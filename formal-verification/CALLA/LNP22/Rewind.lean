import CALLA.LNP22.ZKTools
import CALLA.LNP22.Probability

/-! # Rewinding the last round, and one bound over all challenges

The generic steps of knowledge soundness that LNP22, HyperLNP22 and the CA protocol share. In each
of them only the last challenge `c` needs several transcripts (three); every earlier challenge only
has to avoid a bad set.

* `findTree μP A`: Attema–Cramer–Kohl's rewinding of the last round. Sample the earlier challenges
  `π` and a last challenge `c₀`. If the prover is accepted, scan the other last challenges in a
  uniformly random order and keep the first two that are accepted. The output is the prefix and
  three distinct accepted challenges, or `⊥` (`mem_support_findTree`).
* `findTree_bound`: if the prover is accepted with probability `ε`, a tree is found with
  probability at least `ε − 2/#C`: at a prefix with `a` accepted challenges, it is found with
  probability `a/#C` if `a ≥ 3`, and `a/#C ≤ 2/#C` otherwise.
* `findTree_prefix_le`: the prefix of a found tree is not biased upwards, so a bad set of
  prefixes has at most its probability.
* `seq_union_le`: the sequential union bound. A bad event of a round may depend on the earlier
  rounds, and is bounded only when no earlier bad event happened.
* `probEvent_eq_toOuterMeasure`: the bridge from VCV-io's `Pr[· | mx]` to a `PMF`.

The scan stops at the second extra acceptance, so the expected number of prover runs is at most
`3` (ACK21), proved in `RewindCost.lean` (`findTreeRuns_expect_le`). The time of one prover run is
not modelled, as everywhere in this formalization. `findTree` draws a whole permutation; an
efficient implementation draws the order lazily, without replacement, with the same law of the
examined challenges. -/

open ENNReal OracleComp

namespace CALLA.LNP22

/-- An event has probability at most `1`. -/
theorem toOuterMeasure_le_one {α : Type} (p : PMF α) (s : Set α) : p.toOuterMeasure s ≤ 1 :=
  (MeasureTheory.measure_mono (Set.subset_univ s)).trans
    (le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)))

/-! ## The scan -/

section Scan

variable {Ch : Type} [Fintype Ch] [DecidableEq Ch]

/-- The last challenges in the order `σ` puts them. -/
noncomputable def permList (σ : Equiv.Perm Ch) : List Ch :=
  (List.finRange (Fintype.card Ch)).map fun i => σ ((Fintype.equivFin Ch).symm i)

omit [DecidableEq Ch] in
theorem permList_nodup (σ : Equiv.Perm Ch) : (permList σ).Nodup := by
  refine (List.nodup_finRange _).map ?_
  intro i j h
  simpa using h

omit [DecidableEq Ch] in
theorem mem_permList (σ : Equiv.Perm Ch) (c : Ch) : c ∈ permList σ := by
  simp only [permList, List.mem_map, List.mem_finRange, true_and]
  exact ⟨Fintype.equivFin Ch (σ.symm c), by simp⟩

/-- The first two accepted challenges other than `c₀`, in the order `σ`. As a function it equals
the scan that stops at the second acceptance. -/
noncomputable def scan (A : Ch → Prop) (c₀ : Ch) (σ : Equiv.Perm Ch) : Option (Ch × Ch) :=
  open scoped Classical in
  match (permList σ).filter (fun c => decide (c ≠ c₀ ∧ A c)) with
  | c₁ :: c₂ :: _ => some (c₁, c₂)
  | _ => none

private theorem isSome_match_iff {α : Type} (l : List α) :
    (match l with
      | c₁ :: c₂ :: _ => some (c₁, c₂)
      | _ => none).isSome ↔ 2 ≤ l.length := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp

open scoped Classical in
theorem scan_isSome_iff (A : Ch → Prop) (c₀ : Ch) (σ : Equiv.Perm Ch) :
    (scan A c₀ σ).isSome ↔ 2 ≤ (Finset.univ.filter fun c => c ≠ c₀ ∧ A c).card := by
  unfold scan
  rw [isSome_match_iff]
  have hnd := (permList_nodup σ).filter (fun c => decide (c ≠ c₀ ∧ A c))
  rw [← List.toFinset_card_of_nodup hnd]
  congr! 2
  ext c
  simp [mem_permList]

open scoped Classical in
theorem scan_spec {A : Ch → Prop} {c₀ c₁ c₂ : Ch} {σ : Equiv.Perm Ch}
    (h : scan A c₀ σ = some (c₁, c₂)) :
    c₁ ≠ c₀ ∧ c₂ ≠ c₀ ∧ c₁ ≠ c₂ ∧ A c₁ ∧ A c₂ := by
  unfold scan at h
  have hnd := (permList_nodup σ).filter (fun c => decide (c ≠ c₀ ∧ A c))
  generalize hl : (permList σ).filter (fun c => decide (c ≠ c₀ ∧ A c)) = l at h hnd
  have hmem : ∀ c ∈ l, c ≠ c₀ ∧ A c := fun c hc => by
    rw [← hl] at hc; simpa using (List.mem_filter.mp hc).2
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp at h
  · simp at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have ha := hmem a (by simp)
    have hb := hmem b (by simp)
    exact ⟨ha.1, hb.1, fun hab => (List.nodup_cons.mp hnd).1 (by rw [hab]; exact List.mem_cons_self),
      ha.2, hb.2⟩

end Scan

/-! ## Finding a tree -/

section Tree

variable {Px Ch : Type} [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]

open scoped Classical in
/-- **Rewinding the last round** (ACK21): the prefix `π`, a last challenge `c₀`, and if it is
accepted, the first two other accepted last challenges in a uniformly random order. -/
noncomputable def findTree (μP : PMF Px) (A : Px → Ch → Prop) : PMF (Option (Px × (Fin 3 → Ch))) :=
  μP.bind fun π => (PMF.uniformOfFintype Ch).bind fun c₀ =>
    if A π c₀ then (PMF.uniformOfFintype (Equiv.Perm Ch)).map fun σ =>
      (scan (A π) c₀ σ).map fun cc => (π, ![c₀, cc.1, cc.2])
    else PMF.pure none

omit [Fintype Ch] [Nonempty Ch] [DecidableEq Ch] in
private theorem injective_vec3 {c₀ c₁ c₂ : Ch} (h₁ : c₁ ≠ c₀) (h₂ : c₂ ≠ c₀) (h₁₂ : c₁ ≠ c₂) :
    Function.Injective ![c₀, c₁, c₂] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

open scoped Classical in
/-- A found tree: the sampled prefix, three distinct challenges, all accepted. -/
theorem mem_support_findTree {μP : PMF Px} {A : Px → Ch → Prop} {π : Px} {cs : Fin 3 → Ch}
    (h : some (π, cs) ∈ (findTree μP A).support) : Function.Injective cs ∧ ∀ i, A π (cs i) := by
  simp only [findTree, PMF.mem_support_bind_iff] at h
  obtain ⟨π', -, c₀, -, h⟩ := h
  split_ifs at h with hA
  · rw [PMF.support_map] at h
    obtain ⟨σ, -, hσ⟩ := h
    dsimp only at hσ
    cases hs : scan (A π') c₀ σ with
    | none => rw [hs] at hσ; simp at hσ
    | some cc =>
      rw [hs] at hσ
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hσ
      obtain ⟨rfl, rfl⟩ := hσ
      obtain ⟨h₁, h₂, h₁₂, hA₁, hA₂⟩ := scan_spec hs
      refine ⟨injective_vec3 h₁ h₂ h₁₂, fun i => ?_⟩
      fin_cases i <;> simpa
  · simp at h

open scoped Classical in
/-- A found tree's prefix was sampled from `μP`. -/
theorem mem_support_findTree_prefix {μP : PMF Px} {A : Px → Ch → Prop} {π : Px} {cs : Fin 3 → Ch}
    (h : some (π, cs) ∈ (findTree μP A).support) : π ∈ μP.support := by
  simp only [findTree, PMF.mem_support_bind_iff] at h
  obtain ⟨π', hπ', c₀, -, h⟩ := h
  split_ifs at h with hA
  · rw [PMF.support_map] at h
    obtain ⟨σ, -, hσ⟩ := h
    dsimp only at hσ
    cases hs : scan (A π') c₀ σ with
    | none => rw [hs] at hσ; simp at hσ
    | some cc =>
      rw [hs] at hσ
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hσ
      exact hσ.1 ▸ hπ'
  · simp at h

open scoped Classical in
/-- At one prefix: if `a` last challenges are accepted, a tree is found with probability `a/#C`
when `a ≥ 3`, and `a/#C ≤ 2/#C` otherwise. -/
private theorem findTree_bound_at (A : Ch → Prop) :
    (PMF.uniformOfFintype Ch).toOuterMeasure {c | A c} ≤
      ((PMF.uniformOfFintype Ch).bind fun c₀ =>
        if A c₀ then (PMF.uniformOfFintype (Equiv.Perm Ch)).map fun σ =>
          (scan A c₀ σ).map fun cc => (c₀, cc)
        else PMF.pure none).toOuterMeasure {t | t.isSome} + 2 / Fintype.card Ch := by
  set a := (Finset.univ.filter fun c => A c).card with ha
  rw [PMF.toOuterMeasure_uniformOfFintype_apply]
  have hcard : Fintype.card {c | A c} = a := by
    rw [ha, ← Fintype.card_subtype]; rfl
  rw [hcard]
  by_cases h3 : 3 ≤ a
  · refine le_trans (le_of_eq ?_) le_self_add
    rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
    have hterm : ∀ c₀, PMF.uniformOfFintype Ch c₀ *
        (if A c₀ then (PMF.uniformOfFintype (Equiv.Perm Ch)).map fun σ =>
          (scan A c₀ σ).map fun cc => (c₀, cc) else PMF.pure none).toOuterMeasure {t | t.isSome} =
        if A c₀ then (Fintype.card Ch : ℝ≥0∞)⁻¹ else 0 := by
      intro c₀
      rw [PMF.uniformOfFintype_apply]
      split_ifs with hA
      · rw [PMF.toOuterMeasure_map_apply]
        have hall : (fun σ => (scan A c₀ σ).map fun cc => (c₀, cc)) ⁻¹' {t | t.isSome} = Set.univ := by
          ext σ
          simp only [Set.mem_preimage, Set.mem_setOf_eq, Option.isSome_map, Set.mem_univ, iff_true]
          rw [scan_isSome_iff]
          have : (Finset.univ.filter fun c => c ≠ c₀ ∧ A c) = (Finset.univ.filter fun c => A c).erase c₀ := by
            ext c; simp [and_comm]
          rw [this, Finset.card_erase_of_mem (by simpa using hA)]
          omega
        rw [hall, PMF.toOuterMeasure_apply_eq_one_iff _ _ |>.mpr (Set.subset_univ _), mul_one]
      · rw [PMF.toOuterMeasure_pure_apply]
        simp
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  · have : (a : ℝ≥0∞) / Fintype.card Ch ≤ 2 / Fintype.card Ch := by
      gcongr; exact_mod_cast (by omega : a ≤ 2)
    exact this.trans le_add_self

open scoped Classical in
/-- **Rewinding finds a tree** (ACK21, last round): `ε ≤ Pr[found] + 2/#C`. -/
theorem findTree_bound (μP : PMF Px) (A : Px → Ch → Prop) :
    (μP.bind fun π => (PMF.uniformOfFintype Ch).map fun c => decide (A π c)) true ≤
      (findTree μP A).toOuterMeasure {t | t.isSome} + 2 / Fintype.card Ch := by
  rw [PMF.bind_apply, findTree, PMF.toOuterMeasure_bind_apply]
  calc ∑' π, μP π * ((PMF.uniformOfFintype Ch).map fun c => decide (A π c)) true
      ≤ ∑' π, μP π * (((PMF.uniformOfFintype Ch).bind fun c₀ =>
          if A π c₀ then (PMF.uniformOfFintype (Equiv.Perm Ch)).map fun σ =>
            (scan (A π) c₀ σ).map fun cc => (π, ![c₀, cc.1, cc.2])
          else PMF.pure none).toOuterMeasure {t | t.isSome} + 2 / Fintype.card Ch) := by
        refine ENNReal.tsum_le_tsum fun π => mul_le_mul' le_rfl ?_
        have h1 : ((PMF.uniformOfFintype Ch).map fun c => decide (A π c)) true =
            (PMF.uniformOfFintype Ch).toOuterMeasure {c | A π c} := by
          rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
          congr 1; ext c; simp
        have h2 : ((PMF.uniformOfFintype Ch).bind fun c₀ =>
            if A π c₀ then (PMF.uniformOfFintype (Equiv.Perm Ch)).map fun σ =>
              (scan (A π) c₀ σ).map fun cc => (π, ![c₀, cc.1, cc.2])
            else PMF.pure none).toOuterMeasure {t | t.isSome} =
            ((PMF.uniformOfFintype Ch).bind fun c₀ =>
            if A π c₀ then (PMF.uniformOfFintype (Equiv.Perm Ch)).map fun σ =>
              (scan (A π) c₀ σ).map fun cc => (c₀, cc)
            else PMF.pure none).toOuterMeasure {t | t.isSome} := by
          rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
          congr 1; ext c₀; congr 1
          split_ifs
          · rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
            congr 1; ext σ; simp
          · simp [PMF.toOuterMeasure_pure_apply]
        rw [h1, h2]
        exact findTree_bound_at (A π)
    _ = _ := by
        simp_rw [mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

open scoped Classical in
/-- **The prefix of a found tree is not biased upwards.** -/
theorem findTree_prefix_le (μP : PMF Px) (A : Px → Ch → Prop) (S : Set Px) :
    (findTree μP A).toOuterMeasure {t | ∃ π cs, t = some (π, cs) ∧ π ∈ S} ≤ μP.toOuterMeasure S := by
  rw [findTree, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun π => ?_
  rw [Set.indicator_apply]
  split_ifs with hS
  · exact mul_le_of_le_one_right' (toOuterMeasure_le_one _ _)
  · refine le_of_eq (mul_eq_zero_of_right _ ?_)
    refine (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr ?_
    rw [Set.disjoint_left]
    rintro t ht ⟨π', cs, rfl, hπ'⟩
    simp only [PMF.mem_support_bind_iff] at ht
    obtain ⟨c₀, -, ht⟩ := ht
    split_ifs at ht
    · rw [PMF.support_map] at ht
      obtain ⟨σ, -, hσ⟩ := ht
      dsimp only at hσ
      cases hs : scan (A π) c₀ σ with
      | none => rw [hs] at hσ; simp at hσ
      | some cc =>
        rw [hs] at hσ
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hσ
        exact hS (by rw [hσ.1]; exact hπ')
    · simp at ht

end Tree

/-! ## The sequential union bound -/

/-- **One bound over all challenges**: a bad event of the first round, then one of the second round
that is bounded whenever the first did not happen. Nested, it covers any number of rounds. -/
theorem seq_union_le {α β : Type} (A : PMF α) (B : α → PMF β) (P : α → Prop) (Q : α → β → Prop)
    (ε₁ ε₂ : ℝ≥0∞) (h₁ : A.toOuterMeasure {a | P a} ≤ ε₁)
    (h₂ : ∀ a, ¬ P a → (B a).toOuterMeasure {b | Q a b} ≤ ε₂) :
    (A.bind fun a => (B a).map (a, ·)).toOuterMeasure {x | P x.1 ∨ Q x.1 x.2} ≤ ε₁ + ε₂ := by
  classical
  rw [PMF.toOuterMeasure_bind_apply]
  calc _ ≤ ∑' a, ({a | P a}.indicator A a + A a * ε₂) := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        rw [PMF.toOuterMeasure_map_apply, Set.indicator_apply]
        split_ifs with hP
        · exact (mul_le_of_le_one_right' (toOuterMeasure_le_one _ _)).trans le_self_add
        · rw [zero_add]
          simp only [Set.mem_setOf_eq] at hP
          refine mul_le_mul' le_rfl ((le_of_eq ?_).trans (h₂ a hP))
          congr 1; ext b; simp [hP]
    _ = A.toOuterMeasure {a | P a} + ε₂ := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
          PMF.toOuterMeasure_apply]
    _ ≤ ε₁ + ε₂ := add_le_add h₁ le_rfl

/-! ## From `ProbComp` to `PMF` -/

/-- A `ProbComp` whose distribution is a `PMF` `P`: its event probabilities are `P`'s. -/
theorem probEvent_eq_toOuterMeasure {α : Type} (mx : ProbComp α) (P : PMF α)
    (h : 𝒟[mx] = liftM P) (p : α → Prop) : Pr[p | mx] = P.toOuterMeasure {x | p x} := by
  rw [probEvent_def, h, SPMF.liftM_eq_map]
  show (P.map Option.some).toOuterMeasure _ = _
  rw [PMF.toOuterMeasure_map_apply, Set.preimage_image_eq _ (Option.some_injective α)]

end CALLA.LNP22
