import CALLA.Core.PMF
import CALLA.LNP22.Rewind

/-! # The generic extraction bound: binding by the most likely opening

An abstract protocol whose last challenge needs three transcripts (`TreeSpec`): a found tree is
interpreted either as a solution of a hard problem (`inl`, e.g. a short kernel vector of the
commitment matrix) or as an opening of the first message (`inr`). Two trees at the same coins with
different openings give a solution too (binding), and an opening that is no bad set's victim gives
a witness. Everything is fixed by `ω`, the coins and public data before the first challenge.

* `extractor`: find one tree and output its opening's witness. `red₁`: find one tree and output
  its solution. `red₂`: find two trees and output the two-tree solution if their openings differ.
* `extract_bound`: the extractor fails only if a tree is not found, or one of the reductions
  succeeds, or a bad set is hit:
  `ε ≤ Pr[E outputs a witness] + 2/#C + β + Adv(red₁) + θ + Adv(red₂)/θ`, for every `θ > 0`.
  `extract_bound_real` takes the best `θ`: `+ 2 √Adv(red₂)`.

**The proof** (per `ω`). Let `q(o)` be the probability that the found tree has opening `o`, `g` its
total, and `O*` the most likely opening, which depends only on `ω`.
- A found tree whose opening is `O*` gives a witness unless its earlier challenges are bad for
  `O*`. As `O*` is fixed by `ω`, that has probability at most `β` (`findTree_prefix_le`).
- Other openings have probability `g − q(O*)`.
- `red₂` succeeds with probability at least `Σ_{o ≠ o'} q(o) q(o') ≥ g (g − q(O*))`.
- So `g − q(O*) ≤ θ + Adv(red₂)/θ`: split on `g ≤ θ`.

`O*` exists only in the proof: no algorithm computes it. -/

open ENNReal

namespace CALLA.LNP22

/-- An abstract protocol whose last round needs three transcripts. -/
structure TreeSpec (Ω Px Ch Op Sol Wit : Type) where
  /-- The prover with coins `ω` is accepted on the challenges `(π, c)`. -/
  Acc : Ω → Px → Ch → Prop
  /-- A tree: a solution, or an opening. -/
  interp : Ω → Px → (Fin 3 → Ch) → Sol ⊕ Op
  /-- Two trees at the same coins. -/
  two : Ω → Px → (Fin 3 → Ch) → Px → (Fin 3 → Ch) → Sol
  /-- The witness read from an opening. -/
  wit : Ω → Px → Op → Wit
  /-- A bad set of earlier challenges for an opening. -/
  Bad : Ω → Op → Px → Prop
  IsSol : Ω → Sol → Prop
  IsWit : Ω → Wit → Prop

namespace TreeSpec

variable {Ω Px Ch Op Sol Wit : Type} (S : TreeSpec Ω Px Ch Op Sol Wit)

/-- Three distinct challenges, all accepted. -/
def Valid (ω : Ω) (π : Px) (cs : Fin 3 → Ch) : Prop :=
  Function.Injective cs ∧ ∀ i, S.Acc ω π (cs i)

/-- What the extraction needs of the protocol. -/
structure Sound : Prop where
  h_in : ∀ ω π cs s, S.Valid ω π cs → S.interp ω π cs = Sum.inl s → S.IsSol ω s
  h_two : ∀ ω π cs π' cs' o o', S.Valid ω π cs → S.Valid ω π' cs' →
    S.interp ω π cs = Sum.inr o → S.interp ω π' cs' = Sum.inr o' → o ≠ o' →
    S.IsSol ω (S.two ω π cs π' cs')
  h_wit : ∀ ω π cs o, S.Valid ω π cs → S.interp ω π cs = Sum.inr o → ¬ S.Bad ω o π →
    S.IsWit ω (S.wit ω π o)

/-- The opening of a found tree. -/
def openOf (ω : Ω) : Option (Px × (Fin 3 → Ch)) → Option Op
  | some (π, cs) => (S.interp ω π cs).getRight?
  | none => none

/-- The solution of a found tree. -/
def solOf (ω : Ω) : Option (Px × (Fin 3 → Ch)) → Option Sol
  | some (π, cs) => (S.interp ω π cs).getLeft?
  | none => none

/-- The witness of a found tree's opening. -/
def witOf (ω : Ω) : Option (Px × (Fin 3 → Ch)) → Option Wit
  | some (π, cs) => (S.interp ω π cs).getRight?.map (S.wit ω π)
  | none => none

/-- The two-tree solution, when both trees open and their openings differ. -/
noncomputable def twoOf [DecidableEq Op] (ω : Ω) : Option (Px × (Fin 3 → Ch)) → Option (Px × (Fin 3 → Ch)) →
    Option Sol
  | some (π, cs), some (π', cs') =>
    match S.interp ω π cs, S.interp ω π' cs' with
    | Sum.inr o, Sum.inr o' => if o = o' then none else some (S.two ω π cs π' cs')
    | _, _ => none
  | _, _ => none

variable [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]

/-- **The extractor**: one tree, and its opening's witness. -/
noncomputable def extractor (μP : PMF Px) (ω : Ω) : PMF (Option Wit) :=
  (findTree μP (S.Acc ω)).map (S.witOf ω)

/-- **The first reduction**: one tree, and its solution. -/
noncomputable def red₁ (μP : PMF Px) (ω : Ω) : PMF (Option Sol) :=
  (findTree μP (S.Acc ω)).map (S.solOf ω)

/-- **The second reduction**: two trees at the same coins, and the two-tree solution. -/
noncomputable def red₂ [DecidableEq Op] (μP : PMF Px) (ω : Ω) : PMF (Option Sol) :=
  (findTree μP (S.Acc ω)).bind fun t => (findTree μP (S.Acc ω)).map (S.twoOf ω t)

open scoped Classical in
/-- The prover is accepted. -/
noncomputable def accGame (μΩ : PMF Ω) (μP : PMF Px) : PMF Bool :=
  μΩ.bind fun ω => μP.bind fun π => (PMF.uniformOfFintype Ch).map fun c => decide (S.Acc ω π c)

open scoped Classical in
/-- The extractor outputs a witness. -/
noncomputable def extGame (μΩ : PMF Ω) (μP : PMF Px) : PMF Bool :=
  μΩ.bind fun ω => (S.extractor μP ω).map fun ow => decide (∃ w, ow = some w ∧ S.IsWit ω w)

open scoped Classical in
/-- The first reduction outputs a solution. -/
noncomputable def red₁Game (μΩ : PMF Ω) (μP : PMF Px) : PMF Bool :=
  μΩ.bind fun ω => (S.red₁ μP ω).map fun os => decide (∃ x, os = some x ∧ S.IsSol ω x)

open scoped Classical in
/-- The second reduction outputs a solution. -/
noncomputable def red₂Game [DecidableEq Op] (μΩ : PMF Ω) (μP : PMF Px) : PMF Bool :=
  μΩ.bind fun ω => (S.red₂ μP ω).map fun os => decide (∃ x, os = some x ∧ S.IsSol ω x)

end TreeSpec

/-! ## Tools -/

theorem map_decide_true {α : Type} (p : PMF α) (P : α → Prop) [DecidablePred P] :
    (p.map fun x => decide (P x)) true = p.toOuterMeasure {x | P x} := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  congr 1; ext x; simp

/-! ## The bound at fixed coins -/

namespace TreeSpec

variable {Ω Px Ch Op Sol Wit : Type} (S : TreeSpec Ω Px Ch Op Sol Wit)
  [Fintype Ch] [Nonempty Ch] [DecidableEq Ch] (μP : PMF Px)

theorem valid_of_mem {ω : Ω} {π : Px} {cs : Fin 3 → Ch}
    (h : some (π, cs) ∈ (findTree μP (S.Acc ω)).support) : S.Valid ω π cs :=
  mem_support_findTree h

/-- A sum over the support is at least another, when its terms are. -/
private theorem tsum_le_tsum_support {α : Type} (p : PMF α) (X Y : α → ℝ≥0∞)
    (h : ∀ a ∈ p.support, Y a ≤ X a) : ∑' a, p a * Y a ≤ ∑' a, p a * X a :=
  ENNReal.tsum_le_tsum fun a => by
    rcases eq_or_ne (p a) 0 with ha | ha
    · simp [ha]
    · exact mul_le_mul' le_rfl (h a ((PMF.mem_support_iff _ _).mpr ha))

open scoped Classical in
/-- **A found tree at fixed coins**: a solution, a witness, a bad prefix for `O`, or an opening other
than `O`. -/
theorem found_le (hS : S.Sound) (ω : Ω) (O : Op) :
    (findTree μP (S.Acc ω)).toOuterMeasure {t | t.isSome} ≤
      (findTree μP (S.Acc ω)).toOuterMeasure {t | ∃ x, S.solOf ω t = some x ∧ S.IsSol ω x} +
      (findTree μP (S.Acc ω)).toOuterMeasure {t | ∃ w, S.witOf ω t = some w ∧ S.IsWit ω w} +
      μP.toOuterMeasure {π | S.Bad ω O π} +
      ((findTree μP (S.Acc ω)).map (S.openOf ω)).toOuterMeasure
        {oo | ∃ o, oo = some o ∧ o ≠ O} := by
  set F := findTree μP (S.Acc ω)
  rw [PMF.toOuterMeasure_map_apply]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl
    (findTree_prefix_le μP (S.Acc ω) {π | S.Bad ω O π})) le_rfl)
  rw [← PMF.toOuterMeasure_apply_inter_support]
  refine (MeasureTheory.measure_mono ?_).trans ((MeasureTheory.measure_union_le _ _).trans
    (add_le_add ((MeasureTheory.measure_union_le _ _).trans
      (add_le_add (MeasureTheory.measure_union_le _ _) le_rfl)) le_rfl))
  rintro t ⟨ht, hsupp⟩
  obtain ⟨⟨π, cs⟩, rfl⟩ := Option.isSome_iff_exists.mp ht
  have hv := valid_of_mem S μP hsupp
  cases hi : S.interp ω π cs with
  | inl x =>
    refine Or.inl (Or.inl (Or.inl ⟨x, by simp [solOf, hi], hS.h_in ω π cs x hv hi⟩))
  | inr o =>
    by_cases hO : o = O
    · subst hO
      by_cases hB : S.Bad ω o π
      · exact Or.inl (Or.inr ⟨π, cs, rfl, hB⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨S.wit ω π o, by simp [witOf, hi],
          hS.h_wit ω π cs o hv hi hB⟩))
    · exact Or.inr ⟨o, by simp [openOf, hi], hO⟩

open scoped Classical in
/-- **The second reduction at fixed coins** succeeds with probability at least
`Σ_o q(o) · Σ_{o' ≠ o} q(o')`. -/
theorem red₂_ge [Fintype Op] [DecidableEq Op] (hS : S.Sound) (ω : Ω) :
    ∑ o, ((findTree μP (S.Acc ω)).map (S.openOf ω)) (some o) *
        ∑ o' ∈ Finset.univ.erase o, ((findTree μP (S.Acc ω)).map (S.openOf ω)) (some o') ≤
      (S.red₂ μP ω).toOuterMeasure {os | ∃ x, os = some x ∧ S.IsSol ω x} := by
  set F := findTree μP (S.Acc ω)
  set q := F.map (S.openOf ω)
  set h : Option Op → ℝ≥0∞ := fun oo => match oo with
    | some o => ∑ o' ∈ Finset.univ.erase o, q (some o')
    | none => 0
  have hsum : ∑ o, q (some o) * ∑ o' ∈ Finset.univ.erase o, q (some o') = ∑' oo, q oo * h oo := by
    rw [tsum_option _ ENNReal.summable, tsum_fintype]
    simp [h]
  rw [hsum, tsum_map_mul, red₂, PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum_support F _ _ fun t ht => ?_
  rw [PMF.toOuterMeasure_map_apply]
  cases hot : S.openOf ω t with
  | none => exact zero_le
  | some o =>
    obtain ⟨⟨π, cs⟩, rfl⟩ : ∃ x, t = some x := by
      cases t with
      | none => simp [openOf] at hot
      | some x => exact ⟨x, rfl⟩
    have hi : S.interp ω π cs = Sum.inr o := by
      simp only [openOf] at hot
      cases hh : S.interp ω π cs <;> simp_all
    have hv := valid_of_mem S μP ht
    show ∑ o' ∈ Finset.univ.erase o, q (some o') ≤ _
    have hq' : F.toOuterMeasure {t' | ∃ o', S.openOf ω t' = some o' ∧ o' ≠ o} =
        q.toOuterMeasure {oo | ∃ o', oo = some o' ∧ o' ≠ o} :=
      (PMF.toOuterMeasure_map_apply (S.openOf ω) F {oo | ∃ o', oo = some o' ∧ o' ≠ o}).symm
    have hq : ∑ o' ∈ Finset.univ.erase o, q (some o') =
        F.toOuterMeasure {t' | ∃ o', S.openOf ω t' = some o' ∧ o' ≠ o} := by
      rw [hq', PMF.toOuterMeasure_apply_fintype, Fintype.sum_option]
      simp only [Set.indicator_apply, Set.mem_setOf_eq, reduceCtorEq, false_and, exists_false,
        if_false, zero_add, Option.some.injEq, exists_eq_left']
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      congr 1
      ext o'; simp
    rw [hq, ← PMF.toOuterMeasure_apply_inter_support]
    refine MeasureTheory.measure_mono ?_
    rintro t' ⟨⟨o', hot', hne⟩, hsupp'⟩
    obtain ⟨⟨π', cs'⟩, rfl⟩ : ∃ x, t' = some x := by
      cases t' with
      | none => simp [openOf] at hot'
      | some x => exact ⟨x, rfl⟩
    have hi' : S.interp ω π' cs' = Sum.inr o' := by
      simp only [openOf] at hot'
      cases hh : S.interp ω π' cs' <;> simp_all
    refine ⟨S.two ω π cs π' cs', ?_, hS.h_two ω π cs π' cs' o o' hv (valid_of_mem S μP hsupp') hi hi'
      (Ne.symm hne)⟩
    simp [twoOf, hi, hi', Ne.symm hne]

open scoped Classical in
/-- **At fixed coins**, with `O` the most likely opening: a found tree is a solution, a witness, a
bad prefix (`β`), or another opening, whose probability is at most `θ + Adv(red₂)/θ`. -/
theorem found_bound [Fintype Op] [Nonempty Op] [DecidableEq Op] (hS : S.Sound) (ω : Ω) (β θ : ℝ≥0∞)
    (hθ : θ ≠ 0) (hθt : θ ≠ ⊤) (hβ : ∀ o, μP.toOuterMeasure {π | S.Bad ω o π} ≤ β) :
    (findTree μP (S.Acc ω)).toOuterMeasure {t | t.isSome} ≤
      (findTree μP (S.Acc ω)).toOuterMeasure {t | ∃ x, S.solOf ω t = some x ∧ S.IsSol ω x} +
      (findTree μP (S.Acc ω)).toOuterMeasure {t | ∃ w, S.witOf ω t = some w ∧ S.IsWit ω w} + β + θ +
      (S.red₂ μP ω).toOuterMeasure {os | ∃ x, os = some x ∧ S.IsSol ω x} / θ := by
  set F := findTree μP (S.Acc ω)
  set q := F.map (S.openOf ω)
  obtain ⟨O, -, hO⟩ := Finset.exists_max_image Finset.univ (fun o => q (some o)) Finset.univ_nonempty
  set g := ∑ o, q (some o)
  set r := ∑ o ∈ Finset.univ.erase O, q (some o)
  have hrest : ∀ o, (∑ o' ∈ Finset.univ.erase o, q (some o')) + q (some o) = g := fun o =>
    Finset.sum_erase_add _ _ (Finset.mem_univ o)
  have hfin : ∀ o, q (some o) ≠ ⊤ := fun o => PMF.apply_ne_top _ _
  -- every other opening's mass is at least `r`
  have hge : ∀ o, r ≤ ∑ o' ∈ Finset.univ.erase o, q (some o') := fun o => by
    refine ENNReal.le_of_add_le_add_right (hfin O) ?_
    rw [hrest O, ← hrest o]
    exact add_le_add le_rfl (hO o (Finset.mem_univ o))
  have hred : g * r ≤ (S.red₂ μP ω).toOuterMeasure {os | ∃ x, os = some x ∧ S.IsSol ω x} :=
    calc g * r = ∑ o, q (some o) * r := Finset.sum_mul _ _ _
      _ ≤ ∑ o, q (some o) * ∑ o' ∈ Finset.univ.erase o, q (some o') :=
          Finset.sum_le_sum fun o _ => mul_le_mul' le_rfl (hge o)
      _ ≤ _ := red₂_ge S μP hS ω
  have hr : r ≤ θ + g * r / θ := by
    rcases le_or_gt g θ with hg | hg
    · exact ((Finset.sum_le_sum_of_subset (Finset.erase_subset O Finset.univ)).trans hg).trans
        le_self_add
    · refine le_trans ?_ le_add_self
      calc r = r * θ / θ := (ENNReal.mul_div_cancel_right hθ hθt).symm
        _ ≤ r * g / θ := by gcongr
        _ = g * r / θ := by rw [mul_comm]
  have hS4 : q.toOuterMeasure {oo | ∃ o, oo = some o ∧ o ≠ O} = r := by
    rw [PMF.toOuterMeasure_apply_fintype, Fintype.sum_option]
    simp only [Set.indicator_apply, Set.mem_setOf_eq, reduceCtorEq, false_and, exists_false,
      if_false, zero_add, Option.some.injEq, exists_eq_left']
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1
    ext o; simp
  calc _ ≤ _ := found_le S μP hS ω O
    _ ≤ (F.toOuterMeasure {t | ∃ x, S.solOf ω t = some x ∧ S.IsSol ω x} +
          F.toOuterMeasure {t | ∃ w, S.witOf ω t = some w ∧ S.IsWit ω w}) + β +
          (θ + (S.red₂ μP ω).toOuterMeasure {os | ∃ x, os = some x ∧ S.IsSol ω x} / θ) := by
        rw [hS4]
        exact add_le_add (add_le_add le_rfl (hβ O)) (hr.trans (add_le_add le_rfl
          (ENNReal.div_le_div_right hred θ)))
    _ = _ := by ring

end TreeSpec

/-! ## The bound -/

namespace TreeSpec

variable {Ω Px Ch Op Sol Wit : Type} (S : TreeSpec Ω Px Ch Op Sol Wit)
  [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]

open scoped Classical in
/-- **The extraction bound**: for every `θ > 0`,
`ε ≤ Pr[E outputs a witness] + 2/#C + β + Adv(red₁) + θ + Adv(red₂)/θ`, when every bad set has
probability at most `β` for every coins and every opening. -/
theorem extract_bound [Fintype Op] [Nonempty Op] [DecidableEq Op] (hS : S.Sound) (μΩ : PMF Ω)
    (μP : PMF Px) (β : ℝ≥0∞) (hβ : ∀ ω o, μP.toOuterMeasure {π | S.Bad ω o π} ≤ β) (θ : ℝ≥0∞)
    (hθ : θ ≠ 0) (hθt : θ ≠ ⊤) :
    S.accGame μΩ μP true ≤ S.extGame μΩ μP true + 2 / Fintype.card Ch + β + S.red₁Game μΩ μP true +
      θ + S.red₂Game μΩ μP true / θ := by
  simp only [accGame, extGame, red₁Game, red₂Game, PMF.bind_apply]
  set E : Ω → ℝ≥0∞ := fun ω => ((S.extractor μP ω).map fun ow =>
    decide (∃ w, ow = some w ∧ S.IsWit ω w)) true
  set A₁ : Ω → ℝ≥0∞ := fun ω => ((S.red₁ μP ω).map fun os => decide (∃ x, os = some x ∧ S.IsSol ω x)) true
  set A₂ : Ω → ℝ≥0∞ := fun ω => ((S.red₂ μP ω).map fun os => decide (∃ x, os = some x ∧ S.IsSol ω x)) true
  have hω : ∀ ω, (μP.bind fun π => (PMF.uniformOfFintype Ch).map fun c => decide (S.Acc ω π c)) true ≤
      E ω + A₁ ω + β + θ + A₂ ω / θ + 2 / Fintype.card Ch := by
    intro ω
    refine (findTree_bound μP (S.Acc ω)).trans (add_le_add ?_ le_rfl)
    have hE : E ω = (findTree μP (S.Acc ω)).toOuterMeasure
        {t | ∃ w, S.witOf ω t = some w ∧ S.IsWit ω w} := by
      simp only [E, map_decide_true, extractor, PMF.toOuterMeasure_map_apply]; rfl
    have hA₁ : A₁ ω = (findTree μP (S.Acc ω)).toOuterMeasure
        {t | ∃ x, S.solOf ω t = some x ∧ S.IsSol ω x} := by
      simp only [A₁, map_decide_true, red₁, PMF.toOuterMeasure_map_apply]; rfl
    have hA₂ : A₂ ω = (S.red₂ μP ω).toOuterMeasure {os | ∃ x, os = some x ∧ S.IsSol ω x} := by
      simp only [A₂, map_decide_true]
    rw [hE, hA₁, hA₂]
    exact (found_bound S μP hS ω β θ hθ hθt (hβ ω)).trans (le_of_eq (by ring))
  calc ∑' ω, μΩ ω * _ ≤ ∑' ω, μΩ ω * (E ω + A₁ ω + β + θ + A₂ ω / θ + 2 / Fintype.card Ch) :=
        ENNReal.tsum_le_tsum fun ω => mul_le_mul' le_rfl (hω ω)
    _ = (∑' ω, μΩ ω * E ω) + (∑' ω, μΩ ω * A₁ ω) + β + θ + (∑' ω, μΩ ω * A₂ ω) / θ +
          2 / Fintype.card Ch := by
        simp only [mul_add, ENNReal.tsum_add, div_eq_mul_inv, ← mul_assoc,
          ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ = _ := by ring

open scoped Classical in
/-- **The extraction bound at the best `θ`**, over the reals:
`ε ≤ Pr[E outputs a witness] + 2/#C + β + Adv(red₁) + 2 √Adv(red₂)`. -/
theorem extract_bound_real [Fintype Op] [Nonempty Op] [DecidableEq Op] (hS : S.Sound)
    (μΩ : PMF Ω) (μP : PMF Px) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ : ∀ ω o, μP.toOuterMeasure {π | S.Bad ω o π} ≤ ENNReal.ofReal β) :
    (S.accGame μΩ μP true).toReal ≤ (S.extGame μΩ μP true).toReal + 2 / Fintype.card Ch + β +
      (S.red₁Game μΩ μP true).toReal + 2 * Real.sqrt (S.red₂Game μΩ μP true).toReal := by
  set a₂ := (S.red₂Game μΩ μP true).toReal with ha₂
  have hN : (0 : ℝ) < Fintype.card Ch := by exact_mod_cast Fintype.card_pos
  have key : ∀ θ : ℝ, 0 < θ → (S.accGame μΩ μP true).toReal ≤
      (S.extGame μΩ μP true).toReal + 2 / Fintype.card Ch + β + (S.red₁Game μΩ μP true).toReal +
        θ + a₂ / θ := by
    intro θ hθ
    have h := S.extract_bound hS μΩ μP (ENNReal.ofReal β) hβ (ENNReal.ofReal θ)
      (by simpa using hθ) ENNReal.ofReal_ne_top
    have h2N : (2 : ℝ≥0∞) / Fintype.card Ch ≠ ⊤ :=
      ENNReal.div_ne_top (by norm_num) (by exact_mod_cast Fintype.card_ne_zero)
    have hdiv : S.red₂Game μΩ μP true / ENNReal.ofReal θ ≠ ⊤ :=
      ENNReal.div_ne_top (PMF.apply_ne_top _ _) (by simpa using hθ)
    have hR := ENNReal.toReal_mono (by
      simp only [ne_eq, ENNReal.add_eq_top, not_or]
      exact ⟨⟨⟨⟨⟨PMF.apply_ne_top _ _, h2N⟩, ENNReal.ofReal_ne_top⟩, PMF.apply_ne_top _ _⟩,
        ENNReal.ofReal_ne_top⟩, hdiv⟩) h
    rw [ENNReal.toReal_add (by simp [ENNReal.add_eq_top, PMF.apply_ne_top, h2N]) hdiv,
      ENNReal.toReal_add (by simp [ENNReal.add_eq_top, PMF.apply_ne_top, h2N]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_add (by simp [ENNReal.add_eq_top, PMF.apply_ne_top, h2N]) (PMF.apply_ne_top _ _),
      ENNReal.toReal_add (by simp [ENNReal.add_eq_top, PMF.apply_ne_top, h2N]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_add (PMF.apply_ne_top _ _) h2N, ENNReal.toReal_div, ENNReal.toReal_div,
      ENNReal.toReal_ofReal hβ0, ENNReal.toReal_ofReal hθ.le, ENNReal.toReal_natCast] at hR
    simpa using hR
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ a₂) with h0 | hpos
  · have h0' : a₂ = 0 := h0.symm
    rw [h0', Real.sqrt_zero, mul_zero, add_zero]
    refine le_of_forall_pos_le_add fun θ hθ => ?_
    have := key θ hθ
    rw [h0', zero_div, add_zero] at this
    exact this
  · have hs := Real.sqrt_pos.mpr hpos
    have := key (Real.sqrt a₂) hs
    rwa [Real.div_sqrt, add_assoc _ (Real.sqrt a₂), ← two_mul] at this

end TreeSpec

end CALLA.LNP22
