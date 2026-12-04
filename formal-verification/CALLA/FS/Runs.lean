import CALLA.FS.KS
import CALLA.LNP22.RewindCost

/-! # The extractor's expected number of continuations

The formalization models no running time; it counts the substance, as `LNP22.RewindCost` does: the
continuations the extractor runs, one per scanned challenge other than the proof's own `c₀`. Each
continuation is the rest of a prover run from the forked context, then the verifier. The initial
replay of the log is not counted.

- **The instrumented scan** (`scanMC`) is `scanM` with that count (`fst_scanMC`).
- **Its law, with a table** (`lawP_count_scanMC`): the count is `scanStop` on the scanned list
  without `c₀`, that is `LNP22.scanRuns`, for a table of continuations.
- **Per context** (`runs_at_le`): the ACK21 count `LNP22.sum_treeRuns_le` bounds the expected
  number of continuations of an accepted run by `2`.
- **The extractor's count** (`fsTreeC`, `fsRuns`; its first component is `fsTree`, `fst_fsTreeC`).
  A gated proof is accepted (`verify_gated_accept`), so the count is that of the combined run
  (`runs_le_comb`); summed over the last point's fresh index it is at most `2·(Q + r)`
  (`runs_comb_le`, `fsExt_runs`). As in AFK22, the cost is linear in `Q`: a prover can make each
  of its fresh queries a candidate last point. -/

open OracleComp OracleSpec ENNReal

namespace CALLA.FS

section Count

variable {C T : Type} [DecidableEq C]

/-- **The instrumented scan**: `scanM`, with the number of entries other than `c₀` it visits. -/
noncomputable def scanMC (get : C → ProbComp (Option T)) (c₀ : C) :
    List C → ℕ → ProbComp (List (C × T) × ℕ)
  | [], _ => pure ([], 0)
  | _ :: _, 0 => pure ([], 0)
  | c :: l, k + 1 => do
      let o ← get c
      match o with
      | some t => (fun p => ((c, t) :: p.1, p.2 + if c = c₀ then 0 else 1)) <$> scanMC get c₀ l k
      | none => (fun p => (p.1, p.2 + if c = c₀ then 0 else 1)) <$> scanMC get c₀ l (k + 1)

/-- **The instrumented scan is the scan.** -/
theorem fst_scanMC (get : C → ProbComp (Option T)) (c₀ : C) :
    ∀ (l : List C) (k : ℕ), Prod.fst <$> scanMC get c₀ l k = scanM get l k
  | [], _ => by simp [scanMC, scanM]
  | _ :: _, 0 => by simp [scanMC, scanM]
  | c :: l, k + 1 => by
    simp only [scanMC, scanM, map_bind]
    congr 1; funext o
    rcases o with _ | t
    · dsimp only
      rw [← fst_scanMC get c₀ l (k + 1), Functor.map_map]
    · dsimp only
      rw [← fst_scanMC get c₀ l k, Functor.map_map, Functor.map_map]

open Classical in
/-- **The count with a table**: `scanStop` on the list without `c₀`, accepting the table's
`some` entries. -/
noncomputable def countT (tbl : C → Option T) (c₀ : C) (l : List C) (k : ℕ) : ℕ :=
  (LNP22.scanStop (fun c => (tbl c).isSome) k (l.filter fun c => decide (c ≠ c₀))).2

open Classical in
theorem countT_cons (tbl : C → Option T) (c₀ c : C) (l : List C) (k : ℕ) :
    countT tbl c₀ (c :: l) (k + 1) = if c = c₀ then countT tbl c₀ l (k + 1) else
      (if (tbl c).isSome then countT tbl c₀ l k else countT tbl c₀ l (k + 1)) + 1 := by
  unfold countT
  by_cases hc : c = c₀
  · simp [hc]
  · rw [if_neg hc, List.filter_cons_of_pos (by simpa using hc)]
    simp only [LNP22.scanStop]
    split_ifs <;> rfl

open Classical in
theorem countT_update (tbl : C → Option T) (c₀ c : C) (v : Option T) (l : List C) (hc : c ∉ l)
    (k : ℕ) : countT (Function.update tbl c v) c₀ l k = countT tbl c₀ l k := by
  unfold countT
  refine congrArg Prod.snd (LNP22.scanStop_congr _ _ k _ fun x hx => ?_)
  have hx' := (List.mem_filter.mp (List.mem_of_mem_take hx)).1
  rw [Function.update_of_ne (fun e => hc (by rw [← e]; exact hx'))]

open Classical in
/-- The count does not read the table at `c₀`. -/
theorem countT_update_self (tbl : C → Option T) (c₀ : C) (v : Option T) (l : List C) (k : ℕ) :
    countT (Function.update tbl c₀ v) c₀ l k = countT tbl c₀ l k := by
  unfold countT
  refine congrArg Prod.snd (LNP22.scanStop_congr _ _ k _ fun x hx => ?_)
  have hx' := (List.mem_filter.mp (List.mem_of_mem_take hx)).2
  rw [Function.update_of_ne (by simpa using hx')]

open Classical in
/-- **The count's law, with a table**: for a list without repetitions, and no continuation at `c₀`,
the number of continuations the scan runs is the table count of a table of continuations. -/
theorem lawP_count_scanMC [Fintype C] (get : C → ProbComp (Option T)) (c₀ : C)
    (hc₀ : lawP (get c₀) = PMF.pure none) :
    ∀ (l : List C), l.Nodup → ∀ k, lawP (Prod.snd <$> scanMC get c₀ l k) =
      (pmfPiF fun c => lawP (get c)).map fun tbl => countT tbl c₀ l k
  | [], _, k => by
    have h0 : ∀ tbl : C → Option T, countT tbl c₀ [] k = 0 := by
      intro tbl; rcases k with _ | k <;> rfl
    simp only [scanMC, map_pure, lawP_pure, h0]
    exact (map_fun_const _ _).symm
  | c :: l, hl, 0 => by
    have h0 : ∀ tbl : C → Option T, countT tbl c₀ (c :: l) 0 = 0 := fun tbl => by
      simp [countT, LNP22.scanStop]
    simp only [scanMC, map_pure, lawP_pure, h0]
    exact (map_fun_const _ _).symm
  | c :: l, hl, k + 1 => by
    have hc : c ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    have hcount : (fun tbl : C → Option T => countT tbl c₀ (c :: l) (k + 1)) =
        (fun w : Option T × (ℕ × ℕ) => if c = c₀ then w.2.2 else
          (if w.1.isSome then w.2.1 else w.2.2) + 1) ∘
        (fun tbl => (tbl c, (countT tbl c₀ l k, countT tbl c₀ l (k + 1)))) := by
      funext tbl
      simp only [Function.comp_apply, countT_cons]
    rw [hcount, ← PMF.map_comp, pmfPiF_indep _ c _ (fun tbl v => by
      rw [countT_update _ _ _ _ _ hc, countT_update _ _ _ _ _ hc]), scanMC, map_bind, lawP_bind,
      PMF.map_bind]
    by_cases hcc : c = c₀
    · subst hcc
      rw [hc₀, PMF.pure_bind, PMF.pure_bind]
      simp only [if_true, add_zero, Functor.map_map]
      rw [lawP_count_scanMC get c hc₀ l hl' (k + 1), PMF.map_comp, PMF.map_comp]
      rfl
    · congr 1; funext o
      rcases o with _ | t
      · simp only [hcc, if_false, Functor.map_map]
        rw [lawP_map, show (fun a : List (C × T) × ℕ => a.2 + 1) = (fun n => n + 1) ∘ Prod.snd
          from rfl, ← PMF.map_comp, ← lawP_map, lawP_count_scanMC get c₀ hc₀ l hl' (k + 1),
          PMF.map_comp, PMF.map_comp, PMF.map_comp]
        rfl
      · simp only [hcc, if_false, Functor.map_map]
        rw [lawP_map, show (fun a : List (C × T) × ℕ => a.2 + 1) = (fun n => n + 1) ∘ Prod.snd
          from rfl, ← PMF.map_comp, ← lawP_map, lawP_count_scanMC get c₀ hc₀ l hl' k,
          PMF.map_comp, PMF.map_comp, PMF.map_comp]
        rfl

end Count

/-! ## One context -/

section Context

variable {Y C Z T : Type} [Fintype Y] [Nonempty Y] [SampleableType Y] [Fintype C] [Nonempty C]
  [DecidableEq C] [Fintype Z] [Nonempty Z] [SampleableType Z]

omit [Nonempty C] in
open Classical in
/-- **ACK21's count, without the first run**: summed over `c₀` and the orders, the continuations
of accepted `c₀` number at most `2·N·#Perm`. -/
theorem sum_scanRuns_good_le (A : C → Prop) :
    ∑ c₀, ∑ σ : Equiv.Perm C, (if A c₀ then LNP22.scanRuns A c₀ σ else 0) ≤
      2 * (Fintype.card C * Fintype.card (Equiv.Perm C)) := by
  have h := LNP22.sum_treeRuns_le A
  have hsplit : ∑ c₀, ∑ σ : Equiv.Perm C, LNP22.treeRuns A c₀ σ =
      Fintype.card C * Fintype.card (Equiv.Perm C) +
        ∑ c₀, ∑ σ : Equiv.Perm C, (if A c₀ then LNP22.scanRuns A c₀ σ else 0) := by
    simp only [LNP22.treeRuns, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one]
  omega

/-- The continuations of the scan of the other challenges than `c₀`. -/
noncomputable def getOthers (eY : Y ≃ C × Z) (cont : Y → ProbComp (Option T)) (c₀ c : C) :
    ProbComp (Option T) :=
  if c = c₀ then pure none else do
    let z ← $ᵗ Z
    cont (eY.symm (c, z))

/-- **The number of continuations** of the scan of the other challenges than `c₀`. -/
noncomputable def scanOthersRuns (eY : Y ≃ C × Z) (cont : Y → ProbComp (Option T)) (c₀ : C) :
    ProbComp ℕ := do
  let σ ← (letI := SampleableType.ofFintype (Equiv.Perm C); $ᵗ (Equiv.Perm C))
  let p ← scanMC (getOthers eY cont c₀) c₀ (LNP22.permList σ) 2
  pure p.2

omit [Fintype Y] [Nonempty Y] [SampleableType Y] [Fintype C] [Nonempty C] [Fintype Z] [Nonempty Z] in
theorem lawP_getOthers (eY : Y ≃ C × Z) (cont : Y → ProbComp (Option T)) (c₀ : C) :
    (fun c => lawP (getOthers eY cont c₀ c)) = Function.update (contLaw eY cont) c₀ (PMF.pure none) := by
  funext c
  by_cases hc : c = c₀
  · subst hc; simp [getOthers, lawP_pure]
  · simp [getOthers, hc, contLaw]

omit [Fintype Y] [Nonempty Y] [SampleableType Y] [Nonempty C] [Fintype Z] [Nonempty Z] in
/-- The law of the count, with a table of continuations, `none` at `c₀`. -/
theorem lawP_scanOthersRuns (eY : Y ≃ C × Z) (cont : Y → ProbComp (Option T)) (c₀ : C) :
    lawP (scanOthersRuns eY cont c₀) = (PMF.uniformOfFintype (Equiv.Perm C)).bind fun σ =>
      (pmfPiF (contLaw eY cont)).map fun tbl => countT tbl c₀ (LNP22.permList σ) 2 := by
  rw [scanOthersRuns, lawP_bind, @lawP_uniform _ (SampleableType.ofFintype _)]
  congr 1; funext σ
  rw [show (scanMC (getOthers eY cont c₀) c₀ (LNP22.permList σ) 2 >>= fun p => pure p.2) =
    Prod.snd <$> scanMC (getOthers eY cont c₀) c₀ (LNP22.permList σ) 2 by
      rw [map_eq_bind_pure_comp]; rfl]
  rw [lawP_count_scanMC _ c₀ (by rw [show lawP (getOthers eY cont c₀ c₀) = _ from
    congrFun (lawP_getOthers eY cont c₀) c₀]; exact Function.update_self ..) _
    (LNP22.permList_nodup σ), lawP_getOthers,
    pmfPiF_update_map _ c₀ _ _ fun a v => by
      rw [countT_update_self]]

omit [Fintype Y] [Nonempty Y] [SampleableType Y] [Nonempty C] [Fintype Z] [Nonempty Z] in
/-- **The count at one `c₀`**: an accepted `c₀`'s continuations, in a table of continuations. -/
theorem law_runs_at (eY : Y ≃ C × Z) (cont : Y → ProbComp (Option T)) (c₀ : C) :
    ((contLaw eY cont c₀).bind fun a => (lawP (scanOthersRuns eY cont c₀)).map
        fun n => if a.isSome then n else 0) =
      (PMF.uniformOfFintype (Equiv.Perm C)).bind fun σ => (pmfPiF (contLaw eY cont)).map
        fun T => if (T c₀).isSome then countT T c₀ (LNP22.permList σ) 2 else 0 := by
  set D := contLaw eY cont
  rw [lawP_scanOthersRuns]
  simp only [PMF.map_bind, PMF.map_comp]
  rw [PMF.bind_comm]
  congr 1; funext σ
  have hinv : ∀ (a : C → Option T) v, countT (Function.update a c₀ v) c₀ (LNP22.permList σ) 2 =
      countT a c₀ (LNP22.permList σ) 2 := fun a v => countT_update_self _ _ _ _ _
  have h := pmfPiF_indep D c₀ (fun T => countT T c₀ (LNP22.permList σ) 2) hinv
  have hmap : (pmfPiF D).map (fun T => if (T c₀).isSome then countT T c₀ (LNP22.permList σ) 2
      else 0) = ((pmfPiF D).map fun T => (T c₀, countT T c₀ (LNP22.permList σ) 2)).map
        (fun w => if w.1.isSome then w.2 else 0) := by
    rw [PMF.map_comp]; rfl
  rw [hmap, h, PMF.map_bind]
  congr 1; funext a
  rw [PMF.map_comp, PMF.map_comp]
  rfl

omit [Nonempty C] in
/-- **Per context** (ACK21): an accepted run's scan runs at most `2` continuations in
expectation. -/
theorem runs_at_le (eY : Y ≃ C × Z) (cont : Y → ProbComp (Option T)) :
    LNP22.pmfMean (lawP (do
      let y ← $ᵗ Y
      let a ← cont y
      let n ← scanOthersRuns eY cont (eY y).1
      pure (if a.isSome then n else 0))) ≤ 2 := by
  classical
  haveI : Nonempty C := ⟨(eY (Classical.arbitrary Y)).1⟩
  have hlaw : lawP (do
      let y ← $ᵗ Y
      let a ← cont y
      let n ← scanOthersRuns eY cont (eY y).1
      pure (if a.isSome then n else 0)) = (PMF.uniformOfFintype C).bind fun c₀ =>
        (contLaw eY cont c₀).bind fun a => (lawP (scanOthersRuns eY cont c₀)).map
          fun n => if a.isSome then n else 0 := by
    rw [lawP_bind, lawP_uniform, uniform_bind_equiv eY]
    congr 1; funext c₀
    simp only [contLaw, lawP_bind, lawP_uniform, lawP_pure, Equiv.apply_symm_apply,
      PMF.bind_bind]
    rfl
  rw [hlaw, LNP22.pmfMean_bind]
  simp only [law_runs_at]
  simp only [LNP22.pmfMean_bind, LNP22.pmfMean_map]
  set N := Fintype.card C
  set P := Fintype.card (Equiv.Perm C)
  set f : (C → Option T) → C → Equiv.Perm C → ℕ :=
    fun T c₀ σ => if (T c₀).isSome then countT T c₀ (LNP22.permList σ) 2 else 0
  calc ∑' c₀, PMF.uniformOfFintype C c₀ * ∑' σ, PMF.uniformOfFintype (Equiv.Perm C) σ *
        ∑' T, pmfPiF (contLaw eY cont) T * (f T c₀ σ : ℝ≥0∞)
      = ∑' T, pmfPiF (contLaw eY cont) T * ((N : ℝ≥0∞)⁻¹ * (P : ℝ≥0∞)⁻¹ *
          ((∑ c₀, ∑ σ : Equiv.Perm C, f T c₀ σ : ℕ) : ℝ≥0∞)) := by
        simp only [PMF.uniformOfFintype_apply, tsum_fintype]
        have e1 : ∀ T, pmfPiF (contLaw eY cont) T * ((N : ℝ≥0∞)⁻¹ * (P : ℝ≥0∞)⁻¹ *
            ((∑ c₀, ∑ σ : Equiv.Perm C, f T c₀ σ : ℕ) : ℝ≥0∞)) =
            ∑ c₀, (N : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm C, (P : ℝ≥0∞)⁻¹ *
              (pmfPiF (contLaw eY cont) T * (f T c₀ σ : ℝ≥0∞)) := by
          intro T
          push_cast
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c₀ _ => Finset.sum_congr rfl fun σ _ => ?_
          ring
        simp only [e1]
        symm
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine Finset.sum_congr rfl fun c₀ _ => ?_
        rw [ENNReal.tsum_mul_left]
        congr 1
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [ENNReal.tsum_mul_left]
    _ ≤ ∑' T, pmfPiF (contLaw eY cont) T * 2 := ENNReal.tsum_le_tsum fun T => by
        refine mul_le_mul' le_rfl ?_
        have hsum : (∑ c₀, ∑ σ : Equiv.Perm C, f T c₀ σ) ≤ 2 * (N * P) := by
          refine le_trans (le_of_eq ?_) (sum_scanRuns_good_le fun c => (T c).isSome)
          refine Finset.sum_congr rfl fun c₀ _ => Finset.sum_congr rfl fun σ _ => ?_
          simp only [f, LNP22.scanRuns, countT]
          congr
        have hN0 : (N : ℝ≥0∞) ≠ 0 := by simp [N, Fintype.card_ne_zero]
        have hP0 : (P : ℝ≥0∞) ≠ 0 := by simp [P, Fintype.card_ne_zero]
        calc (N : ℝ≥0∞)⁻¹ * (P : ℝ≥0∞)⁻¹ * ((∑ c₀, ∑ σ : Equiv.Perm C, f T c₀ σ : ℕ) : ℝ≥0∞)
            ≤ (N : ℝ≥0∞)⁻¹ * (P : ℝ≥0∞)⁻¹ * ((2 * (N * P) : ℕ) : ℝ≥0∞) := by
              gcongr
          _ = 2 := by
              push_cast
              rw [show (N : ℝ≥0∞)⁻¹ * (P : ℝ≥0∞)⁻¹ * (2 * (N * P)) =
                2 * ((N : ℝ≥0∞)⁻¹ * N) * ((P : ℝ≥0∞)⁻¹ * P) by ring,
                ENNReal.inv_mul_cancel hN0 (ENNReal.natCast_ne_top _),
                ENNReal.inv_mul_cancel hP0 (ENNReal.natCast_ne_top _), mul_one, mul_one]
    _ = 2 := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end Context

/-! ## Means of computations -/

section Mean

/-- Equal laws have equal `lawP`. -/
theorem lawP_congr {α : Type} {a b : ProbComp α} (h : 𝒟[a] = 𝒟[b]) : lawP a = lawP b := by
  ext x
  rw [lawP_apply, lawP_apply, probOutput_def, probOutput_def, h]

/-- `pmfMean ∘ lawP` of a bind. -/
theorem mean_bind {α : Type} (m : ProbComp α) (f : α → ProbComp ℕ) :
    LNP22.pmfMean (lawP (m >>= f)) = ∑' a, Pr[= a | m] * LNP22.pmfMean (lawP (f a)) := by
  rw [lawP_bind, LNP22.pmfMean_bind]
  rfl

theorem mean_pure (n : ℕ) : LNP22.pmfMean (lawP (pure n : ProbComp ℕ)) = n := by
  rw [lawP_pure, LNP22.pmfMean, tsum_eq_single n fun k hk => by
    rw [PMF.pure_apply_of_ne _ _ hk, zero_mul], PMF.pure_apply_self, one_mul]

theorem mean_bind_le_const {α : Type} (m : ProbComp α) (f : α → ProbComp ℕ) (c : ℝ≥0∞)
    (h : ∀ a ∈ support m, LNP22.pmfMean (lawP (f a)) ≤ c) :
    LNP22.pmfMean (lawP (m >>= f)) ≤ c := by
  rw [mean_bind]
  calc ∑' a, Pr[= a | m] * LNP22.pmfMean (lawP (f a)) ≤ ∑' a, Pr[= a | m] * c :=
        ENNReal.tsum_le_tsum fun a => by
          by_cases ha : a ∈ support m
          · exact mul_le_mul' le_rfl (h a ha)
          · simp [probOutput_eq_zero_of_not_mem_support ha]
    _ ≤ c := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_of_le_one_left' tsum_probOutput_le_one

theorem mean_bind_le_bind {α : Type} (m : ProbComp α) (f g : α → ProbComp ℕ)
    (h : ∀ a ∈ support m, LNP22.pmfMean (lawP (f a)) ≤ LNP22.pmfMean (lawP (g a))) :
    LNP22.pmfMean (lawP (m >>= f)) ≤ LNP22.pmfMean (lawP (m >>= g)) := by
  rw [mean_bind, mean_bind]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ support m
  · exact mul_le_mul' le_rfl (h a ha)
  · simp [probOutput_eq_zero_of_not_mem_support ha]

/-- **A mean, split over finitely many cases** that cover every positive branch. -/
theorem mean_le_sum {α ι : Type} (m : ProbComp α) (f : α → ProbComp ℕ) (s : Finset ι)
    (G : ι → α → Prop) [∀ i a, Decidable (G i a)]
    (h : ∀ a ∈ support m, (∃ i ∈ s, G i a) ∨ LNP22.pmfMean (lawP (f a)) = 0) :
    LNP22.pmfMean (lawP (m >>= f)) ≤
      ∑ i ∈ s, LNP22.pmfMean (lawP (m >>= fun a => if G i a then f a else pure 0)) := by
  simp only [mean_bind]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun a => ?_
  rw [← Finset.mul_sum]
  by_cases ha : a ∈ support m
  · refine mul_le_mul' le_rfl ?_
    rcases h a ha with ⟨i₀, hi₀, hG⟩ | h0
    · refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i =>
        LNP22.pmfMean (lawP (if G i a then f a else pure 0))) (fun _ _ => zero_le) hi₀)
      simp [hG]
    · rw [h0]; exact zero_le
  · simp [probOutput_eq_zero_of_not_mem_support ha]

end Mean

/-! ## The extractor's count -/

section Game

variable {PP Stmt Wit Coin Tr X X₀ Y : Type} {r : ℕ} [DecidableEq X] [DecidableEq Y]
  [SampleableType Y] [Inhabited Y] [Fintype Y] [Nonempty Y]
  (P : FSProt PP Stmt Wit Coin Tr X X₀ Y r)
  {R : PP → Stmt → Wit → Prop} {C Z Op Sol : Type} [Fintype C] [Nonempty C] [DecidableEq C]
  [Fintype Z] [Nonempty Z] [SampleableType Z] [Inhabited Wit]
  (K : KSRec P R C Z Op Sol)
  (Pv : Prover PP Stmt (Option (Tr × (Fin r → Y))) (Fin r × (X × (Fin r → Option Y))) Y)
  (pp : PP)

/-- **The found tree from a history, with its count**: the continuations the scan runs. -/
noncomputable def fsTreeFromC (x : Stmt) (t : Tr × (Fin r → Y))
    (hist : QueryLog (spec (Fin r × (X × (Fin r → Option Y))) Y)) :
    ProbComp (Option (Fin 3 → Tr × (Fin r → Y)) × ℕ) :=
  match replayTo (K.ℓ, P.chain.preOf pp x t K.ℓ) hist (ksMain P Pv pp) ∅ [] with
  | none => pure (none, 0)
  | some ctx => do
    let σ ← (letI := SampleableType.ofFintype (Equiv.Perm C); $ᵗ (Equiv.Perm C))
    let q ← scanMC (scanEntry P K pp x t ctx) (K.eY (t.2 K.ℓ)).1 (LNP22.permList σ) 2
    pure (twoOf t q.1, q.2)

omit [Nonempty C] [Fintype Z] [Nonempty Z] [Inhabited Wit] in
theorem fst_fsTreeFromC (x : Stmt) (t : Tr × (Fin r → Y))
    (hist : QueryLog (spec (Fin r × (X × (Fin r → Option Y))) Y)) :
    Prod.fst <$> fsTreeFromC P K Pv pp x t hist = fsTreeFrom P K Pv pp x t hist := by
  unfold fsTreeFromC fsTreeFrom
  cases replayTo (K.ℓ, P.chain.preOf pp x t K.ℓ) hist (ksMain P Pv pp) ∅ [] with
  | none => simp
  | some ctx =>
    simp only [map_bind, map_pure]
    congr 1; funext σ
    rw [← fst_scanMC _ (K.eY (t.2 K.ℓ)).1, bind_map_left]

open Classical in
/-- **The extractor's tree, with its count.** -/
noncomputable def fsTreeC (x : Stmt) (π : Option (Tr × (Fin r → Y)))
    (log : QueryLog (spec (Fin r × (X × (Fin r → Option Y))) Y)) :
    ProbComp (Option (Fin 3 → Tr × (Fin r → Y)) × ℕ) :=
  match π with
  | none => pure (none, 0)
  | some t =>
    if gateOK P pp x t log then fsTreeFromC P K Pv pp x t (log ++ verEntries P pp x t)
    else pure (none, 0)

omit [Nonempty C] [Fintype Z] [Nonempty Z] [Inhabited Wit] in
/-- **The count counts the extractor's continuations**: the first component is `fsTree`. -/
theorem fst_fsTreeC (x : Stmt) (π : Option (Tr × (Fin r → Y)))
    (log : QueryLog (spec (Fin r × (X × (Fin r → Option Y))) Y)) :
    Prod.fst <$> fsTreeC P K Pv pp x π log = fsTree P K Pv pp x π log := by
  classical
  unfold fsTreeC fsTree
  rcases π with _ | t
  · simp
  · dsimp only
    split_ifs
    · exact fst_fsTreeFromC P K Pv pp x t _
    · simp

/-- **The extractor's number of continuations.** -/
noncomputable def fsRuns (x : Stmt) (π : Option (Tr × (Fin r → Y)))
    (log : QueryLog (spec (Fin r × (X × (Fin r → Option Y))) Y)) : ProbComp ℕ :=
  Prod.snd <$> fsTreeC P K Pv pp x π log

omit [Fintype Y] [Nonempty Y] [Inhabited Wit] in
/-- **A gated proof is accepted** by the real verifier: every point it queries is cached with the
answer the proof carries. -/
theorem verify_gated_accept (x : Stmt) (t : Tr × (Fin r → Y))
    (s₁ : (hSpec (Fin r × (X × (Fin r → Option Y))) Y).QueryCache)
    (L₁ : QueryLog (spec (Fin r × (X × (Fin r → Option Y))) Y))
    (hcache : ∀ p y, (⟨Sum.inr p, y⟩ : (q : (spec (Fin r × (X × (Fin r → Option Y))) Y).Domain) ×
      (spec (Fin r × (X × (Fin r → Option Y))) Y).Range q) ∈ L₁ → s₁ p = some y)
    (hg : gateOK P pp x t L₁) :
    ∀ r₂ ∈ support (runH (fsVerify P.chain pp x (some t)) s₁ L₁), r₂.1 = true := by
  intro r₂ hr₂
  simp only [fsVerify] at hr₂
  rw [mem_support_iff_of_evalDist_eq (runH_bind _ _ _ _), support_bind, Set.mem_iUnion₂] at hr₂
  obtain ⟨w, hw, hr₂⟩ := hr₂
  rw [runH_pure, support_pure, Set.mem_singleton_iff] at hr₂
  rw [hr₂]
  have hys : w.1 = t.2 := by
    funext i
    have hH := runH_askRounds_hist (fun i => P.chain.preOf pp x t i) r le_rfl s₁ L₁ w hw
    obtain ⟨L, hL, hC⟩ := runH_hist_cached _ _ _ _ hw
    rw [hH] at hL
    have hL' := List.append_cancel_left hL
    have h1 := hC _ _ (by rw [← hL']; exact mem_roundEntries _ _ i r i.2)
    have h2 := runH_cache_mono _ _ _ w hw (hcache _ _ (hg.1 i))
    rw [h1] at h2
    exact Option.some_injective _ h2
  show P.chain.check pp x w.1 t = true
  rw [hys]
  exact hg.2

/-- **The count of a combined run's tree**, when the run is accepted. -/
noncomputable def runsOf (z : KRes Stmt Tr X Y r) : ProbComp ℕ :=
  match z.1 with
  | ((x, some t), true) => Prod.snd <$> fsTreeFromC P K Pv pp x t z.2.2
  | _ => pure 0

omit [Nonempty C] [Fintype Z] [Nonempty Z] [Inhabited Wit] in
/-- **Step 1**: the extractor's count is at most the combined run's count. -/
theorem runs_le_comb :
    LNP22.pmfMean (lawP (runH (Pv pp) ∅ [] >>= fun r₁ => fsRuns P K Pv pp r₁.1.1 r₁.1.2 r₁.2.2)) ≤
      LNP22.pmfMean (lawP (runH (ksMain P Pv pp) ∅ [] >>= runsOf P K Pv pp)) := by
  classical
  have hR : lawP (runH (ksMain P Pv pp) ∅ [] >>= runsOf P K Pv pp) =
      lawP (comb <$> jointRun P Pv pp >>= runsOf P K Pv pp) :=
    lawP_congr (by rw [evalDist_bind, ksMain_split, ← evalDist_bind])
  rw [hR]
  simp only [jointRun, map_bind, map_pure, bind_assoc, pure_bind]
  refine mean_bind_le_bind _ _ _ fun r₁ hr₁ => ?_
  obtain ⟨⟨x, π⟩, s₁, L₁⟩ := r₁
  have hzero : LNP22.pmfMean (lawP (pure 0 : ProbComp ℕ)) = 0 := by rw [mean_pure]; simp
  rcases π with _ | t
  · simp only [fsRuns, fsTreeC, map_pure]
    rw [hzero]; exact zero_le
  by_cases hg : gateOK P pp x t L₁
  swap
  · simp only [fsRuns, fsTreeC, if_neg hg, map_pure]
    rw [hzero]; exact zero_le
  have hcache : ∀ p y, (⟨Sum.inr p, y⟩ :
      (q : (spec (Fin r × (X × (Fin r → Option Y))) Y).Domain) ×
        (spec (Fin r × (X × (Fin r → Option Y))) Y).Range q) ∈ L₁ → s₁ p = some y := by
    intro p y hp
    obtain ⟨L, hL, hC⟩ := runH_hist_cached _ _ _ _ hr₁
    exact hC p y (by simpa [show L = L₁ from (List.nil_append L).symm.trans hL.symm] using hp)
  rw [mean_bind]
  have hone : ∑' r₂, Pr[= r₂ | runH (fsVerify P.chain pp x (some t)) s₁ L₁] = 1 :=
    (lawP (runH (fsVerify P.chain pp x (some t)) s₁ L₁)).tsum_coe
  refine le_of_eq ?_
  calc LNP22.pmfMean (lawP (fsRuns P K Pv pp x (some t) L₁))
      = ∑' r₂, Pr[= r₂ | runH (fsVerify P.chain pp x (some t)) s₁ L₁] *
          LNP22.pmfMean (lawP (fsRuns P K Pv pp x (some t) L₁)) := by
        rw [ENNReal.tsum_mul_right, hone, one_mul]
    _ = ∑' r₂, Pr[= r₂ | runH (fsVerify P.chain pp x (some t)) s₁ L₁] *
          LNP22.pmfMean (lawP (runsOf P K Pv pp (comb (((x, some t), s₁, L₁), r₂)))) :=
        tsum_congr fun r₂ => by
          by_cases hr₂ : r₂ ∈ support (runH (fsVerify P.chain pp x (some t)) s₁ L₁)
          · have hok := verify_gated_accept P pp x t s₁ L₁ hcache hg r₂ hr₂
            have hH := verify_hist_accept P pp x t s₁ L₁ r₂ hr₂ hok
            congr 3
            simp only [fsRuns, fsTreeC, if_pos hg, runsOf, comb, hok, hH]
          · simp [probOutput_eq_zero_of_not_mem_support hr₂]

omit [Nonempty C] [Inhabited Wit] in
open Classical in
/-- **Step 2**: an accepted combined run's count, summed over its last point's fresh index, is at
most `2` per index. -/
theorem runs_comb_le (Q : ℕ) (hQ : IsQueryBoundP (Pv pp) IsHQuery Q) :
    LNP22.pmfMean (lawP (runH (ksMain P Pv pp) ∅ [] >>= runsOf P K Pv pp)) ≤ 2 * (Q + r) := by
  have hN := ksMain_queryBound P Pv pp Q hQ
  have hzero : LNP22.pmfMean (lawP (pure 0 : ProbComp ℕ)) = 0 := by rw [mean_pure]; simp
  let G : ℕ → KRes Stmt Tr X Y r → Prop := fun j z =>
    ∃ c y, replayN j z.2.2 (ksMain P Pv pp) ∅ [] = some (c, y) ∧ lastPt P K.ℓ pp z.1 = some c.pt
  refine le_trans (mean_le_sum _ _ (Finset.range (Q + r)) G fun z hz => ?_) ?_
  · obtain ⟨⟨⟨x, π⟩, ok⟩, cz, hzl⟩ := z
    rcases π with _ | t
    · exact Or.inr (by simp only [runsOf]; exact hzero)
    rcases ok with _ | _
    · exact Or.inr (by simp only [runsOf]; exact hzero)
    left
    obtain ⟨x', t', h1, hC⟩ := ksMain_accept P Pv pp _ hz rfl
    simp only [Prod.mk.injEq, Option.some.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨L₀, hL₀, j, c, y, hR, hpt, -⟩ :=
      exists_replayN_of_new (ksMain P Pv pp) ∅ [] _ hz (K.ℓ, P.chain.preOf pp x t K.ℓ) rfl
        (by rw [hC]; simp)
    rw [List.nil_append] at hL₀
    refine ⟨j, Finset.mem_range.mpr ?_, c, y, by rw [hL₀]; exact hR, by rw [hpt]; rfl⟩
    by_contra hj
    rw [replayN_eq_none_of_bound (ksMain P Pv pp) (Q + r) hN ∅ [] _ hz L₀ (by rw [hL₀]; rfl) j
      (not_lt.mp hj)] at hR
    simp at hR
  · calc ∑ j ∈ Finset.range (Q + r), LNP22.pmfMean (lawP (runH (ksMain P Pv pp) ∅ [] >>=
          fun z => if G j z then runsOf P K Pv pp z else pure 0))
        ≤ ∑ _j ∈ Finset.range (Q + r), (2 : ℝ≥0∞) := Finset.sum_le_sum fun j _ => ?_
      _ = 2 * (Q + r) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
    rw [lawP_congr (b := (upTo j (ksMain P Pv pp) ∅ [] >>= Sum.elim pure
      fun c => ($ᵗ Y) >>= resume c) >>= fun z => if G j z then runsOf P K Pv pp z else pure 0)
      (by rw [evalDist_bind, runH_eq_upTo (ksMain P Pv pp) j, ← evalDist_bind]), bind_assoc]
    refine mean_bind_le_const _ _ _ fun u hu => ?_
    rcases u with r₀ | c
    · simp only [Sum.elim_inl, pure_bind]
      have hG : ¬ G j r₀ := by
        rintro ⟨c', y', hc', -⟩
        obtain ⟨L₀, hH, hR⟩ := replayN_done (ksMain P Pv pp) j ∅ [] r₀ hu
        rw [hH, List.nil_append, hR] at hc'
        simp at hc'
      rw [if_neg hG, hzero]
      exact zero_le
    simp only [Sum.elim_inr, bind_assoc]
    refine le_trans ?_ (runs_at_le K.eY (ctxCont P K.ℓ pp c))
    simp only [ctxCont, bind_assoc, pure_bind]
    refine mean_bind_le_bind _ _ _ fun y _ => ?_
    refine mean_bind_le_bind _ _ _ fun z hz => ?_
    by_cases hGz : G j z
    swap
    · rw [if_neg hGz, hzero]; exact zero_le
    rw [if_pos hGz]
    obtain ⟨c', y', hR, hpt⟩ := hGz
    obtain ⟨L, hL, hR'⟩ := replayN_resume _ j ∅ [] c hu y z hz
    rw [List.nil_append] at hL
    rw [hL, hR'] at hR
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some_injective _ hR)
    have hzr := mem_support_runH_of_resume _ j ∅ [] c hu y z hz
    obtain ⟨⟨⟨x, π⟩, ok⟩, cz, hzl⟩ := z
    rcases π with _ | t
    · simp [lastPt] at hpt
    rcases ok with _ | _
    · simp [lastPt] at hpt
    have hpt' : c.pt = (K.ℓ, P.chain.preOf pp x t K.ℓ) := (Option.some_injective _ hpt).symm
    obtain ⟨x', t', h1, hC⟩ := ksMain_accept P Pv pp _ hzr rfl
    simp only [Prod.mk.injEq, Option.some.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨⟨L', hL', hRT⟩, hy⟩ := resume_replay _ j ∅ [] c hu y _ hz
    rw [List.nil_append] at hL'
    have hty : t.2 K.ℓ = y := by
      have h := hC K.ℓ
      simp only at h hy
      rw [← hpt', hy] at h
      exact (Option.some_injective _ h).symm
    have hentry : scanEntry P K pp x t c = getOthers K.eY (ctxCont P K.ℓ pp c) (K.eY y).1 := by
      funext ch
      simp only [scanEntry, getOthers, ctxCont, hpt', hty]
    have hacc : accAt P K.ℓ c.pt.2 pp ((x, some t), true) = some t := by
      rw [hpt']
      simp [accAt]
    simp only [runsOf]
    simp only at hL'
    rw [fsTreeFromC, ← hpt', hL', hRT]
    simp only [hentry, hty, hacc, scanOthersRuns, Option.isSome_some, if_true, map_bind, map_pure,
      bind_assoc, pure_bind]
    exact le_rfl

omit [Nonempty C] [Inhabited Wit] in
/-- **The extractor runs at most `2·(Q + r)` continuations in expectation** (ACK21 per fresh index
of the last point, as in AFK22): over `Setup`, the prover's run and the extractor's scan. Its
first component is the extractor's tree (`fst_fsTreeC`). -/
theorem fsExt_runs (setup : ProbComp PP) (Q : ℕ) (hQ : ∀ pp, IsQueryBoundP (Pv pp) IsHQuery Q) :
    LNP22.pmfMean (lawP (do
      let pp ← setup
      let r₁ ← runH (Pv pp) ∅ []
      fsRuns P K Pv pp r₁.1.1 r₁.1.2 r₁.2.2)) ≤ 2 * (Q + r) :=
  mean_bind_le_const _ _ _ fun pp _ =>
    (runs_le_comb P K Pv pp).trans (runs_comb_le P K Pv pp Q (hQ pp))

end Game

end CALLA.FS
