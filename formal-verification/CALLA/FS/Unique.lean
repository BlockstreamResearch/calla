import CALLA.FS.Tree
import CALLA.FS.First

/-! # Unique openings by rerunning (`lemma:sc-unique`)

An experiment runs against the lazy random oracle (`runH`) and may return a value `o` for its
`j`-th fresh query to `H`. Before that query is answered, the context `c` (`upTo j`) fixes
everything sampled so far, and so the law of what the continuation returns. `o*_j` (`starO`) is a
value it returns most often.

- **The first run** (`firstRun`) is the context, a uniform answer, and the continuation; it gives
  `some (c, o)` when the experiment returns `(j, o)`. By `runH_eq_upTo` this is the experiment's
  run, cut at its `j`-th fresh query.
- **The rerun adversary** `𝒟` of `lemma:sc-unique` (`rerunLaw`) runs the experiment once and, if it
  returns `(j, o)`, reruns the continuation from `c` until it returns `(j, o')`. Its output law is
  the first run followed by `o'` from the continuation's law conditioned on returning `j`
  (`condO`). Running time is not modelled, so the law is all that matters: the expected
  number of reruns, `Q + 1` in the paper, is not formalized.
- **`sc_unique`**: returning `o ≠ o*_j` is at most as likely as `𝒟` finding `o ≠ o'`. The core is
  `sc_core`: with `p` the masses and `a = Σ p`, `(Σ_{o ≠ o*} p o)·a ≤ Σ_{o ≠ o'} p o · p o'`,
  because `Σ_o p(o)² ≤ p(o*)·a`. -/

open OracleComp OracleSpec ENNReal

namespace CALLA.FS

/-- **The core inequality of `lemma:sc-unique`**: for masses `p` with a largest one at `o₀`, the
mass off `o₀` times the total is at most the mass of two independent draws that differ. -/
theorem sc_core {O : Type} [Fintype O] [DecidableEq O] (p : O → ℝ≥0∞) (o₀ : O)
    (hmax : ∀ o, p o ≤ p o₀) :
    (∑ o, if o = o₀ then 0 else p o) * ∑ o, p o ≤
      ∑ o, ∑ o', if o = o' then 0 else p o * p o' := by
  set A : O → ℝ≥0∞ := fun o => ∑ o', if o = o' then 0 else p o * p o' with hA
  have hrow : ∀ o, ∑ o', p o * p o' = A o + p o * p o := by
    intro o
    have : ∀ o', p o * p o' = (if o = o' then 0 else p o * p o') + if o = o' then p o * p o' else 0 :=
      fun o' => by split_ifs <;> simp
    rw [Finset.sum_congr rfl fun o' _ => this o', Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp [hA]
  have hlhs : (∑ o, if o = o₀ then 0 else p o) * ∑ o, p o =
      (∑ o, if o = o₀ then 0 else A o) + ∑ o, if o = o₀ then 0 else p o * p o := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    split_ifs
    · simp
    · rw [Finset.mul_sum, hrow]
  have hrhs : ∑ o, A o = A o₀ + ∑ o, if o = o₀ then 0 else A o := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o₀)]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    congr 1
    ext o
    simp [and_comm]
  change _ ≤ ∑ o, A o
  rw [hlhs, hrhs, add_comm (A o₀)]
  refine add_le_add le_rfl ?_
  rw [hA]
  refine Finset.sum_le_sum fun o _ => ?_
  by_cases ho : o = o₀
  · simp [ho]
  · rw [if_neg ho, if_neg (Ne.symm ho)]
    exact mul_le_mul' (hmax o) le_rfl

variable {X Y : Type} [DecidableEq X] [SampleableType Y]
variable {α O : Type} [Fintype O] [DecidableEq O] [Nonempty O]

/-- The continuation from the context `c`: a uniform answer at its point, then the run. -/
noncomputable def cont (c : Ctx X Y α) :
    ProbComp (α × (hSpec X Y).QueryCache × QueryLog (spec X Y)) :=
  ($ᵗ Y) >>= resume c

/-- The mass of `o` in the continuation from `c`: the run returns `(j, o)`. -/
noncomputable def contP (out : α × (hSpec X Y).QueryCache × QueryLog (spec X Y) → Option (ℕ × O))
    (j : ℕ) (c : Ctx X Y α) (o : O) : ℝ≥0∞ :=
  Pr[= some (j, o) | out <$> cont c]

/-- **`o*_j`**: a value that the continuation from `c` returns most often for `j`. It depends only
on `c`, which is fixed before the answer to the `j`-th fresh query. -/
noncomputable def starO (out : α × (hSpec X Y).QueryCache × QueryLog (spec X Y) → Option (ℕ × O))
    (j : ℕ) (c : Ctx X Y α) : O :=
  Classical.choose (Finite.exists_max (contP out j c))

omit [DecidableEq O] in
theorem contP_le_starO (out : α × (hSpec X Y).QueryCache × QueryLog (spec X Y) → Option (ℕ × O))
    (j : ℕ) (c : Ctx X Y α) (o : O) : contP out j c o ≤ contP out j c (starO out j c) :=
  Classical.choose_spec (Finite.exists_max (contP out j c)) o

/-- **`o'`**: the law of the value that the continuation from `c` returns, conditioned on
returning `j` (the rerun of `lemma:sc-unique` stops at the first such return). If the
continuation never returns `j`, it is never used (`rerunLaw`). -/
noncomputable def condO (out : α × (hSpec X Y).QueryCache × QueryLog (spec X Y) → Option (ℕ × O))
    (j : ℕ) (c : Ctx X Y α) : PMF O := by
  classical
  exact if h : ∑ o, contP out j c o = 0 then PMF.pure (starO out j c) else
    PMF.normalize (contP out j c) (by rwa [tsum_fintype])
      (by
        rw [tsum_fintype]
        exact ENNReal.sum_ne_top.mpr fun o _ => ne_top_of_le_ne_top one_ne_top probOutput_le_one)

/-- **The first run**, cut at its `j`-th fresh query: the context `c` there, then the
continuation; `some (c, o)` when the experiment returns `(j, o)`. -/
noncomputable def firstRun (oa : OracleComp (spec X Y) α)
    (out : α × (hSpec X Y).QueryCache × QueryLog (spec X Y) → Option (ℕ × O)) (j : ℕ) :
    ProbComp (Option (Ctx X Y α × O)) :=
  upTo j oa ∅ [] >>= Sum.elim (fun _ => pure none) fun c =>
    (fun r => (out r).bind fun jo => if jo.1 = j then some (c, jo.2) else none) <$> cont c

/-- The second step of the rerun adversary, after the first run returned `v` from the context
`c`: if `v = (j, o)`, draw `o'` from `condO`; otherwise give up. -/
noncomputable def rerunStep (out : α × (hSpec X Y).QueryCache × QueryLog (spec X Y) → Option (ℕ × O))
    (j : ℕ) (c : Ctx X Y α) : Option (ℕ × O) → PMF (Option (O × O))
  | some (j', o) => if j' = j then (condO out j c).map fun o' => some (o, o') else PMF.pure none
  | none => PMF.pure none

/-- **The rerun adversary's law** (`𝒟` of `lemma:sc-unique`): the first run (the context at the
`j`-th fresh query, then the continuation) and, if it returns `(j, o)`, a second value `o'` from
the continuation from the same context, conditioned on returning `j`. -/
noncomputable def rerunLaw (oa : OracleComp (spec X Y) α)
    (out : α × (hSpec X Y).QueryCache × QueryLog (spec X Y) → Option (ℕ × O)) (j : ℕ) :
    PMF (Option (O × O)) :=
  (lawP (upTo j oa ∅ [])).bind (Sum.elim (fun _ => PMF.pure none) fun c =>
    (lawP (out <$> cont c)).bind (rerunStep out j c))

/-- The pair event of `𝒟`: two values that differ. -/
def DiffPair : Set (Option (O × O)) := {z | ∃ o o', z = some (o, o') ∧ o ≠ o'}

/-- **`lemma:sc-unique` for one context**: from `c`, the continuation returns `(j, o)` with
`o ≠ o*_j` at most as often as a return `(j, o)` followed by `o' ← condO` gives `o ≠ o'`. -/
theorem sc_ctx (out : α × (hSpec X Y).QueryCache × QueryLog (spec X Y) → Option (ℕ × O))
    (j : ℕ) (c : Ctx X Y α) :
    (∑ o, if o = starO out j c then 0 else contP out j c o) ≤
      ∑ o, contP out j c o * (condO out j c).toOuterMeasure {o' | o ≠ o'} := by
  classical
  set p := contP out j c with hp
  set o₀ := starO out j c
  have hmax : ∀ o, p o ≤ p o₀ := contP_le_starO out j c
  have hcond : ∀ o, (condO out j c).toOuterMeasure {o' | o ≠ o'} =
      ∑ o', if o = o' then 0 else condO out j c o' := by
    intro o
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun o' _ => ?_
    by_cases h : o = o' <;> simp [h]
  by_cases ha : ∑ o, p o = 0
  · have h0 : ∀ o, p o = 0 := fun o => (Finset.sum_eq_zero_iff.mp ha) o (Finset.mem_univ o)
    simp [h0]
  · have hne : ∑ o, p o ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun o _ => ne_top_of_le_ne_top one_ne_top probOutput_le_one
    have hc : ∀ o', condO out j c o' = p o' * (∑ o, p o)⁻¹ := by
      intro o'
      simp only [condO, ← hp]
      rw [dif_neg ha, PMF.normalize_apply, tsum_fintype]
    simp_rw [hcond, hc]
    have hR : ∑ o, p o * ∑ o', (if o = o' then 0 else p o' * (∑ o, p o)⁻¹) =
        (∑ o, ∑ o', if o = o' then 0 else p o * p o') * (∑ o, p o)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun o' _ => ?_
      split_ifs <;> ring
    rw [hR]
    calc (∑ o, if o = o₀ then 0 else p o)
        = (∑ o, if o = o₀ then 0 else p o) * (∑ o, p o) * (∑ o, p o)⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel ha hne, mul_one]
      _ ≤ _ := mul_le_mul' (sc_core p o₀ hmax) le_rfl

/-- **`lemma:sc-unique`** at the `j`-th fresh query: the experiment returns `(j, o)` with
`o ≠ o*_j` at most as often as the rerun adversary finds two values `o ≠ o'`. -/
theorem sc_unique (oa : OracleComp (spec X Y) α)
    (out : α × (hSpec X Y).QueryCache × QueryLog (spec X Y) → Option (ℕ × O)) (j : ℕ) :
    Pr[fun z => ∃ c o, z = some (c, o) ∧ o ≠ starO out j c | firstRun oa out j] ≤
      (rerunLaw oa out j).toOuterMeasure DiffPair := by
  classical
  have hinj : Function.Injective fun o : O => (some (j, o) : Option (ℕ × O)) := fun a b h => by
    simpa using h
  rw [rerunLaw, PMF.toOuterMeasure_bind_apply, firstRun, probEvent_bind_eq_tsum]
  refine ENNReal.tsum_le_tsum fun e => mul_le_mul' le_rfl ?_
  rcases e with r | c
  · simp
  · simp only [Sum.elim_inr]
    rw [PMF.toOuterMeasure_bind_apply, probEvent_map]
    set o₀ := starO out j c
    -- the left side, as the masses off `o*`
    have hL : Pr[(fun z => ∃ c' o, z = some (c', o) ∧ o ≠ starO out j c') ∘
        (fun r => (out r).bind fun jo => if jo.1 = j then some (c, jo.2) else none) | cont c] =
        ∑ o, if o = o₀ then 0 else contP out j c o := by
      have hE : ((fun z => ∃ c' o, z = some (c', o) ∧ o ≠ starO out j c') ∘
          (fun r => (out r).bind fun jo => if jo.1 = j then some (c, jo.2) else none)) =
          (fun v : Option (ℕ × O) => ∃ o, v = some (j, o) ∧ o ≠ o₀) ∘ out := by
        funext r
        apply propext
        dsimp only [Function.comp_apply]
        cases h : out r with
        | none => simp
        | some jo =>
          obtain ⟨j', o⟩ := jo
          by_cases hj : j' = j
          · subst hj; simp [o₀]
          · simp [hj]
      rw [hE, ← probEvent_map, probEvent_eq_tsum_ite]
      rw [← (hinj.tsum_eq (f := fun v => if ∃ o, v = some (j, o) ∧ o ≠ o₀ then
        Pr[= v | out <$> cont c] else 0) ?_), tsum_fintype]
      · refine Finset.sum_congr rfl fun o _ => ?_
        by_cases ho : o = o₀ <;> simp [ho, contP]
      · intro v hv
        by_contra hr
        apply hv
        dsimp only
        rw [if_neg]
        rintro ⟨o, rfl, -⟩
        exact hr ⟨o, rfl⟩
    -- the right side, as `contP` times `condO` off the diagonal
    have hR : ∑' v, lawP (out <$> cont c) v * (rerunStep out j c v).toOuterMeasure DiffPair =
        ∑ o, contP out j c o * (condO out j c).toOuterMeasure {o' | o ≠ o'} := by
      rw [← (hinj.tsum_eq (f := fun v =>
        lawP (out <$> cont c) v * (rerunStep out j c v).toOuterMeasure DiffPair) ?_),
        tsum_fintype]
      · refine Finset.sum_congr rfl fun o _ => ?_
        have hpre : (fun o' => (some (o, o') : Option (O × O))) ⁻¹' DiffPair = {o' | o ≠ o'} := by
          ext o'; simp [DiffPair]
        simp only [rerunStep, ↓reduceIte, PMF.toOuterMeasure_map_apply, hpre]
        rfl
      · intro v hv
        rcases v with _ | ⟨j', o⟩
        · exfalso; apply hv; simp [rerunStep, DiffPair]
        · by_cases hj : j' = j
          · subst hj; exact ⟨o, rfl⟩
          · exfalso; apply hv; simp [rerunStep, hj, DiffPair]
    rw [hL, hR]
    exact sc_ctx out j c

/-! ## The rerun adversary at all queries

The paper's `𝒟` reads the query `j` off the first run's value and reruns from the context there.
`rerunAdv` is its law; `sc_unique_all` sums `sc_ctx` over the queries. The rerun keeps the whole run,
so a value's companion data (a witness, say) can be read off both runs. -/

/-- A run with its cache and history. -/
abbrev HRun (X Y α : Type) := α × (hSpec X Y).QueryCache × QueryLog (spec X Y)

/-- **The rerun from `c`** that ends with `o'`: a run of the continuation from `c` that returns
`(j, o')`. If none does, any run of the continuation; it is then never used. -/
noncomputable def condRun (out : HRun X Y α → Option (ℕ × O)) (j : ℕ) (c : Ctx X Y α) (o' : O) :
    PMF (HRun X Y α) := by
  classical
  exact if h : ∃ r ∈ {r : HRun X Y α | out r = some (j, o')}, r ∈ (lawP (cont c)).support then
    (lawP (cont c)).filter {r | out r = some (j, o')} h else lawP (cont c)

/-- The second step of the rerun adversary from the first run `r`: if `r` returns `(j, o)`, the
value `o'` that the reruns from the context at its `j`-th fresh query end with (`condO`), and a
rerun that returns `(j, o')`. -/
noncomputable def rerunStepAll (oa : OracleComp (spec X Y) α) (out : HRun X Y α → Option (ℕ × O))
    (r : HRun X Y α) : PMF (Option (HRun X Y α × HRun X Y α)) :=
  match out r with
  | some (j, _) =>
    match replayN j r.2.2 oa ∅ [] with
    | some (c, _) => (condO out j c).bind fun o' => (condRun out j c o').map fun r' => some (r, r')
    | none => PMF.pure none
  | none => PMF.pure none

/-- **The rerun adversary `𝒟` of `lemma:sc-unique`** at all queries: a run, then `rerunStepAll`. -/
noncomputable def rerunAdv (oa : OracleComp (spec X Y) α) (out : HRun X Y α → Option (ℕ × O)) :
    PMF (Option (HRun X Y α × HRun X Y α)) :=
  (lawP (runH oa ∅ [])).bind (rerunStepAll oa out)

/-- Two runs that return values for the same query, and the values differ. -/
def DiffRuns (out : HRun X Y α → Option (ℕ × O)) : Set (Option (HRun X Y α × HRun X Y α)) :=
  {z | ∃ r r' j o o', z = some (r, r') ∧ out r = some (j, o) ∧ out r' = some (j, o') ∧ o ≠ o'}

omit [Nonempty O] in
theorem mem_support_lawP {β : Type} (g : ProbComp β) (b : β) :
    b ∈ (lawP g).support ↔ b ∈ support g := by
  rw [PMF.mem_support_iff, lawP_apply, ne_eq, probOutput_eq_zero_iff, not_not]

theorem condO_apply_of_ne (out : HRun X Y α → Option (ℕ × O)) (j : ℕ) (c : Ctx X Y α)
    (h : ∑ o, contP out j c o ≠ 0) (o' : O) :
    condO out j c o' = contP out j c o' * (∑ o, contP out j c o)⁻¹ := by
  classical
  simp only [condO]
  rw [dif_neg h, PMF.normalize_apply, tsum_fintype]

omit [Fintype O] [DecidableEq O] [Nonempty O] in
/-- A value that a run resumed from `c` returns has positive mass. -/
theorem contP_ne_zero (out : HRun X Y α → Option (ℕ × O)) (j : ℕ) (c : Ctx X Y α) (y : Y)
    (r : HRun X Y α) (hr : r ∈ support (resume c y)) (o : O) (ho : out r = some (j, o)) :
    contP out j c o ≠ 0 := by
  unfold contP
  rw [ne_eq, probOutput_eq_zero_iff, not_not, support_map]
  refine ⟨r, ?_, ho⟩
  simp only [cont, support_bind, Set.mem_iUnion₂]
  exact ⟨y, by simp, hr⟩

omit [Fintype O] [DecidableEq O] [Nonempty O] in
/-- **A rerun that ends with `o'`** returns `(j, o')`, and is a run of the continuation. -/
theorem mem_support_condRun (out : HRun X Y α → Option (ℕ × O)) (j : ℕ) (c : Ctx X Y α) (o' : O)
    (h : contP out j c o' ≠ 0) (r' : HRun X Y α) (hr' : r' ∈ (condRun out j c o').support) :
    out r' = some (j, o') ∧ r' ∈ support (cont c) := by
  classical
  have hex : ∃ r ∈ {r : HRun X Y α | out r = some (j, o')}, r ∈ (lawP (cont c)).support := by
    unfold contP at h
    rw [ne_eq, probOutput_eq_zero_iff, not_not, support_map] at h
    obtain ⟨r, hr, hro⟩ := h
    exact ⟨r, hro, (mem_support_lawP _ _).mpr hr⟩
  unfold condRun at hr'
  rw [dif_pos hex, PMF.mem_support_filter_iff] at hr'
  exact ⟨hr'.1, (mem_support_lawP _ _).mp hr'.2⟩

/-- **The runs of the rerun adversary**: two runs that return values for the same query `j`, both
resumed from the same context at their `j`-th fresh query. -/
theorem mem_support_rerunAdv (oa : OracleComp (spec X Y) α) (out : HRun X Y α → Option (ℕ × O))
    (r r' : HRun X Y α) (hz : some (r, r') ∈ (rerunAdv oa out).support) :
    r ∈ support (runH oa ∅ []) ∧ r' ∈ support (runH oa ∅ []) ∧ ∃ j o o' c y y',
      out r = some (j, o) ∧ out r' = some (j, o') ∧ replayN j r.2.2 oa ∅ [] = some (c, y) ∧
        replayN j r'.2.2 oa ∅ [] = some (c, y') := by
  rw [rerunAdv, PMF.mem_support_bind_iff] at hz
  obtain ⟨r₁, hr₁, hz⟩ := hz
  rw [mem_support_lawP] at hr₁
  unfold rerunStepAll at hz
  rcases hout : out r₁ with _ | ⟨j, o⟩
  · simp [hout] at hz
  rcases hrep : replayN j r₁.2.2 oa ∅ [] with _ | ⟨c, y⟩
  · simp [hout, hrep] at hz
  simp only [hout, hrep] at hz
  rw [PMF.mem_support_bind_iff] at hz
  obtain ⟨o', ho', hz⟩ := hz
  rw [PMF.mem_support_map_iff] at hz
  obtain ⟨r'', hr'', hrr⟩ := hz
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some_injective _ hrr)
  obtain ⟨hc, hrc⟩ := replayN_ctx oa r₁ hr₁ j c y hrep
  have hsum : ∑ o, contP out j c o ≠ 0 := fun h0 =>
    contP_ne_zero out j c y r₁ hrc o hout ((Finset.sum_eq_zero_iff.mp h0) o (Finset.mem_univ _))
  have hco' : contP out j c o' ≠ 0 := by
    intro h0
    apply (PMF.mem_support_iff _ _).mp ho'
    rw [condO_apply_of_ne out j c hsum, h0, zero_mul]
  obtain ⟨hout', hr'c⟩ := mem_support_condRun out j c o' hco' r'' hr''
  simp only [cont, support_bind, Set.mem_iUnion₂] at hr'c
  obtain ⟨y', -, hr'y⟩ := hr'c
  obtain ⟨L, hL, hR⟩ := replayN_resume oa j ∅ [] c hc y' r'' hr'y
  rw [List.nil_append] at hL
  exact ⟨hr₁, mem_support_runH_of_resume oa j ∅ [] c hc y' r'' hr'y, j, o, o', c, y, y', hout,
    hout', hrep, hL ▸ hR⟩

/-- **The rerun step finds a different value** at least as often as `condO` does. -/
theorem condO_le_rerunStepAll (oa : OracleComp (spec X Y) α) (out : HRun X Y α → Option (ℕ × O))
    (j : ℕ) (c : Ctx X Y α) (y : Y) (r : HRun X Y α) (o : O) (hr : out r = some (j, o))
    (hrep : replayN j r.2.2 oa ∅ [] = some (c, y)) (hs : ∑ o, contP out j c o ≠ 0) :
    (condO out j c).toOuterMeasure {o' | o ≠ o'} ≤
      (rerunStepAll oa out r).toOuterMeasure (DiffRuns out) := by
  unfold rerunStepAll
  simp only [hr, hrep]
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun o' => ?_
  rw [Set.indicator_apply]
  split_ifs with hne
  · by_cases h0 : condO out j c o' = 0
    · simp [h0]
    · have hc : contP out j c o' ≠ 0 := by
        intro h; apply h0; rw [condO_apply_of_ne out j c hs, h, zero_mul]
      have h1 : ((condRun out j c o').map fun r' => some (r, r')).toOuterMeasure (DiffRuns out) =
          1 := by
        rw [PMF.toOuterMeasure_apply_eq_one_iff, PMF.support_map]
        rintro _ ⟨r', hr', rfl⟩
        exact ⟨r, r', j, o, o', rfl, hr, (mem_support_condRun out j c o' hc r' hr').1, hne⟩
      rw [h1, mul_one]
  · exact zero_le

/-- **`lemma:sc-unique` at one context, against the runs**: from `c`, the continuation returns
`(j, o)` with `o ≠ o*_j` at most as often as the average of `D` over its runs that return `j`, for
any `D` at least `condO`'s mass off `o` on the runs that return `(j, o)`. -/
theorem sc_ctx_runs (out : HRun X Y α → Option (ℕ × O)) (j : ℕ) (c : Ctx X Y α)
    (D : HRun X Y α → ℝ≥0∞)
    (hD : ∀ r ∈ support (cont c), ∀ o, out r = some (j, o) → ∑ o', contP out j c o' ≠ 0 →
      (condO out j c).toOuterMeasure {o' | o ≠ o'} ≤ D r) :
    Pr[fun r => ∃ o, out r = some (j, o) ∧ o ≠ starO out j c | cont c] ≤
      ∑' r, Pr[= r | cont c] * (if ∃ o, out r = some (j, o) then D r else 0) := by
  classical
  set o₀ := starO out j c
  have hinj : Function.Injective fun o : O => (some (j, o) : Option (ℕ × O)) := fun a b h => by
    simpa using h
  have hL : Pr[fun r => ∃ o, out r = some (j, o) ∧ o ≠ o₀ | cont c] =
      ∑ o, if o = o₀ then 0 else contP out j c o := by
    rw [show (fun r => ∃ o, out r = some (j, o) ∧ o ≠ o₀) =
      (fun v : Option (ℕ × O) => ∃ o, v = some (j, o) ∧ o ≠ o₀) ∘ out from rfl,
      ← probEvent_map, probEvent_eq_tsum_ite]
    rw [← (hinj.tsum_eq (f := fun v => if ∃ o, v = some (j, o) ∧ o ≠ o₀ then
      Pr[= v | out <$> cont c] else 0) ?_), tsum_fintype]
    · refine Finset.sum_congr rfl fun o _ => ?_
      by_cases ho : o = o₀ <;> simp [ho, contP]
    · intro v hv
      by_contra hr
      apply hv
      dsimp only
      rw [if_neg]
      rintro ⟨o, rfl, -⟩
      exact hr ⟨o, rfl⟩
  rw [hL]
  by_cases hs : ∑ o, contP out j c o = 0
  · have h0 : ∀ o, contP out j c o = 0 := fun o =>
      (Finset.sum_eq_zero_iff.mp hs) o (Finset.mem_univ o)
    simp [h0]
  refine (sc_ctx out j c).trans ?_
  have hcP : ∀ o, contP out j c o = ∑' r, if out r = some (j, o) then Pr[= r | cont c] else 0 :=
    fun o => by
      unfold contP
      rw [probOutput_map_eq_tsum_ite]
      exact tsum_congr fun r => by simp only [eq_comm]
  calc ∑ o, contP out j c o * (condO out j c).toOuterMeasure {o' | o ≠ o'}
      = ∑ o, ∑' r, (if out r = some (j, o) then Pr[= r | cont c] else 0) *
          (condO out j c).toOuterMeasure {o' | o ≠ o'} := by
        simp_rw [hcP, ENNReal.tsum_mul_right]
    _ = ∑' r, ∑ o, (if out r = some (j, o) then Pr[= r | cont c] else 0) *
          (condO out j c).toOuterMeasure {o' | o ≠ o'} := by
        exact (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
    _ ≤ ∑' r, Pr[= r | cont c] * (if ∃ o, out r = some (j, o) then D r else 0) :=
        ENNReal.tsum_le_tsum fun r => by
          by_cases hr : r ∈ support (cont c)
          · rcases hout : out r with _ | ⟨j', o⟩
            · simp
            · by_cases hj : j' = j
              · subst hj
                rw [Finset.sum_eq_single o (fun o' _ ho' => by simp [Ne.symm ho']) (by simp)]
                simp only [↓reduceIte]
                rw [if_pos ⟨o, rfl⟩]
                exact mul_le_mul' le_rfl (hD r hr o hout hs)
              · simp [hj]
          · simp [probOutput_eq_zero_of_not_mem_support hr]

omit [Nonempty O] in
/-- An expectation over a bind is the average of the expectations over its branches. -/
theorem tsum_probOutput_bind_mul {β γ : Type} (m : ProbComp β) (k : β → ProbComp γ)
    (f : γ → ℝ≥0∞) :
    ∑' z, Pr[= z | m >>= k] * f z = ∑' b, Pr[= b | m] * ∑' z, Pr[= z | k b] * f z := by
  simp_rw [probOutput_bind_eq_tsum, ← ENNReal.tsum_mul_right, mul_assoc]
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]

/-- **`lemma:sc-unique`** (`𝒟` at all queries): the experiment returns some `(j, o)` with
`o ≠ o*_j` at most as often as the rerun adversary finds two runs that return different values for
the same query. -/
theorem sc_unique_all (oa : OracleComp (spec X Y) α) (out : HRun X Y α → Option (ℕ × O)) :
    Pr[fun r => ∃ j o c y, out r = some (j, o) ∧ replayN j r.2.2 oa ∅ [] = some (c, y) ∧
        o ≠ starO out j c | runH oa ∅ []] ≤
      (rerunAdv oa out).toOuterMeasure (DiffRuns out) := by
  classical
  rw [rerunAdv, PMF.toOuterMeasure_bind_apply]
  set G : HRun X Y α → ℝ≥0∞ := fun r => (rerunStepAll oa out r).toOuterMeasure (DiffRuns out)
  set Gj : ℕ → HRun X Y α → ℝ≥0∞ := fun j r => if ∃ o, out r = some (j, o) then G r else 0
  have hG : ∀ r, ∑' j, Gj j r ≤ G r := fun r => by
    rcases hr : out r with _ | ⟨j₀, o⟩
    · simp [Gj, hr]
    · rw [show (fun j => Gj j r) = fun j => if j = j₀ then G r else 0 from
        funext fun j => by simp [Gj, hr, eq_comm], tsum_ite_eq]
  have hper : ∀ j, Pr[fun r => ∃ o c y, out r = some (j, o) ∧
      replayN j r.2.2 oa ∅ [] = some (c, y) ∧ o ≠ starO out j c | runH oa ∅ []] ≤
      ∑' r, Pr[= r | runH oa ∅ []] * Gj j r := fun j => by
    have hp : ∀ r, Pr[= r | runH oa ∅ []] =
        Pr[= r | upTo j oa ∅ [] >>= Sum.elim pure fun c => ($ᵗ Y) >>= resume c] := fun r => by
      rw [probOutput_def, probOutput_def, runH_eq_upTo oa j ∅ []]
    rw [probEvent_def, runH_eq_upTo oa j ∅ [], ← probEvent_def, probEvent_bind_eq_tsum]
    simp_rw [hp]
    rw [tsum_probOutput_bind_mul]
    refine ENNReal.tsum_le_tsum fun e => ?_
    by_cases he : e ∈ support (upTo j oa ∅ [])
    · refine mul_le_mul' le_rfl ?_
      rcases e with r₀ | c
      · obtain ⟨L₀, hH, hR⟩ := replayN_done oa j ∅ [] r₀ he
        rw [Sum.elim_inl, probEvent_pure, if_neg]
        · exact zero_le
        · rintro ⟨o, c, y, -, hc, -⟩
          rw [hH, List.nil_append, hR] at hc
          simp at hc
      · simp only [Sum.elim_inr]
        have hE : Pr[fun r => ∃ o c' y, out r = some (j, o) ∧
            replayN j r.2.2 oa ∅ [] = some (c', y) ∧ o ≠ starO out j c' | ($ᵗ Y) >>= resume c] =
            Pr[fun r => ∃ o, out r = some (j, o) ∧ o ≠ starO out j c | cont c] := by
          refine probEvent_ext fun r hr => ?_
          simp only [support_bind, Set.mem_iUnion₂] at hr
          obtain ⟨y, -, hry⟩ := hr
          obtain ⟨L, hL, hR⟩ := replayN_resume oa j ∅ [] c he y r hry
          rw [List.nil_append] at hL
          rw [← hL] at hR
          constructor
          · rintro ⟨o, c', y', ho, hc', hne⟩
            rw [hR] at hc'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some_injective _ hc')
            exact ⟨o, ho, hne⟩
          · rintro ⟨o, ho, hne⟩
            exact ⟨o, c, y, ho, hR, hne⟩
        rw [hE]
        refine sc_ctx_runs out j c G fun r hr o ho hs => ?_
        simp only [cont, support_bind, Set.mem_iUnion₂] at hr
        obtain ⟨y, -, hry⟩ := hr
        obtain ⟨L, hL, hR⟩ := replayN_resume oa j ∅ [] c he y r hry
        rw [List.nil_append] at hL
        exact condO_le_rerunStepAll oa out j c y r o ho (hL ▸ hR) hs
    · simp [probOutput_eq_zero_of_not_mem_support he]
  calc _ ≤ ∑' j, Pr[fun r => ∃ o c y, out r = some (j, o) ∧
          replayN j r.2.2 oa ∅ [] = some (c, y) ∧ o ≠ starO out j c | runH oa ∅ []] :=
        probEvent_exists_le_tsum _ _
    _ ≤ ∑' j, ∑' r, Pr[= r | runH oa ∅ []] * Gj j r := ENNReal.tsum_le_tsum hper
    _ = ∑' r, Pr[= r | runH oa ∅ []] * ∑' j, Gj j r := by
        rw [ENNReal.tsum_comm]
        simp_rw [ENNReal.tsum_mul_left]
    _ ≤ ∑' r, lawP (runH oa ∅ []) r * G r :=
        ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl (hG r)

/-! ## Using `lemma:sc-unique` with a key of the first query

The knowledge-soundness proofs apply `sc_unique_all` to an `out` that returns, on a valid run, the
first query whose point carries a key of the run's outcome (`t_A`, or `(t_A, t_B)`), and an
opening. Two facts follow for every such `out`: the opening `o*` read off any later query with the
key is the first query's (`starO_ctxFirst`), and two runs of the rerun adversary with different
openings share the key (`rerunAdv_diff_le_of`). -/

omit [DecidableEq O] in
/-- **`o*` read off a later query is the first query's** (`app:lookup-ks`): if the run `r`'s first
query with a point in `A` is its `j₀`-th, with context `c₀`, then at every query of `r` with a point
in `A`, `starO` at the first such query, read off that query's context, is `starO out j₀ c₀`. -/
theorem starO_ctxFirst (oa : OracleComp (spec X Y) α) (out : HRun X Y α → Option (ℕ × O))
    (A : X → Prop) (r : HRun X Y α) {j₀ : ℕ} {c₀ : Ctx X Y α} {y₀ : Y}
    (hfirst : firstIdx oa A r.2.2 = some j₀) (hrep₀ : replayN j₀ r.2.2 oa ∅ [] = some (c₀, y₀))
    (j : ℕ) (c : Ctx X Y α) (y : Y) (hc : Sum.inr c ∈ support (upTo j oa ∅ []))
    (hres : r ∈ support (resume c y)) (hA : A c.pt) :
    starO out (ctxFirst oa A j c).1 (ctxFirst oa A j c).2 = starO out j₀ c₀ := by
  obtain ⟨j₁, c₁, y₁, hfirst₁, hrep₁, hctx₁⟩ := ctxFirst_eq oa A j c hc y r hres hA
  rw [hfirst] at hfirst₁
  obtain rfl := Option.some_injective _ hfirst₁
  rw [hrep₀] at hrep₁
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some_injective _ hrep₁)
  rw [hctx₁]

/-- **Two runs of the rerun adversary with different openings share their key**
(`app:lookup-ks`, event 2): `out` returns the first query whose point carries the run's key, and a
point carries one key only (`hPt`), so the two runs' keys agree; then `sol` of their witnesses is
good if `hgood` says so for two such runs. -/
theorem rerunAdv_diff_le_of {K W Sol : Type} (oa : OracleComp (spec X Y) α)
    (out : HRun X Y α → Option (ℕ × O)) (Pt : K → X → Prop) (key : α → K)
    (hPt : ∀ k k' p, Pt k p → Pt k' p → k = k')
    (hout : ∀ r j o, out r = some (j, o) → firstIdx oa (Pt (key r.1)) r.2.2 = some j)
    (wit : α → W) (sol : W → W → Option Sol) (G : Sol → Prop)
    (hgood : ∀ r r' j o o', r ∈ support (runH oa ∅ []) → r' ∈ support (runH oa ∅ []) →
      out r = some (j, o) → out r' = some (j, o') → o ≠ o' → key r.1 = key r'.1 →
      ∃ u, sol (wit r.1) (wit r'.1) = some u ∧ G u) :
    (rerunAdv oa out).toOuterMeasure (DiffRuns out) ≤
      ((rerunAdv oa out).map fun z => z.bind fun rr => sol (wit rr.1.1) (wit rr.2.1)).toOuterMeasure
        {z | ∃ u, z = some u ∧ G u} := by
  rw [PMF.toOuterMeasure_map_apply]
  refine PMF.toOuterMeasure_mono _ fun z ⟨hzD, hzs⟩ => ?_
  obtain ⟨r, r', j, o, o', rfl, hr, hr', hne⟩ := hzD
  obtain ⟨hrs, hrs', j₁, o₁, o₁', c, y, y', h1, h1', hc, hc'⟩ := mem_support_rerunAdv _ _ r r' hzs
  rw [hr] at h1; rw [hr'] at h1'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some_injective _ h1)
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some_injective _ h1')
  obtain ⟨c₁, y₁, hc₁, hA⟩ := firstIdx_spec _ _ _ j (hout r j o hr)
  obtain ⟨c₂, y₂, hc₂, hA'⟩ := firstIdx_spec _ _ _ j (hout r' j o' hr')
  rw [hc] at hc₁; rw [hc'] at hc₂
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some_injective _ hc₁)
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some_injective _ hc₂)
  obtain ⟨u, hu, hg⟩ := hgood r r' j o o' hrs hrs' hr hr' hne (hPt _ _ _ hA hA')
  exact ⟨u, by simpa using hu, hg⟩

end CALLA.FS
