import CALLA.FS.Bind

/-! # The binding reduction

`red₂` runs the prover and the verifier, finds the tree, and forks at its root context: a second
run from it, with its own tree. If both trees open the first message and the openings differ, the
record's `two` gives a solution.

- **Per root context** (`δAt_sq_le`): two independent continuations give different openings with
  probability at least `δ(c)²`. Every opening `o` leaves at least `δ(c)` to the others, because
  `Ostar` is the most likely.
- **Summed over the root context's fresh index** (`red₂_ge`), which is unique in a run
  (`replayN_index_unique`).
- **Binding** (`binding_le`): `2·Pr[opening ≠ Ostar] ≤ Q'·θ + Adv(red₂)/θ` for every `θ`, by
  `2δ ≤ θ + δ²/θ`. -/

open OracleComp OracleSpec ENNReal

namespace CALLA.FS

/-- **AM-GM**: `2δ ≤ θ + δ²/θ`. -/
theorem two_mul_le_add_sq_div (δ θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤) :
    2 * δ ≤ θ + δ ^ 2 / θ := by
  rcases eq_or_ne δ ⊤ with rfl | hδ
  · simp [ENNReal.top_pow, ENNReal.top_div_of_ne_top hθt]
  lift δ to NNReal using hδ
  lift θ to NNReal using hθt
  have hθ0' : (θ : NNReal) ≠ 0 := by exact_mod_cast hθ0
  rw [← ENNReal.coe_pow, ← ENNReal.coe_div hθ0', ← ENNReal.coe_add]
  rw [show (2 : ℝ≥0∞) * δ = ((2 * δ : NNReal) : ℝ≥0∞) by push_cast; rfl]
  rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  have hθpos : (0 : ℝ) < θ := by positivity
  rw [← sub_nonneg]
  have h : (θ : ℝ) + (δ : ℝ) ^ 2 / θ - 2 * δ = ((θ : ℝ) - δ) ^ 2 / θ := by
    field_simp
    ring
  rw [h]
  positivity

/-- **Disjoint events add up** to at most their union. -/
theorem probEvent_finset_sum_le {α ι : Type} (m : ProbComp α) (s : Finset ι) (G : ι → α → Prop)
    (hG : ∀ a ∈ support m, ∀ i ∈ s, ∀ j ∈ s, G i a → G j a → i = j) :
    ∑ i ∈ s, Pr[G i | m] ≤ Pr[fun a => ∃ i ∈ s, G i a | m] := by
  classical
  simp only [probEvent_eq_tsum_indicator]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun a => ?_
  simp only [Set.indicator_apply, Set.mem_setOf_eq]
  by_cases hex : ∃ i ∈ s, G i a
  · obtain ⟨i₀, hi₀, hG₀⟩ := hex
    rw [if_pos ⟨i₀, hi₀, hG₀⟩]
    by_cases ha : a ∈ support m
    · rw [Finset.sum_eq_single i₀ (fun j hj hji => if_neg fun hGj => hji (hG a ha j hj i₀ hi₀ hGj hG₀))
        (fun h => absurd hi₀ h), if_pos hG₀]
    · simp [probOutput_eq_zero_of_not_mem_support ha]
  · rw [Finset.sum_eq_zero fun i hi => if_neg fun h => hex ⟨i, hi, h⟩]
    exact zero_le

/-- An `Option` law's mass at `some` of other values than `o₀`. -/
theorem probEvent_some_ne {Op : Type} [Fintype Op] [DecidableEq Op] (m : ProbComp (Option Op)) (o₀ : Op) :
    Pr[fun o => ∃ op, o = some op ∧ op ≠ o₀ | m] = ∑ op ∈ Finset.univ.erase o₀, Pr[= some op | m] := by
  classical
  rw [probEvent_eq_tsum_indicator, tsum_option _ ENNReal.summable, tsum_fintype]
  simp only [Set.indicator_apply, Set.mem_setOf_eq, reduceCtorEq, false_and, exists_false,
    if_false, zero_add, Option.some.injEq, exists_eq_left']
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  congr 1
  ext op
  simp [and_comm]

/-- An `Option` law's mass at `some`. -/
theorem probEvent_isSome {Op : Type} [Fintype Op] (m : ProbComp (Option Op)) :
    Pr[fun o => o.isSome | m] = ∑ op, Pr[= some op | m] := by
  classical
  rw [probEvent_eq_tsum_indicator, tsum_option _ ENNReal.summable, tsum_fintype]
  simp

section Game

variable {PP Stmt Wit Coin Tr X X₀ Y : Type} {r : ℕ} [DecidableEq X] [DecidableEq Y]
  [DecidableEq X₀] [SampleableType Y] [Inhabited Y] [Fintype Y] [Nonempty Y]
  (P : FSProt PP Stmt Wit Coin Tr X X₀ Y r)
  {R : PP → Stmt → Wit → Prop} {C Z Op Sol : Type} [Fintype C] [DecidableEq C]
  [SampleableType Z] [Fintype Op] [Nonempty Op]
  (K : KSRec P R C Z Op Sol)
  (Pv : Prover PP Stmt (Option (Tr × (Fin r → Y))) (Fin r × (X × (Fin r → Option Y))) Y)
  (pp : PP)

/-- **Every opening leaves at least `δ(c)` to the others**, as `Ostar` is the most likely. -/
theorem δAt_le_ne (c : KCtx Stmt Tr X Y r) (op : Op) :
    δAt P K Pv pp c ≤ Pr[fun o => ∃ op', o = some op' ∧ op' ≠ op | openAt P K Pv pp c] := by
  classical
  rw [δAt, probEvent_some_ne, probEvent_some_ne]
  set q := fun o => Pr[= some o | openAt P K Pv pp c]
  have hfin : ∀ o, q o ≠ ⊤ := fun o => probOutput_ne_top
  refine ENNReal.le_of_add_le_add_right (hfin (Ostar P K Pv pp c)) ?_
  rw [Finset.sum_erase_add _ _ (Finset.mem_univ _), ← Finset.sum_erase_add _ _ (Finset.mem_univ op)]
  exact add_le_add le_rfl (Ostar_max P K Pv pp c op)

/-- `δ(c)` is at most the mass of openings. -/
theorem δAt_le_sum (c : KCtx Stmt Tr X Y r) :
    δAt P K Pv pp c ≤ ∑ op, Pr[= some op | openAt P K Pv pp c] := by
  classical
  rw [δAt, probEvent_some_ne]
  exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)

/-- **Two continuations differ**: from a context, two independent runs give different openings
with probability at least `δ(c)²`. -/
theorem δAt_sq_le (c : KCtx Stmt Tr X Y r) :
    δAt P K Pv pp c ^ 2 ≤ Pr[fun w => ∃ op op', w.1 = some op ∧ w.2 = some op' ∧ op ≠ op' | do
      let o₁ ← openAt P K Pv pp c
      let o₂ ← openAt P K Pv pp c
      pure (o₁, o₂)] := by
  set δ := δAt P K Pv pp c
  have hinner : ∀ op, δ ≤ Pr[fun w => ∃ op op', w.1 = some op ∧ w.2 = some op' ∧ op ≠ op' |
      openAt P K Pv pp c >>= fun o₂ => pure (some op, o₂)] := by
    intro op
    refine (δAt_le_ne P K Pv pp c op).trans ?_
    conv_lhs => rw [← bind_pure (openAt P K Pv pp c)]
    refine probEvent_bind_le_bind _ _ _ _ _ fun o₂ _ => ?_
    refine probEvent_pure_le_pure _ _ _ _ fun h => ?_
    obtain ⟨op', h1, h2⟩ := h
    exact ⟨op, op', rfl, h1, Ne.symm h2⟩
  rw [probEvent_bind_eq_tsum, tsum_option _ ENNReal.summable, tsum_fintype]
  calc δ ^ 2 = δ * δ := sq δ
    _ ≤ (∑ op, Pr[= some op | openAt P K Pv pp c]) * δ :=
        mul_le_mul' (δAt_le_sum P K Pv pp c) le_rfl
    _ = ∑ op, Pr[= some op | openAt P K Pv pp c] * δ := Finset.sum_mul _ _ _
    _ ≤ ∑ op, Pr[= some op | openAt P K Pv pp c] *
          Pr[fun w => ∃ op op', w.1 = some op ∧ w.2 = some op' ∧ op ≠ op' |
            openAt P K Pv pp c >>= fun o₂ => pure (some op, o₂)] :=
        Finset.sum_le_sum fun op _ => mul_le_mul' le_rfl (hinner op)
    _ ≤ _ := le_add_self

omit [DecidableEq X] [DecidableEq Y] [SampleableType Y] [Inhabited Y] [Fintype C] [DecidableEq C]
  [SampleableType Z] [Fintype Op] [Nonempty Op] in
/-- An opening is read off an accepted run with a tree, at the context's root. -/
theorem openOf_eq_some (c : KCtx Stmt Tr X Y r) (z : KRes Stmt Tr X Y r)
    (tr : Option (Fin 3 → Tr × (Fin r → Y))) (op : Op) (h : openOf P K pp c z tr = some op) :
    ∃ x t ts, z.1 = ((x, some t), true) ∧ tr = some ts ∧
      P.root (P.chain.preOf pp x t K.ℓ).1 = P.root c.pt.2.1 ∧ K.extract pp x ts = Sum.inr op := by
  obtain ⟨⟨⟨x, π⟩, ok⟩, cz, hzl⟩ := z
  rcases π with _ | t <;> rcases ok with _ | _ <;> rcases tr with _ | ts <;>
    simp only [openOf, reduceCtorEq] at h
  split_ifs at h with hr
  refine ⟨x, t, ts, rfl, rfl, hr, ?_⟩
  revert h
  cases K.extract pp x ts <;> simp

open Classical in
/-- **Two trees' solution**, when both open the first message and the openings differ. -/
noncomputable def sol2 (c : KCtx Stmt Tr X Y r) (z : KRes Stmt Tr X Y r)
    (tr : Option (Fin 3 → Tr × (Fin r → Y))) (z' : KRes Stmt Tr X Y r)
    (tr' : Option (Fin 3 → Tr × (Fin r → Y))) : Option Sol :=
  match tr, tr' with
  | some ts, some ts' =>
    match openOf P K pp c z tr, openOf P K pp c z' tr' with
    | some o, some o' => if o = o' then none else some (K.two pp z.1.1.1 ts z'.1.1.1 ts')
    | _, _ => none
  | _, _ => none

omit [DecidableEq X] [DecidableEq Y] [SampleableType Y] [Inhabited Y] [Fintype C]
  [SampleableType Z] [Fintype Op] [Nonempty Op] in
theorem sol2_eq (c : KCtx Stmt Tr X Y r) (z z' : KRes Stmt Tr X Y r)
    (ts ts' : Fin 3 → Tr × (Fin r → Y)) (op op' : Op)
    (h : openOf P K pp c z (some ts) = some op) (h' : openOf P K pp c z' (some ts') = some op')
    (hne : op ≠ op') :
    sol2 P K pp c z (some ts) z' (some ts') = some (K.two pp z.1.1.1 ts z'.1.1.1 ts') := by
  simp only [sol2, h, h', hne, ↓reduceIte]

/-- **The fork at the root context**: a second run from it, with its tree. -/
noncomputable def red₂Fork (o : KRes Stmt Tr X Y r × Option (Fin 3 → Tr × (Fin r → Y))) :
    ProbComp (Option Sol) :=
  match rootCtxOf P K Pv pp o.1 with
  | none => pure none
  | some c => do
    let y' ← $ᵗ Y
    let z' ← resume c y'
    let tr' ← treeOf P K Pv pp z'
    pure (sol2 P K pp c o.1 o.2 z' tr')

/-- `red₂` with its first run kept. -/
noncomputable def red₂Full :
    ProbComp ((KRes Stmt Tr X Y r × Option (Fin 3 → Tr × (Fin r → Y))) × Option Sol) := do
  let z ← runH (ksMain P Pv pp) ∅ []
  let tr ← treeOf P K Pv pp z
  let s ← red₂Fork P K Pv pp (z, tr)
  pure ((z, tr), s)

/-- **The binding reduction**: run the prover and the verifier, find the tree, and fork at its root
context. -/
noncomputable def red₂ : ProbComp (Option Sol) := Prod.snd <$> red₂Full P K Pv pp

open Classical in
/-- **`red₂` succeeds** with probability at least `Σ_j E_{c ∼ upTo j}[1{root} δ(c)²]`. -/
theorem red₂_ge (hGood : ∀ o ∈ support (Pv pp), K.Good pp o.1) (N : ℕ) :
    ∑ j ∈ Finset.range N, ∑' u, Pr[= u | upTo j (ksMain P Pv pp) ∅ []] *
      Sum.elim (fun _ => 0) (fun c => if IsRoot P c then δAt P K Pv pp c ^ 2 else 0) u ≤
    Pr[fun s => ∃ s', s = some s' ∧ K.IsSol pp s' | red₂ P K Pv pp] := by
  have hsucc : Pr[fun s => ∃ s', s = some s' ∧ K.IsSol pp s' | red₂ P K Pv pp] =
      Pr[fun w => ∃ s', w.2 = some s' ∧ K.IsSol pp s' | red₂Full P K Pv pp] := by
    rw [red₂, probEvent_map]
    rfl
  rw [hsucc]
  have hrun : ∀ w ∈ support (red₂Full P K Pv pp), w.1.1 ∈ support (runH (ksMain P Pv pp) ∅ []) := by
    intro w hw
    simp only [red₂Full, support_bind, Set.mem_iUnion₂, support_pure, Set.mem_singleton_iff] at hw
    obtain ⟨z, hz, tr, -, s, -, rfl⟩ := hw
    exact hz
  calc _ ≤ ∑ j ∈ Finset.range N, Pr[fun w => (∃ c y, replayN j w.1.1.2.2 (ksMain P Pv pp) ∅ [] =
          some (c, y) ∧ rootCtxOf P K Pv pp w.1.1 = some c) ∧
          ∃ s', w.2 = some s' ∧ K.IsSol pp s' | red₂Full P K Pv pp] :=
        Finset.sum_le_sum fun j _ => ?_
    _ ≤ Pr[fun w => ∃ j ∈ Finset.range N, (∃ c y, replayN j w.1.1.2.2 (ksMain P Pv pp) ∅ [] =
          some (c, y) ∧ rootCtxOf P K Pv pp w.1.1 = some c) ∧
          ∃ s', w.2 = some s' ∧ K.IsSol pp s' | red₂Full P K Pv pp] := by
        refine probEvent_finset_sum_le _ _ _ fun w hw i _ j _ hi hj => ?_
        obtain ⟨⟨c, y, hR, hrc⟩, -⟩ := hi
        obtain ⟨⟨c', y', hR', hrc'⟩, -⟩ := hj
        rw [hrc] at hrc'
        obtain rfl := Option.some_injective _ hrc'
        exact replayN_index_unique _ _ (hrun w hw) c i j y y' hR hR'
    _ ≤ _ := probEvent_mono fun w _ ⟨_, _, _, hE⟩ => hE
  rw [red₂Full, probEvent_def, evalDist_bind, runH_eq_upTo (ksMain P Pv pp) j, ← evalDist_bind,
    ← probEvent_def, bind_assoc, probEvent_bind_eq_tsum]
  refine ENNReal.tsum_le_tsum fun u => ?_
  by_cases ho : u ∈ support (upTo j (ksMain P Pv pp) ∅ [])
  · refine mul_le_mul' le_rfl ?_
    rcases u with r₀ | c
    · exact zero_le
    simp only [Sum.elim_inr]
    by_cases hroot : IsRoot P c
    swap
    · rw [if_neg hroot]
      exact zero_le
    rw [if_pos hroot]
    refine (δAt_sq_le P K Pv pp c).trans ?_
    rw [bind_assoc]
    set F : Option Op → ProbComp (Option Op × Option Op) :=
      fun o₁ => openAt P K Pv pp c >>= fun o₂ => pure (o₁, o₂) with hF
    have hL : (openAt P K Pv pp c >>= F) = ($ᵗ Y) >>= fun y => resume c y >>= fun z =>
        treeOf P K Pv pp z >>= fun tr => F (openOf P K pp c z tr) := by
      simp only [openAt, bind_assoc, pure_bind]
    rw [hL]
    refine probEvent_bind_le_bind _ _ _ _ _ fun y _ => ?_
    refine probEvent_bind_le_bind _ _ _ _ _ fun z hz => ?_
    refine probEvent_bind_le_bind _ _ _ _ _ fun tr htr => ?_
    cases hop : openOf P K pp c z tr with
    | none =>
      refine le_of_eq_of_le (probEvent_eq_zero fun w hw hd => ?_) zero_le
      simp only [hF, support_bind, Set.mem_iUnion₂, support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨o₂, -, rfl⟩ := hw
      obtain ⟨op, op', h1, -⟩ := hd
      simp at h1
    | some op =>
      obtain ⟨x, t, ts, hz1, rfl, hroot_eq, hext⟩ := openOf_eq_some P K pp c z tr op hop
      have hzr := mem_support_runH_of_resume _ j ∅ [] c ho y z hz
      have hrc : rootCtxOf P K Pv pp z = some c := by
        obtain ⟨L₀, hH, hR⟩ := upTo_ctx_first
          (fun p => P.root p.2.1 = P.root (P.chain.preOf pp x t K.ℓ).1) (ksMain P Pv pp) j ∅ []
          c ho hroot_eq.symm (fun p _ hp hD => hroot p hp (hD.trans hroot_eq))
        obtain ⟨L, hL⟩ := runH_hist _ _ _ z hz
        unfold rootCtxOf
        rw [hz1]
        show replayFirst _ z.2.2 _ ∅ [] = some c
        rw [hL, QueryLog.logQuery, QueryLog.singleton, hH, List.nil_append, List.append_assoc]
        exact hR _
      obtain ⟨L, hL, hRN⟩ := replayN_resume _ j ∅ [] c ho y z hz
      rw [List.nil_append] at hL
      have hfork : red₂Fork P K Pv pp (z, some ts) = ($ᵗ Y) >>= fun y' => resume c y' >>=
          fun z' => treeOf P K Pv pp z' >>= fun tr' => pure (sol2 P K pp c z (some ts) z' tr') := by
        unfold red₂Fork
        rw [hrc]
      rw [hfork]
      simp only [hF, openAt, bind_assoc, pure_bind]
      refine probEvent_bind_le_bind _ _ _ _ _ fun y' _ => ?_
      refine probEvent_bind_le_bind _ _ _ _ _ fun z' hz' => ?_
      refine probEvent_bind_le_bind _ _ _ _ _ fun tr' htr' => ?_
      refine probEvent_pure_le_pure _ _ _ _ fun hd => ?_
      obtain ⟨op₁, op₂, h1, h2, hne⟩ := hd
      obtain rfl := Option.some_injective _ h1
      obtain ⟨x', t', ts', hz1', rfl, hroot', hext'⟩ := openOf_eq_some P K pp c z' tr' op₂ h2
      have hzr' := mem_support_runH_of_resume _ j ∅ [] c ho y' z' hz'
      obtain ⟨x₀, t₀, hz10, hts0, hval⟩ := treeOf_valid P K Pv pp z hzr ts htr
      obtain ⟨x₀', t₀', hz10', hts0', hval'⟩ := treeOf_valid P K Pv pp z' hzr' ts' htr'
      rw [hz1] at hz10
      rw [hz1'] at hz10'
      simp only [Prod.mk.injEq, Option.some.injEq] at hz10 hz10'
      obtain ⟨⟨rfl, rfl⟩, -⟩ := hz10
      obtain ⟨⟨rfl, rfl⟩, -⟩ := hz10'
      have hG : K.Good pp x := by
        have := hGood _ (ksMain_out P Pv pp z hzr).1
        rwa [hz1] at this
      have hG' : K.Good pp x' := by
        have := hGood _ (ksMain_out P Pv pp z' hzr').1
        rwa [hz1'] at this
      refine ⟨⟨c, y, by rw [hL]; exact hRN, hrc⟩, K.two pp x ts x' ts', ?_, ?_⟩
      · rw [sol2_eq P K pp c z z' ts ts' op op₂ hop h2 hne, hz1, hz1']
      · refine K.h_two pp x ts x' ts' op op₂ hG hG' hval hval' ?_ hext hext' hne
        rw [hts0, hts0', hroot_eq, hroot']
  · rw [probOutput_eq_zero_of_not_mem_support ho, zero_mul, zero_mul]

open Classical in
/-- **Binding** (θ-form): for every `θ ∉ {0, ⊤}`, the tree's opening differs from `Ostar` at the
root context with `2·Pr ≤ (Q + r)·θ + Adv(red₂)/θ`. Taking `θ = √(Adv/(Q + r))` gives
`√((Q + r)·Adv(red₂))`; `fs_ks` takes it after averaging over `Setup`. -/
theorem binding_le [Nonempty C] [Fintype Z] [Nonempty Z]
    (hGood : ∀ o ∈ support (Pv pp), K.Good pp o.1) (Q : ℕ)
    (hQ : IsQueryBoundP (Pv pp) IsHQuery Q) (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤) :
    2 * Pr[BindFail P K Pv pp | do
      let z ← runH (ksMain P Pv pp) ∅ []
      let tr ← treeOf P K Pv pp z
      pure (z, tr)] ≤
      (Q + r) * θ + Pr[fun s => ∃ s', s = some s' ∧ K.IsSol pp s' | red₂ P K Pv pp] / θ := by
  set w := fun j u => Pr[= u | upTo j (ksMain P Pv pp) ∅ []]
  set A : _ → ℝ≥0∞ := Sum.elim (fun _ => 0) (fun c => if IsRoot P c then δAt P K Pv pp c else 0)
  set B : _ → ℝ≥0∞ :=
    Sum.elim (fun _ => 0) (fun c => if IsRoot P c then δAt P K Pv pp c ^ 2 else 0)
  have hj : ∀ j, 2 * ∑' u, w j u * A u ≤ θ + (∑' u, w j u * B u) / θ := by
    intro j
    rw [← ENNReal.tsum_mul_left]
    calc ∑' u, 2 * (w j u * A u) ≤ ∑' u, (w j u * θ + w j u * B u * θ⁻¹) :=
          ENNReal.tsum_le_tsum fun u => by
            rw [mul_left_comm, mul_assoc, ← mul_add]
            refine mul_le_mul' le_rfl ?_
            rcases u with _ | c
            · simp [A]
            · simp only [A, B, Sum.elim_inr]
              split_ifs
              · rw [← div_eq_mul_inv]
                exact two_mul_le_add_sq_div _ θ hθ0 hθt
              · simp
      _ = (∑' u, w j u) * θ + (∑' u, w j u * B u) / θ := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, div_eq_mul_inv]
      _ ≤ θ + (∑' u, w j u * B u) / θ := by
          gcongr
          exact mul_le_of_le_one_left' tsum_probOutput_le_one
  calc 2 * Pr[BindFail P K Pv pp | _]
      ≤ 2 * ∑ j ∈ Finset.range (Q + r), ∑' u, w j u * A u :=
        mul_le_mul' le_rfl (bind_decomp P K Pv pp Q hQ)
    _ = ∑ j ∈ Finset.range (Q + r), 2 * ∑' u, w j u * A u := Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ Finset.range (Q + r), (θ + (∑' u, w j u * B u) / θ) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = (Q + r) * θ + (∑ j ∈ Finset.range (Q + r), ∑' u, w j u * B u) / θ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul]
        push_cast
        rfl
    _ ≤ _ := by
        gcongr
        exact red₂_ge P K Pv pp hGood (Q + r)

end Game

end CALLA.FS
