import CALLA.TCom.Hiding
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod

/-! # From the knapsack problem to LWE (`prop:tcom`)

The duality of Micciancio and Mol: given an LWE sample `(A, b)` with `A ∈ ℤ_q^{n×(n−h)}`, sample a
uniform `G ∈ ℤ_q^{h×n}` of rank `h` with `G A = 0` and pass `(G, G b)` to the knapsack adversary.
A real sample `b = A s + e` gives `G b = G e`, a knapsack sample; a uniform `b` gives a uniform
`G b`. Averaged over a uniform full-rank `A`, `G` is uniform among the matrices of rank `h`: every
such `A` has the same number of compatible `G`, and every `G` of rank `h` the same number of
compatible `A`. A
uniform `A` is rank-deficient, and a uniform `h × n` matrix is, with probability at most
`q^{-h}/(q−1)` and `q^{h−n}/(q−1)`; these are the only losses.

Matrices of full rank are stated through linear independence of their rows (for `G`) and of the
rows of the transpose (the columns, for `A`), so that `card_linearIndependent` applies. -/

open OracleComp OracleSpec ENNReal Matrix Module Finset

namespace CALLA.TCom

/-! ## Uniform distributions -/

/-- A computation that gives every value the same probability is uniform. -/
theorem probOutput_eq_inv_card_of_const {β : Type} [Fintype β] (mx : ProbComp β)
    (h : ∀ y y', Pr[= y | mx] = Pr[= y' | mx]) (y : β) :
    Pr[= y | mx] = (Fintype.card β : ℝ≥0∞)⁻¹ := by
  have hsum : ∑ y', Pr[= y' | mx] = 1 := sum_probOutput_eq_one probFailure_eq_zero
  rw [Finset.sum_congr rfl fun y' _ => h y' y, sum_const, card_univ, nsmul_eq_mul] at hsum
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm] at hsum)

/-- Two computations that each give every value the same probability have the same
distribution. -/
theorem evalDist_eq_of_const {β : Type} [Fintype β] (mx my : ProbComp β)
    (hx : ∀ y y', Pr[= y | mx] = Pr[= y' | mx]) (hy : ∀ y y', Pr[= y | my] = Pr[= y' | my]) :
    𝒟[mx] = 𝒟[my] :=
  evalDist_ext fun y => by
    rw [probOutput_eq_inv_card_of_const mx hx, probOutput_eq_inv_card_of_const my hy]

/-- Sampling `x` uniformly among the `x` with `PX x`, and then `y` uniformly among the `y` with
`PY y` related to `x`, gives a uniform `y` among those with `PY y`, when every such `x` has `c₁`
partners and every such `y` has `c₂` partners. -/
theorem evalDist_fiber_eq {X Y : Type} [Fintype X] [Fintype Y] (PX : X → Prop) (PY : Y → Prop)
    (R : X → Y → Prop) (sX : ProbComp {x // PX x})
    (hsX : ∀ x, Pr[= x | sX] = (Nat.card {x // PX x} : ℝ≥0∞)⁻¹)
    (samp : ∀ x, ProbComp {y // PY y ∧ R x y})
    (hsamp : ∀ x y, Pr[= y | samp x] = (Nat.card {y // PY y ∧ R x y} : ℝ≥0∞)⁻¹)
    (sY : ProbComp {y // PY y}) (hsY : ∀ y, Pr[= y | sY] = (Nat.card {y // PY y} : ℝ≥0∞)⁻¹)
    (c₁ c₂ : ℕ) (h₁ : ∀ x, PX x → Nat.card {y // PY y ∧ R x y} = c₁)
    (h₂ : ∀ y, PY y → Nat.card {x // PX x ∧ R x y} = c₂) :
    𝒟[do let x ← sX; let z ← samp x.1; pure z.1] = 𝒟[Subtype.val <$> sY] := by
  classical
  let lhs : ProbComp {y // PY y} := do
    let x ← sX
    let z ← samp x.1
    pure ⟨z.1, z.2.1⟩
  have key : ∀ y, Pr[= y | lhs] = (Nat.card {x // PX x} : ℝ≥0∞)⁻¹ * (c₂ * (c₁ : ℝ≥0∞)⁻¹) :=
      fun y => by
    have hx : ∀ x : {x // PX x}, Pr[= y | (fun z : {y // PY y ∧ R x.1 y} =>
        (⟨z.1, z.2.1⟩ : {y // PY y})) <$> samp x.1] = if R x.1 y.1 then (c₁ : ℝ≥0∞)⁻¹ else 0 :=
        fun x => by
      split_ifs with hR
      · rw [show y = (fun z : {y // PY y ∧ R x.1 y} => (⟨z.1, z.2.1⟩ : {y // PY y}))
            ⟨y.1, y.2, hR⟩ from rfl, probOutput_map_injective _ (fun a b hab => by
            simpa [Subtype.ext_iff] using hab), hsamp, h₁ _ x.2]
      · refine probOutput_eq_zero_of_not_mem_support fun hy => ?_
        simp only [support_map, Set.mem_image] at hy
        obtain ⟨z, -, rfl⟩ := hy
        exact hR z.2.2
    simp only [← bind_pure_comp] at hx
    simp only [lhs, probOutput_bind_eq_tsum, tsum_fintype, hsX, hx, mul_ite, mul_zero]
    rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    have hc : #{x : {x // PX x} | R x.1 y.1} = c₂ := by
      rw [← Fintype.card_subtype, Fintype.card_eq_nat_card, ← h₂ y.1 y.2]
      exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter PX (fun x => R x y.1))
    rw [hc]
    ring
  have hD : 𝒟[lhs] = 𝒟[sY] := evalDist_eq_of_const _ _ (fun y y' => by rw [key, key])
    (fun y y' => by rw [hsY, hsY])
  have := congrArg (fun d => Subtype.val <$> d) hD
  simp only [← evalDist_map] at this
  simpa [lhs, map_bind] using this

/-- A uniform value of a subtype and a uniform value of the whole type are at total variation
distance at most the probability of the complement. -/
theorem tvDist_val_uniform_le {α : Type} [Fintype α] [DecidableEq α] [SampleableType α]
    (P : α → Prop)
    [DecidablePred P] (samp : ProbComp {x // P x})
    (hsamp : ∀ s, Pr[= s | samp] = (Fintype.card {x // P x} : ℝ≥0∞)⁻¹) :
    tvDist (Subtype.val <$> samp) ($ᵗ α) ≤ (Pr[fun x => ¬ P x | $ᵗ α]).toReal := by
  classical
  let br : α → ProbComp {x // P x} := fun x => if hx : P x then pure ⟨x, hx⟩ else samp
  let U' : ProbComp {x // P x} := ($ᵗ α) >>= br
  have hbr : ∀ x s, Pr[= s | br x] = if P x then (if s.1 = x then 1 else 0)
      else (Fintype.card {x // P x} : ℝ≥0∞)⁻¹ := fun x s => by
    by_cases hx : P x
    · simp only [br, hx, dite_true, if_true, probOutput_pure, Subtype.ext_iff]
    · simp only [br, hx, dite_false, if_false, hsamp]
  have hU' : ∀ s, Pr[= s | U'] = (Fintype.card α : ℝ≥0∞)⁻¹ *
      (1 + #{x | ¬ P x} * (Fintype.card {x // P x} : ℝ≥0∞)⁻¹) := fun s => by
    simp only [U', probOutput_bind_eq_tsum, tsum_fintype, probOutput_uniformSample, hbr,
      ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_ite, sum_const, nsmul_eq_mul, Finset.sum_ite_eq,
      if_pos (by simpa using s.2)]
  have hD : 𝒟[U'] = 𝒟[samp] := evalDist_eq_of_const _ _ (fun s s' => by rw [hU', hU'])
    (fun s s' => by rw [hsamp, hsamp])
  have h₁ : tvDist (Subtype.val <$> samp) (Subtype.val <$> U') = 0 := by
    rw [tvDist_eq_zero_iff, evalDist_map, evalDist_map, hD]
  have h₂ : tvDist (Subtype.val <$> U') ($ᵗ α) ≤ (Pr[fun x => ¬ P x | $ᵗ α]).toReal := by
    have := tvDist_bind_left_event_le ($ᵗ α) (fun x => Subtype.val <$> br x) pure
      (fun x => ¬ P x) fun x hx => by
        simp only [not_not] at hx
        simp [br, hx]
    simpa [U', map_bind] using this
  calc tvDist (Subtype.val <$> samp) ($ᵗ α)
      ≤ tvDist (Subtype.val <$> samp) (Subtype.val <$> U') +
          tvDist (Subtype.val <$> U') ($ᵗ α) := tvDist_triangle _ _ _
    _ ≤ _ := by rw [h₁, zero_add]; exact h₂

/-! ## Full-rank matrices and their kernels -/

section LinearAlgebra

variable {F : Type} [Field F]

/-- A matrix with independent rows is onto. -/
theorem mulVecLin_surjective_of_rows {r n : ℕ} (M : Matrix (Fin r) (Fin n) F)
    (hM : LinearIndependent F M.row) : Function.Surjective M.mulVecLin := by
  have hrank : M.rank = r := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (finrank_span_eq_card hM).trans (Fintype.card_fin r)
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  change M.rank = _
  rw [hrank, Module.finrank_fin_fun]

/-- The kernel of a matrix with `r` independent rows has dimension `n − r`. -/
theorem finrank_ker_of_rows {r n : ℕ} (M : Matrix (Fin r) (Fin n) F)
    (hM : LinearIndependent F M.row) :
    finrank F (LinearMap.ker M.mulVecLin) = n - r := by
  have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [LinearMap.range_eq_top.mpr (mulVecLin_surjective_of_rows M hM), finrank_top,
    Module.finrank_fin_fun, Module.finrank_fin_fun] at h
  omega

/-- The independent `k`-families in the kernel of a matrix with `r = n − k` independent rows:
`∏_{i<k} (q^k − q^i)` of them, whatever the matrix. -/
theorem card_indep_in_ker [Fintype F] {r n k : ℕ} (M : Matrix (Fin r) (Fin n) F)
    (hM : LinearIndependent F M.row) (hn : k + r = n) :
    Nat.card {G : Fin k → Fin n → F // LinearIndependent F G ∧ ∀ i, M *ᵥ G i = 0} =
      ∏ i : Fin k, (Fintype.card F ^ k - Fintype.card F ^ i.val) := by
  set W := LinearMap.ker M.mulVecLin
  have hW : finrank F W = k := by rw [finrank_ker_of_rows M hM]; omega
  let e : {G : Fin k → Fin n → F // LinearIndependent F G ∧ ∀ i, M *ᵥ G i = 0} ≃
      {s : Fin k → W // LinearIndependent F s} :=
    { toFun := fun G => ⟨fun i => ⟨G.1 i, by simpa [W] using G.2.2 i⟩,
        LinearIndependent.of_comp W.subtype (by simpa [Function.comp_def] using G.2.1)⟩
      invFun := fun s => ⟨fun i => (s.1 i : Fin n → F),
        ⟨by simpa [Function.comp_def] using s.2.map' W.subtype (Submodule.ker_subtype W),
          fun i => (s.1 i).2⟩⟩
      left_inv := fun G => rfl
      right_inv := fun s => rfl }
  rw [Nat.card_congr e, card_linearIndependent (by rw [hW]), hW]

end LinearAlgebra

/-- `G b` is uniform for uniform `b` when `G` has independent rows. -/
theorem probOutput_mulVec_const {q : ℕ} [NeZero q] [Fact q.Prime] {h n : ℕ}
    (G : Matrix (Fin h) (Fin n) (ZMod q)) (hG : LinearIndependent (ZMod q) G.row)
    (t t' : Fin h → ZMod q) :
    Pr[= t | (G *ᵥ ·) <$> ($ᵗ (Fin n → ZMod q))] =
      Pr[= t' | (G *ᵥ ·) <$> ($ᵗ (Fin n → ZMod q))] := by
  classical
  have hs := mulVecLin_surjective_of_rows G hG
  simp only [probOutput_map_eq_tsum_ite, tsum_fintype, probOutput_uniformSample]
  rw [← Finset.sum_filter, ← Finset.sum_filter, sum_const, sum_const]
  have hc : #{x | t = G *ᵥ x} = #{x | t' = G *ᵥ x} := by
    have := AddMonoidHom.card_fiber_eq_of_mem_range G.mulVecLin.toAddMonoidHom (hs t) (hs t')
    simpa [eq_comm] using this
  rw [hc]

/-! ## Rank-deficient matrices are rare -/

/-- `1 − ∏ (1 − xᵢ) ≤ ∑ xᵢ` for `xᵢ ∈ [0, 1]`. -/
theorem one_sub_prod_le_sum (x : ℕ → ℝ) (k : ℕ) (h0 : ∀ i < k, 0 ≤ x i)
    (h1 : ∀ i < k, x i ≤ 1) : 1 - ∏ i ∈ range k, (1 - x i) ≤ ∑ i ∈ range k, x i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, sum_range_succ]
    have ih := ih (fun i hi => h0 i (by omega)) (fun i hi => h1 i (by omega))
    have hP1 : ∏ i ∈ range k, (1 - x i) ≤ 1 :=
      prod_le_one (fun i hi => by linarith [h1 i (by simp at hi; omega)])
        (fun i hi => by linarith [h0 i (by simp at hi; omega)])
    nlinarith [mul_nonneg (sub_nonneg.mpr hP1) (h0 k (by omega))]

/-- `∑_{i<k} q^i ≤ q^k / 2` for `q ≥ 3`. -/
theorem geom_sum_le_half (q : ℝ) (hq : 3 ≤ q) (k : ℕ) : ∑ i ∈ range k, q ^ i ≤ q ^ k / 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    have : 0 ≤ q ^ k := pow_nonneg (by linarith) k
    nlinarith

variable {q : ℕ} [NeZero q] [Fact q.Prime]

/-- A uniform `k × N` matrix over `ℤ_q` has dependent rows with probability at most
`∑_{i<k} q^i / q^N`. -/
theorem probEvent_not_indep_le {k N : ℕ} (hk : k ≤ N) :
    (Pr[fun M => ¬ LinearIndependent (ZMod q) M.row |
      $ᵗ Matrix (Fin k) (Fin N) (ZMod q)]).toReal ≤ ∑ i ∈ range k, (q : ℝ) ^ i / (q : ℝ) ^ N := by
  classical
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).one_lt.le
  have hcard : (#{M : Matrix (Fin k) (Fin N) (ZMod q) | LinearIndependent (ZMod q) M.row} : ℝ) =
      ∏ i ∈ range k, ((q : ℝ) ^ N - (q : ℝ) ^ i) := by
    rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
    have := card_linearIndependent (K := ZMod q) (V := Fin N → ZMod q) (k := k)
      (by rwa [Module.finrank_fin_fun])
    rw [Module.finrank_fin_fun, ZMod.card] at this
    change (Nat.card {M : Fin k → Fin N → ZMod q // LinearIndependent (ZMod q) M} : ℝ) = _
    rw [this, Nat.cast_prod, Fin.prod_univ_eq_prod_range (fun i => ((q ^ N - q ^ i : ℕ) : ℝ))]
    refine prod_congr rfl fun i hi => ?_
    rw [Nat.cast_sub (Nat.pow_le_pow_right (NeZero.pos q) (by simp at hi; omega))]
    push_cast; ring
  have hcompl := probEvent_compl ($ᵗ Matrix (Fin k) (Fin N) (ZMod q))
    (fun M => LinearIndependent (ZMod q) M.row)
  rw [probFailure_uniformSample, tsub_zero] at hcompl
  have hreal : (Pr[fun M => ¬ LinearIndependent (ZMod q) M.row |
      $ᵗ Matrix (Fin k) (Fin N) (ZMod q)]).toReal = 1 - (Pr[fun M => LinearIndependent (ZMod q) M.row |
      $ᵗ Matrix (Fin k) (Fin N) (ZMod q)]).toReal := by
    have := congrArg ENNReal.toReal hcompl
    rw [ENNReal.toReal_add probEvent_ne_top probEvent_ne_top, ENNReal.toReal_one] at this
    linarith
  have hM : Fintype.card (Matrix (Fin k) (Fin N) (ZMod q)) = (q ^ N) ^ k := by
    change Fintype.card (Fin k → Fin N → ZMod q) = _
    simp [ZMod.card]
  rw [hreal, probEvent_uniformSample, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, hcard, hM]
  have hprod : (∏ i ∈ range k, ((q : ℝ) ^ N - (q : ℝ) ^ i)) / ((q ^ N) ^ k : ℕ) =
      ∏ i ∈ range k, (1 - (q : ℝ) ^ i / (q : ℝ) ^ N) := by
    have hqN : (q : ℝ) ^ N ≠ 0 := pow_ne_zero _ (by positivity)
    rw [show (((q ^ N) ^ k : ℕ) : ℝ) = ∏ _i ∈ range k, (q : ℝ) ^ N by simp,
      ← Finset.prod_div_distrib (f := fun i => (q : ℝ) ^ N - (q : ℝ) ^ i)
        (g := fun _ => (q : ℝ) ^ N)]
    exact prod_congr rfl fun i _ => by field_simp
  rw [hprod]
  refine one_sub_prod_le_sum _ k (fun i _ => by positivity) fun i hi => ?_
  rw [div_le_one (by positivity)]
  exact pow_le_pow_right₀ hq1 (by omega)

/-- Probabilities over a uniform matrix and over its transpose agree. -/
theorem probEvent_transpose {r N : ℕ} (Q : Matrix (Fin r) (Fin N) (ZMod q) → Prop) :
    Pr[fun A => Q Aᵀ | $ᵗ Matrix (Fin N) (Fin r) (ZMod q)] =
      Pr[Q | $ᵗ Matrix (Fin r) (Fin N) (ZMod q)] := by
  classical
  rw [probEvent_uniformSample, probEvent_uniformSample]
  congr 1
  · norm_cast
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr ((Matrix.transposeAddEquiv _ _ _).toEquiv.subtypeEquiv
      fun A => Iff.rfl)
  · norm_cast
    exact Fintype.card_congr (Matrix.transposeAddEquiv _ _ _).toEquiv

/-! ## Families in a kernel -/

/-- A kernel of dimension at least `k` holds `k` independent vectors. -/
theorem exists_indep_in_ker {F : Type} [Field F] [Fintype F] {r N : ℕ}
    (M : Matrix (Fin r) (Fin N) F) (k : ℕ) (hk : k + r ≤ N) :
    ∃ G : Fin k → Fin N → F, LinearIndependent F G ∧ ∀ i, M *ᵥ G i = 0 := by
  have hW : k ≤ finrank F (LinearMap.ker M.mulVecLin) := by
    have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have hr : finrank F (LinearMap.range M.mulVecLin) ≤ r :=
      (Submodule.finrank_le _).trans (Module.finrank_fin_fun F).le
    rw [Module.finrank_fin_fun] at h
    omega
  let b := Module.finBasis F (LinearMap.ker M.mulVecLin)
  refine ⟨fun i => (b (Fin.castLE hW i) : Fin N → F), ?_, fun i => (b (Fin.castLE hW i)).2⟩
  simpa [Function.comp_def] using
    (b.linearIndependent.comp _ (Fin.castLE_injective hW)).map'
      (LinearMap.ker M.mulVecLin).subtype (Submodule.ker_subtype _)

/-! ## LWE and the duality reduction -/

variable {h n : ℕ}

/-- An adversary against LWE with `n` samples in dimension `r`. -/
abbrev LWEAdv (q n r : ℕ) := Matrix (Fin n) (Fin r) (ZMod q) × (Fin n → ZMod q) → ProbComp Bool

/-- The LWE game of `prop:tcom`: `(A, A s + e)` for uniform `A ∈ ℤ_q^{n×r}` and
`s ∈ ℤ_q^r` and binary uniform `e` if `real`, else `(A, b)` for uniform `b`. -/
def lweGame {r : ℕ} (D : LWEAdv q n r) (real : Bool) : ProbComp Bool := do
  let A ← $ᵗ Matrix (Fin n) (Fin r) (ZMod q)
  let b ← if real then (do
      let s ← $ᵗ (Fin r → ZMod q)
      let e ← $ᵗ (Fin n → Bool)
      pure (A *ᵥ s + bin e))
    else $ᵗ (Fin n → ZMod q)
  D (A, b)

/-- `Adv^LWE_𝓓 = |Pr[real] − Pr[uniform]|`. -/
noncomputable def lweAdv {r : ℕ} (D : LWEAdv q n r) : ℝ :=
  (lweGame D true).boolDistAdvantage (lweGame D false)

/-- `G` is compatible with `A`: it has independent rows and `G A = 0`. -/
def Compat {r : ℕ} (A : Matrix (Fin n) (Fin r) (ZMod q)) (G : Matrix (Fin h) (Fin n) (ZMod q)) :
    Prop :=
  LinearIndependent (ZMod q) G.row ∧ ∀ i, Aᵀ *ᵥ G i = 0

theorem compat_nonempty (hh : h ≤ n) (A : Matrix (Fin n) (Fin (n - h)) (ZMod q)) :
    Nonempty {G : Matrix (Fin h) (Fin n) (ZMod q) // Compat A G} := by
  obtain ⟨G, hG, hA⟩ := exists_indep_in_ker Aᵀ h (by omega)
  exact ⟨⟨G, hG, hA⟩⟩

/-- A uniform `G` compatible with `A`. -/
noncomputable def fibSamp (hh : h ≤ n) (A : Matrix (Fin n) (Fin (n - h)) (ZMod q)) :
    ProbComp {G : Matrix (Fin h) (Fin n) (ZMod q) // Compat A G} :=
  haveI := compat_nonempty hh A
  haveI := Fintype.ofFinite {G : Matrix (Fin h) (Fin n) (ZMod q) // Compat A G}
  @uniformSample _ (SampleableType.ofFintype _)

theorem probOutput_fibSamp (hh : h ≤ n) (A : Matrix (Fin n) (Fin (n - h)) (ZMod q)) (G) :
    Pr[= G | fibSamp hh A] = (Nat.card {G : Matrix (Fin h) (Fin n) (ZMod q) // Compat A G} :
      ℝ≥0∞)⁻¹ := by
  classical
  unfold fibSamp
  rw [probOutput_uniformSample, Fintype.card_eq_nat_card]

/-- **The duality reduction**: run the knapsack adversary on `(G, G b)` for a uniform `G`
compatible with `A`. Sampling `G` efficiently (a basis of the left kernel of `A` times a random
matrix of rank `h`) is a side condition, not formalized. -/
noncomputable def dualRed (hh : h ≤ n) (D : KnapAdv q h n) : LWEAdv q n (n - h) := fun z => do
  let G ← fibSamp hh z.1
  D (G.1, G.1 *ᵥ z.2)

/-! ## The `G` of the reduction is close to uniform -/

/-- The distribution of the `G` that `dualRed` uses. -/
noncomputable def dualMat (hh : h ≤ n) : ProbComp (Matrix (Fin h) (Fin n) (ZMod q)) := do
  let A ← $ᵗ Matrix (Fin n) (Fin (n - h)) (ZMod q)
  let G ← fibSamp hh A
  pure G.1

/-- The statistical loss of the duality: the probabilities that a uniform `A` and a uniform
`h × n` matrix are rank-deficient. -/
noncomputable def dualLoss (q h n : ℕ) [NeZero q] : ℝ :=
  (Pr[fun A => ¬ LinearIndependent (ZMod q) Aᵀ.row |
      $ᵗ Matrix (Fin n) (Fin (n - h)) (ZMod q)]).toReal +
    (Pr[fun V => ¬ LinearIndependent (ZMod q) V.row |
      $ᵗ Matrix (Fin h) (Fin n) (ZMod q)]).toReal

omit [NeZero q] in
theorem compat_iff {r : ℕ} (A : Matrix (Fin n) (Fin r) (ZMod q))
    (G : Matrix (Fin h) (Fin n) (ZMod q)) :
    (∀ i, Aᵀ *ᵥ G i = 0) ↔ ∀ j, G *ᵥ Aᵀ j = 0 := by
  constructor <;> intro hc
  · intro j; funext i
    have := congrFun (hc i) j
    simp only [mulVec, Pi.zero_apply] at this ⊢
    rw [dotProduct_comm]
    exact this
  · intro i; funext j
    have := congrFun (hc j) i
    simp only [mulVec, Pi.zero_apply] at this ⊢
    rw [dotProduct_comm]
    exact this

/-- A uniform sampler of a nonempty finite subtype. -/
noncomputable def subSamp {α : Type} [Finite α] (P : α → Prop) (hP : Nonempty {x // P x}) :
    ProbComp {x // P x} :=
  haveI := Fintype.ofFinite {x // P x}
  @uniformSample _ (SampleableType.ofFintype _)

theorem probOutput_subSamp {α : Type} [Finite α] (P : α → Prop) (hP : Nonempty {x // P x}) (x) :
    Pr[= x | subSamp P hP] = (Nat.card {x // P x} : ℝ≥0∞)⁻¹ := by
  classical
  haveI := Fintype.ofFinite α
  unfold subSamp
  rw [probOutput_uniformSample, Fintype.card_eq_nat_card]

theorem tvDist_dualMat_le (hh : h ≤ n) :
    tvDist (dualMat (q := q) hh) ($ᵗ Matrix (Fin h) (Fin n) (ZMod q)) ≤ dualLoss q h n := by
  classical
  let PA : Matrix (Fin n) (Fin (n - h)) (ZMod q) → Prop := fun A => LinearIndependent (ZMod q) Aᵀ.row
  let PV : Matrix (Fin h) (Fin n) (ZMod q) → Prop := fun V => LinearIndependent (ZMod q) V.row
  have hA : Nonempty {A // PA A} := by
    obtain ⟨G, hG, -⟩ := exists_indep_in_ker (0 : Matrix (Fin 0) (Fin n) (ZMod q)) (n - h)
      (by omega)
    exact ⟨⟨(Matrix.of G)ᵀ, hG⟩⟩
  have hV : Nonempty {V // PV V} := by
    obtain ⟨G⟩ := compat_nonempty (q := q) hh 0
    exact ⟨⟨G.1, G.2.1⟩⟩
  let sA := subSamp PA hA
  let sV := subSamp PV hV
  let f : Matrix (Fin n) (Fin (n - h)) (ZMod q) → ProbComp (Matrix (Fin h) (Fin n) (ZMod q)) :=
    fun A => Subtype.val <$> fibSamp hh A
  have hcard : ∀ (P : Matrix (Fin n) (Fin (n - h)) (ZMod q) → Prop) [DecidablePred P] (s : ProbComp {x // P x}),
      (∀ x, Pr[= x | s] = (Nat.card {x // P x} : ℝ≥0∞)⁻¹) →
      ∀ x, Pr[= x | s] = (Fintype.card {x // P x} : ℝ≥0∞)⁻¹ := fun P _ s hs x => by
    rw [hs, Fintype.card_eq_nat_card]
  have hcardV : ∀ x, Pr[= x | sV] = (Fintype.card {x // PV x} : ℝ≥0∞)⁻¹ := fun x => by
    rw [probOutput_subSamp, Fintype.card_eq_nat_card]
  -- the hybrid with a full-rank `A`
  have h₁ : tvDist (dualMat (q := q) hh) ((Subtype.val <$> sA) >>= f) ≤
      (Pr[fun A => ¬ PA A | $ᵗ Matrix (Fin n) (Fin (n - h)) (ZMod q)]).toReal := by
    have hd : dualMat (q := q) hh = ($ᵗ Matrix (Fin n) (Fin (n - h)) (ZMod q)) >>= f := by
      simp [dualMat, f, map_eq_bind_pure_comp]
    rw [hd]
    refine (tvDist_bind_right_le f _ _).trans ?_
    rw [tvDist_comm]
    exact tvDist_val_uniform_le PA sA (hcard PA sA (probOutput_subSamp PA hA))
  -- with a full-rank `A`, `G` is uniform among the full-rank matrices
  have h₂ : 𝒟[(Subtype.val <$> sA) >>= f] = 𝒟[Subtype.val <$> sV] := by
    have hc₁ : ∀ A, PA A → Nat.card {G // PV G ∧ ∀ i, Aᵀ *ᵥ G i = 0} =
        ∏ i : Fin h, (Fintype.card (ZMod q) ^ h - Fintype.card (ZMod q) ^ i.val) :=
      fun A hA' => card_indep_in_ker Aᵀ hA' (by omega)
    have hc₂ : ∀ G, PV G → Nat.card {A // PA A ∧ ∀ i, Aᵀ *ᵥ G i = 0} =
        ∏ i : Fin (n - h), (Fintype.card (ZMod q) ^ (n - h) - Fintype.card (ZMod q) ^ i.val) :=
        fun G hG => by
      rw [← card_indep_in_ker G hG (by omega)]
      refine Nat.card_congr ((Matrix.transposeAddEquiv _ _ _).toEquiv.subtypeEquiv fun A => ?_)
      simp only [AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv, Matrix.transposeAddEquiv_apply]
      exact and_congr Iff.rfl (compat_iff A G)
    have := evalDist_fiber_eq PA PV (fun A G => ∀ i, Aᵀ *ᵥ G i = 0) sA
      (probOutput_subSamp PA hA) (fun A => fibSamp hh A) (fun A G => probOutput_fibSamp hh A G)
      sV (probOutput_subSamp PV hV) _ _ hc₁ hc₂
    have e : (Subtype.val <$> sA) >>= f = (do let x ← sA; let z ← fibSamp hh x.1; pure z.1) := by
      simp [f, map_eq_bind_pure_comp]
    rw [e]
    exact this
  have h₃ : tvDist (Subtype.val <$> sV) ($ᵗ Matrix (Fin h) (Fin n) (ZMod q)) ≤
      (Pr[fun V => ¬ PV V | $ᵗ Matrix (Fin h) (Fin n) (ZMod q)]).toReal :=
    tvDist_val_uniform_le PV sV hcardV
  calc tvDist (dualMat (q := q) hh) ($ᵗ Matrix (Fin h) (Fin n) (ZMod q))
      ≤ tvDist (dualMat (q := q) hh) ((Subtype.val <$> sA) >>= f) +
          tvDist ((Subtype.val <$> sA) >>= f) ($ᵗ Matrix (Fin h) (Fin n) (ZMod q)) :=
        tvDist_triangle _ _ _
    _ = tvDist (dualMat (q := q) hh) ((Subtype.val <$> sA) >>= f) +
          tvDist (Subtype.val <$> sV) ($ᵗ Matrix (Fin h) (Fin n) (ZMod q)) := by
        simp only [tvDist, h₂]
    _ ≤ dualLoss q h n := add_le_add h₁ h₃

/-! ## From the knapsack problem to LWE -/

omit [NeZero q] in
theorem Compat.mulVec_mulVec {r : ℕ} {A : Matrix (Fin n) (Fin r) (ZMod q)}
    {G : Matrix (Fin h) (Fin n) (ZMod q)} (hG : Compat A G) (s : Fin r → ZMod q) :
    G *ᵥ (A *ᵥ s) = 0 := by
  have hGA : G * A = 0 := by
    ext i j
    have := congrFun (hG.2 i) j
    simp only [mulVec, Pi.zero_apply] at this
    rw [Matrix.mul_apply, Matrix.zero_apply, ← this, dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  simp [hGA]

/-- With real samples, the reduction runs the knapsack adversary on `(G, G e)`. -/
theorem lweGame_dualRed_real (hh : h ≤ n) (D : KnapAdv q h n) :
    𝒟[lweGame (dualRed hh D) true] = 𝒟[dualMat hh >>= fun V => do
      let ρ ← $ᵗ (Fin n → Bool)
      D (V, V *ᵥ bin ρ)] := by
  simp only [lweGame, dualRed, dualMat, if_true, bind_assoc, pure_bind]
  refine evalDist_bind_congr' _ fun A => ?_
  have hc : (($ᵗ (Fin (n - h) → ZMod q)) >>= fun s => ($ᵗ (Fin n → Bool)) >>= fun e =>
      fibSamp hh A >>= fun G => D (G.1, G.1 *ᵥ (A *ᵥ s + bin e))) =
      (($ᵗ (Fin (n - h) → ZMod q)) >>= fun _ => ($ᵗ (Fin n → Bool)) >>= fun e =>
        fibSamp hh A >>= fun G => D (G.1, G.1 *ᵥ bin e)) := by
    refine bind_congr fun s => bind_congr fun e => bind_congr fun G => ?_
    rw [mulVec_add, G.2.mulVec_mulVec, zero_add]
  rw [hc, evalDist_uniform_bind_const]
  exact evalDist_bind_bind_swap _ _ _

/-- With uniform samples, `G b` is uniform, so the reduction runs the knapsack adversary on
`(G, t)` for uniform `t`. -/
theorem lweGame_dualRed_unif (hh : h ≤ n) (D : KnapAdv q h n) :
    𝒟[lweGame (dualRed hh D) false] = 𝒟[dualMat hh >>= fun V => do
      let t ← $ᵗ (Fin h → ZMod q)
      D (V, t)] := by
  simp only [lweGame, dualRed, dualMat, Bool.false_eq_true, if_false, bind_assoc, pure_bind]
  refine evalDist_bind_congr' _ fun A => ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun G => ?_
  have hu : 𝒟[(G.1 *ᵥ ·) <$> ($ᵗ (Fin n → ZMod q))] = 𝒟[$ᵗ (Fin h → ZMod q)] :=
    evalDist_eq_of_const _ _ (probOutput_mulVec_const G.1 G.2.1)
      (fun t t' => by rw [probOutput_uniformSample, probOutput_uniformSample])
  rw [show (($ᵗ (Fin n → ZMod q)) >>= fun b => D (G.1, G.1 *ᵥ b)) =
      ((G.1 *ᵥ ·) <$> ($ᵗ (Fin n → ZMod q))) >>= fun t => D (G.1, t) by
    simp [bind_map_left], evalDist_bind, hu, ← evalDist_bind]

/-- **`prop:tcom`** (the duality of Micciancio and Mol):
`Adv^Knap_𝓓 ≤ Adv^LWE_{dualRed 𝓓} + 2 (δ_A + δ_V)`. -/
theorem knapAdv_le_lweAdv (hh : h ≤ n) (D : KnapAdv q h n) :
    knapAdv D ≤ lweAdv (dualRed hh D) + 2 * dualLoss q h n := by
  have hR : knapGame D true = ($ᵗ Matrix (Fin h) (Fin n) (ZMod q)) >>= fun V =>
      ($ᵗ (Fin n → Bool)) >>= fun ρ => D (V, V *ᵥ bin ρ) := by
    simp [knapGame, bind_map_left]
  have hU : knapGame D false = ($ᵗ Matrix (Fin h) (Fin n) (ZMod q)) >>= fun V =>
      ($ᵗ (Fin h → ZMod q)) >>= fun t => D (V, t) := by
    simp [knapGame]
  have hε := tvDist_dualMat_le (q := q) hh
  have d₁ : |(Pr[= true | lweGame (dualRed hh D) true]).toReal -
      (Pr[= true | knapGame D true]).toReal| ≤ dualLoss q h n := by
    rw [evalDist_ext_iff.mp (lweGame_dualRed_real hh D), hR]
    exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans
      ((tvDist_bind_right_le _ _ _).trans hε)
  have d₀ : |(Pr[= true | lweGame (dualRed hh D) false]).toReal -
      (Pr[= true | knapGame D false]).toReal| ≤ dualLoss q h n := by
    rw [evalDist_ext_iff.mp (lweGame_dualRed_unif hh D), hU]
    exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans
      ((tvDist_bind_right_le _ _ _).trans hε)
  simp only [knapAdv, lweAdv, ProbComp.boolDistAdvantage]
  have t₁ := abs_sub_le (Pr[= true | knapGame D true]).toReal
    (Pr[= true | lweGame (dualRed hh D) true]).toReal (Pr[= true | knapGame D false]).toReal
  have t₂ := abs_sub_le (Pr[= true | lweGame (dualRed hh D) true]).toReal
    (Pr[= true | lweGame (dualRed hh D) false]).toReal (Pr[= true | knapGame D false]).toReal
  rw [abs_sub_comm] at d₁
  linarith

/-! ## `prop:tcom` and hiding against LWE -/

/-- `δ_A + δ_V ≤ q^{-h}` for `q ≥ 3` and `n ≥ 2h`. -/
theorem dualLoss_le (hq : 3 ≤ q) (h2 : 2 * h ≤ n) : dualLoss q h n ≤ ((q : ℝ) ^ h)⁻¹ := by
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hA : (Pr[fun A => ¬ LinearIndependent (ZMod q) Aᵀ.row |
      $ᵗ Matrix (Fin n) (Fin (n - h)) (ZMod q)]).toReal ≤ ((q : ℝ) ^ h)⁻¹ / 2 := by
    rw [probEvent_transpose (fun M : Matrix (Fin (n - h)) (Fin n) (ZMod q) =>
      ¬ LinearIndependent (ZMod q) M.row)]
    refine (probEvent_not_indep_le (by omega)).trans ?_
    rw [← Finset.sum_div]
    have hn : (q : ℝ) ^ n = (q : ℝ) ^ (n - h) * (q : ℝ) ^ h := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    calc _ ≤ (q : ℝ) ^ (n - h) / 2 / (q : ℝ) ^ n :=
          div_le_div_of_nonneg_right (geom_sum_le_half _ hq' _) (by positivity)
      _ = ((q : ℝ) ^ h)⁻¹ / 2 := by
          rw [hn]
          field_simp
  have hV : (Pr[fun V => ¬ LinearIndependent (ZMod q) V.row |
      $ᵗ Matrix (Fin h) (Fin n) (ZMod q)]).toReal ≤ ((q : ℝ) ^ h)⁻¹ / 2 := by
    refine (probEvent_not_indep_le (by omega)).trans ?_
    rw [← Finset.sum_div]
    have hn : (q : ℝ) ^ h * (q : ℝ) ^ h ≤ (q : ℝ) ^ n := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hq1 (by omega)
    calc _ ≤ (q : ℝ) ^ h / 2 / (q : ℝ) ^ n :=
          div_le_div_of_nonneg_right (geom_sum_le_half _ hq' _) (by positivity)
      _ ≤ ((q : ℝ) ^ h)⁻¹ / 2 := by
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          field_simp
          nlinarith [pow_pos (show (0 : ℝ) < q by linarith) h]
  unfold dualLoss
  linarith

/-- **`prop:tcom` (ii)**: for a prime `q ≥ 3` and `n ≥ 2h`, every hiding
adversary `𝓑` against `TCom` gives the LWE adversary `dualRed (knapRed 𝓑)` such that
`Adv^Hide_𝓑 ≤ 2 · Adv^LWE + 4 q^{-h}`; LWE is in dimension `n − h` with `n` samples and binary
errors. Its running time (essentially that of `𝓑`, given an efficient kernel sampler and a
decidable `ℳ`) is not formalized. -/
theorem hideAdv_le_lweAdv (hq : 3 ≤ q) (h2 : 2 * h ≤ n) {a : ℕ} {P' Msg : Type}
    (setup' : ProbComp P') (enc : Msg → Fin a → Bool) (M : Msg → Prop)
    (B : HideAdv (PP q h a n P') Msg (Fin h → ZMod q)) :
    hideAdv (setup h a n setup') (commitment enc M) B ≤
      2 * lweAdv (dualRed (by omega) (knapRed setup' enc M B)) + 4 / (q : ℝ) ^ h := by
  rw [hideAdv_eq_two_mul_knapAdv]
  have := knapAdv_le_lweAdv (by omega : h ≤ n) (knapRed setup' enc M B)
  have hl := dualLoss_le (h := h) (n := n) hq h2
  rw [div_eq_mul_inv]
  linarith

end CALLA.TCom
