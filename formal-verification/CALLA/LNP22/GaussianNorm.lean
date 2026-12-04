import CALLA.LNP22.Gaussian

/-! # The norm of a discrete Gaussian (`lemma:discrete-gaussian-correctness`)

`E[e^{s‖z‖²}] ≤ (1 − 2sσ²)^{−n/2}` for `z ← D^n_σ`, for every `σ > 0`: by Poisson summation,
`S_σ(0) = σ√(2π) Θ(σ)` with `Θ` decreasing, so `S_{σ'}/S_σ ≤ σ'/σ`. Markov's inequality then gives
the paper's tail `τⁿ e^{n(1−τ²)/2}`. The paper's condition `σ ≥ η_ε(ℤⁿ)` is not needed. -/

namespace CALLA.LNP22

open LatticeCrypto Real

variable (σ : ℝ) (hσ : 0 < σ)

/-- `Θ(σ) := Σ_k e^{−2π²σ²k²}`, the Fourier side of `S_σ(0)`. -/
noncomputable def theta (σ : ℝ) : ℝ := ∑' k : ℤ, Real.exp (-(2 * π ^ 2 * σ ^ 2 * (k : ℝ) ^ 2))

include hσ in
theorem summable_theta : Summable fun k : ℤ => Real.exp (-(2 * π ^ 2 * σ ^ 2 * (k : ℝ) ^ 2)) := by
  have hσ' : 0 < 1 / (2 * π * σ) := by positivity
  refine (discreteGaussianSum_summable (1 / (2 * π * σ)) 0 hσ').congr fun k => ?_
  unfold discreteGaussianWeight
  congr 1
  field_simp
  ring

include hσ in
/-- `S_σ(0) = σ √(2π) Θ(σ)`. -/
theorem sum0_eq : discreteGaussianSum σ 0 = σ * Real.sqrt (2 * π) * theta σ := by
  set A : ℝ := 1 / (2 * π * σ ^ 2) with hA_def
  have hA : 0 < A := by positivity
  have h := Real.tsum_exp_neg_mul_int_sq hA
  have hl : discreteGaussianSum σ 0 = ∑' n : ℤ, Real.exp (-π * A * (n : ℝ) ^ 2) := by
    unfold discreteGaussianSum discreteGaussianWeight
    congr 1; ext k; congr 1; rw [hA_def]; field_simp; ring
  have hr : ∑' n : ℤ, Real.exp (-π / A * (n : ℝ) ^ 2) = theta σ := by
    unfold theta
    congr 1; ext k; congr 1; rw [hA_def]; field_simp
  have hc : (1 : ℝ) / A ^ (1 / 2 : ℝ) = σ * Real.sqrt (2 * π) := by
    rw [← Real.sqrt_eq_rpow, hA_def, Real.sqrt_div' _ (by positivity), Real.sqrt_one,
      one_div_one_div, Real.sqrt_mul' _ (sq_nonneg σ), Real.sqrt_sq hσ.le]
    ring
  rw [hl, h, hr, hc]

include hσ in
theorem theta_pos : 0 < theta σ :=
  (summable_theta σ hσ).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)

include hσ in
/-- `Θ` decreases. -/
theorem theta_anti {σ' : ℝ} (h : σ ≤ σ') : theta σ' ≤ theta σ := by
  refine (summable_theta σ' (hσ.trans_le h)).tsum_le_tsum (fun k => ?_) (summable_theta σ hσ)
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  have : 2 * π ^ 2 * σ ^ 2 * (k : ℝ) ^ 2 ≤ 2 * π ^ 2 * σ' ^ 2 * (k : ℝ) ^ 2 := by gcongr
  linarith

/-- The one-dimensional moment `E_{x←D_σ}[e^{s x²}] ≤ (1 − 2sσ²)^{−1/2}`. -/
theorem mgfSq1_le (s : ℝ) (hs : 0 ≤ s) (hs' : 2 * s * σ ^ 2 < 1) :
    ∑' x : ℤ, discreteGaussianDist σ 0 hσ x * ENNReal.ofReal (Real.exp (s * (x : ℝ) ^ 2)) ≤
      ENNReal.ofReal ((1 - 2 * s * σ ^ 2) ^ (-(1 : ℝ) / 2)) := by
  have hu : 0 < 1 - 2 * s * σ ^ 2 := by linarith
  set σ' : ℝ := σ / Real.sqrt (1 - 2 * s * σ ^ 2) with hσ'_def
  have hsq : 0 < Real.sqrt (1 - 2 * s * σ ^ 2) := Real.sqrt_pos.mpr hu
  have hσ' : 0 < σ' := div_pos hσ hsq
  have hσσ' : σ ≤ σ' := by
    rw [hσ'_def, le_div_iff₀ hsq]
    have : Real.sqrt (1 - 2 * s * σ ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; nlinarith [sq_nonneg σ]
    nlinarith
  have hS0 := discreteGaussianSum_pos σ 0 hσ
  have hterm : ∀ x : ℤ, discreteGaussianDist σ 0 hσ x * ENNReal.ofReal (Real.exp (s * (x : ℝ) ^ 2)) =
      ENNReal.ofReal (discreteGaussianWeight σ' 0 x / discreteGaussianSum σ 0) := by
    intro x
    show ENNReal.ofReal (discreteGaussianPMF σ 0 x) * _ = _
    rw [← ENNReal.ofReal_mul (discreteGaussianPMF_nonneg σ 0 hσ x)]
    congr 1
    unfold discreteGaussianPMF discreteGaussianWeight
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    rw [hσ'_def, div_pow, Real.sq_sqrt hu.le]
    field_simp
    ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun x => div_nonneg (discreteGaussianWeight_nonneg _ _ _) hS0.le)
      ((discreteGaussianSum_summable σ' 0 hσ').div_const _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [tsum_div_const, show (∑' x : ℤ, discreteGaussianWeight σ' 0 x) = discreteGaussianSum σ' 0 from rfl,
    sum0_eq σ hσ, sum0_eq σ' hσ', div_le_iff₀ (by have := theta_pos σ hσ; positivity)]
  have hrp : (1 - 2 * s * σ ^ 2) ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt (1 - 2 * s * σ ^ 2) := by
    rw [Real.sqrt_eq_rpow, neg_div, Real.rpow_neg hu.le]
    exact (one_div _).symm
  rw [hrp]
  have ht := theta_anti σ hσ hσσ'
  have htp := theta_pos σ' hσ'
  have h2 : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
  calc σ' * Real.sqrt (2 * π) * theta σ' ≤ σ' * Real.sqrt (2 * π) * theta σ := by gcongr
    _ = 1 / Real.sqrt (1 - 2 * s * σ ^ 2) * (σ * Real.sqrt (2 * π) * theta σ) := by
        rw [hσ'_def]; ring

/-- The moment `E_{z←D^n_σ}[e^{s‖z‖²}] ≤ (1 − 2sσ²)^{−n/2}`. -/
theorem mgfSq_le (n : ℕ) (s : ℝ) (hs : 0 ≤ s) (hs' : 2 * s * σ ^ 2 < 1) :
    ∑' z, dgauss σ hσ n 0 z * ENNReal.ofReal (Real.exp (s * sqZ z)) ≤
      ENNReal.ofReal ((1 - 2 * s * σ ^ 2) ^ (-(n : ℝ) / 2)) := by
  have hu : 0 < 1 - 2 * s * σ ^ 2 := by linarith
  induction n with
  | zero =>
    simp only [sqZ, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero,
      ENNReal.ofReal_one, mul_one, PMF.tsum_coe, CharP.cast_eq_zero, neg_zero, zero_div,
      Real.rpow_zero, le_refl]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ => ℤ)).tsum_eq]
    have hsplit : ∀ c : ℤ × (Fin n → ℤ),
        dgauss σ hσ (n + 1) 0 ((Fin.consEquiv fun _ => ℤ) c) *
            ENNReal.ofReal (Real.exp (s * sqZ ((Fin.consEquiv fun _ => ℤ) c))) =
          (discreteGaussianDist σ 0 hσ c.1 * ENNReal.ofReal (Real.exp (s * (c.1 : ℝ) ^ 2))) *
            (dgauss σ hσ n 0 c.2 * ENNReal.ofReal (Real.exp (s * sqZ c.2))) := by
      rintro ⟨a, w⟩
      have hc : (Fin.consEquiv fun _ => ℤ) (a, w) = (Fin.cons a w : Fin (n + 1) → ℤ) := rfl
      rw [hc, dgauss_cons, sqZ_succ, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      simp only [Pi.zero_apply, Int.cast_zero, Fin.cons_zero, Fin.tail_cons]
      have : Fin.tail (0 : Fin (n + 1) → ℤ) = 0 := rfl
      rw [this]
      ring
    simp_rw [hsplit]
    rw [ENNReal.tsum_prod (f := fun (a : ℤ) (w : Fin n → ℤ) =>
      (discreteGaussianDist σ 0 hσ a * ENNReal.ofReal (Real.exp (s * (a : ℝ) ^ 2))) *
        (dgauss σ hσ n 0 w * ENNReal.ofReal (Real.exp (s * sqZ w))))]
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    calc _ ≤ ENNReal.ofReal ((1 - 2 * s * σ ^ 2) ^ (-(1 : ℝ) / 2)) *
          ENNReal.ofReal ((1 - 2 * s * σ ^ 2) ^ (-(n : ℝ) / 2)) :=
          mul_le_mul' (mgfSq1_le σ hσ s hs hs') ih
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _), ← Real.rpow_add hu]
        congr 2
        push_cast
        ring

/-- `τⁿ e^{n(1−τ²)/2}` at `τ = √2`. -/
noncomputable def gtail (n : ℕ) : ℝ := Real.sqrt 2 ^ n * Real.exp (-(n : ℝ) / 2)

/-- **`lemma:discrete-gaussian-correctness`**, for every `σ > 0`:
`Pr_{z←D^n_σ}[‖z‖₂ ≥ τσ√n] ≤ τⁿ e^{n(1−τ²)/2}` for `τ > 1`. -/
theorem dgauss_norm_tail (n : ℕ) (τ : ℝ) (hτ : 1 < τ) :
    (dgauss σ hσ n 0).toOuterMeasure {z | τ * σ * Real.sqrt n ≤ normZ z} ≤
      ENNReal.ofReal (τ ^ n * Real.exp (n * (1 - τ ^ 2) / 2)) := by
  have hτ0 : 0 < τ := zero_lt_one.trans hτ
  set s : ℝ := (1 - (τ ^ 2)⁻¹) / (2 * σ ^ 2) with hs_def
  have hτ2 : 1 < τ ^ 2 := by nlinarith
  have hs : 0 ≤ s := div_nonneg (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hτ2.le) (by positivity)
  have h1 : 1 - 2 * s * σ ^ 2 = (τ ^ 2)⁻¹ := by rw [hs_def]; field_simp; ring
  have hs' : 2 * s * σ ^ 2 < 1 := by
    have : 0 < (τ ^ 2)⁻¹ := by positivity
    linarith
  rw [PMF.toOuterMeasure_apply]
  calc ∑' z, Set.indicator {z | τ * σ * Real.sqrt n ≤ normZ z} (dgauss σ hσ n 0) z
      ≤ ∑' z, ENNReal.ofReal (Real.exp (-(s * (τ ^ 2 * σ ^ 2 * n)))) *
          (dgauss σ hσ n 0 z * ENNReal.ofReal (Real.exp (s * sqZ z))) := by
        refine ENNReal.tsum_le_tsum fun z => ?_
        rw [Set.indicator_apply]
        split_ifs with hz
        · rw [← mul_assoc, mul_comm (ENNReal.ofReal _) (dgauss σ hσ n 0 z), mul_assoc,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          conv_lhs => rw [← mul_one (dgauss σ hσ n 0 z)]
          gcongr
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
          have hz' : τ * σ * Real.sqrt n ≤ normZ z := hz
          have h0 : 0 ≤ sqZ z := Finset.sum_nonneg fun j _ => sq_nonneg _
          have hsq : (τ * σ * Real.sqrt n) ^ 2 ≤ sqZ z := by
            rw [← Real.sq_sqrt h0]
            exact pow_le_pow_left₀ (by positivity) hz' 2
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
          have : s * (τ ^ 2 * σ ^ 2 * n) ≤ s * sqZ z := mul_le_mul_of_nonneg_left hsq hs
          linarith
        · exact zero_le
    _ = ENNReal.ofReal (Real.exp (-(s * (τ ^ 2 * σ ^ 2 * n)))) *
          ∑' z, dgauss σ hσ n 0 z * ENNReal.ofReal (Real.exp (s * sqZ z)) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (Real.exp (-(s * (τ ^ 2 * σ ^ 2 * n)))) *
          ENNReal.ofReal ((1 - 2 * s * σ ^ 2) ^ (-(n : ℝ) / 2)) := by
        gcongr
        exact mgfSq_le σ hσ n s hs hs'
    _ = ENNReal.ofReal (τ ^ n * Real.exp (n * (1 - τ ^ 2) / 2)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, h1]
        congr 1
        have hpow : ((τ ^ 2)⁻¹) ^ (-(n : ℝ) / 2) = τ ^ n := by
          rw [Real.inv_rpow (by positivity), neg_div, Real.rpow_neg (by positivity), inv_inv,
            ← Real.rpow_natCast τ 2, ← Real.rpow_mul hτ0.le, ← Real.rpow_natCast]
          congr 1; push_cast; ring
        rw [hpow, mul_comm]
        congr 1
        congr 1
        rw [hs_def]
        field_simp
        ring

/-- The instance used by the norm checks of LNP22 (`τ = √2`):
`Pr[σ√(2n) < ‖z‖₂] ≤ (√2)ⁿ e^{−n/2}`. -/
theorem dgauss_norm_tail_sqrt2 (n : ℕ) :
    (dgauss σ hσ n 0).toOuterMeasure {z | σ * Real.sqrt (2 * n) < normZ z} ≤
      ENNReal.ofReal (gtail n) := by
  have h2 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hb : Real.sqrt 2 ^ n * Real.exp (n * (1 - Real.sqrt 2 ^ 2) / 2) = gtail n := by
    rw [Real.sq_sqrt (by norm_num), gtail]
    congr 2
    ring
  refine (MeasureTheory.measure_mono fun z hz => ?_).trans
    ((dgauss_norm_tail σ hσ n _ h2).trans_eq (by rw [hb]))
  simp only [Set.mem_setOf_eq] at hz ⊢
  rw [Real.sqrt_mul (by norm_num)] at hz
  linarith


end CALLA.LNP22
