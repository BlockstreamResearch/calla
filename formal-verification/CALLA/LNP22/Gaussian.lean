import LatticeCrypto.DiscreteGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Discrete Gaussians on `ℤⁿ` (`def:discrete-gaussian`) -/

namespace CALLA.LNP22

open LatticeCrypto

/-- `⟨z, v⟩`, over `ℝ`. -/
def ipZ {n : ℕ} (z v : Fin n → ℤ) : ℝ := ∑ j, (z j : ℝ) * v j

/-- `‖v‖²`, over `ℝ`. -/
def sqZ {n : ℕ} (v : Fin n → ℤ) : ℝ := ∑ j, (v j : ℝ) ^ 2

/-- `‖v‖₂`. -/
noncomputable def normZ {n : ℕ} (v : Fin n → ℤ) : ℝ := √(sqZ v)

/-- The discrete Gaussian `D^n_{v,σ}` on `ℤⁿ` (`def:discrete-gaussian`), coordinate by coordinate
from VCV-io's one-dimensional `discreteGaussianDist`. -/
noncomputable def dgauss (σ : ℝ) (hσ : 0 < σ) : (n : ℕ) → (Fin n → ℤ) → PMF (Fin n → ℤ)
  | 0, _ => PMF.pure (fun i => Fin.elim0 i)
  | n + 1, v => (discreteGaussianDist σ (v 0) hσ).bind fun x =>
      (dgauss σ hσ n (Fin.tail v)).map (fun w => (Fin.cons x w : Fin (n + 1) → ℤ))

variable (σ : ℝ) (hσ : 0 < σ)

private theorem map_cons_apply {n : ℕ} (p : PMF (Fin n → ℤ)) (x : ℤ) (z : Fin (n + 1) → ℤ) :
    p.map (fun w => (Fin.cons x w : Fin (n + 1) → ℤ)) z =
      if z 0 = x then p (Fin.tail z) else 0 := by
  rw [PMF.map_apply]
  split_ifs with h
  · rw [tsum_eq_single (Fin.tail z)]
    · rw [if_pos]; rw [← h, Fin.cons_self_tail]
    · intro a ha
      rw [if_neg]
      intro hz; apply ha; rw [hz, Fin.tail_cons]
  · refine (ENNReal.tsum_eq_zero.mpr fun a => ?_)
    rw [if_neg]
    intro hz; apply h; rw [hz, Fin.cons_zero]

/-- The mass of `D^n_{v,σ}` is the product of the coordinates' masses. -/
theorem dgauss_apply (n : ℕ) (v z : Fin n → ℤ) :
    dgauss σ hσ n v z = ∏ j, discreteGaussianDist σ (v j) hσ (z j) := by
  induction n with
  | zero =>
    simp only [dgauss, Finset.univ_eq_empty, Finset.prod_empty]
    rw [PMF.pure_apply, if_pos (Subsingleton.elim _ _)]
  | succ n ih =>
    simp only [dgauss]
    rw [PMF.bind_apply, tsum_eq_single (z 0)]
    · rw [map_cons_apply, if_pos rfl, ih, Fin.prod_univ_succ]
      rfl
    · intro x hx
      rw [map_cons_apply, if_neg (Ne.symm hx), mul_zero]

/-- Shifting the centre by an integer does not change the normalizer. -/
theorem discreteGaussianSum_intShift (k : ℤ) :
    discreteGaussianSum σ k = discreteGaussianSum σ 0 := by
  unfold discreteGaussianSum
  rw [← (Equiv.addRight k).tsum_eq]
  congr 1; ext z
  simp only [discreteGaussianWeight, Equiv.coe_addRight, Int.cast_add, add_sub_cancel_right,
    sub_zero]

private theorem dist_intShift (k x : ℤ) :
    discreteGaussianDist σ k hσ x = discreteGaussianDist σ 0 hσ (x - k) := by
  show ENNReal.ofReal (discreteGaussianPMF σ k x) = ENNReal.ofReal (discreteGaussianPMF σ 0 (x - k))
  unfold discreteGaussianPMF
  rw [discreteGaussianSum_intShift]
  congr 2
  simp only [discreteGaussianWeight, Int.cast_sub, sub_zero]

/-- `D^n_{v,σ}(z) = D^n_σ(z − v)` for integer `v`. -/
theorem dgauss_sub (n : ℕ) (v z : Fin n → ℤ) :
    dgauss σ hσ n v z = dgauss σ hσ n 0 (z - v) := by
  rw [dgauss_apply, dgauss_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [dist_intShift]
  simp

/-- Sampling `y ← D^n_σ` and outputting `y + v` gives `D^n_{v,σ}`. -/
theorem dgauss_map_add (n : ℕ) (v : Fin n → ℤ) :
    (dgauss σ hσ n 0).map (· + v) = dgauss σ hσ n v := by
  ext z
  rw [PMF.map_apply, tsum_eq_single (z - v), if_pos (sub_add_cancel z v).symm,
    dgauss_sub σ hσ n v z]
  intro a ha
  rw [if_neg]
  intro h; apply ha; rw [h, add_sub_cancel_right]

/-- **`def:discrete-gaussian`**, the paper's formula: for an integer centre `v`,
`D^n_{v,σ}(z) = e^{−‖z − v‖²/2σ²} / Σ_{y ∈ ℤⁿ} e^{−‖y − v‖²/2σ²}`. -/
theorem dgauss_apply_formula (n : ℕ) (v z : Fin n → ℤ) :
    dgauss σ hσ n v z = ENNReal.ofReal (Real.exp (-sqZ (z - v) / (2 * σ ^ 2))) /
      ∑' y : Fin n → ℤ, ENNReal.ofReal (Real.exp (-sqZ (y - v) / (2 * σ ^ 2))) := by
  have hS := discreteGaussianSum_pos σ 0 hσ
  have hprod : ∀ y : Fin n → ℤ, dgauss σ hσ n v y =
      ENNReal.ofReal (Real.exp (-sqZ (y - v) / (2 * σ ^ 2))) /
        ENNReal.ofReal (discreteGaussianSum σ 0 ^ n) := by
    intro y
    have hd : ∀ j, discreteGaussianDist σ (v j) hσ (y j) =
        ENNReal.ofReal (discreteGaussianPMF σ (v j) (y j)) := fun j => rfl
    rw [dgauss_apply, Finset.prod_congr rfl fun j _ => hd j,
      ← ENNReal.ofReal_prod_of_nonneg fun j _ => (discreteGaussianPMF_pos σ _ hσ _).le,
      ← ENNReal.ofReal_div_of_pos (pow_pos hS n)]
    congr 1
    simp only [discreteGaussianPMF, Finset.prod_div_distrib, discreteGaussianSum_intShift,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    simp only [discreteGaussianWeight]
    rw [← Real.exp_sum]
    congr 1
    simp only [sqZ, Pi.sub_apply, Int.cast_sub, neg_div, Finset.sum_neg_distrib, Finset.sum_div]
  have hc0 : ENNReal.ofReal (discreteGaussianSum σ 0 ^ n) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hS n)).ne'
  have hsum : ∑' y : Fin n → ℤ, ENNReal.ofReal (Real.exp (-sqZ (y - v) / (2 * σ ^ 2))) =
      ENNReal.ofReal (discreteGaussianSum σ 0 ^ n) := by
    have h1 := (dgauss σ hσ n v).tsum_coe
    simp only [hprod, div_eq_mul_inv, ENNReal.tsum_mul_right] at h1
    exact (ENNReal.div_eq_one_iff hc0 ENNReal.ofReal_ne_top).mp (by rwa [div_eq_mul_inv])
  rw [hsum, hprod]

private theorem dist_zero_eq (v z : ℤ) :
    discreteGaussianDist σ 0 hσ z =
      ENNReal.ofReal (Real.exp (((v : ℝ) ^ 2 - 2 * ((z : ℝ) * v)) / (2 * σ ^ 2))) *
        discreteGaussianDist σ 0 hσ (z - v) := by
  show ENNReal.ofReal (discreteGaussianPMF σ 0 z) = _ * ENNReal.ofReal (discreteGaussianPMF σ 0 (z - v))
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  unfold discreteGaussianPMF discreteGaussianWeight
  rw [← mul_div_assoc, ← Real.exp_add]
  congr 2
  push_cast
  field_simp
  ring

/-- The ratio `D^n_σ(z) / D^n_{v,σ}(z) = exp((‖v‖² − 2⟨z, v⟩)/2σ²)`, multiplied out. -/
theorem dgauss_zero_eq (n : ℕ) (v z : Fin n → ℤ) :
    dgauss σ hσ n 0 z =
      ENNReal.ofReal (Real.exp ((sqZ v - 2 * ipZ z v) / (2 * σ ^ 2))) * dgauss σ hσ n v z := by
  rw [dgauss_sub σ hσ n v z, dgauss_apply, dgauss_apply]
  simp only [Pi.zero_apply, Int.cast_zero, Pi.sub_apply]
  rw [Finset.prod_congr rfl fun j _ => dist_zero_eq σ hσ (v j) (z j), Finset.prod_mul_distrib,
    ← ENNReal.ofReal_prod_of_nonneg (fun j _ => (Real.exp_pos _).le), ← Real.exp_sum]
  congr 3
  simp only [sqZ, ipZ, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.mul_sum]


section Poisson

open Real

/-! ### `S(c) ≤ S(0)`

With `A = 1/(2πσ²)` and `B = c/(2πσ²)`, Poisson summation (`Complex.tsum_exp_neg_quadratic`) gives
`S(c) = e^{−c²/2σ²} A^{−1/2} Σ_k e^{−(π/A)(k + iB)²}`. Each term has norm
`e^{πB²/A} e^{−πk²/A}`, and `e^{−c²/2σ²} e^{πB²/A} = 1`, so `S(c) ≤ A^{−1/2} Σ_k e^{−πk²/A}`,
which is `S(0)` by `Real.tsum_exp_neg_mul_int_sq`. -/

/-- The terms of the Fourier side have norm `exp(πB²/A) · exp(−πk²/A)`. -/
private theorem norm_fourier_term (A B : ℝ) (k : ℤ) :
    ‖Complex.exp (-π / (A : ℂ) * ((k : ℂ) + Complex.I * (B : ℂ)) ^ 2)‖ =
      Real.exp (π / A * B ^ 2) * Real.exp (-π / A * (k : ℝ) ^ 2) := by
  have h : -π / (A : ℂ) * ((k : ℂ) + Complex.I * (B : ℂ)) ^ 2 =
      ((-π / A * ((k : ℝ) ^ 2 - B ^ 2) : ℝ) : ℂ) + ((-π / A * (2 * k * B) : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination (-(π : ℂ) / A * (B : ℂ) ^ 2) * Complex.I_sq
  rw [h, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp,
    Complex.ofReal_re, ← Real.exp_add]
  congr 1; ring

include hσ in
/-- A shifted Gaussian sum is at most the centred one: `S(c) ≤ S(0)` for every real `c`. -/
theorem discreteGaussianSum_le (c : ℝ) :
    discreteGaussianSum σ c ≤ discreteGaussianSum σ 0 := by
  set A : ℝ := 1 / (2 * π * σ ^ 2) with hA_def
  have hA : 0 < A := by positivity
  set B : ℝ := c / (2 * π * σ ^ 2) with hB_def
  set K : ℝ := ∑' k : ℤ, Real.exp (-π / A * (k : ℝ) ^ 2) with hK_def
  have hσ' : 0 < 1 / (2 * π * σ) := by positivity
  have hsum : Summable fun k : ℤ => Real.exp (-π / A * (k : ℝ) ^ 2) := by
    refine (discreteGaussianSum_summable (1 / (2 * π * σ)) 0 hσ').congr fun k => ?_
    unfold discreteGaussianWeight
    congr 1
    rw [hA_def]
    field_simp
    ring
  -- `S(0) = A^{-1/2} K` (Mathlib's real Jacobi identity)
  have h0 : discreteGaussianSum σ 0 = 1 / A ^ (1 / 2 : ℝ) * K := by
    rw [← Real.tsum_exp_neg_mul_int_sq hA]
    unfold discreteGaussianSum discreteGaussianWeight
    congr 1; ext k
    congr 1
    rw [hA_def]
    field_simp
    ring
  -- `S(c)` through Poisson summation
  have hc : (discreteGaussianSum σ c : ℂ) = (Real.exp (-c ^ 2 / (2 * σ ^ 2)) : ℂ) *
      (1 / (A : ℂ) ^ (1 / 2 : ℂ) *
        ∑' k : ℤ, Complex.exp (-π / (A : ℂ) * ((k : ℂ) + Complex.I * (B : ℂ)) ^ 2)) := by
    rw [← Complex.tsum_exp_neg_quadratic (by simpa using hA) (B : ℂ)]
    unfold discreteGaussianSum discreteGaussianWeight
    rw [Complex.ofReal_tsum, ← tsum_mul_left]
    congr 1; ext k
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    rw [hA_def, hB_def]
    push_cast
    field_simp
    ring
  have hcpow : (A : ℂ) ^ (1 / 2 : ℂ) = ((A ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hA.le]; push_cast; rfl
  have hApos : 0 < A ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hA _
  have hnsum : Summable fun k : ℤ =>
      ‖Complex.exp (-π / (A : ℂ) * ((k : ℂ) + Complex.I * (B : ℂ)) ^ 2)‖ := by
    simp_rw [norm_fourier_term]
    exact hsum.mul_left _
  have hone : Real.exp (-c ^ 2 / (2 * σ ^ 2)) * Real.exp (π / A * B ^ 2) = 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]
    congr 1
    rw [hA_def, hB_def]
    field_simp
    ring
  calc discreteGaussianSum σ c = ‖(discreteGaussianSum σ c : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (discreteGaussianSum_pos σ c hσ).le]
    _ = Real.exp (-c ^ 2 / (2 * σ ^ 2)) * (1 / A ^ (1 / 2 : ℝ)) *
          ‖∑' k : ℤ, Complex.exp (-π / (A : ℂ) * ((k : ℂ) + Complex.I * (B : ℂ)) ^ 2)‖ := by
        rw [hc, norm_mul, norm_mul, hcpow, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, norm_div, norm_one, Complex.norm_real,
          Real.norm_of_nonneg hApos.le, mul_assoc]
    _ ≤ Real.exp (-c ^ 2 / (2 * σ ^ 2)) * (1 / A ^ (1 / 2 : ℝ)) *
          ∑' k : ℤ, ‖Complex.exp (-π / (A : ℂ) * ((k : ℂ) + Complex.I * (B : ℂ)) ^ 2)‖ := by
        gcongr
        exact norm_tsum_le_tsum_norm hnsum
    _ = 1 / A ^ (1 / 2 : ℝ) * K := by
        simp_rw [norm_fourier_term]
        rw [tsum_mul_left, ← hK_def,
          show ∀ x y z : ℝ, x * z * (y * K) = (x * y) * z * K from fun x y z => by ring, hone,
          one_mul]
    _ = discreteGaussianSum σ 0 := h0.symm

end Poisson


/-! ### Moment and tail bounds -/

/-- The one-dimensional moment bound `E_{x←D_σ}[e^{tx}] ≤ e^{t²σ²/2}`. -/
theorem mgf1_le (t : ℝ) :
    ∑' x : ℤ, discreteGaussianDist σ 0 hσ x * ENNReal.ofReal (Real.exp (t * x)) ≤
      ENNReal.ofReal (Real.exp (t ^ 2 * σ ^ 2 / 2)) := by
  have hS0 := discreteGaussianSum_pos σ 0 hσ
  have hterm : ∀ x : ℤ, discreteGaussianDist σ 0 hσ x * ENNReal.ofReal (Real.exp (t * x)) =
      ENNReal.ofReal (Real.exp (t ^ 2 * σ ^ 2 / 2) / discreteGaussianSum σ 0 *
        discreteGaussianWeight σ (t * σ ^ 2) x) := by
    intro x
    show ENNReal.ofReal (discreteGaussianPMF σ 0 x) * _ = _
    rw [← ENNReal.ofReal_mul (discreteGaussianPMF_nonneg σ 0 hσ x)]
    congr 1
    unfold discreteGaussianPMF discreteGaussianWeight
    rw [div_mul_eq_mul_div, ← Real.exp_add, div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    field_simp
    ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun x => mul_nonneg (div_nonneg (Real.exp_pos _).le hS0.le)
        (discreteGaussianWeight_nonneg _ _ _))
      ((discreteGaussianSum_summable σ (t * σ ^ 2) hσ).mul_left _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [tsum_mul_left, div_mul_eq_mul_div, div_le_iff₀ hS0]
  exact mul_le_mul_of_nonneg_left (discreteGaussianSum_le σ hσ _) (Real.exp_pos _).le

theorem dgauss_cons (n : ℕ) (v : Fin (n + 1) → ℤ) (a : ℤ) (w : Fin n → ℤ) :
    dgauss σ hσ (n + 1) v (Fin.cons a w) =
      discreteGaussianDist σ (v 0) hσ a * dgauss σ hσ n (Fin.tail v) w := by
  rw [dgauss_apply, dgauss_apply, Fin.prod_univ_succ]
  simp [Fin.tail]

private theorem ipZ_cons {n : ℕ} (a : ℤ) (w : Fin n → ℤ) (v : Fin (n + 1) → ℤ) :
    ipZ (Fin.cons a w : Fin (n + 1) → ℤ) v = a * v 0 + ipZ w (Fin.tail v) := by
  simp [ipZ, Fin.sum_univ_succ, Fin.tail]

theorem sqZ_succ {n : ℕ} (v : Fin (n + 1) → ℤ) :
    sqZ v = (v 0 : ℝ) ^ 2 + sqZ (Fin.tail v) := by
  simp [sqZ, Fin.sum_univ_succ, Fin.tail]

/-- The moment bound `E_{z←D^n_σ}[e^{t⟨z,v⟩}] ≤ e^{t²σ²‖v‖²/2}`. -/
theorem mgf_le (n : ℕ) (v : Fin n → ℤ) (t : ℝ) :
    ∑' z, dgauss σ hσ n 0 z * ENNReal.ofReal (Real.exp (t * ipZ z v)) ≤
      ENNReal.ofReal (Real.exp (t ^ 2 * σ ^ 2 * sqZ v / 2)) := by
  induction n with
  | zero =>
    simp only [ipZ, sqZ, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, zero_div,
      Real.exp_zero, ENNReal.ofReal_one, mul_one, PMF.tsum_coe, le_refl]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ => ℤ)).tsum_eq]
    have hsplit : ∀ c : ℤ × (Fin n → ℤ),
        dgauss σ hσ (n + 1) 0 ((Fin.consEquiv fun _ => ℤ) c) *
            ENNReal.ofReal (Real.exp (t * ipZ ((Fin.consEquiv fun _ => ℤ) c) v)) =
          (discreteGaussianDist σ 0 hσ c.1 * ENNReal.ofReal (Real.exp ((t * v 0) * c.1))) *
            (dgauss σ hσ n 0 c.2 * ENNReal.ofReal (Real.exp (t * ipZ c.2 (Fin.tail v)))) := by
      rintro ⟨a, w⟩
      have hc : (Fin.consEquiv fun _ => ℤ) (a, w) = (Fin.cons a w : Fin (n + 1) → ℤ) := rfl
      rw [hc, dgauss_cons, ipZ_cons, mul_add, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
      simp only [Pi.zero_apply, Int.cast_zero]
      have : Fin.tail (0 : Fin (n + 1) → ℤ) = 0 := rfl
      rw [this]
      ring_nf
    simp_rw [hsplit]
    rw [ENNReal.tsum_prod (f := fun (a : ℤ) (w : Fin n → ℤ) =>
      (discreteGaussianDist σ 0 hσ a * ENNReal.ofReal (Real.exp ((t * v 0) * a))) *
        (dgauss σ hσ n 0 w * ENNReal.ofReal (Real.exp (t * ipZ w (Fin.tail v)))))]
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    calc _ ≤ ENNReal.ofReal (Real.exp ((t * v 0) ^ 2 * σ ^ 2 / 2)) *
          ENNReal.ofReal (Real.exp (t ^ 2 * σ ^ 2 * sqZ (Fin.tail v) / 2)) :=
          mul_le_mul' (mgf1_le σ hσ _) (ih _)
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sqZ_succ]
        congr 2
        ring

private theorem normZ_pos {n : ℕ} {v : Fin n → ℤ} (hv : v ≠ 0) : 0 < normZ v := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  refine Real.sqrt_pos.mpr (Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ _, ?_⟩)
  have : (v j : ℝ) ≠ 0 := by exact_mod_cast hj
  exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 this))

/-- The tail bound `Pr_{z←D^n_σ}[⟨z, v⟩ ≤ −rσ‖v‖] ≤ e^{−r²/2}` for `v ≠ 0`. -/
theorem tail_le (n : ℕ) (v : Fin n → ℤ) (hv : v ≠ 0) (r : ℝ) (hr : 0 ≤ r) :
    (dgauss σ hσ n 0).toOuterMeasure {z | ipZ z v ≤ -(r * σ * normZ v)} ≤
      ENNReal.ofReal (Real.exp (-(r ^ 2) / 2)) := by
  have hs := normZ_pos hv
  have hσ0 := hσ.ne'
  have hs0 := hs.ne'
  set t : ℝ := r / (σ * normZ v) with ht_def
  have ht : 0 ≤ t := div_nonneg hr (mul_pos hσ hs).le
  rw [PMF.toOuterMeasure_apply]
  calc ∑' z, Set.indicator {z | ipZ z v ≤ -(r * σ * normZ v)} (dgauss σ hσ n 0) z
      ≤ ∑' z, ENNReal.ofReal (Real.exp (-(r ^ 2))) *
          (dgauss σ hσ n 0 z * ENNReal.ofReal (Real.exp (-t * ipZ z v))) := by
        refine ENNReal.tsum_le_tsum fun z => ?_
        rw [Set.indicator_apply]
        split_ifs with hz
        · rw [← mul_assoc, mul_comm (ENNReal.ofReal _) (dgauss σ hσ n 0 z), mul_assoc,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          conv_lhs => rw [← mul_one (dgauss σ hσ n 0 z)]
          gcongr
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
          have hz' : ipZ z v ≤ -(r * σ * normZ v) := hz
          have h1 : t * ipZ z v ≤ t * (-(r * σ * normZ v)) := mul_le_mul_of_nonneg_left hz' ht
          have h2 : t * (-(r * σ * normZ v)) = -(r ^ 2) := by
            rw [ht_def]; field_simp
          linarith
        · exact zero_le
    _ = ENNReal.ofReal (Real.exp (-(r ^ 2))) *
          ∑' z, dgauss σ hσ n 0 z * ENNReal.ofReal (Real.exp (-t * ipZ z v)) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (Real.exp (-(r ^ 2))) *
          ENNReal.ofReal (Real.exp ((-t) ^ 2 * σ ^ 2 * sqZ v / 2)) := by
        gcongr
        exact mgf_le σ hσ n v (-t)
    _ = ENNReal.ofReal (Real.exp (-(r ^ 2) / 2)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        have hsq : sqZ v = normZ v ^ 2 := by
          have h0 : 0 ≤ sqZ v := Finset.sum_nonneg fun j _ => sq_nonneg _
          rw [normZ, Real.sq_sqrt h0]
        rw [hsq, ht_def]
        field_simp
        ring


end CALLA.LNP22
