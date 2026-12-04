import CALLA.LNP22.Gaussian
import ToMathlib.Probability.ProbabilityMassFunction.TotalVariation
import ToMathlib.General

/-! # Rejection sampling (`fig:rej`, `lemma:rejection-sampling`)

Lyubashevsky's general lemma (Lyubashevsky 2012, Lemma 4.7) on `PMF`s: Real samples `v ← h`,
`z ← g_v` and accepts with probability `min(1, f(z)/(M·g_v(z)))`; Ideal samples `v ← h`, `z ← f`
and accepts with probability `1/M`. The paper's coin `u ← (0, 1)`, `u ≤ …` is a Bernoulli coin with
the acceptance probability (`coin`). -/

namespace CALLA.LNP22

open ENNReal

/-- A coin that comes up `true` with probability `min p 1`. -/
noncomputable def coin (p : ℝ≥0∞) : PMF Bool :=
  PMF.ofFintype (fun b => if b then min p 1 else 1 - min p 1) (by
    simp [add_tsub_cancel_of_le (min_le_right p 1)])

theorem coin_true (p : ℝ≥0∞) : coin p true = min p 1 := by simp [coin]

theorem coin_false (p : ℝ≥0∞) : coin p false = 1 - min p 1 := by simp [coin]

variable {V Z : Type}

/-- `some (v, z)` if the coin accepts, `none` otherwise. -/
def rsOut (v : V) (z : Z) (b : Bool) : Option (V × Z) := if b then some (v, z) else none

/-- Lyubashevsky's Real: `v ← h`, `z ← g_v`, accept with probability `min(1, f(z)/(M·g_v(z)))`. -/
noncomputable def rejReal (h : PMF V) (f : PMF Z) (g : V → PMF Z) (M : ℝ≥0∞) :
    PMF (Option (V × Z)) :=
  h.bind fun v => (g v).bind fun z => (coin (f z / (M * g v z))).map (rsOut v z)

/-- Lyubashevsky's Ideal: `v ← h`, `z ← f`, accept with probability `1/M`. -/
noncomputable def rejIdeal (h : PMF V) (f : PMF Z) (M : ℝ≥0∞) : PMF (Option (V × Z)) :=
  h.bind fun v => f.bind fun z => (coin M⁻¹).map (rsOut v z)

open Classical in
private theorem map_rsOut_some (c : PMF Bool) (v v' : V) (z z' : Z) :
    c.map (rsOut v z) (some (v', z')) = if v' = v ∧ z' = z then c true else 0 := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [rsOut, eq_comm]

private theorem map_rsOut_none (c : PMF Bool) (v : V) (z : Z) :
    c.map (rsOut v z) none = c false := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [rsOut]

/-- The mass of `p`'s `some`-part: `p none = 1 − Σ p(some x)`. -/
private theorem none_eq {α : Type} (p : PMF (Option α)) :
    p none = 1 - ∑' x, p (some x) := by
  have h1 : p none + ∑' x, p (some x) = 1 := by
    rw [← tsum_option _ ENNReal.summable, PMF.tsum_coe]
  exact ENNReal.eq_sub_of_add_eq
    (ne_top_of_le_ne_top one_ne_top (h1 ▸ le_add_self)) h1

private theorem mul_min_div (M a b : ℝ≥0∞) (hM0 : M ≠ 0) (hMt : M ≠ ⊤) (hb : b ≠ ⊤) :
    b * min (a / (M * b)) 1 = min b (a / M) := by
  by_cases hb0 : b = 0
  · simp [hb0]
  rw [(show Monotone (b * ·) from fun x y hxy => by dsimp only; gcongr).map_min, mul_one,
    min_comm]
  congr 1
  rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hM0) (Or.inl hMt),
    show b * (a * (M⁻¹ * b⁻¹)) = a * M⁻¹ * (b * b⁻¹) by ring, ENNReal.mul_inv_cancel hb0 hb,
    mul_one]

theorem rejReal_some (h : PMF V) (f : PMF Z) (g : V → PMF Z) (M : ℝ≥0∞) (hM0 : M ≠ 0)
    (hMt : M ≠ ⊤) (v : V) (z : Z) :
    rejReal h f g M (some (v, z)) = h v * min (g v z) (f z / M) := by
  rw [rejReal, PMF.bind_apply, tsum_eq_single v]
  · rw [PMF.bind_apply, tsum_eq_single z]
    · rw [map_rsOut_some, if_pos ⟨rfl, rfl⟩, coin_true, mul_min_div M _ _ hM0 hMt (PMF.apply_ne_top _ _)]
    · intro z' hz'
      rw [map_rsOut_some, if_neg (fun h => hz' h.2.symm), mul_zero]
  · intro v' hv'
    rw [PMF.bind_apply]
    refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.mpr fun z' => ?_)
    rw [map_rsOut_some, if_neg (fun h => hv' h.1.symm), mul_zero]

theorem rejIdeal_some (h : PMF V) (f : PMF Z) (M : ℝ≥0∞) (hM : 1 ≤ M) (v : V) (z : Z) :
    rejIdeal h f M (some (v, z)) = h v * (f z / M) := by
  rw [rejIdeal, PMF.bind_apply, tsum_eq_single v]
  · rw [PMF.bind_apply, tsum_eq_single z]
    · rw [map_rsOut_some, if_pos ⟨rfl, rfl⟩, coin_true,
        min_eq_left (ENNReal.inv_le_one.mpr hM), div_eq_mul_inv]
    · intro z' hz'
      rw [map_rsOut_some, if_neg (fun h => hz' h.2.symm), mul_zero]
  · intro v' hv'
    rw [PMF.bind_apply]
    refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.mpr fun z' => ?_)
    rw [map_rsOut_some, if_neg (fun h => hv' h.1.symm), mul_zero]

private theorem some_sum_le_one {α : Type} (p : PMF (Option α)) : ∑' x, p (some x) ≤ 1 := by
  calc ∑' x, p (some x) ≤ p none + ∑' x, p (some x) := le_add_self
    _ = 1 := by rw [← tsum_option _ ENNReal.summable, PMF.tsum_coe]

/-- **Rejection sampling** (Lyubashevsky 2012, Lemma 4.7): if `f(z) > M·g_v(z)` has probability at
most `ε` under `f` for every `v` in the support of `h`, then Real and Ideal are within `ε/M`. -/
theorem rejection_tv (h : PMF V) (f : PMF Z) (g : V → PMF Z) (M ε : ℝ≥0∞) (hM : 1 ≤ M)
    (hMt : M ≠ ⊤) (hbad : ∀ v ∈ h.support, f.toOuterMeasure {z | M * g v z < f z} ≤ ε) :
    (rejReal h f g M).etvDist (rejIdeal h f M) ≤ ε / M := by
  have hM0 : M ≠ 0 := (zero_lt_one.trans_le hM).ne'
  set p := rejReal h f g M with hp
  set q := rejIdeal h f M with hq
  have hle : ∀ x : V × Z, p (some x) ≤ q (some x) := by
    rintro ⟨v, z⟩
    rw [hp, hq, rejReal_some h f g M hM0 hMt, rejIdeal_some h f M hM]
    gcongr
    exact min_le_right _ _
  have hP : ∑' x, p (some x) ≠ ⊤ := ne_top_of_le_ne_top one_ne_top (some_sum_le_one p)
  set D := ∑' x : V × Z, (q (some x) - p (some x)) with hD_def
  have habs_some : ∀ x, ENNReal.absDiff (p (some x)) (q (some x)) = q (some x) - p (some x) := by
    intro x
    simp [ENNReal.absDiff, tsub_eq_zero_of_le (hle x)]
  have habs_none : ENNReal.absDiff (p none) (q none) = D := by
    rw [none_eq p, none_eq q,
      ENNReal.absDiff_tsub_tsub (some_sum_le_one p) (some_sum_le_one q) one_ne_top]
    simp only [ENNReal.absDiff, tsub_eq_zero_of_le (ENNReal.tsum_le_tsum hle), zero_add]
    refine (ENNReal.eq_sub_of_add_eq hP ?_).symm
    rw [← ENNReal.tsum_add]
    exact tsum_congr fun x => tsub_add_cancel_of_le (hle x)
  have hD : D ≤ ε / M := by
    have hterm : ∀ x : V × Z, q (some x) - p (some x) ≤
        h x.1 * ({z | M * g x.1 z < f z}.indicator f x.2 * M⁻¹) := by
      rintro ⟨v, z⟩
      rw [hp, hq, rejReal_some h f g M hM0 hMt, rejIdeal_some h f M hM,
        ← ENNReal.mul_sub (fun _ _ => PMF.apply_ne_top h v)]
      gcongr
      rw [Set.indicator_apply]
      split_ifs with hz
      · rw [← div_eq_mul_inv]; exact tsub_le_self
      · have hz' : f z ≤ M * g v z := not_lt.mp hz
        rw [zero_mul, min_eq_right (ENNReal.div_le_of_le_mul (by rwa [mul_comm])), tsub_self]
    calc D ≤ ∑' x : V × Z, h x.1 * ({z | M * g x.1 z < f z}.indicator f x.2 * M⁻¹) :=
          ENNReal.tsum_le_tsum hterm
      _ = ∑' v, h v * (f.toOuterMeasure {z | M * g v z < f z} * M⁻¹) := by
          rw [ENNReal.tsum_prod (f := fun v z => h v * ({z | M * g v z < f z}.indicator f z * M⁻¹))]
          congr 1; ext v
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, PMF.toOuterMeasure_apply]
      _ ≤ ∑' v, h v * (ε * M⁻¹) := by
          refine ENNReal.tsum_le_tsum fun v => ?_
          by_cases hv : h v = 0
          · simp [hv]
          · gcongr
            exact hbad v ((PMF.mem_support_iff _ _).mpr hv)
      _ = ε / M := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, div_eq_mul_inv]
  rw [PMF.etvDist, tsum_option _ ENNReal.summable, habs_none]
  simp_rw [habs_some]
  rw [← hD_def, ← two_mul, mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ofNat_ne_top]
  exact hD

/-- **Rejection sampling**, acceptance: Real outputs `some` with probability at least `(1 − ε)/M`. -/
theorem rejection_accept (h : PMF V) (f : PMF Z) (g : V → PMF Z) (M ε : ℝ≥0∞) (hM : 1 ≤ M)
    (hMt : M ≠ ⊤) (hbad : ∀ v ∈ h.support, f.toOuterMeasure {z | M * g v z < f z} ≤ ε) :
    (1 - ε) / M ≤ (rejReal h f g M).toOuterMeasure {o | o.isSome} := by
  have hM0 : M ≠ 0 := (zero_lt_one.trans_le hM).ne'
  rw [PMF.toOuterMeasure_apply, tsum_option _ ENNReal.summable]
  simp only [Set.indicator_apply, Set.mem_setOf_eq, Option.isSome_none, Bool.false_eq_true,
    if_false, Option.isSome_some, if_true, zero_add]
  calc (1 - ε) / M = ∑' v, h v * ((1 - ε) * M⁻¹) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, div_eq_mul_inv]
    _ ≤ ∑' v, h v * ∑' z, min (g v z) (f z / M) := by
        refine ENNReal.tsum_le_tsum fun v => ?_
        by_cases hv : h v = 0
        · simp [hv]
        gcongr
        set B := {z | M * g v z < f z}
        have hb := hbad v ((PMF.mem_support_iff _ _).mpr hv)
        rw [PMF.toOuterMeasure_apply] at hb
        have hsplit : ∑' z, Bᶜ.indicator f z + ∑' z, B.indicator f z = 1 := by
          rw [← ENNReal.tsum_add]
          simp_rw [Set.indicator_compl_add_self_apply]
          exact PMF.tsum_coe f
        have hBt : ∑' z, B.indicator f z ≠ ⊤ :=
          ne_top_of_le_ne_top one_ne_top (hsplit ▸ le_add_self)
        calc (1 - ε) * M⁻¹ ≤ (∑' z, Bᶜ.indicator f z) * M⁻¹ := by
              gcongr
              rw [ENNReal.eq_sub_of_add_eq hBt hsplit]
              exact tsub_le_tsub_left hb 1
          _ = ∑' z, Bᶜ.indicator f z * M⁻¹ := ENNReal.tsum_mul_right.symm
          _ ≤ ∑' z, min (g v z) (f z / M) := ENNReal.tsum_le_tsum fun z => by
              rw [Set.indicator_apply]
              split_ifs with hz
              · have hz' : f z ≤ M * g v z := not_lt.mp hz
                rw [min_eq_right (ENNReal.div_le_of_le_mul (by rwa [mul_comm])), div_eq_mul_inv]
              · rw [zero_mul]; exact zero_le
    _ = ∑' x : V × Z, rejReal h f g M (some x) := by
        rw [ENNReal.tsum_prod (f := fun v z => rejReal h f g M (some (v, z)))]
        congr 1; ext v
        rw [← ENNReal.tsum_mul_left]
        congr 1; ext z
        rw [rejReal_some h f g M hM0 hMt]

open Classical in
/-- **Accepted responses are short**: Real outputs some `(v, z)` with `z ∈ E` with probability
at most `f(E)/M`, since its mass at `some (v, z)` is `h(v)·min(g_v(z), f(z)/M) ≤ h(v)·f(z)/M`.
No bound on `v` is needed. -/
theorem rejReal_some_le (h : PMF V) (f : PMF Z) (g : V → PMF Z) (M : ℝ≥0∞) (hM : 1 ≤ M)
    (hMt : M ≠ ⊤) (E : Set Z) :
    (rejReal h f g M).toOuterMeasure {o | ∃ v z, o = some (v, z) ∧ z ∈ E} ≤
      f.toOuterMeasure E / M := by
  have hM0 : M ≠ 0 := (zero_lt_one.trans_le hM).ne'
  rw [PMF.toOuterMeasure_apply, tsum_option _ ENNReal.summable]
  have hnone : Set.indicator {o : Option (V × Z) | ∃ v z, o = some (v, z) ∧ z ∈ E}
      (rejReal h f g M) none = 0 := by
    rw [Set.indicator_apply, if_neg]
    rintro ⟨v, z, h1, -⟩
    simp at h1
  rw [hnone, zero_add]
  calc ∑' x : V × Z, Set.indicator {o | ∃ v z, o = some (v, z) ∧ z ∈ E} (rejReal h f g M) (some x)
      ≤ ∑' x : V × Z, h x.1 * (E.indicator f x.2 * M⁻¹) := by
        refine ENNReal.tsum_le_tsum fun ⟨v, z⟩ => ?_
        rw [Set.indicator_apply, Set.indicator_apply]
        by_cases hz : z ∈ E
        · rw [if_pos ⟨v, z, rfl, hz⟩, if_pos hz, rejReal_some h f g M hM0 hMt, ← div_eq_mul_inv]
          gcongr
          exact min_le_right _ _
        · rw [if_neg (by rintro ⟨v', z', h1, h2⟩; cases h1; exact hz h2)]
          exact zero_le
    _ = ∑' v, h v * (f.toOuterMeasure E * M⁻¹) := by
        rw [ENNReal.tsum_prod (f := fun v z => h v * (E.indicator f z * M⁻¹))]
        congr 1; ext v
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, PMF.toOuterMeasure_apply]
    _ = f.toOuterMeasure E / M := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, div_eq_mul_inv]

/-! ## `lemma:rejection-sampling` -/

section Instance

variable (σ : ℝ) (hσ : 0 < σ)

/-- `r_λ := √(2 ln 2 (λ + 1))`. -/
noncomputable def rLam (lam : ℕ) : ℝ := √(2 * Real.log 2 * (lam + 1))

/-- `M := exp(r_λ T/σ + T²/(2σ²))`. -/
noncomputable def rejM (σ T : ℝ) (lam : ℕ) : ℝ := Real.exp (rLam lam * T / σ + T ^ 2 / (2 * σ ^ 2))

/-- `Rej(z, v, σ)` (`fig:rej`) accepts with probability `min(1, rejAcc)`. -/
noncomputable def rejAcc {n : ℕ} (M : ℝ≥0∞) (z v : Fin n → ℤ) : ℝ≥0∞ :=
  dgauss σ hσ n 0 z / (M * dgauss σ hσ n v z)

/-- The paper's Real: `v ← p`, `y ← D^n_σ`, `z := y + v`, output `(v, z)` if `Rej` accepts. -/
noncomputable def rsReal (n : ℕ) (T : ℝ) (lam : ℕ) (p : PMF (Fin n → ℤ)) :
    PMF (Option ((Fin n → ℤ) × (Fin n → ℤ))) :=
  p.bind fun v => (dgauss σ hσ n 0).bind fun y =>
    (coin (rejAcc σ hσ (ENNReal.ofReal (rejM σ T lam)) (y + v) v)).map (rsOut v (y + v))

/-- The paper's Ideal: `v ← p`, `z ← D^n_σ`, output `(v, z)` with probability `1/M`. -/
noncomputable def rsIdeal (n : ℕ) (T : ℝ) (lam : ℕ) (p : PMF (Fin n → ℤ)) :
    PMF (Option ((Fin n → ℤ) × (Fin n → ℤ))) :=
  p.bind fun v => (dgauss σ hσ n 0).bind fun z =>
    (coin (ENNReal.ofReal (rejM σ T lam))⁻¹).map (rsOut v z)

theorem rLam_nonneg (lam : ℕ) : 0 ≤ rLam lam := Real.sqrt_nonneg _

private theorem rsReal_eq (n : ℕ) (T : ℝ) (lam : ℕ) (p : PMF (Fin n → ℤ)) :
    rsReal σ hσ n T lam p = rejReal p (dgauss σ hσ n 0) (dgauss σ hσ n)
      (ENNReal.ofReal (rejM σ T lam)) := by
  have hK : ∀ (v : Fin n → ℤ) (K : (Fin n → ℤ) → PMF (Option ((Fin n → ℤ) × (Fin n → ℤ)))),
      (dgauss σ hσ n v).bind K = (dgauss σ hσ n 0).bind (K ∘ (· + v)) := fun v K => by
    rw [← PMF.bind_map, dgauss_map_add]
  unfold rsReal rejReal
  congr 1; ext1 v
  conv_rhs => rw [hK v]
  rfl

include hσ in
theorem one_le_rejM {T : ℝ} (hT : 0 ≤ T) (lam : ℕ) : 1 ≤ rejM σ T lam :=
  Real.one_le_exp (by have := rLam_nonneg lam; positivity)

/-- The bad set of `lemma:rejection-sampling` has probability at most `2^{−λ}`. -/
theorem rsBad_le (n : ℕ) {T : ℝ} (lam : ℕ) (v : Fin n → ℤ) (hv : normZ v ≤ T) :
    (dgauss σ hσ n 0).toOuterMeasure
        {z | ENNReal.ofReal (rejM σ T lam) * dgauss σ hσ n v z < dgauss σ hσ n 0 z} ≤
      ENNReal.ofReal ((2⁻¹ : ℝ) ^ lam) := by
  have hT : 0 ≤ T := (Real.sqrt_nonneg _).trans hv
  by_cases hv0 : v = 0
  · subst hv0
    have hempty : {z | ENNReal.ofReal (rejM σ T lam) * dgauss σ hσ n 0 z < dgauss σ hσ n 0 z} = ∅ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      calc dgauss σ hσ n 0 z = 1 * dgauss σ hσ n 0 z := (one_mul _).symm
        _ ≤ _ := by
          gcongr
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (one_le_rejM σ hσ hT lam)
    rw [hempty, MeasureTheory.measure_empty]
    exact zero_le
  have hr := rLam_nonneg lam
  have hsub : {z | ENNReal.ofReal (rejM σ T lam) * dgauss σ hσ n v z < dgauss σ hσ n 0 z} ⊆
      {z | ipZ z v ≤ -(rLam lam * σ * normZ v)} := by
    intro z hz
    simp only [Set.mem_setOf_eq] at hz ⊢
    rw [dgauss_zero_eq σ hσ n v z] at hz
    set c := rLam lam * T / σ + T ^ 2 / (2 * σ ^ 2)
    set d := (sqZ v - 2 * ipZ z v) / (2 * σ ^ 2)
    have hcd : c < d := by
      by_contra hcon
      have hcon : d ≤ c := not_lt.mp hcon
      refine (not_lt.mpr ?_) hz
      gcongr
      exact Real.exp_le_exp.mpr hcon
    have h2σ : 0 < 2 * σ ^ 2 := by positivity
    have key : 2 * (rLam lam * σ * T) + T ^ 2 < sqZ v - 2 * ipZ z v := by
      have := (lt_div_iff₀ h2σ).mp hcd
      have e : c * (2 * σ ^ 2) = 2 * (rLam lam * σ * T) + T ^ 2 := by
        simp only [c]; field_simp
      linarith
    have hsq : sqZ v ≤ T ^ 2 := by
      have h0 : 0 ≤ sqZ v := Finset.sum_nonneg fun j _ => sq_nonneg _
      rw [← Real.sq_sqrt h0]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hv 2
    have h3 : rLam lam * σ * normZ v ≤ rLam lam * σ * T :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    linarith
  calc _ ≤ (dgauss σ hσ n 0).toOuterMeasure {z | ipZ z v ≤ -(rLam lam * σ * normZ v)} :=
        MeasureTheory.measure_mono hsub
    _ ≤ ENNReal.ofReal (Real.exp (-(rLam lam ^ 2) / 2)) := tail_le σ hσ n v hv0 _ hr
    _ ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ lam) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : rLam lam ^ 2 = 2 * Real.log 2 * (lam + 1) :=
          Real.sq_sqrt (by positivity)
        have hpow : Real.exp (-(rLam lam ^ 2) / 2) = (2⁻¹ : ℝ) ^ (lam + 1) := by
          rw [hsq, ← Real.exp_log (by positivity : (0 : ℝ) < (2⁻¹ : ℝ) ^ (lam + 1)),
            Real.log_pow, Real.log_inv]
          congr 1; push_cast; ring
        rw [hpow]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ lam)

/-- **`lemma:rejection-sampling`**: Real and Ideal are within statistical distance `2^{−λ}/M`. -/
theorem rejection_sampling (n : ℕ) (T : ℝ) (lam : ℕ) (p : PMF (Fin n → ℤ))
    (hp : ∀ v ∈ p.support, normZ v ≤ T) :
    (rsReal σ hσ n T lam p).etvDist (rsIdeal σ hσ n T lam p) ≤
      ENNReal.ofReal ((2⁻¹ : ℝ) ^ lam / rejM σ T lam) := by
  obtain ⟨v₀, hv₀⟩ := p.support_nonempty
  have hT : 0 ≤ T := (Real.sqrt_nonneg _).trans (hp v₀ hv₀)
  have hM := one_le_rejM σ hσ hT lam
  rw [rsReal_eq, ENNReal.ofReal_div_of_pos (zero_lt_one.trans_le hM)]
  refine rejection_tv _ _ _ _ _ ?_ ENNReal.ofReal_ne_top fun v hv => rsBad_le σ hσ n lam v (hp v hv)
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hM

/-- **`lemma:rejection-sampling`**, acceptance: Real outputs something other than `⊥` with
probability at least `(1 − 2^{−λ})/M`. -/
theorem rejection_accept_rs (n : ℕ) (T : ℝ) (lam : ℕ) (p : PMF (Fin n → ℤ))
    (hp : ∀ v ∈ p.support, normZ v ≤ T) :
    ENNReal.ofReal ((1 - (2⁻¹ : ℝ) ^ lam) / rejM σ T lam) ≤
      (rsReal σ hσ n T lam p).toOuterMeasure {o | o.isSome} := by
  obtain ⟨v₀, hv₀⟩ := p.support_nonempty
  have hT : 0 ≤ T := (Real.sqrt_nonneg _).trans (hp v₀ hv₀)
  have hM := one_le_rejM σ hσ hT lam
  rw [rsReal_eq, ENNReal.ofReal_div_of_pos (zero_lt_one.trans_le hM),
    ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
  refine rejection_accept _ _ _ _ _ ?_ ENNReal.ofReal_ne_top
    fun v hv => rsBad_le σ hσ n lam v (hp v hv)
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hM

end Instance

end CALLA.LNP22
