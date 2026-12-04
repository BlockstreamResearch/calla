import CALLA.Hyper.SumCheckMasked

/-! # Zero-knowledge of the sum-check (`lemma:sumcheck`)

The masked sum-check of `fig:sumcheck` on a true claim `Σ_b g(b) = H` is simulated exactly from the
single value `g(ζ)`.
- **The transcript** (`scReal`): `σ_G = Σ_b G(b)`, then the coefficients of the honest round
  polynomials of `ĝ = g + εG` along `ζ`, then `G(ζ)`. The mask `G = libra g₀ gs` has uniform
  coefficients.
- **The simulator** (`scSim`): `σ` and the coefficients `1 … D` of every round are uniform; each
  round's constant term is set by `s_i(0) + s_i(1) = u_i`, and the last component by
  `u_μ = g(ζ) + εG(ζ)`.
- **The proof** (`sumcheck_zk`).
  - Round `i`'s coefficient `j + 1` is `g`'s, plus `ε · 2^{μ−1−i} · gs_{i,j}` (`coeff_rounds_libra`).
  - `σ_G = 2^μ g₀ + Σ_b (libra 0 gs)(b)`.
  - So `G ↦ (σ_G, coefficients ≥ 1)` is a bijection (`maskEquiv`, with `ε ≠ 0` and `2 ≠ 0`), and
    the rest is determined by completeness (`scRounds_honest`). -/

open MvPolynomial ENNReal Finset

namespace CALLA.Hyper

variable {𝔽 : Type} [Field 𝔽]

/-! ## The round polynomials along `ζ` -/

/-- A strategy's round polynomials along the challenges `ζ`. -/
noncomputable def roundsAlong : {μ : ℕ} → Strategy 𝔽 μ → (Fin μ → 𝔽) → Fin μ → Polynomial 𝔽
  | 0, _, _ => Fin.elim0
  | _ + 1, P, ζ => Fin.cons P.1 (roundsAlong (P.2 (ζ 0)) (Fin.tail ζ))

theorem roundPoly_add {n : ℕ} (P Q : MvPolynomial (Fin (n + 1)) 𝔽) :
    roundPoly (P + Q) = roundPoly P + roundPoly Q := by
  simp only [roundPoly, map_add, Polynomial.map_add, Finset.sum_add_distrib]

theorem roundPoly_C_mul {n : ℕ} (c : 𝔽) (P : MvPolynomial (Fin (n + 1)) 𝔽) :
    roundPoly (C c * P) = Polynomial.C c * roundPoly P := by
  have hC : finSuccEquiv 𝔽 n (C c) = Polynomial.C (C c) := by
    simpa using (finSuccEquiv 𝔽 n).commutes c
  simp only [roundPoly, map_mul, hC, Polynomial.map_mul, Polynomial.map_C, eval_C, Finset.mul_sum]

theorem peval_add {n : ℕ} (a : 𝔽) (P Q : MvPolynomial (Fin (n + 1)) 𝔽) :
    peval a (P + Q) = peval a P + peval a Q := by
  simp only [peval, map_add, Polynomial.eval_add]

theorem peval_C_mul {n : ℕ} (a c : 𝔽) (P : MvPolynomial (Fin (n + 1)) 𝔽) :
    peval a (C c * P) = C c * peval a P := by
  have hC : finSuccEquiv 𝔽 n (C c) = Polynomial.C (C c) := by
    simpa using (finSuccEquiv 𝔽 n).commutes c
  simp only [peval, map_mul, hC, Polynomial.eval_mul, Polynomial.eval_C]

theorem rounds_add : ∀ {μ : ℕ} (P Q : MvPolynomial (Fin μ) 𝔽) (ζ : Fin μ → 𝔽) (i : Fin μ),
    roundsAlong (honest (P + Q)) ζ i = roundsAlong (honest P) ζ i + roundsAlong (honest Q) ζ i
  | 0, _, _, _, i => i.elim0
  | _ + 1, P, Q, ζ, i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [roundsAlong, honest, Fin.cons_zero, roundPoly_add]
    · simp only [roundsAlong, honest, Fin.cons_succ, peval_add]
      exact rounds_add _ _ _ i

theorem rounds_C_mul : ∀ {μ : ℕ} (c : 𝔽) (P : MvPolynomial (Fin μ) 𝔽) (ζ : Fin μ → 𝔽) (i : Fin μ),
    roundsAlong (honest (C c * P)) ζ i = Polynomial.C c * roundsAlong (honest P) ζ i
  | 0, _, _, _, i => i.elim0
  | _ + 1, c, P, ζ, i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [roundsAlong, honest, Fin.cons_zero, roundPoly_C_mul]
    · simp only [roundsAlong, honest, Fin.cons_succ, peval_C_mul]
      exact rounds_C_mul _ _ _ i

/-! ## The Libra mask's rounds -/

section Libra

variable {D : ℕ}

theorem libra_eq_C_add (g₀ : 𝔽) {μ : ℕ} (gs : Fin μ → Fin D → 𝔽) :
    libra g₀ gs = C g₀ + libra 0 gs := by
  simp [libra]

/-- `finSuccEquiv` sends the mask to `libra g₀ (tail gs)` plus `Σ_j gs_{0,j} X^{j+1}`. -/
theorem finSuccEquiv_libra {n : ℕ} (g₀ : 𝔽) (gs : Fin (n + 1) → Fin D → 𝔽) :
    finSuccEquiv 𝔽 n (libra g₀ gs) = Polynomial.C (libra g₀ (Fin.tail gs)) +
      ∑ j : Fin D, Polynomial.C (C (gs 0 j)) * Polynomial.X ^ (j.val + 1) := by
  have hC : ∀ c : 𝔽, finSuccEquiv 𝔽 n (C c) = Polynomial.C (C c) := fun c => by
    simpa using (finSuccEquiv 𝔽 n).commutes c
  simp only [libra, map_add, map_sum, map_mul, map_pow, hC, Fin.sum_univ_succ, finSuccEquiv_X_zero,
    finSuccEquiv_X_succ, Fin.tail]
  ring

theorem peval_libra {n : ℕ} (a g₀ : 𝔽) (gs : Fin (n + 1) → Fin D → 𝔽) :
    peval a (libra g₀ gs) = libra (g₀ + ∑ j : Fin D, gs 0 j * a ^ (j.val + 1)) (Fin.tail gs) := by
  rw [peval, finSuccEquiv_libra]
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, libra, C_add, map_sum, C_mul,
    C_pow]
  ring

theorem coeff_roundPoly_libra {n : ℕ} (g₀ : 𝔽) (gs : Fin (n + 1) → Fin D → 𝔽) (j : Fin D) :
    (roundPoly (libra g₀ gs)).coeff (j.val + 1) = 2 ^ n * gs 0 j := by
  simp only [roundPoly, finSuccEquiv_libra, Polynomial.map_add, Polynomial.map_C,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.finsetSum_coeff, Polynomial.coeff_add, Polynomial.coeff_C, eval_C,
    Polynomial.coeff_C_mul_X_pow]
  simp [Fin.val_inj, Fintype.card_bool, Nat.cast_pow]

/-- **The mask's rounds**: coefficient `j + 1` of round `i` is `2^{μ−1−i} · gs_{i,j}`. -/
theorem coeff_rounds_libra : ∀ {μ : ℕ} (g₀ : 𝔽) (gs : Fin μ → Fin D → 𝔽) (ζ : Fin μ → 𝔽)
    (i : Fin μ) (j : Fin D),
    (roundsAlong (honest (libra g₀ gs)) ζ i).coeff (j.val + 1) = 2 ^ (μ - 1 - i) * gs i j
  | 0, _, _, _, i, _ => i.elim0
  | n + 1, g₀, gs, ζ, i, j => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [roundsAlong, honest, Fin.cons_zero, coeff_roundPoly_libra]
      simp
    · simp only [roundsAlong, honest, Fin.cons_succ, peval_libra]
      rw [coeff_rounds_libra]
      simp only [Fin.tail, Fin.val_succ]
      congr 2
      omega

theorem hsum_C (μ : ℕ) (c : 𝔽) : hsum (C c : MvPolynomial (Fin μ) 𝔽) = 2 ^ μ * c := by
  simp [hsum, Fintype.card_bool]

end Libra

/-! ## The determined parts: completeness fixes the constant terms and the last claim -/

section Post

variable {D : ℕ}

/-- From a claim `u` and the coefficients `1 … D` of every round: each round's constant term from
`s(0) + s(1) = u`, the next claim `s(ζ_i)`, and the last claim. -/
noncomputable def scRounds : {μ : ℕ} → 𝔽 → (Fin μ → Fin D → 𝔽) → (Fin μ → 𝔽) →
    (Fin μ → Fin (D + 1) → 𝔽) × 𝔽
  | 0, u, _, _ => (Fin.elim0, u)
  | _ + 1, u, a, ζ =>
    let c : Fin (D + 1) → 𝔽 := Fin.cons ((u - ∑ j, a 0 j) / 2) (a 0)
    let r := scRounds (∑ k, c k * ζ 0 ^ (k : ℕ)) (Fin.tail a) (Fin.tail ζ)
    (Fin.cons c r.1, r.2)

/-- **The honest rounds are determined by their higher coefficients**: for `P` of degree at most
`D` in each variable, `scRounds` recovers every coefficient and the last claim `P(ζ)`. -/
theorem scRounds_honest (h2 : (2 : 𝔽) ≠ 0) : ∀ {μ : ℕ} (P : MvPolynomial (Fin μ) 𝔽),
    (∀ i, degreeOf i P ≤ D) → ∀ ζ : Fin μ → 𝔽,
      scRounds (hsum P) (fun i (j : Fin D) => (roundsAlong (honest P) ζ i).coeff (j.val + 1)) ζ =
        (fun i (k : Fin (D + 1)) => (roundsAlong (honest P) ζ i).coeff k, eval ζ P)
  | 0, P, _, ζ => by
    simp only [scRounds, Prod.mk.injEq]
    exact ⟨funext fun i => i.elim0, hsum_zero P ζ⟩
  | n + 1, P, hD, ζ => by
    have hdeg : (roundPoly P).natDegree < D + 1 :=
      Nat.lt_succ_of_le ((natDegree_roundPoly_le P).trans (hD 0))
    have hsum1 : (roundPoly P).eval 1 = ∑ k ∈ Finset.range (D + 1), (roundPoly P).coeff k := by
      rw [Polynomial.eval_eq_sum_range' hdeg]; simp
    have hc0 : (hsum P - ∑ j : Fin D, (roundPoly P).coeff (j.val + 1)) / 2 = (roundPoly P).coeff 0 := by
      rw [div_eq_iff h2, hsum_succ, hsum1, Finset.sum_range_succ',
        ← Polynomial.coeff_zero_eq_eval_zero,
        Fin.sum_univ_eq_sum_range (fun j => (roundPoly P).coeff (j + 1))]
      ring
    have hc : (Fin.cons ((hsum P - ∑ j : Fin D, (roundPoly P).coeff (j.val + 1)) / 2)
        (fun j : Fin D => (roundPoly P).coeff (j.val + 1)) : Fin (D + 1) → 𝔽) =
        fun k : Fin (D + 1) => (roundPoly P).coeff k := by
      funext k
      refine Fin.cases ?_ (fun j => ?_) k
      · simp [hc0]
      · simp
    have heval : ∑ k : Fin (D + 1), (roundPoly P).coeff k * ζ 0 ^ (k : ℕ) =
        hsum (peval (ζ 0) P) := by
      rw [← eval_roundPoly, Polynomial.eval_eq_sum_range' hdeg,
        ← Fin.sum_univ_eq_sum_range (fun k => (roundPoly P).coeff k * ζ 0 ^ k)]
    have htail : Fin.tail (fun i (j : Fin D) => ((Fin.cons (roundPoly P)
        (roundsAlong (honest (peval (ζ 0) P)) (Fin.tail ζ)) : Fin (n + 1) → Polynomial 𝔽) i).coeff
          (j.val + 1)) =
        fun i (j : Fin D) =>
          (roundsAlong (honest (peval (ζ 0) P)) (Fin.tail ζ) i).coeff (j.val + 1) := by
      funext i j
      simp [Fin.tail]
    have ih := scRounds_honest h2 (peval (ζ 0) P)
      (fun i => (degreeOf_peval_le _ _ i).trans (hD _)) (Fin.tail ζ)
    simp only [scRounds, roundsAlong, honest, Fin.cons_zero]
    rw [hc, heval, htail, ih, eval_peval, Fin.cons_self_tail]
    simp only [Prod.mk.injEq, and_true]
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp

end Post

/-! ## The simulator -/

section Sim

variable [Fintype 𝔽] [DecidableEq 𝔽] {D μ : ℕ}

/-- The verifier's view of the masked sum-check: `σ_G`, the rounds' coefficients, and `G(ζ)`. -/
abbrev SCView (𝔽 : Type) (μ D : ℕ) := 𝔽 × (Fin μ → Fin (D + 1) → 𝔽) × 𝔽

variable (D) in
/-- **The real view**: `σ_G`, the honest rounds of `g + εG` along `ζ`, and `G(ζ)`, for the mask
`G = libra g₀ gs`. -/
noncomputable def scReal (g : MvPolynomial (Fin μ) 𝔽) (ε : 𝔽) (ζ : Fin μ → 𝔽) (g₀ : 𝔽)
    (gs : Fin μ → Fin D → 𝔽) : SCView 𝔽 μ D :=
  (hsum (libra g₀ gs), fun i k => (roundsAlong (honest (g + C ε * libra g₀ gs)) ζ i).coeff k,
    eval ζ (libra g₀ gs))

variable (D) in
/-- The simulator's post-processing of `(σ, a)`, from the claim `H`, `ε`, `ζ` and `g(ζ)` only. -/
noncomputable def scPost (H ε : 𝔽) (ζ : Fin μ → 𝔽) (gζ : 𝔽) (x : 𝔽 × (Fin μ → Fin D → 𝔽)) :
    SCView 𝔽 μ D :=
  (x.1, (scRounds (H + ε * x.1) x.2 ζ).1, ((scRounds (H + ε * x.1) x.2 ζ).2 - gζ) / ε)

variable (D) in
/-- **The simulator**: `σ` and the higher coefficients uniform, the rest from `scPost`. It reads
only `H`, `ε`, `ζ` and `g(ζ)`. -/
noncomputable def scSim (H ε : 𝔽) (ζ : Fin μ → 𝔽) (gζ : 𝔽) : PMF (SCView 𝔽 μ D) :=
  (PMF.uniformOfFintype (𝔽 × (Fin μ → Fin D → 𝔽))).map (scPost D H ε ζ gζ)

/-- The higher coefficients of `g`'s rounds. -/
noncomputable def scGCoeff (g : MvPolynomial (Fin μ) 𝔽) (ζ : Fin μ → 𝔽) : Fin μ → Fin D → 𝔽 :=
  fun i j => (roundsAlong (honest g) ζ i).coeff (j.val + 1)

/-- **The mask's coordinates**: `(g₀, gs) ↦ (σ_G, coefficients ≥ 1 of every round)`, a bijection
when `ε ≠ 0` and `2 ≠ 0`. -/
noncomputable def maskEquiv (g : MvPolynomial (Fin μ) 𝔽) (ε : 𝔽) (ζ : Fin μ → 𝔽) (hε : ε ≠ 0)
    (h2 : (2 : 𝔽) ≠ 0) : 𝔽 × (Fin μ → Fin D → 𝔽) ≃ 𝔽 × (Fin μ → Fin D → 𝔽) where
  toFun x := (2 ^ μ * x.1 + hsum (libra 0 x.2),
    fun i j => scGCoeff g ζ i j + ε * 2 ^ (μ - 1 - (i : ℕ)) * x.2 i j)
  invFun y :=
    let gs : Fin μ → Fin D → 𝔽 := fun i j => (y.2 i j - scGCoeff g ζ i j) / (ε * 2 ^ (μ - 1 - (i : ℕ)))
    ((y.1 - hsum (libra 0 gs)) / 2 ^ μ, gs)
  left_inv x := by
    have hp : ∀ i : Fin μ, ε * (2 : 𝔽) ^ (μ - 1 - (i : ℕ)) ≠ 0 := fun i =>
      mul_ne_zero hε (pow_ne_zero _ h2)
    have hgs : (fun i j => (scGCoeff g ζ i j + ε * 2 ^ (μ - 1 - (i : ℕ)) * x.2 i j - scGCoeff g ζ i j) /
        (ε * 2 ^ (μ - 1 - (i : ℕ)))) = x.2 := by
      funext i j
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (hp i)]
    simp only [hgs, add_sub_cancel_right, mul_div_cancel_left₀ _ (pow_ne_zero μ h2)]
  right_inv y := by
    have hp : ∀ i : Fin μ, ε * (2 : 𝔽) ^ (μ - 1 - (i : ℕ)) ≠ 0 := fun i =>
      mul_ne_zero hε (pow_ne_zero _ h2)
    refine Prod.ext ?_ ?_
    · simp only
      rw [mul_div_cancel₀ _ (pow_ne_zero μ h2), sub_add_cancel]
    · funext i j
      simp only
      rw [mul_div_cancel₀ _ (hp i), add_sub_cancel]

omit [Fintype 𝔽] [DecidableEq 𝔽] in
/-- The real view is the post-processing of the mask's coordinates. -/
theorem scReal_eq (g : MvPolynomial (Fin μ) 𝔽) (hD : ∀ i, degreeOf i g ≤ D) {H ε : 𝔽}
    (hH : hsum g = H) (hε : ε ≠ 0) (h2 : (2 : 𝔽) ≠ 0) (ζ : Fin μ → 𝔽) (x : 𝔽 × (Fin μ → Fin D → 𝔽)) :
    scReal D g ε ζ x.1 x.2 = scPost D H ε ζ (eval ζ g) (maskEquiv g ε ζ hε h2 x) := by
  set G := libra x.1 x.2
  have hDG : ∀ i, degreeOf i (g + C ε * G) ≤ D := degreeOf_masked_le hD (degreeOf_libra_le _ _) ε
  have hpost := scRounds_honest h2 (g + C ε * G) hDG ζ
  have hsumG : hsum G = 2 ^ μ * x.1 + hsum (libra 0 x.2) := by
    rw [show G = C x.1 + libra 0 x.2 from libra_eq_C_add _ _, hsum_add, hsum_C]
  have hhs : hsum (g + C ε * G) = H + ε * (2 ^ μ * x.1 + hsum (libra 0 x.2)) := by
    rw [hsum_add, hsum_C_mul, hH, hsumG]
  have hco : (fun i (j : Fin D) => (roundsAlong (honest (g + C ε * G)) ζ i).coeff (j.val + 1)) =
      fun i j => scGCoeff g ζ i j + ε * 2 ^ (μ - 1 - (i : ℕ)) * x.2 i j := by
    funext i j
    rw [rounds_add, rounds_C_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, coeff_rounds_libra]
    simp only [scGCoeff]
    ring
  rw [hhs, hco] at hpost
  simp only [scReal, scPost, maskEquiv, Equiv.coe_fn_mk]
  rw [hpost, eval_add, eval_mul, eval_C, add_sub_cancel_left, mul_div_cancel_left₀ _ hε, hsumG]

omit [DecidableEq 𝔽] in
/-- **Zero-knowledge of the sum-check** (`lemma:sumcheck`): on a true claim `Σ_b g(b) = H`, with
`g` of degree at most `D` in each variable, a uniform mask `G = libra g₀ gs`, `ε ≠ 0` and `2 ≠ 0`,
the verifier's view `(σ_G, s_0, …, s_{μ−1}, G(ζ))` is exactly the simulator's, which reads only
`H`, `ε`, `ζ` and `g(ζ)`. -/
theorem sumcheck_zk (g : MvPolynomial (Fin μ) 𝔽) (hD : ∀ i, degreeOf i g ≤ D) {H ε : 𝔽}
    (hH : hsum g = H) (hε : ε ≠ 0) (h2 : (2 : 𝔽) ≠ 0) (ζ : Fin μ → 𝔽) :
    (PMF.uniformOfFintype (𝔽 × (Fin μ → Fin D → 𝔽))).map (fun p => scReal D g ε ζ p.1 p.2) =
      scSim D H ε ζ (eval ζ g) := by
  have hfun : (fun p : 𝔽 × (Fin μ → Fin D → 𝔽) => scReal D g ε ζ p.1 p.2) =
      scPost D H ε ζ (eval ζ g) ∘ maskEquiv g ε ζ hε h2 :=
    funext fun p => scReal_eq g hD hH hε h2 ζ p
  rw [hfun, ← PMF.map_comp, LNP22.uniform_map_equiv]
  rfl

end Sim

end CALLA.Hyper
