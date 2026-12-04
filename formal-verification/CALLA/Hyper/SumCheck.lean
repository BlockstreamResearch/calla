import CALLA.Hyper.MLE

/-! # The sum-check protocol (`fig:sumcheck`)

Round `i` fixes variable `i` (variable `0` is the paper's `T_1`). The verifier is split so that it
never reads `g`: `RoundsOK` runs the rounds from the claim `u`, and `finalClaim` is the last claim
`u_μ`, which the caller compares with `g(ζ)` (in HyperLNP22, through LNP22).

* `hsum_succ`: the hypercube sum splits as `r(0) + r(1)` for the round polynomial `r`;
* `sumcheck_complete`: the honest prover passes every round and ends at `g(ζ)`. -/

namespace CALLA.Hyper

open MvPolynomial

variable {𝔽 : Type} [Field 𝔽] {n : ℕ}

/-- The hypercube sum `Σ_{b ∈ {0,1}^μ} g(b)`. -/
noncomputable def hsum {μ : ℕ} (g : MvPolynomial (Fin μ) 𝔽) : 𝔽 :=
  ∑ b : Fin μ → Bool, eval (pt b) g

/-- `g(a, ·)`: the first variable fixed to `a`. -/
noncomputable def peval (a : 𝔽) (g : MvPolynomial (Fin (n + 1)) 𝔽) : MvPolynomial (Fin n) 𝔽 :=
  Polynomial.eval (C a) (finSuccEquiv 𝔽 n g)

theorem eval_peval (a : 𝔽) (g : MvPolynomial (Fin (n + 1)) 𝔽) (s : Fin n → 𝔽) :
    eval s (peval a g) = eval (Fin.cons a s : Fin (n + 1) → 𝔽) g := by
  rw [eval_eq_eval_mv_eval', Polynomial.eval_map, peval, ← Polynomial.eval₂_hom, eval_C]

theorem degreeOf_peval_le (a : 𝔽) (g : MvPolynomial (Fin (n + 1)) 𝔽) (i : Fin n) :
    degreeOf i (peval a g) ≤ degreeOf i.succ g := by
  rw [peval, Polynomial.eval_eq_sum_range]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k _ => ?_)
  rw [← map_pow, mul_comm]
  exact (degreeOf_C_mul_le _ _ _).trans (degreeOf_coeff_finSuccEquiv g i k)

/-- The honest round polynomial: the sum over the other variables, the first one free. -/
noncomputable def roundPoly (g : MvPolynomial (Fin (n + 1)) 𝔽) : Polynomial 𝔽 :=
  ∑ b : Fin n → Bool, Polynomial.map (eval (pt b)) (finSuccEquiv 𝔽 n g)

theorem eval_roundPoly (g : MvPolynomial (Fin (n + 1)) 𝔽) (a : 𝔽) :
    (roundPoly g).eval a = hsum (peval a g) := by
  simp only [roundPoly, hsum, Polynomial.eval_finsetSum, eval_peval, eval_eq_eval_mv_eval']

theorem pt_cons (x : Bool) (b : Fin n → Bool) :
    (pt (Fin.cons x b : Fin (n + 1) → Bool) : Fin (n + 1) → 𝔽) = Fin.cons (bitF x) (pt b) := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [pt]

theorem hsum_succ (g : MvPolynomial (Fin (n + 1)) 𝔽) :
    hsum g = (roundPoly g).eval 0 + (roundPoly g).eval 1 := by
  rw [eval_roundPoly, eval_roundPoly, hsum,
    ← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    add_comm]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, pt_cons, hsum, eval_peval]
  simp [bitF]

theorem natDegree_roundPoly_le (g : MvPolynomial (Fin (n + 1)) 𝔽) :
    (roundPoly g).natDegree ≤ degreeOf 0 g :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    Polynomial.natDegree_map_le.trans (natDegree_finSuccEquiv g).le

/-- A prover strategy: a round polynomial, then a strategy for each challenge (adaptive). -/
def Strategy (𝔽 : Type) [Semiring 𝔽] : ℕ → Type
  | 0 => Unit
  | n + 1 => Polynomial 𝔽 × (𝔽 → Strategy 𝔽 n)

/-- The verifier's rounds from the claim `u`: each round polynomial has degree `≤ D`, `s(0) + s(1)`
is the running claim, and the next claim is `s(ζ_i)`. -/
def RoundsOK (D : ℕ) : {μ : ℕ} → 𝔽 → Strategy 𝔽 μ → (Fin μ → 𝔽) → Prop
  | 0, _, _, _ => True
  | _ + 1, u, P, ζ => P.1.natDegree ≤ D ∧ P.1.eval 0 + P.1.eval 1 = u ∧
      RoundsOK D (P.1.eval (ζ 0)) (P.2 (ζ 0)) (Fin.tail ζ)

/-- The last claim `u_μ`, which the verifier compares with `g(ζ)`. -/
def finalClaim : {μ : ℕ} → 𝔽 → Strategy 𝔽 μ → (Fin μ → 𝔽) → 𝔽
  | 0, u, _, _ => u
  | _ + 1, _, P, ζ => finalClaim (P.1.eval (ζ 0)) (P.2 (ζ 0)) (Fin.tail ζ)

/-- The honest prover. -/
noncomputable def honest : {μ : ℕ} → MvPolynomial (Fin μ) 𝔽 → Strategy 𝔽 μ
  | 0, _ => ()
  | _ + 1, g => (roundPoly g, fun a => honest (peval a g))

/-- **Completeness** of the sum-check: from the true claim `hsum g`, the honest prover passes every
round and the final claim is `g(ζ)`. -/
theorem sumcheck_complete {D : ℕ} : ∀ {μ : ℕ} (g : MvPolynomial (Fin μ) 𝔽),
    (∀ i, degreeOf i g ≤ D) → ∀ ζ : Fin μ → 𝔽,
      RoundsOK D (hsum g) (honest g) ζ ∧ finalClaim (hsum g) (honest g) ζ = eval ζ g
  | 0, g, _, ζ => ⟨trivial, by
      simp only [finalClaim, hsum, Fintype.sum_unique]
      exact congrArg (fun x : Fin 0 → 𝔽 => eval x g) (Subsingleton.elim _ _)⟩
  | _ + 1, g, hD, ζ => by
      obtain ⟨h1, h2⟩ := sumcheck_complete (peval (ζ 0) g)
        (fun i => (degreeOf_peval_le _ _ i).trans (hD _)) (Fin.tail ζ)
      refine ⟨⟨(natDegree_roundPoly_le g).trans (hD 0), (hsum_succ g).symm, ?_⟩, ?_⟩
      · show RoundsOK D ((roundPoly g).eval (ζ 0)) (honest (peval (ζ 0) g)) (Fin.tail ζ)
        rw [eval_roundPoly]; exact h1
      · show finalClaim ((roundPoly g).eval (ζ 0)) (honest (peval (ζ 0) g)) (Fin.tail ζ) = _
        rw [eval_roundPoly, h2, eval_peval, Fin.cons_self_tail]

theorem hsum_zero (g : MvPolynomial (Fin 0) 𝔽) (ζ : Fin 0 → 𝔽) : hsum g = eval ζ g := by
  simp only [hsum, Fintype.sum_unique]
  exact congrArg (fun x : Fin 0 → 𝔽 => eval x g) (Subsingleton.elim _ _)

section Soundness

open Finset OracleComp ENNReal

variable [Fintype 𝔽] [DecidableEq 𝔽]

open Classical in
/-- **Two different polynomials of degree at most `D` agree at most at `D` points.** -/
theorem card_eval_eq_le {D : ℕ} (p t : Polynomial 𝔽) (hne : p ≠ t) (hp : p.natDegree ≤ D)
    (ht : t.natDegree ≤ D) : #{a | p.eval a = t.eval a} ≤ D :=
  calc #{a | p.eval a = t.eval a}
      ≤ (p - t).roots.toFinset.card := card_le_card fun a ha => by
        rw [mem_filter] at ha
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne), Polynomial.IsRoot,
          Polynomial.eval_sub, ha.2, sub_self]
    _ ≤ Multiset.card (p - t).roots := Multiset.toFinset_card_le _
    _ ≤ (p - t).natDegree := Polynomial.card_roots' _
    _ ≤ D := (Polynomial.natDegree_sub_le _ _).trans (max_le hp ht)

open Classical in
/-- **Soundness** of the sum-check as a count: from a false claim `u ≠ hsum g`, every strategy passes
the rounds and ends at `g(ζ)` for at most a `μD/#𝔽` fraction of the challenges `ζ ∈ 𝔽^μ`. -/
theorem card_sumcheck_le {D : ℕ} : ∀ {μ : ℕ} (g : MvPolynomial (Fin μ) 𝔽) (u : 𝔽)
    (P : Strategy 𝔽 μ), (∀ i, degreeOf i g ≤ D) → u ≠ hsum g →
    #{ζ : Fin μ → 𝔽 | RoundsOK D u P ζ ∧ finalClaim u P ζ = eval ζ g} * Fintype.card 𝔽 ≤
      μ * D * Fintype.card 𝔽 ^ μ
  | 0, g, u, P, _, hu => by
      have : #{ζ : Fin 0 → 𝔽 | RoundsOK D u P ζ ∧ finalClaim u P ζ = eval ζ g} = 0 :=
        card_eq_zero.mpr (filter_eq_empty_iff.mpr fun ζ _ h =>
          hu ((show u = eval ζ g from h.2).trans (hsum_zero g ζ).symm))
      rw [this, zero_mul]; exact Nat.zero_le _
  | n + 1, g, u, P, hD, hu => by
      by_cases h0 : P.1.natDegree ≤ D ∧ P.1.eval 0 + P.1.eval 1 = u
      swap
      · have : #{ζ : Fin (n + 1) → 𝔽 | RoundsOK D u P ζ ∧ finalClaim u P ζ = eval ζ g} = 0 :=
          card_eq_zero.mpr (filter_eq_empty_iff.mpr fun ζ _ h => h0 ⟨h.1.1, h.1.2.1⟩)
        rw [this, zero_mul]; exact Nat.zero_le _
      obtain ⟨hdeg, hsu⟩ := h0
      have hne : P.1 - roundPoly g ≠ 0 := fun h =>
        hu (by rw [← hsu, sub_eq_zero.mp h, ← hsum_succ])
      set F := Fintype.card 𝔽
      -- the count for a fixed first challenge `a`
      let A : 𝔽 → ℕ := fun a => #{ζ' : Fin n → 𝔽 | RoundsOK D (P.1.eval a) (P.2 a) ζ' ∧
        finalClaim (P.1.eval a) (P.2 a) ζ' = eval ζ' (peval a g)}
      have hsplit : #{ζ : Fin (n + 1) → 𝔽 | RoundsOK D u P ζ ∧ finalClaim u P ζ = eval ζ g} =
          ∑ a, A a := by
        rw [card_filter, ← (Fin.consEquiv fun _ : Fin (n + 1) => 𝔽).sum_comp,
          Fintype.sum_prod_type]
        refine sum_congr rfl fun a _ => ?_
        simp only [A]
        rw [card_filter]
        refine sum_congr rfl fun ζ' _ => ?_
        simp only [Fin.consEquiv, Equiv.coe_fn_mk, RoundsOK, finalClaim, Fin.cons_zero,
          Fin.tail_cons, ← eval_peval, hdeg, hsu, true_and]
      have hA : ∀ a, A a * F ≤
          (if P.1.eval a = (roundPoly g).eval a then F ^ n * F else 0) + n * D * F ^ n := by
        intro a
        split_ifs with hb
        · have : A a ≤ F ^ n :=
            (card_filter_le _ _).trans (by simp [F])
          exact (Nat.mul_le_mul_right F this).trans (Nat.le_add_right _ _)
        · have := card_sumcheck_le (peval a g) (P.1.eval a) (P.2 a)
            (fun i => (degreeOf_peval_le a g i).trans (hD _)) (by rw [← eval_roundPoly]; exact hb)
          simpa using this
      have hbad : #{a | P.1.eval a = (roundPoly g).eval a} ≤ D :=
        card_eval_eq_le _ _ (sub_ne_zero.mp hne) hdeg ((natDegree_roundPoly_le g).trans (hD 0))
      calc #{ζ : Fin (n + 1) → 𝔽 | RoundsOK D u P ζ ∧ finalClaim u P ζ = eval ζ g} * F
          = ∑ a, A a * F := by rw [hsplit, sum_mul]
        _ ≤ ∑ a, ((if P.1.eval a = (roundPoly g).eval a then F ^ n * F else 0) + n * D * F ^ n) :=
            sum_le_sum fun a _ => hA a
        _ = #{a | P.1.eval a = (roundPoly g).eval a} * (F ^ n * F) + F * (n * D * F ^ n) := by
            rw [sum_add_distrib, sum_ite, sum_const, sum_const_zero, sum_const, card_univ,
              smul_eq_mul, smul_eq_mul, add_zero]
        _ ≤ D * (F ^ n * F) + F * (n * D * F ^ n) := by gcongr
        _ = (n + 1) * D * F ^ (n + 1) := by ring

/-- **Soundness** of the sum-check (`lemma:sumcheck`, without the Libra mask): from a false claim,
`Pr_ζ[the rounds pass and the final claim is g(ζ)] ≤ μD/#𝔽`, for every adaptive strategy. -/
theorem sumcheck_sound [SampleableType 𝔽] {D μ : ℕ} (g : MvPolynomial (Fin μ) 𝔽) (u : 𝔽)
    (P : Strategy 𝔽 μ) (hD : ∀ i, degreeOf i g ≤ D) (hu : u ≠ hsum g) :
    Pr[fun ζ => RoundsOK D u P ζ ∧ finalClaim u P ζ = eval ζ g | $ᵗ (Fin μ → 𝔽)] ≤
      ((μ * D : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 := by
  classical
  exact prob_le_of_card (μ * D) (card_sumcheck_le g u P hD hu)

/-- With no variables, a false claim is always rejected. -/
theorem sumcheck_sound_zero [SampleableType 𝔽] {D : ℕ} (g : MvPolynomial (Fin 0) 𝔽) (u : 𝔽)
    (P : Strategy 𝔽 0) (hu : u ≠ hsum g) :
    Pr[fun ζ => RoundsOK D u P ζ ∧ finalClaim u P ζ = eval ζ g | $ᵗ (Fin 0 → 𝔽)] = 0 :=
  le_antisymm ((sumcheck_sound g u P (fun i => i.elim0) hu).trans (by simp)) (by simp)

end Soundness

/-- The Libra mask `G = g_0 + Σ_{i ∈ [μ], j ∈ [D]} g_{i,j} T_i^j` (`fig:sumcheck`). -/
noncomputable def libra {μ D : ℕ} (g₀ : 𝔽) (gs : Fin μ → Fin D → 𝔽) : MvPolynomial (Fin μ) 𝔽 :=
  C g₀ + ∑ i, ∑ j : Fin D, C (gs i j) * X i ^ (j.val + 1)

theorem degreeOf_libra_le {μ D : ℕ} (g₀ : 𝔽) (gs : Fin μ → Fin D → 𝔽) (i : Fin μ) :
    degreeOf i (libra g₀ gs) ≤ D := by
  refine (degreeOf_add_le _ _ _).trans (max_le (by rw [degreeOf_C]; exact Nat.zero_le _) ?_)
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i' _ => ?_)
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_pow_le _ _ _).trans ?_)
  rw [degreeOf_X]
  have := j.isLt
  split_ifs <;> omega

end CALLA.Hyper
