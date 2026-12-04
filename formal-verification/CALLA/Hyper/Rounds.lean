import CALLA.Hyper.SumCheckZK

/-! # Round polynomials along the challenges

A non-interactive sum-check sends fixed round polynomials, by their `D + 1` coefficients. The
verifier reads them as a strategy that ignores the challenges (`stratOf`); the honest polynomials
are a strategy's polynomials along `ζ` (`roundsAlong`), which the sum-check reads only along `ζ`
(`roundsOK_along`, `finalClaim_along`). -/

namespace CALLA.Hyper

open MvPolynomial

/-! ## Round polynomials along the challenges -/

section Rounds

variable {𝔽 : Type} [Field 𝔽]

/-- The strategy that sends fixed round polynomials, whatever the challenges. -/
def stratOf : {μ : ℕ} → (Fin μ → Polynomial 𝔽) → Strategy 𝔽 μ
  | 0, _ => ()
  | _ + 1, ps => (ps 0, fun _ => stratOf (Fin.tail ps))

/-- **The sum-check reads a strategy only along `ζ`**: its rounds pass for `P` iff they pass for
the fixed polynomials `P` sends along `ζ`. -/
theorem roundsOK_along (D : ℕ) : ∀ {μ : ℕ} (u : 𝔽) (P : Strategy 𝔽 μ) (ζ : Fin μ → 𝔽),
    RoundsOK D u P ζ ↔ RoundsOK D u (stratOf (roundsAlong P ζ)) ζ
  | 0, _, _, _ => Iff.rfl
  | _ + 1, u, P, ζ => by
    simp only [RoundsOK, stratOf, roundsAlong, Fin.cons_zero, Fin.tail_cons]
    rw [roundsOK_along D (P.1.eval (ζ 0)) (P.2 (ζ 0)) (Fin.tail ζ)]

/-- The final claim reads a strategy only along `ζ`. -/
theorem finalClaim_along : ∀ {μ : ℕ} (u : 𝔽) (P : Strategy 𝔽 μ) (ζ : Fin μ → 𝔽),
    finalClaim u P ζ = finalClaim u (stratOf (roundsAlong P ζ)) ζ
  | 0, _, _, _ => rfl
  | _ + 1, u, P, ζ => by
    simp only [finalClaim, stratOf, roundsAlong, Fin.cons_zero, Fin.tail_cons]
    exact finalClaim_along _ _ _

/-- Round `j`'s polynomial reads only the challenges before `ζ_j`. -/
theorem roundsAlong_congr : ∀ {μ : ℕ} (P : Strategy 𝔽 μ) (ζ ζ' : Fin μ → 𝔽) (j : Fin μ),
    (∀ i : Fin μ, i < j → ζ i = ζ' i) → roundsAlong P ζ j = roundsAlong P ζ' j
  | 0, _, _, _, j, _ => j.elim0
  | _ + 1, P, ζ, ζ', j, h => by
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      simp only [roundsAlong, Fin.cons_succ]
      rw [h 0 (Fin.succ_pos j)]
      exact roundsAlong_congr _ _ _ j fun i hi => h i.succ (Fin.succ_lt_succ_iff.mpr hi)

/-- The polynomial of `D + 1` coefficients. -/
noncomputable def polyOf {D : ℕ} (a : Fin (D + 1) → 𝔽) : Polynomial 𝔽 :=
  ∑ e, Polynomial.C (a e) * Polynomial.X ^ (e : ℕ)

/-- The first `D + 1` coefficients of a polynomial. -/
noncomputable def coeffsOf (D : ℕ) (p : Polynomial 𝔽) : Fin (D + 1) → 𝔽 := fun e => p.coeff e

/-- A polynomial of degree at most `D` is its first `D + 1` coefficients. -/
theorem polyOf_coeffsOf {D : ℕ} (p : Polynomial 𝔽) (hp : p.natDegree ≤ D) :
    polyOf (coeffsOf D p) = p := by
  conv_rhs => rw [p.as_sum_range' (D + 1) (by omega)]
  rw [polyOf, Finset.sum_range]
  simp [coeffsOf, Polynomial.C_mul_X_pow_eq_monomial]

/-- The round polynomials along `ζ` of any strategy that passes the sum-check have degree at most
`D`. -/
theorem roundsOK_deg {D : ℕ} : ∀ {μ : ℕ} {u : 𝔽} {P : Strategy 𝔽 μ} {ζ : Fin μ → 𝔽},
    RoundsOK D u P ζ → ∀ j, (roundsAlong P ζ j).natDegree ≤ D
  | 0, _, _, _, _, j => j.elim0
  | _ + 1, _, _, _, h, j => by
    cases j using Fin.cases with
    | zero => simp only [roundsAlong, Fin.cons_zero]; exact h.1
    | succ j => simp only [roundsAlong, Fin.cons_succ]; exact roundsOK_deg h.2.2 j

end Rounds

end CALLA.Hyper
