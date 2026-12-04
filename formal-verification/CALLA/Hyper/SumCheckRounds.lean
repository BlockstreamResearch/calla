import CALLA.LNP22.NIComplete
import CALLA.Hyper.HStmt
import CALLA.Hyper.KS
import CALLA.Hyper.SumCheckZK
import CALLA.Hyper.Rounds

/-! # The sum-check and the lookup checks, round by round

Fiat–Shamir hashes each round of the lookup and CA arguments on its own, so each round needs its own
bad set.

- **The sum-check rounds.**
  - Round `j`'s true polynomial is `roundsAlong (honest g) ζ j`, which reads `ζ` only before
    `j`.
  - Round `j` is bad (`RoundBad`) when the sent polynomial differs from it but agrees with it at
    `ζ_j`. For any fixed earlier challenges, this has probability at most `D/#𝔽`
    (`prob_eval_eq_le`).
  - From a false start claim, a run with no bad round that passes the rounds does not end at
    `g(ζ)` (`sumcheck_rounds_sound`).
- **The `(λ, ξ, ε)` round** (`LookBad1`): the lookup constraints fail, and `BadLam`, `BadXi` or
  `BadEps` holds. For a uniform triple this has probability at most `1/#𝔽 + μ/#𝔽 + 1/(#𝔽 − 1)`
  (`prob_lookBad1_le`).
-/

open MvPolynomial ENNReal Finset

namespace CALLA.Hyper

section Rounds

variable {𝔽 : Type} [Field 𝔽]

/-- **Round `j` is bad**: the sent polynomial differs from the true one along `ζ`, and agrees with
it at `ζ_j`. -/
def RoundBad {μ : ℕ} (g : MvPolynomial (Fin μ) 𝔽) (ps : Fin μ → Polynomial 𝔽) (ζ : Fin μ → 𝔽)
    (j : Fin μ) : Prop :=
  ps j ≠ roundsAlong (honest g) ζ j ∧
    (ps j).eval (ζ j) = (roundsAlong (honest g) ζ j).eval (ζ j)

/-- **Sum-check soundness, round by round**: from a false claim `u ≠ Σ_b g(b)`, a run of fixed
round polynomials with no bad round that passes the rounds does not end at `g(ζ)`. -/
theorem sumcheck_rounds_sound {D : ℕ} : ∀ {μ : ℕ} (g : MvPolynomial (Fin μ) 𝔽) (u : 𝔽)
    (ps : Fin μ → Polynomial 𝔽) (ζ : Fin μ → 𝔽), u ≠ hsum g → (∀ j, ¬ RoundBad g ps ζ j) →
    RoundsOK D u (stratOf ps) ζ → finalClaim u (stratOf ps) ζ ≠ eval ζ g
  | 0, g, u, _, ζ, hu, _, _ => by
      show u ≠ eval ζ g
      rwa [← hsum_zero g ζ]
  | _ + 1, g, u, ps, ζ, hu, hb, hR => by
      obtain ⟨-, hsu, hR'⟩ := hR
      change (ps 0).eval 0 + (ps 0).eval 1 = u at hsu
      change RoundsOK D ((ps 0).eval (ζ 0)) (stratOf (Fin.tail ps)) (Fin.tail ζ) at hR'
      have hne : ps 0 ≠ roundPoly g := fun h => hu (by rw [← hsu, h, ← hsum_succ])
      have h0 : (ps 0).eval (ζ 0) ≠ hsum (peval (ζ 0) g) := by
        rw [← eval_roundPoly]
        exact fun h => hb 0 ⟨hne, h⟩
      have h := sumcheck_rounds_sound (peval (ζ 0) g) ((ps 0).eval (ζ 0)) (Fin.tail ps)
        (Fin.tail ζ) h0 (fun j hj => hb j.succ hj) hR'
      rw [eval_peval, Fin.cons_self_tail] at h
      exact h

/-- Polynomials sent by their `D + 1` coefficients have degree at most `D`. -/
theorem natDegree_polyOf_le {D : ℕ} (a : Fin (D + 1) → 𝔽) : (polyOf a).natDegree ≤ D := by
  unfold polyOf
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e _ => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  exact Nat.lt_succ_iff.mp e.2

/-- The true round polynomials of a polynomial of degree at most `D` in each variable have degree
at most `D`. -/
theorem natDegree_roundsAlong_le {D μ : ℕ} (g : MvPolynomial (Fin μ) 𝔽)
    (hD : ∀ i, degreeOf i g ≤ D) (ζ : Fin μ → 𝔽) (j : Fin μ) :
    (roundsAlong (honest g) ζ j).natDegree ≤ D :=
  roundsOK_deg (sumcheck_complete g hD ζ).1 j

variable [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽]

/-- **A uniform point is a point of agreement of two different polynomials of degree at most `D`
with probability at most `D/#𝔽`.** -/
theorem prob_eval_eq_le {D : ℕ} (s t : Polynomial 𝔽) (hs : s.natDegree ≤ D)
    (ht : t.natDegree ≤ D) :
    (PMF.uniformOfFintype 𝔽).toOuterMeasure {a | s ≠ t ∧ s.eval a = t.eval a} ≤
      D / Fintype.card 𝔽 := by
  classical
  rw [← LNP22.probEvent_uniform, probEvent_uniformSample]
  by_cases hst : s = t
  · simp [hst]
  · gcongr
    have h := card_eval_eq_le s t hst hs ht
    simp only [hst, ne_eq, not_false_eq_true, true_and]
    exact_mod_cast h

end Rounds

section Look

variable {q : ℕ} [Fact q.Prime] {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] {μ κ N J : ℕ}
  (L : Layout μ κ N) (𝒯 : Finset (ZMod q)) (α₀ : ZMod q) (z : Fin N → ZMod q)
  (r : (Fin κ → Bool) → ZMod q) (φ : Fin J → Fin N → ZMod q → 𝔽) (H : Fin J → 𝔽)
  (g₀ : 𝔽) (gs : Fin μ → Fin (𝒯.card + 2) → 𝔽) (σG : 𝔽)

/-- **The `(λ, ξ, ε)` round is bad**: the lookup constraints fail, and batching, the zero-check or
the Libra mask is fooled. It is `LookBad` without the sum-check's `Lucky`. -/
def LookBad1 (lam : Fin J → 𝔽) (ξ : Fin μ → 𝔽) (ε : 𝔽) : Prop :=
  ¬ LookupOK 𝒯 z φ H ∧ (BadLam 𝒯 z φ H lam ∨ BadXi L 𝒯 α₀ z r φ H lam ξ ∨
    BadEps L 𝒯 α₀ z r φ H g₀ gs σG lam ξ ε)

variable [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽]

/-- **The `(λ, ξ, ε)` round is bad with probability at most `1/#𝔽 + μ/#𝔽 + 1/(#𝔽 − 1)`** for a
uniform triple (`ε` uniform on `𝔽ˣ`). -/
theorem prob_lookBad1_le :
    (PMF.uniformOfFintype ((Fin J → 𝔽) × (Fin μ → 𝔽) × 𝔽ˣ)).toOuterMeasure
        {x | LookBad1 L 𝒯 α₀ z r φ H g₀ gs σG x.1 x.2.1 x.2.2} ≤
      1 / Fintype.card 𝔽 + μ / Fintype.card 𝔽 + 1 / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞) := by
  by_cases hok : LookupOK 𝒯 z φ H
  · have h0 : {x : (Fin J → 𝔽) × (Fin μ → 𝔽) × 𝔽ˣ |
        LookBad1 L 𝒯 α₀ z r φ H g₀ gs σG x.1 x.2.1 x.2.2} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => hx.1 hok
    rw [h0]
    simp
  have hset : {x : (Fin J → 𝔽) × (Fin μ → 𝔽) × 𝔽ˣ |
      LookBad1 L 𝒯 α₀ z r φ H g₀ gs σG x.1 x.2.1 x.2.2} =
      {x | BadLam 𝒯 z φ H x.1 ∨ (BadXi L 𝒯 α₀ z r φ H x.1 x.2.1 ∨
        BadEps L 𝒯 α₀ z r φ H g₀ gs σG x.1 x.2.1 x.2.2)} := by
    ext x
    simp only [Set.mem_setOf_eq, LookBad1, hok, not_false_eq_true, true_and]
  rw [hset, add_assoc, ← LNP22.uniform_prod (α := Fin J → 𝔽) (β := (Fin μ → 𝔽) × 𝔽ˣ)]
  refine LNP22.seq_union_le (PMF.uniformOfFintype (Fin J → 𝔽))
    (fun _ => PMF.uniformOfFintype ((Fin μ → 𝔽) × 𝔽ˣ))
    (fun lam => BadLam 𝒯 z φ H lam)
    (fun lam y => BadXi L 𝒯 α₀ z r φ H lam y.1 ∨ BadEps L 𝒯 α₀ z r φ H g₀ gs σG lam y.1 y.2)
    _ _ ?_ fun lam hl => ?_
  · rw [← LNP22.probEvent_uniform]
    exact prob_badLam_le 𝒯 z φ H hok
  rw [← LNP22.uniform_prod (α := Fin μ → 𝔽) (β := 𝔽ˣ)]
  refine LNP22.seq_union_le (PMF.uniformOfFintype (Fin μ → 𝔽)) (fun _ => PMF.uniformOfFintype 𝔽ˣ)
    (fun ξ => BadXi L 𝒯 α₀ z r φ H lam ξ)
    (fun ξ ε => BadEps L 𝒯 α₀ z r φ H g₀ gs σG lam ξ ε) _ _ ?_ fun ξ hx => ?_
  · rw [← LNP22.probEvent_uniform]
    exact prob_badXi_le L 𝒯 α₀ z r φ H lam hl
  · rw [← LNP22.probEvent_uniform]
    exact prob_badEps_le L 𝒯 α₀ z r φ H g₀ gs σG lam ξ hx

end Look

end CALLA.Hyper
