import CALLA.LNP22.Protocol
import Mathlib.Tactic.LinearCombination
import CALLA.LNP22.Negacyclic

/-! # Completeness of LNP22, algebraic part (`thm:lnp22`)

For every witness satisfying the exact constraints of `R_LNP22` (`f_i(w) = 0`, `ct(F_i(w)) = 0`),
all random values of the prover with `ct(p_i) = 0`, and all challenges with `c* = c`, the honest
transcript passes the verifier's three equality checks (`eqChecks_prove`). Hence the verifier
accepts it exactly when the norm checks pass (`verify_prove_iff`); that they pass with
overwhelming probability, and that rejection sampling accepts, are the probabilistic part of
completeness, not stated here.

* Check 1: `ct(p̂_i) = 0`. The user constant constraints have `ct = 0` by the relation; each norm
  function has `ct = 0` because `ct(⟨R_{i,j}*, Π_i x⟩) = (R_i coef(Π_i x))_j` and
  `ct(⟨1_{i,j}*, m⟩) = y_i[j]` (`ct_qeval_normFun`), both by `ct(f* g) = ⟨coef f, coef g⟩`.
* Check 2: `A z + A_ρ z_ρ = c t_A + t_y`, by linearity.
* Check 3: as `c* = c`, `z_w = c w + y_w` and `z_p = c p + y_p`; the left side is
  `c² Φ(w, p) + c Φ₁ + Φ₀ − (c Φ₁ − B_Φ y_ρ) = c² Φ(w, p) + v`, and `Φ(w, p) = 0` by the choice of
  `p̂` and `f_i(w) = 0` (the sentence after Fig. `fig:lnp22`). -/

open Matrix

namespace CALLA.LNP22

variable {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M K : ℕ}

/-! ## Quadratic functions under the `ℤ_q`-action -/

theorem qeval_zsmul {ι : Type} [Fintype ι] (a : ZMod q) (F : Quad ι R) (w : ι → R) :
    qeval (a • F) w = a • qeval F w := by
  rw [← algebraMap_smul R a F, qeval_smul, Algebra.smul_def]

theorem qeval_const {ι : Type} [Fintype ι] (b : R) (w : ι → R) : qeval ((0, 0, b) : Quad ι R) w = b := by
  simp [qeval]

/-! ## Check 1: the constant coefficients of `p̂` -/

section Check1

variable (st : Stmt R d κ m r n s k N M K) (wt : Wit R m n r) (co : Coins R m r k K)
  (Ri : (i : Fin K) → Matrix (Fin 256) (Fin (st.mi i) × Fin d) ℤ)

theorem longMsg_inl : longMsg Rg st wt co ∘ Sum.inl = wt.mu := rfl

theorem longMsg_inr : longMsg Rg st wt co ∘ Sum.inr = placeY Rg st co.yi := rfl

/-- The value of a norm function at the honest extended witness. -/
theorem qeval_normFun (z : Fin K → Fin 256 → ℤ) (ij : Fin K × Fin 256) :
    qeval (normFun Rg st Ri z ij) (extWit Rg st wt co) =
      (∑ l, Rg.star (rowPoly Rg st Ri ij.1 ij.2 l) * (st.Pm ij.1 *ᵥ wt.x) l) +
        Rg.star (Rg.mono (st.pos ij).2) * placeY Rg st co.yi (st.pos ij).1 -
        ((z ij.1 ij.2 : ℤ) : R) := by
  simp only [qeval, normFun, extWit, ext, extU, longMsg, zero_mulVec, dotProduct_zero, zero_add,
    sumElim_dotProduct_sumElim, zero_dotProduct, add_zero]
  rw [sub_eq_add_neg]
  congr 2
  · simp only [dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
  · simp [dotProduct]

/-- Each norm function has a vanishing constant coefficient at the honest witness. -/
theorem ct_qeval_normFun (ij : Fin K × Fin 256) :
    Rg.ct (qeval (normFun Rg st Ri (msg2 Rg st wt co Ri) ij) (extWit Rg st wt co)) = 0 := by
  rw [qeval_normFun, Rg.ct_sub, Rg.ct_add, Rg.ct_sum, Rg.ct_star_mono_mul, coef_placeY,
    Rg.ct_intCast]
  simp only [CTRing.ct_star_mul', rowPoly, LinearEquiv.apply_symm_apply, msg2, Pi.add_apply,
    mulVec, dotProduct, Int.cast_add, Int.cast_sum, Int.cast_mul, ZMod.coe_valMinAbs, coefPi]
  rw [Fintype.sum_prod_type]
  ring

/-- **Check 1**: `ct(p̂_i) = 0`. -/
theorem ct_msg3_eq_zero (hw : ExactRel Rg st wt.x wt.mu) (hp : ∀ i, Rg.ct (co.p i) = 0)
    (ψ : Fin k → Fin M ⊕ Fin K × Fin 256 → ZMod q) (i : Fin k) :
    Rg.ct (msg3 Rg st wt co Ri ψ i) = 0 := by
  rw [msg3, Rg.ct_add, hp, zero_add, Rg.ct_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Rg.ct_smul]
  rcases j with j | ij
  · simp only [Fall, Sum.elim_inl, extWit, qeval_liftU_ext, longMsg_inl, hw.2 j, mul_zero]
  · simp only [Fall, Sum.elim_inr]
    rw [ct_qeval_normFun, mul_zero]

end Check1

/-! ## Check 2: the linear check -/

/-- **Check 2**: `A z + A_ρ z_ρ = c t_A + t_y`. -/
theorem linear_check (st : Stmt R d κ m r n s k N M K) (wt : Wit R m n r) (co : Coins R m r k K)
    (c : R) :
    st.pp.A *ᵥ (msg5 wt co c).1 + st.pp.Aρ *ᵥ (msg5 wt co c).2 =
      c • (msg1 Rg st wt co).1 + (st.pp.A *ᵥ co.y + st.pp.Aρ *ᵥ co.yρ) := by
  simp only [msg5, msg1, com, mulVec_add, mulVec_smul, smul_add]
  abel

/-! ## Check 3: the quadratic check -/

section Check3

variable (st : Stmt R d κ m r n s k N M K) (wt : Wit R m n r) (co : Coins R m r k K)
  (ch : Chal R q d k N M K st.mi)

/-- `z_m = c m + y_m`. -/
theorem zm_eq :
    ch.c • (msg1 Rg st wt co).2.1 - st.pp.B *ᵥ (msg5 wt co ch.c).2 =
      ch.c • longMsg Rg st wt co + -(st.pp.B *ᵥ co.yρ) := by
  simp only [msg1, msg5, com, mulVec_add, mulVec_smul, smul_add]
  abel

/-- `z_w = c w + y_w`, as `c* = c`. -/
theorem zw_eq (hc : Rg.star ch.c = ch.c) :
    ext Rg (msg5 wt co ch.c).1 (ch.c • (msg1 Rg st wt co).2.1 - st.pp.B *ᵥ (msg5 wt co ch.c).2) =
      ch.c • extWit Rg st wt co + maskW Rg st co := by
  rw [zm_eq]
  simp only [msg5]
  rw [ext_add, ext_smul_of_star_eq Rg _ hc]
  rfl

/-- `z_p = c p + y_p`. -/
theorem zp_eq :
    ch.c • (msg1 Rg st wt co).2.2 - st.pp.Bp *ᵥ (msg5 wt co ch.c).2 =
      ch.c • co.p + -(st.pp.Bp *ᵥ co.yρ) := by
  simp only [msg1, msg5, mulVec_add, mulVec_smul, smul_add]
  abel

/-- `Φ(w, p) = 0` for the honest prover. -/
theorem phi_eq_zero (hw : ExactRel Rg st wt.x wt.mu) :
    qeval (proverPhi Rg st wt co ch.Ri ch.ψ ch.ϑ) (extWit Rg st wt co) + ϑp ch.ϑ ⬝ᵥ co.p = 0 := by
  simp only [proverPhi, phiData, qeval_add, qeval_sum, qeval_smul, qeval_sub, qeval_zsmul,
    qeval_const]
  have hf : ∀ i, qeval (liftU (st.f i)) (extWit Rg st wt co) = 0 := fun i => by
    rw [extWit, qeval_liftU_ext, longMsg_inl, hw.1 i]
  simp only [hf, mul_zero, Finset.sum_const_zero, zero_add, msg3, ϑp, dotProduct]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  ring

/-- **Check 3**: the quadratic check, `c² Φ(w, p) + v = v`. -/
theorem quadratic_check (hw : ExactRel Rg st wt.x wt.mu) (hc : Rg.star ch.c = ch.c) :
    qveval (phiData Rg st ch.Ri ch.ψ ch.ϑ (msg2 Rg st wt co ch.Ri) (msg3 Rg st wt co ch.Ri ch.ψ))
        (ext Rg (msg5 wt co ch.c).1
          (ch.c • (msg1 Rg st wt co).2.1 - st.pp.B *ᵥ (msg5 wt co ch.c).2)) ch.c +
      ch.c * (ϑp ch.ϑ ⬝ᵥ (ch.c • (msg1 Rg st wt co).2.2 - st.pp.Bp *ᵥ (msg5 wt co ch.c).2)) -
      (ch.c * (msg4 Rg st wt co ch.Ri ch.ψ ch.ϑ).2.1 - st.pp.BΦ ⬝ᵥ (msg5 wt co ch.c).2) =
      (msg4 Rg st wt co ch.Ri ch.ψ ch.ϑ).2.2 := by
  have hΦ := phi_eq_zero Rg st wt co ch hw
  rw [zw_eq Rg st wt co ch hc, zp_eq]
  change qveval (proverPhi Rg st wt co ch.Ri ch.ψ ch.ϑ) _ ch.c + _ - _ = _
  rw [qveval_affine]
  simp only [msg4, msg5, phi1, phi0, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linear_combination ch.c ^ 2 * hΦ

end Check3

/-! ## Completeness -/

variable (st : Stmt R d κ m r n s k N M K)

/-- **Completeness, equality checks**: for every witness satisfying the exact constraints, all
prover values with `ct(p_i) = 0` and all challenges with `c* = c`, the honest transcript passes
every equality check of the verifier. -/
theorem eqChecks_prove (wt : Wit R m n r) (co : Coins R m r k K) (ch : Chal R q d k N M K st.mi)
    (hw : ExactRel Rg st wt.x wt.mu) (hp : ∀ i, Rg.ct (co.p i) = 0) (hc : Rg.star ch.c = ch.c) :
    eqChecks Rg st ch (prove Rg st wt co ch) :=
  ⟨fun i => ct_msg3_eq_zero Rg st wt co ch.Ri hw hp ch.ψ i, linear_check Rg st wt co ch.c,
    quadratic_check Rg st wt co ch hw hc⟩

/-- **Completeness** (algebraic part of `thm:lnp22`): the verifier accepts the honest transcript
exactly when its norm checks pass. -/
theorem verify_prove_iff (wt : Wit R m n r) (co : Coins R m r k K) (ch : Chal R q d k N M K st.mi)
    (hw : ExactRel Rg st wt.x wt.mu) (hp : ∀ i, Rg.ct (co.p i) = 0) (hc : Rg.star ch.c = ch.c) :
    verify Rg st ch (prove Rg st wt co ch) ↔ normsOK Rg st (prove Rg st wt co ch) :=
  and_iff_left (eqChecks_prove Rg st wt co ch hw hp hc)

/-- Completeness over `R_q = ℤ_q[X]/(X^d + 1)` itself. -/
theorem verify_prove_iff_Rq {q d : ℕ} [NeZero d] [Fact (1 < q)]
    (st : Stmt (Rq q d) d κ m r n s k N M K) (wt : Wit (Rq q d) m n r)
    (co : Coins (Rq q d) m r k K) (ch : Chal (Rq q d) q d k N M K st.mi)
    (hw : ExactRel (negacyclic q d) st wt.x wt.mu) (hp : ∀ i, (negacyclic q d).ct (co.p i) = 0)
    (hc : (negacyclic q d).star ch.c = ch.c) :
    verify (negacyclic q d) st ch (prove (negacyclic q d) st wt co ch) ↔
      normsOK (negacyclic q d) st (prove (negacyclic q d) st wt co ch) :=
  verify_prove_iff (negacyclic q d) st wt co ch hw hp hc

end CALLA.LNP22
