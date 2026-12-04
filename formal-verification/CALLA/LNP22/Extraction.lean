import CALLA.LNP22.Completeness

/-! # LNP22: extraction from three transcripts (`thm:lnp22`, knowledge soundness)

A tree of three accepting transcripts shares every message before the last challenge and has
challenges `c₀, c₁, c₂` with invertible differences. Then:

* `t_A = A x̄ + A_ρ ρ̄` for `x̄ = (z₁ - z₀)/(c₁ - c₀)`, `ρ̄ = (z_{ρ,1} - z_{ρ,0})/(c₁ - c₀)`
  (`opening_eq`);
* `ker = ((c₁-c₀)(z₂-z₀) - (c₂-c₀)(z₁-z₀), …)` is a kernel vector of `[A ‖ A_ρ]` (`ker_mem`); if it
  is nonzero, it is an MSIS solution;
* if it is zero, the three responses are `c_i x̄ + y` for one mask `y`, each quadratic check reads
  `c_i² Φ(w̄, p̄) + c_i g₁ + g₀ = 0`, and three such equations give `Φ(w̄, p̄) = 0`
  (`phi_eq_zero_of_ker`), where `m̄ = t_B - B ρ̄`, `p̄ = t_p - B_p ρ̄`, `w̄ = ext(x̄, m̄)`. -/

open Matrix

namespace CALLA.LNP22

/-- Three values of `g₂ c² + g₁ c + g₀` at points with invertible differences vanish only if
`g₂ = 0`. -/
theorem vandermonde3 {R : Type} [CommRing R] {g₂ g₁ g₀ : R} (c : Fin 3 → R)
    (h01 : IsUnit (c 1 - c 0)) (h02 : IsUnit (c 2 - c 0)) (h12 : IsUnit (c 2 - c 1))
    (h : ∀ i, g₂ * c i ^ 2 + g₁ * c i + g₀ = 0) : g₂ = 0 := by
  have e1 : (c 1 - c 0) * (g₂ * (c 1 + c 0) + g₁) = 0 := by
    linear_combination h 1 - h 0
  have e2 : (c 2 - c 0) * (g₂ * (c 2 + c 0) + g₁) = 0 := by
    linear_combination h 2 - h 0
  have f1 := (h01.mul_right_eq_zero).mp e1
  have f2 := (h02.mul_right_eq_zero).mp e2
  have e3 : (c 2 - c 1) * g₂ = 0 := by linear_combination f2 - f1
  exact (h12.mul_right_eq_zero).mp e3

variable {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M K : ℕ}

/-- A tree of three transcripts: the messages before the last challenge, the earlier
challenges, and three last challenges with their responses. -/
structure Tree (R : Type) (q d κ m r n s k N M K : ℕ) (mi : Fin K → ℕ) where
  tA : Fin κ → R
  tB : L n s → R
  tp : Fin k → R
  zs : Fin K → Fin 256 → ℤ
  phat : Fin k → R
  ty : Fin κ → R
  tΦ : R
  v : R
  Ri : (i : Fin K) → Matrix (Fin 256) (Fin (mi i) × Fin d) ℤ
  ψ : Fin k → Fin M ⊕ Fin K × Fin 256 → ZMod q
  ϑ : Fin N ⊕ Fin k → R
  c : Fin 3 → R
  z : Fin 3 → Fin m → R
  zρ : Fin 3 → Fin r → R

namespace Tree

variable {st : Stmt R d κ m r n s k N M K} (T : Tree R q d κ m r n s k N M K st.mi)

/-- The `i`-th transcript. -/
def tr (i : Fin 3) : Transcript R κ m r n s k K :=
  ⟨T.tA, T.tB, T.tp, T.zs, T.phat, T.ty, T.tΦ, T.v, T.z i, T.zρ i⟩

/-- The `i`-th challenge. -/
def ch (i : Fin 3) : Chal R q d k N M K st.mi := ⟨T.Ri, T.ψ, T.ϑ, T.c i⟩

/-- All three transcripts pass the verifier's equality checks. -/
def Accepts : Prop := ∀ i, eqChecks Rg st (T.ch i) (T.tr i)

/-- `x̄ = (z₁ - z₀)/(c₁ - c₀)`. -/
noncomputable def xbar : Fin m → R := Ring.inverse (T.c 1 - T.c 0) • (T.z 1 - T.z 0)

/-- `ρ̄ = (z_{ρ,1} - z_{ρ,0})/(c₁ - c₀)`. -/
noncomputable def ρbar : Fin r → R := Ring.inverse (T.c 1 - T.c 0) • (T.zρ 1 - T.zρ 0)

/-- The kernel vector `(c₁-c₀)(z₂-z₀) - (c₂-c₀)(z₁-z₀)` (and its `ρ` part). -/
def ker : (Fin m → R) × (Fin r → R) :=
  ((T.c 1 - T.c 0) • (T.z 2 - T.z 0) - (T.c 2 - T.c 0) • (T.z 1 - T.z 0),
    (T.c 1 - T.c 0) • (T.zρ 2 - T.zρ 0) - (T.c 2 - T.c 0) • (T.zρ 1 - T.zρ 0))

/-- `m̄ = t_B - B ρ̄`. -/
noncomputable def mbar : L n s → R := T.tB - st.pp.B *ᵥ T.ρbar

/-- `p̄ = t_p - B_p ρ̄`. -/
noncomputable def pbar : Fin k → R := T.tp - st.pp.Bp *ᵥ T.ρbar

/-- The data of `Φ` the verifier computes (the same for the three transcripts). -/
def phi : Quad (W m n s) R := phiData Rg st T.Ri T.ψ T.ϑ T.zs T.phat

variable {Rg T}

theorem linear (hT : T.Accepts Rg) (i : Fin 3) :
    st.pp.A *ᵥ T.z i + st.pp.Aρ *ᵥ T.zρ i = T.c i • T.tA + T.ty :=
  (hT i).2.1

theorem quadratic (hT : T.Accepts Rg) (i : Fin 3) :
    qveval (T.phi Rg) (ext Rg (T.z i) (T.c i • T.tB - st.pp.B *ᵥ T.zρ i)) (T.c i) +
      T.c i * (ϑp T.ϑ ⬝ᵥ (T.c i • T.tp - st.pp.Bp *ᵥ T.zρ i)) -
      (T.c i * T.tΦ - st.pp.BΦ ⬝ᵥ T.zρ i) = T.v :=
  (hT i).2.2

theorem sub_linear (hT : T.Accepts Rg) (i j : Fin 3) :
    st.pp.A *ᵥ (T.z i - T.z j) + st.pp.Aρ *ᵥ (T.zρ i - T.zρ j) = (T.c i - T.c j) • T.tA := by
  rw [mulVec_sub, mulVec_sub, sub_smul]
  have hi := linear hT i
  have hj := linear hT j
  rw [← sub_eq_zero] at hi hj ⊢
  rw [← sub_eq_zero.mpr (show st.pp.A *ᵥ T.z i + st.pp.Aρ *ᵥ T.zρ i -
    (st.pp.A *ᵥ T.z j + st.pp.Aρ *ᵥ T.zρ j) = T.c i • T.tA - T.c j • T.tA by
      rw [sub_eq_zero.mp hi, sub_eq_zero.mp hj]; abel)]
  abel

/-- **The opening of `t_A`**: `t_A = A x̄ + A_ρ ρ̄`. -/
theorem opening_eq (hT : T.Accepts Rg) (h01 : IsUnit (T.c 1 - T.c 0)) :
    T.tA = st.pp.A *ᵥ T.xbar + st.pp.Aρ *ᵥ T.ρbar := by
  rw [xbar, ρbar, mulVec_smul, mulVec_smul, ← smul_add, sub_linear hT 1 0, smul_smul,
    Ring.inverse_mul_cancel _ h01, one_smul]

/-- **The kernel vector**: `A ker₁ + A_ρ ker₂ = 0`. -/
theorem ker_mem (hT : T.Accepts Rg) : st.pp.A *ᵥ T.ker.1 + st.pp.Aρ *ᵥ T.ker.2 = 0 := by
  simp only [ker, mulVec_sub, mulVec_smul]
  have h2 := sub_linear hT 2 0
  have h1 := sub_linear hT 1 0
  rw [mulVec_sub, mulVec_sub] at h1 h2
  calc _ = (T.c 1 - T.c 0) • (st.pp.A *ᵥ T.z 2 - st.pp.A *ᵥ T.z 0 +
          (st.pp.Aρ *ᵥ T.zρ 2 - st.pp.Aρ *ᵥ T.zρ 0)) -
        (T.c 2 - T.c 0) • (st.pp.A *ᵥ T.z 1 - st.pp.A *ᵥ T.z 0 +
          (st.pp.Aρ *ᵥ T.zρ 1 - st.pp.Aρ *ᵥ T.zρ 0)) := by
          simp only [smul_add, smul_sub]; abel
    _ = 0 := by rw [h2, h1, smul_smul, smul_smul, mul_comm, sub_self]

omit [NeZero d] [Algebra (ZMod q) R] in
/-- `(c₁ - c₀) x̄ = z₁ - z₀`. -/
theorem smul_xbar (h01 : IsUnit (T.c 1 - T.c 0)) : (T.c 1 - T.c 0) • T.xbar = T.z 1 - T.z 0 := by
  rw [xbar, smul_smul, Ring.mul_inverse_cancel _ h01, one_smul]

omit [NeZero d] [Algebra (ZMod q) R] in
theorem smul_ρbar (h01 : IsUnit (T.c 1 - T.c 0)) : (T.c 1 - T.c 0) • T.ρbar = T.zρ 1 - T.zρ 0 := by
  rw [ρbar, smul_smul, Ring.mul_inverse_cancel _ h01, one_smul]

omit [NeZero d] [Algebra (ZMod q) R] in
/-- If the kernel vector is zero, the responses are `c_i x̄ + y` for one mask `y`. -/
theorem z_eq (h01 : IsUnit (T.c 1 - T.c 0)) (hk : T.ker.1 = 0) (i : Fin 3) :
    T.z i = T.c i • T.xbar + (T.z 0 - T.c 0 • T.xbar) := by
  have hx1 := smul_xbar h01
  fin_cases i
  · simp
  · simp only [Fin.mk_one, Fin.isValue]
    rw [sub_smul] at hx1
    rw [← sub_eq_zero, show T.z 1 - (T.c 1 • T.xbar + (T.z 0 - T.c 0 • T.xbar)) =
      -(T.c 1 • T.xbar - T.c 0 • T.xbar - (T.z 1 - T.z 0)) by abel, sub_eq_zero.mpr hx1, neg_zero]
  · simp only [Fin.reduceFinMk, Fin.isValue]
    have h2 : (T.c 1 - T.c 0) • (T.z 2 - T.z 0) = (T.c 1 - T.c 0) • ((T.c 2 - T.c 0) • T.xbar) := by
      rw [smul_comm, hx1]
      exact sub_eq_zero.mp hk
    have h3 := (h01.smul_left_cancel).mp h2
    rw [sub_smul] at h3
    rw [← sub_eq_zero]
    rw [← sub_eq_zero] at h3
    rw [← h3]
    abel

omit [NeZero d] [Algebra (ZMod q) R] in
theorem zρ_eq (h01 : IsUnit (T.c 1 - T.c 0)) (hk : T.ker.2 = 0) (i : Fin 3) :
    T.zρ i = T.c i • T.ρbar + (T.zρ 0 - T.c 0 • T.ρbar) := by
  have hx1 := smul_ρbar h01
  fin_cases i
  · simp
  · simp only [Fin.mk_one, Fin.isValue]
    rw [sub_smul] at hx1
    rw [← sub_eq_zero, show T.zρ 1 - (T.c 1 • T.ρbar + (T.zρ 0 - T.c 0 • T.ρbar)) =
      -(T.c 1 • T.ρbar - T.c 0 • T.ρbar - (T.zρ 1 - T.zρ 0)) by abel, sub_eq_zero.mpr hx1, neg_zero]
  · simp only [Fin.reduceFinMk, Fin.isValue]
    have h2 : (T.c 1 - T.c 0) • (T.zρ 2 - T.zρ 0) =
        (T.c 1 - T.c 0) • ((T.c 2 - T.c 0) • T.ρbar) := by
      rw [smul_comm, hx1]
      exact sub_eq_zero.mp hk
    have h3 := (h01.smul_left_cancel).mp h2
    rw [sub_smul] at h3
    rw [← sub_eq_zero]
    rw [← sub_eq_zero] at h3
    rw [← h3]
    abel

end Tree

/-- The quadratic check at a response `z = c x + y`, `z_ρ = c ρ + y_ρ`, minus `v`, is
`c² (Φ(ext(x, t_B - B ρ)) + ⟨ϑ', t_p - B_p ρ⟩) + c g₁ + g₀` with `g₁, g₀` independent of `c`. -/
theorem quad_expand (st : Stmt R d κ m r n s k N M K) (Φ : Quad (W m n s) R) (ϑ' : Fin k → R)
    (c : R) (hc : Rg.star c = c) (x y : Fin m → R) (ρ yρ : Fin r → R) (tB : L n s → R)
    (tp : Fin k → R) (tΦ v : R) :
    qveval Φ (ext Rg (c • x + y) (c • tB - st.pp.B *ᵥ (c • ρ + yρ))) c +
        c * (ϑ' ⬝ᵥ (c • tp - st.pp.Bp *ᵥ (c • ρ + yρ))) -
        (c * tΦ - st.pp.BΦ ⬝ᵥ (c • ρ + yρ)) - v =
      c ^ 2 * (qeval Φ (ext Rg x (tB - st.pp.B *ᵥ ρ)) + ϑ' ⬝ᵥ (tp - st.pp.Bp *ᵥ ρ)) +
        c * (qcross Φ (ext Rg x (tB - st.pp.B *ᵥ ρ)) (ext Rg y (-(st.pp.B *ᵥ yρ))) +
          ϑ' ⬝ᵥ -(st.pp.Bp *ᵥ yρ) - tΦ + st.pp.BΦ ⬝ᵥ ρ) +
        (ext Rg y (-(st.pp.B *ᵥ yρ)) ⬝ᵥ Φ.1 *ᵥ ext Rg y (-(st.pp.B *ᵥ yρ)) +
          st.pp.BΦ ⬝ᵥ yρ - v) := by
  have hm : c • tB - st.pp.B *ᵥ (c • ρ + yρ) =
      c • (tB - st.pp.B *ᵥ ρ) + -(st.pp.B *ᵥ yρ) := by
    simp only [mulVec_add, mulVec_smul, smul_sub]; abel
  have hp : c • tp - st.pp.Bp *ᵥ (c • ρ + yρ) = c • (tp - st.pp.Bp *ᵥ ρ) + -(st.pp.Bp *ᵥ yρ) := by
    simp only [mulVec_add, mulVec_smul, smul_sub]; abel
  rw [hm, hp, ext_add, ext_smul_of_star_eq Rg c hc, qveval_affine]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

namespace Tree

variable {st : Stmt R d κ m r n s k N M K} {T : Tree R q d κ m r n s k N M K st.mi}

/-- **`Φ(w̄, p̄) = 0`** when the kernel vector is zero (three quadratic checks, Vandermonde). -/
theorem phi_eq_zero_of_ker (hT : T.Accepts Rg) (h01 : IsUnit (T.c 1 - T.c 0))
    (h02 : IsUnit (T.c 2 - T.c 0)) (h12 : IsUnit (T.c 2 - T.c 1)) (hc : ∀ i, Rg.star (T.c i) = T.c i)
    (hk : T.ker = 0) :
    qeval (T.phi Rg) (ext Rg T.xbar T.mbar) + ϑp T.ϑ ⬝ᵥ T.pbar = 0 := by
  have hk1 : T.ker.1 = 0 := by rw [hk]; rfl
  have hk2 : T.ker.2 = 0 := by rw [hk]; rfl
  refine vandermonde3 T.c h01 h02 h12 (g₁ := qcross (T.phi Rg) (ext Rg T.xbar T.mbar)
      (ext Rg (T.z 0 - T.c 0 • T.xbar) (-(st.pp.B *ᵥ (T.zρ 0 - T.c 0 • T.ρbar)))) +
      ϑp T.ϑ ⬝ᵥ -(st.pp.Bp *ᵥ (T.zρ 0 - T.c 0 • T.ρbar)) - T.tΦ + st.pp.BΦ ⬝ᵥ T.ρbar)
    (g₀ := ext Rg (T.z 0 - T.c 0 • T.xbar) (-(st.pp.B *ᵥ (T.zρ 0 - T.c 0 • T.ρbar))) ⬝ᵥ
      (T.phi Rg).1 *ᵥ ext Rg (T.z 0 - T.c 0 • T.xbar) (-(st.pp.B *ᵥ (T.zρ 0 - T.c 0 • T.ρbar))) +
      st.pp.BΦ ⬝ᵥ (T.zρ 0 - T.c 0 • T.ρbar) - T.v) fun i => ?_
  have hq := quadratic hT i
  rw [z_eq h01 hk1 i, zρ_eq h01 hk2 i] at hq
  have he := quad_expand Rg st (T.phi Rg) (ϑp T.ϑ) (T.c i) (hc i) T.xbar
    (T.z 0 - T.c 0 • T.xbar) T.ρbar (T.zρ 0 - T.c 0 • T.ρbar) T.tB T.tp T.tΦ T.v
  rw [hq, sub_self] at he
  rw [mbar, pbar]
  linear_combination -he

end Tree

end CALLA.LNP22
