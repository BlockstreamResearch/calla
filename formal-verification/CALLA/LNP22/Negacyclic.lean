import CALLA.LNP22.Ring
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PowerBasis
import Mathlib.LinearAlgebra.Basis.Bilinear

/-! # `R_q = ℤ_q[X]/(X^d + 1)` as a `CTRing`

The root `ζ` of `X^d + 1` satisfies `ζ^d = -1`, so it is a unit with `ζ⁻¹ = -ζ^{d-1}`. The
conjugation `*` is the algebra map sending `ζ` to `ζ⁻¹`; it is an involution. `coef` is the
coordinate map of the power basis `1, ζ, …, ζ^{d-1}`. For `i, j < d`, `ct(ζ^{-i} ζ^j) = δ_ij`:
`ζ^{j-i}` if `i ≤ j`, and `-ζ^{d-(i-j)}` with `0 < d-(i-j) < d` otherwise. Both sides of
`ct(f* g) = ⟨coef f, coef g⟩` are bilinear, so this basis case gives the identity. -/

open Polynomial Matrix

namespace CALLA.LNP22

variable (q d : ℕ)

/-- `R_q = ℤ_q[X]/(X^d + 1)`. -/
abbrev Rq := AdjoinRoot (X ^ d + C (1 : ZMod q))

theorem monic_cyc [NeZero d] : (X ^ d + C (1 : ZMod q)).Monic := monic_X_pow_add_C _ (NeZero.ne d)

theorem natDegree_cyc [Fact (1 < q)] : (X ^ d + C (1 : ZMod q)).natDegree = d := natDegree_X_pow_add_C

/-- The power basis `ζ^i`, `i < d`. -/
noncomputable def basisRq [NeZero d] [Fact (1 < q)] : Module.Basis (Fin d) (ZMod q) (Rq q d) :=
  (AdjoinRoot.powerBasis' (monic_cyc q d)).basis.reindex (finCongr (natDegree_cyc q d))

section Root

variable {q d}

/-- The root `ζ` of `X^d + 1`. -/
noncomputable abbrev ζ : Rq q d := AdjoinRoot.root _

theorem basisRq_apply [NeZero d] [Fact (1 < q)] (i : Fin d) : basisRq q d i = ζ ^ (i : ℕ) := by
  simp [basisRq]

theorem ζ_pow_d : (ζ : Rq q d) ^ d = -1 := by
  have h := AdjoinRoot.eval₂_root (X ^ d + C (1 : ZMod q))
  simp only [eval₂_add, eval₂_X_pow, map_one, eval₂_one] at h
  exact eq_neg_of_add_eq_zero_left h

variable [NeZero d]

/-- `ζ⁻¹ = -ζ^{d-1}`. -/
noncomputable def ζinv : Rq q d := -ζ ^ (d - 1)

theorem ζinv_mul_ζ : (ζinv : Rq q d) * ζ = 1 := by
  rw [ζinv, neg_mul, ← pow_succ, Nat.sub_add_cancel (NeZero.pos d), ζ_pow_d, neg_neg]

theorem ζinv_pow_mul_ζ_pow (n : ℕ) : (ζinv : Rq q d) ^ n * ζ ^ n = 1 := by
  rw [← mul_pow, ζinv_mul_ζ, one_pow]

theorem ζinv_pow_d : (ζinv : Rq q d) ^ d = -1 := by
  have h := ζinv_pow_mul_ζ_pow (q := q) (d := d) d
  rw [ζ_pow_d, mul_neg_one, neg_eq_iff_eq_neg] at h
  exact h

/-- `ζ^{-t} = -ζ^{d-t}` for `t ≤ d`. -/
theorem ζinv_pow_eq (t : ℕ) (ht : t ≤ d) : (ζinv : Rq q d) ^ t = -ζ ^ (d - t) := by
  have h1 := ζinv_pow_mul_ζ_pow (q := q) (d := d) t
  have h2 : (-ζ ^ (d - t) : Rq q d) * ζ ^ t = 1 := by
    rw [neg_mul, ← pow_add, Nat.sub_add_cancel ht, ζ_pow_d, neg_neg]
  calc (ζinv : Rq q d) ^ t = ζinv ^ t * (ζ ^ t * (-ζ ^ (d - t))) := by
        rw [mul_comm (ζ ^ t), h2, mul_one]
    _ = -ζ ^ (d - t) := by rw [← mul_assoc, h1, one_mul]

/-- The conjugation as an algebra map: `ζ ↦ ζ⁻¹`. -/
noncomputable def starHom : Rq q d →ₐ[ZMod q] Rq q d :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId (ZMod q) (Rq q d)) ζinv (by
    simp only [eval₂_add, eval₂_X_pow, map_one, eval₂_one]
    rw [ζinv_pow_d, neg_add_cancel])

theorem starHom_ζ : starHom (ζ : Rq q d) = ζinv := AdjoinRoot.liftAlgHom_root _ _ _ _

theorem starHom_starHom : (starHom : Rq q d →ₐ[ZMod q] Rq q d).comp starHom = AlgHom.id _ _ := by
  apply AdjoinRoot.algHom_ext
  simp only [AlgHom.comp_apply, AlgHom.id_apply]
  change starHom (starHom ζ) = ζ
  rw [starHom_ζ, ζinv, map_neg, map_pow, starHom_ζ]
  -- `-(ζ⁻¹)^{d-1} = ζ`
  have h := ζinv_pow_eq (q := q) (d := d) (d - 1) (Nat.sub_le d 1)
  rw [h, Nat.sub_sub_self (NeZero.one_le), pow_one, neg_neg]

/-- The conjugation `*` of `R_q`. -/
noncomputable def starRq : Rq q d ≃ₐ[ZMod q] Rq q d :=
  AlgEquiv.ofAlgHom starHom starHom starHom_starHom starHom_starHom

theorem starRq_ζ_pow (i : ℕ) : starRq ((ζ : Rq q d) ^ i) = ζinv ^ i := by
  rw [map_pow]
  exact congrArg (· ^ i) starHom_ζ

/-- `ct(ζ^{-i} ζ^j) = δ_ij` for `i, j < d`. -/
theorem coef_starRq_mul_basis [Fact (1 < q)] (i j : Fin d) :
    (basisRq q d).equivFun (starRq (basisRq q d i) * basisRq q d j) 0 =
      if i = j then 1 else 0 := by
  rw [basisRq_apply, basisRq_apply, starRq_ζ_pow]
  rcases le_or_gt (i : ℕ) j with hij | hij
  · -- `ζ^{-i} ζ^j = ζ^{j-i}`
    have hlt : (j : ℕ) - i < d := lt_of_le_of_lt (Nat.sub_le _ _) j.2
    have e : (ζinv : Rq q d) ^ (i : ℕ) * ζ ^ (j : ℕ) = basisRq q d ⟨j - i, hlt⟩ := by
      rw [basisRq_apply]
      show _ = ζ ^ ((j : ℕ) - i)
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hij
      rw [hk, pow_add, ← mul_assoc, ζinv_pow_mul_ζ_pow, one_mul, Nat.add_sub_cancel_left]
    rw [e, Module.Basis.equivFun_self]
    by_cases h : i = j
    · subst h; simp
    · have h0 : (⟨(j : ℕ) - i, hlt⟩ : Fin d) ≠ 0 := by
        intro h'; apply h; ext; have := congrArg Fin.val h'; simp at this; omega
      simp [h, h0]
  · -- `ζ^{-i} ζ^j = ζ^{-(i-j)} = -ζ^{d-(i-j)}`
    have hlt : d - ((i : ℕ) - j) < d := by omega
    have e : (ζinv : Rq q d) ^ (i : ℕ) * ζ ^ (j : ℕ) = -basisRq q d ⟨d - (i - j), hlt⟩ := by
      rw [basisRq_apply]
      show _ = -ζ ^ (d - ((i : ℕ) - j))
      rw [← ζinv_pow_eq _ (by omega)]
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hij.le
      rw [hk, pow_add, mul_right_comm, ζinv_pow_mul_ζ_pow, one_mul, Nat.add_sub_cancel_left]
    rw [e, map_neg, Pi.neg_apply, Module.Basis.equivFun_self]
    have hne : i ≠ j := fun h => by subst h; omega
    have h0 : (⟨d - ((i : ℕ) - j), hlt⟩ : Fin d) ≠ 0 := by
      intro h'; have := congrArg Fin.val h'; simp at this; omega
    simp [hne, h0]

end Root

/-- `R_q = ℤ_q[X]/(X^d + 1)` as a `CTRing`. -/
noncomputable def negacyclic (q d : ℕ) [NeZero d] [Fact (1 < q)] : CTRing q d (Rq q d) where
  star := starRq
  star_star r := by
    change starHom (starHom r) = r
    rw [← AlgHom.comp_apply, starHom_starHom, AlgHom.id_apply]
  coef := (basisRq q d).equivFun
  ct_star_mul f g := by
    let B₁ : Rq q d →ₗ[ZMod q] Rq q d →ₗ[ZMod q] ZMod q :=
      LinearMap.mk₂ (ZMod q) (fun f g => (basisRq q d).equivFun (starRq f * g) 0)
        (fun f₁ f₂ g => by simp [add_mul]) (fun a f g => by simp)
        (fun f g₁ g₂ => by simp [mul_add]) (fun a f g => by simp)
    let B₂ : Rq q d →ₗ[ZMod q] Rq q d →ₗ[ZMod q] ZMod q :=
      LinearMap.mk₂ (ZMod q) (fun f g => (basisRq q d).equivFun f ⬝ᵥ (basisRq q d).equivFun g)
        (fun f₁ f₂ g => by simp [add_dotProduct]) (fun a f g => by simp [smul_dotProduct])
        (fun f g₁ g₂ => by simp [dotProduct_add]) (fun a f g => by simp [dotProduct_smul])
    have hB : B₁ = B₂ := LinearMap.ext_basis (basisRq q d) (basisRq q d) fun i j => by
      have hb : ∀ k, (basisRq q d).equivFun (basisRq q d k) = Pi.single k 1 := fun k =>
        funext fun l => by simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
      simp only [B₁, B₂, LinearMap.mk₂_apply, coef_starRq_mul_basis, hb, single_dotProduct,
        one_mul, Pi.single_apply]
    exact congrArg (fun B : Rq q d →ₗ[ZMod q] Rq q d →ₗ[ZMod q] ZMod q => B f g) hB

/-- `R_q` is finite: `coef` identifies it with `ℤ_q^d`. -/
noncomputable instance instFintypeRq (q d : ℕ) [NeZero d] [Fact (1 < q)] : Fintype (Rq q d) :=
  haveI : NeZero q := ⟨by have := (Fact.out : 1 < q); omega⟩
  Fintype.ofEquiv _ (negacyclic q d).coef.toEquiv.symm

/-- `#R_q = q^d`. -/
theorem card_Rq (q d : ℕ) [NeZero d] [Fact (1 < q)] : Fintype.card (Rq q d) = q ^ d := by
  haveI : NeZero q := ⟨by have := (Fact.out : 1 < q); omega⟩
  rw [Fintype.card_congr (negacyclic q d).coef.toEquiv, Fintype.card_fun, Fintype.card_fin,
    ZMod.card]

end CALLA.LNP22
