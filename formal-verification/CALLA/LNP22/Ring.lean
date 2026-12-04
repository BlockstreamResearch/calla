import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Data.ZMod.Basic

/-! # The ring of LNP22 (`sec:preliminaries`, `section:lnp22`)

LNP22 works in `R_q = ℤ_q[X]/(X^d + 1)`, and its protocol uses exactly four things about it: the
ring structure over `ℤ_q`, the conjugation `* : X ↦ X⁻¹` (an involutive automorphism), the
coefficient vector `coef`, and the identity `ct(f* g) = ⟨coef f, coef g⟩` relating the constant
coefficient of a product to the inner product of coefficient vectors (`eq:ct-inner-product`,
`subsec:ct-circuits`); `coef 1 = e₀` follows from it (`coef_one`).
`CTRing q d R` bundles these, and the protocol is stated over any such `R`. The instance for
`ℤ_q[X]/(X^d+1)` is in `CALLA.LNP22.Negacyclic`. -/

open Matrix

namespace CALLA.LNP22

/-- What LNP22 uses of its ring `R`: a conjugation `star`, the coefficient vector `coef`, and
`ct(star f * g) = coef f ⬝ᵥ coef g`. -/
structure CTRing (q d : ℕ) [NeZero d] (R : Type) [CommRing R] [Algebra (ZMod q) R] where
  /-- The conjugation `X ↦ X⁻¹`. -/
  star : R ≃ₐ[ZMod q] R
  star_star : ∀ r, star (star r) = r
  /-- The coefficient vector. -/
  coef : R ≃ₗ[ZMod q] (Fin d → ZMod q)
  /-- `ct(f* g) = ⟨coef f, coef g⟩`. -/
  ct_star_mul : ∀ f g, coef (star f * g) 0 = coef f ⬝ᵥ coef g

namespace CTRing

variable {q d : ℕ} [NeZero d] {R : Type} [CommRing R] [Algebra (ZMod q) R] (Rg : CTRing q d R)

/-- The constant coefficient `ct(r)`. -/
def ct (r : R) : ZMod q := Rg.coef r 0

/-- The monomial `X^e`, the ring element with the single coefficient `1` at position `e`. -/
def mono (e : Fin d) : R := Rg.coef.symm (Pi.single e 1)

/-- `1 = X^0`, from `ct(1* g) = ⟨coef 1, coef g⟩`. -/
theorem coef_one : Rg.coef 1 = Pi.single 0 1 := by
  funext k
  have h := Rg.ct_star_mul 1 (Rg.coef.symm (Pi.single k 1))
  rw [map_one, one_mul, LinearEquiv.apply_symm_apply, dotProduct_single, mul_one] at h
  rw [← h]
  simp [Pi.single_apply, eq_comm]

theorem ct_star_mul' (f g : R) : Rg.ct (Rg.star f * g) = Rg.coef f ⬝ᵥ Rg.coef g :=
  Rg.ct_star_mul f g

/-- `ct(X^{-e} g)` is the coefficient of `g` at `e`. -/
theorem ct_star_mono_mul (e : Fin d) (g : R) : Rg.ct (Rg.star (Rg.mono e) * g) = Rg.coef g e := by
  rw [ct_star_mul', mono, LinearEquiv.apply_symm_apply, single_dotProduct, one_mul]

theorem ct_add (r s : R) : Rg.ct (r + s) = Rg.ct r + Rg.ct s := by
  simp [ct]

theorem ct_sub (r s : R) : Rg.ct (r - s) = Rg.ct r - Rg.ct s := by
  simp [ct]

theorem ct_smul (a : ZMod q) (r : R) : Rg.ct (a • r) = a * Rg.ct r := by
  simp [ct]

theorem ct_sum {ι : Type} (s : Finset ι) (f : ι → R) :
    Rg.ct (∑ i ∈ s, f i) = ∑ i ∈ s, Rg.ct (f i) := by
  simp [ct]

theorem ct_one : Rg.ct 1 = 1 := by
  simp [ct, Rg.coef_one]

theorem ct_algebraMap (a : ZMod q) : Rg.ct (algebraMap (ZMod q) R a) = a := by
  rw [Algebra.algebraMap_eq_smul_one, ct_smul, ct_one, mul_one]

theorem ct_intCast (z : ℤ) : Rg.ct (z : R) = (z : ZMod q) := by
  rw [← map_intCast (algebraMap (ZMod q) R), ct_algebraMap]

/-- The conjugate of a vector, entrywise. -/
def vstar {ι : Type} (v : ι → R) : ι → R := fun i => Rg.star (v i)

theorem vstar_add {ι : Type} (v w : ι → R) : Rg.vstar (v + w) = Rg.vstar v + Rg.vstar w := by
  funext i; simp [vstar]

theorem vstar_smul_of_star_eq {ι : Type} (c : R) (hc : Rg.star c = c) (v : ι → R) :
    Rg.vstar (c • v) = c • Rg.vstar v := by
  funext i; simp [vstar, hc]

theorem vstar_neg {ι : Type} (v : ι → R) : Rg.vstar (-v) = -Rg.vstar v := by
  funext i; simp [vstar]

end CTRing

end CALLA.LNP22
