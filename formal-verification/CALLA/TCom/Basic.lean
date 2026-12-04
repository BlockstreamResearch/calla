import CALLA.Core.Commitment

/-! # The truncated commitment `TCom` (`def:tcom`)

`TCom` is stated at the matrix level of `subsec:ct-circuits` and of the introduction: for binary
coefficient vectors `x` of the message and `ρ` of the randomness,
`TCom(x, ρ) = V_X x + V_ρ ρ ∈ ℤ_q^h`, with `V = [V_X ‖ V_ρ]` uniform. Only the coefficients that
may be nonzero are columns of `V`: the remaining coefficients of the paper's polynomials are zero
in every input and do not affect the commitment.

The public parameters also carry the parameters `P'` of the rest of the scheme, sampled
independently of `V` (`setup`). A message of any type `Msg` is committed through a binary
encoding `enc : Msg → Fin a → Bool`; the honest randomness is uniform over `{0,1}^n`, and every
binary randomness is a general one (`χ̄ = supp χ`, as in the confidential transaction
arithmetization). -/

open OracleComp OracleSpec ENNReal Matrix

namespace CALLA.TCom

variable {q : ℕ} [NeZero q]

/-- A binary vector as a vector over `ZMod q`. -/
def bin {ι : Type} (x : ι → Bool) : ι → ZMod q := fun j => if x j then 1 else 0

/-- Public parameters `(V_X, V_ρ, p)`: the matrix `V = [V_X ‖ V_ρ]` of `TCom` and the parameters
`p` of the rest of the scheme. -/
abbrev PP (q h a n : ℕ) (P' : Type) :=
  Matrix (Fin h) (Fin a) (ZMod q) × Matrix (Fin h) (Fin n) (ZMod q) × P'

/-- The setup: `V` uniform, independent of the parameters `p ← setup'` of the rest of the
scheme. -/
def setup (h a n : ℕ) {P' : Type} (setup' : ProbComp P') : ProbComp (PP q h a n P') := do
  let Vρ ← $ᵗ Matrix (Fin h) (Fin n) (ZMod q)
  let VX ← $ᵗ Matrix (Fin h) (Fin a) (ZMod q)
  let p ← setup'
  return (VX, Vρ, p)

variable {h a n : ℕ} {P' Msg : Type}

/-- `TCom(x, ρ) = V_X x + V_ρ ρ`. -/
def com (pp : PP q h a n P') (x : Fin a → Bool) (ρ : Fin n → Bool) : Fin h → ZMod q :=
  pp.1 *ᵥ bin x + pp.2.1 *ᵥ bin ρ

/-- `TCom` as a commitment scheme to messages in `ℳ = M`, encoded by `enc`. -/
def commitment (enc : Msg → Fin a → Bool) (M : Msg → Prop) :
    Commitment (PP q h a n P') Msg (Fin n → Bool) (Fin h → ZMod q) where
  M := M
  com pp m ρ := com pp (enc m) ρ
  χ := $ᵗ (Fin n → Bool)
  χbar _ := True
  supp_sub _ _ := trivial

end CALLA.TCom
