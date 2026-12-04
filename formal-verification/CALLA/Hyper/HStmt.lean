import CALLA.Hyper.HyperLNP22

/-! # HyperLNP22 statements without their table

The statements of HyperLNP22's adaptive zero-knowledge and of its non-interactive argument: an
`R_LU` statement whose table is fixed elsewhere (`HStmt`, `HStmt.luOf`), the lookup coins
(`LCoin`), and the condition that its `R_LNP22` part has a reference statement's projections,
norm data and slots (`Fits`). -/

namespace CALLA.Hyper

/-! ## Statements without their table -/

/-- **A statement without its table**: an `R_LU` statement whose table is fixed elsewhere, and the
public parameters `pp'` of the extended statement `x_0'`. -/
structure HStmt (R 𝔽 : Type) [CommRing R] [Field 𝔽] (q d κA m nr n n' s k N₀ M K N J : ℕ) where
  x0 : LNP22.Stmt R d κA m nr n s k N₀ M K
  proj : (Fin m ⊕ Fin n → Fin d → ZMod q) →ₗ[ZMod q] (Fin N → ZMod q)
  φ : Fin J → Fin N → ZMod q → 𝔽
  H : Fin J → 𝔽
  pp' : LNP22.PP R κA m nr (n + n') s k

/-- The lookup coins: the masks `r` of `ẑ`, and `(g₀, gs)` of the Libra mask `G = libra g₀ gs`. -/
abbrev LCoin (𝔽 : Type) (q μ κ D : ℕ) := ((Fin κ → Bool) → ZMod q) × 𝔽 × (Fin μ → Fin D → 𝔽)

section Stmt

variable {R 𝔽 : Type} [CommRing R] [Field 𝔽] {q d κA m nr n n' s k N₀ M K N J : ℕ}

/-- The `R_LU` statement over the table `tab`. -/
abbrev HStmt.luOf (tab : Finset (ZMod q)) (x : HStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) :
    LUStmt R 𝔽 q d κA m nr n s k N₀ M K N J :=
  ⟨x.x0, x.proj, tab, x.φ, x.H⟩

/-- **`x_0` fits `st₀`**: it has `st₀`'s projections, norm data and slots (and `st₀` may have other
widths `n₂`, `M₂`). -/
def Fits {n₂ M₂ : ℕ} (st₀ : LNP22.Stmt R d κA m nr n₂ s k N₀ M₂ K)
    (x0 : LNP22.Stmt R d κA m nr n s k N₀ M K) : Prop :=
  x0.mi = st₀.mi ∧ HEq x0.Pm st₀.Pm ∧ x0.bound = st₀.bound ∧ x0.pos = st₀.pos ∧ x0.σ = st₀.σ ∧
    x0.σρ = st₀.σρ ∧ x0.σi = st₀.σi

end Stmt

end CALLA.Hyper
