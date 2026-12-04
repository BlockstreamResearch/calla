import CALLA.LNP22.NIKS
import CALLA.Hyper.CA.KS
import CALLA.Hyper.HStmt

/-! # The parameters of one CA attempt and its honest messages

The parameter bundle of the CA protocol's one-attempt layer (`CNIParams`: the basis of `𝔽`, the
layout, the placement of the weights, LNP22's parameters for `x_0''` and the hash decoders), the
statements `x_0''(ζ, v, g, v_η)` (`CNIParams.cx0`) and the honest messages (`cη`, `cw`, `cz`, `cv`,
`cvη`). The law of the honest CA messages (`Hyper/CA/ZK.lean`) and the adaptive zero-knowledge of
one CA attempt (`Hyper/CA/ZKAdaptive.lean`, `ca_zk_adaptive`) are stated on them. -/

namespace CALLA.Hyper

open LNP22 MvPolynomial Finset Matrix CALLA.Arith

/-- The lookup and reduction challenges `(λ, ξ, ε, ξ_inv, (λ_bal, λ_inv))`. -/
abbrev LkCh (𝔽 : Type) [Field 𝔽] (J μ' μ'' : ℕ) :=
  (Fin J → 𝔽) × (Fin (μ' + μ'') → 𝔽) × 𝔽ˣ × (Fin μ' → 𝔽) × (Fin 2 → 𝔽)

/-- **The fixed parameters**: the basis of `𝔽`, the layout and slots `hp` (for round polynomials of
degree `#𝒯 + 2`), the placement `ηp` of the weights, LNP22's parameters for `x_0''`, and the
decoders of `(θ, τ, ψ)`, of the lookup and reduction challenges, and of each `ζ_j`. -/
structure CNIParams (Y 𝔽 : Type) [Field 𝔽] (q : ℕ) [NeZero q] [Algebra (ZMod q) 𝔽] (d : ℕ)
    [NeZero d] (n m L ℓ h μ' μ'' κ n' nη kF κA r s k : ℕ) where
  bF : Module.Basis (Fin kF) (ZMod q) 𝔽
  hp : HParams q d (μ' + μ'') κ (NCA n m L ℓ d) n' kF ((tabCA q ℓ).card + 2)
  ηp : (Fin μ' → Bool) × Fin kF ↪ Fin nη × Fin d
  pa : LNP22.NIParams Y (Rq q d) q d κA (mWCA n m d) r (0 + n' + nη) s k 0 (0 + (kF + kF) + kF) 0
  pre : Y → CAPre 𝔽 (256 / ℓ)
  lk : Y → (Fin (n * h) → 𝔽) × (Fin (μ' + μ'') → 𝔽) × 𝔽ˣ × (Fin μ' → 𝔽) × (Fin 2 → 𝔽)
  ζ : Y → 𝔽

section Params

variable {q d : ℕ} [NeZero d] [Fact q.Prime] {h : ℕ} {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽]
  {Y : Type} {n m L ℓ μ' μ'' κ n' nη kF κA r s k : ℕ}
  (cpa : CNIParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF κA r s k)

/-- The parameters' type. -/
abbrev CNIParams.PPC (_cpa : CNIParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF κA r s k) : Type :=
  FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d (CKParams q d κA (mWCA n m d) r s k n' nη)

/-- `caLUStmt`'s parameters: forget `pp''`. -/
abbrev CNIParams.πC (pp : cpa.PPC) :
    FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d (HLParams q d κA (mWCA n m d) r s k) :=
  (pp.1, pp.2.hl)

/-- The `R^LU_CA` statement of a CA statement. -/
noncomputable def CNIParams.cLU (pp : cpa.PPC) (x : CALLA.Stmt (Fin h → ZMod q)) :=
  caLUStmt (𝔽 := 𝔽) n m L ℓ (cpa.πC pp) x

/-- LNP22's statements at `x_0''`'s widths. -/
abbrev CNIParams.LSt (_cpa : CNIParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF κA r s k) : Type :=
  LNP22.Stmt (Rq q d) d κA (mWCA n m d) r (0 + n' + nη) s k 0 (0 + (kF + kF) + kF) 0

/-- **The parameters fit `st₀`**: the `R_LNP22` part `x_0` of `caLUStmt` has `st₀`'s projections,
norm data and slots. -/
def CNIParams.CFits (st₀ : cpa.LSt) (pp : cpa.PPC) (x : CALLA.Stmt (Fin h → ZMod q)) : Prop :=
  Fits st₀ (cpa.cLU pp x).x0

/-- **LNP22's statement `x_0''(ζ, v, g, v_η)`.** -/
noncomputable def CNIParams.cx0 (pp : cpa.PPC) (x : CALLA.Stmt (Fin h → ZMod q))
    (ζ : Fin (μ' + μ'') → 𝔽) (v g vη : 𝔽) :
    LNP22.Stmt (Rq q d) d κA (mWCA n m d) r (0 + n' + nη) s k 0 (0 + (kF + kF) + kF) 0 :=
  x0'' (negacyclic q d) cpa.bF cpa.ηp (cpa.cLU pp x) cpa.hp pp.2.key ζ v g vη

/-- The lookup coins, and the last-row weight `η_L`. -/
abbrev CNIParams.LC (_cpa : CNIParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF κA r s k) :=
  LCoin 𝔽 q (μ' + μ'') κ ((tabCA q ℓ).card + 2) × 𝔽

/-- The witnesses: the digits of the entries. -/
abbrev CNIParams.Wt (_cpa : CNIParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF κA r s k) :=
  List (EntryCA q d m ℓ (L / ℓ))

/-- **The honest weights** `(ψ − f(a_i))⁻¹`, with `η_L` at the last row. -/
noncomputable def CNIParams.cη (x : CALLA.Stmt (Fin h → ZMod q)) (w : cpa.Wt)
    (pr : CAPre 𝔽 (256 / ℓ)) (ηL : 𝔽) : (Fin μ' → Bool) → 𝔽 :=
  etaHon n (caDataL n x w).a pr.2.2 pr.1 ηL

/-- The extended witness `(x, (masks, G) ++ η)`. -/
noncomputable def CNIParams.cw (w : cpa.Wt) (lc : cpa.LC) (η : (Fin μ' → Bool) → 𝔽) :
    (Fin (mWCA n m d) → Rq q d) × (Fin (0 + n' + nη) → Rq q d) :=
  (encodeCA n m ℓ (L / ℓ) w, Fin.append
    (Fin.append Fin.elim0 (writeE (negacyclic q d) cpa.bF cpa.hp lc.1.1 lc.1.2.1 lc.1.2.2))
    (writeEta (negacyclic q d) cpa.bF cpa.ηp η))

/-- The digits `z` of a witness. -/
noncomputable def CNIParams.cz (pp : cpa.PPC) (x : CALLA.Stmt (Fin h → ZMod q)) (w : cpa.Wt) :
    Fin (NCA n m L ℓ d) → ZMod q :=
  zOf (negacyclic q d) (cpa.cLU pp x) (encodeCA n m ℓ (L / ℓ) w) Fin.elim0

/-- The honest `v = z̃(ζ)`. -/
noncomputable def CNIParams.cv (pp : cpa.PPC) (x : CALLA.Stmt (Fin h → ZMod q)) (w : cpa.Wt)
    (lc : cpa.LC) (ζ : Fin (μ' + μ'') → 𝔽) : 𝔽 :=
  eval ζ (cpa.hp.L.ztil (cpa.cz pp x w) lc.1.1 cpa.hp.α₀)

/-- The honest `v_η = η̃(ζ')`. -/
noncomputable def CNIParams.cvη (x : CALLA.Stmt (Fin h → ZMod q)) (w : cpa.Wt) (lc : cpa.LC)
    (pr : CAPre 𝔽 (256 / ℓ)) (ζ : Fin (μ' + μ'') → 𝔽) : 𝔽 :=
  eval (rowF ζ) (mle (cpa.cη x w pr lc.2))

end Params

end CALLA.Hyper
