import CALLA.CP.Lookup.Prot
import CALLA.Hyper.CA.KS

/-! # The CA argument over a commit-then-prove LNP22 (`fig:ca-protocol`, `app:ca-security`)

`fig:ca-protocol` with LNP22 as the black box of `section:lnp22` (`CPArg`), for `R^LU_CA` at
exactly `n` entries:

1. the prover commits to the limbs `x` (`t_A`);
2. `(γ, θ, τ)` is the hash of the early query `(𝕩, t_A)` (Lean's `ψ` is the paper's `γ`); if a
   weight `1/(γ − f_i)` is undefined, the attempt ends and the prover restarts with a fresh tape,
   so a fresh `t_A` (`caAtt`, `caRetry`);
3. the prover samples the masks of `ẑ`, the Libra mask `G` and the reserved weight, and commits to
   `m` holding them and the honest weights (`t_B`);
4. the challenge `(λ, ξ, ε, ξ_inv, (λ_bal, λ_inv))` is the hash of the challenge query
   `(𝕩, t_A, (γ, θ, τ), t_B, σ_G)`, and `ζ_j` that of the round query, which adds the challenge
   and the rounds so far (`pfx`): every challenge hashes the statement, the transcript so far and
   the earlier challenges (`fig:ca-protocol`'s caption; no `pp`, as the rest of the
   formalization);
5. the sum-check on `Q_CA + εG`, then `(y, y_η, g)`, and LNP22 proves `x_0''(ζ, y, g, y_η)` for
   `cm`.

The proof carries the challenges, which the verifier checks against `H`, as in the lookup
argument (`CP.luVerify`). The verifier runs LNP22's verifier first, then the outer checks
(`caOuter`).

**Restarts.** The tape is `Tape × (Fin T → Tape)`: the first attempt's and those of at most `T`
restarts, independent (`piD`). After `T` restarts the prover outputs `⊥` (`none`), which the
verifier rejects. The cap `T` is a modelling choice (design decision 7): completeness charges the
first attempt only. -/

namespace CALLA.CP

open Hyper LNP22 MvPolynomial OracleComp OracleSpec ENNReal CALLA.Arith

/-- **The law of `T` independent tapes**, one per restart. -/
noncomputable def piD {τ : Type} (D : PMF τ) : (T : ℕ) → PMF (Fin T → τ)
  | 0 => PMF.pure Fin.elim0
  | T + 1 => D.bind fun t => (piD D T).map (Fin.cons t)

/-- The CA challenge `(λ, ξ, ε, ξ_inv, (λ_bal, λ_inv))`. -/
abbrev CaCh (𝔽 : Type) [Field 𝔽] (n h μ' μ'' : ℕ) :=
  (Fin (n * h) → 𝔽) × (Fin (μ' + μ'') → 𝔽) × 𝔽ˣ × (Fin μ' → 𝔽) × (Fin 2 → 𝔽)

/-- The degree bound of the CA round polynomials, `#𝒯 + 2`. -/
abbrev DCA (q ℓ : ℕ) [NeZero q] : ℕ := (tabCA q ℓ).card + 2

/-- The lookup coins (the masks of `ẑ` and the Libra mask `G`) and the reserved weight. -/
abbrev CaLC (𝔽 : Type) (q μ κ D : ℕ) := LCoin 𝔽 q μ κ D × 𝔽

/-- **The CA argument's fixed parameters**: the basis of `𝔽`, the layout and slots `hp` (round
polynomials of degree `#𝒯 + 2`), the placement `ηp` of the weights, and the decoders of
`(θ, τ, ψ)`, of the challenge and of each `ζ_j`. -/
structure CaParams (Y 𝔽 : Type) [Field 𝔽] (q : ℕ) [NeZero q] [Algebra (ZMod q) 𝔽] (d : ℕ)
    [NeZero d] (n m L ℓ h μ' μ'' κ n' nη kF : ℕ) where
  bF : Module.Basis (Fin kF) (ZMod q) 𝔽
  hp : HParams q d (μ' + μ'') κ (NCA n m L ℓ d) n' kF (DCA q ℓ)
  ηp : (Fin μ' → Bool) × Fin kF ↪ Fin nη × Fin d
  pre : Y → CAPre 𝔽 (256 / ℓ)
  lk : Y → CaCh 𝔽 n h μ' μ''
  ζ : Y → 𝔽

/-- The CA argument's public parameters: `caLUStmt`'s, and the key of `x_0''`. -/
abbrev CaPP (q h d m n κA r s k n' nη : ℕ) :=
  FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d (CKParams q d κA (mWCA n m d) r s k n' nη)

/-- LNP22's statements in the CA argument, `x_0''`. -/
abbrev CaCns (q d n m κA r s k n' nη kF : ℕ) :=
  LNP22.Stmt (Rq q d) d κA (mWCA n m d) r (0 + n' + nη) s k 0 (0 + (kF + kF) + kF) 0

/-- The commit-then-prove LNP22 that the CA argument uses: the limbs `x`, the long message
`(masks, G) ++ η`, and the statements `x_0''`. -/
abbrev CaCP (q d n m h κA r s k n' nη kF : ℕ) (Wit' TA TB Pi X Y Tape S₁ S₂ : Type) :=
  CPArg (CaPP q h d m n κA r s k n' nη) (Fin (mWCA n m d) → Rq q d) (Fin (0 + n' + nη) → Rq q d)
    (CaCns q d n m κA r s k n' nη kF) Wit' TA TB Pi X Y Tape S₁ S₂

/-- **The outer hash inputs** (`fig:ca-protocol`): the statement and `t_A` (`none` for the early
query); then `(γ, θ, τ)`, `t_B` and `σ_G` (`none` for the challenge query); then the challenge and
the rounds so far (`pfx`). -/
abbrev CaIn (S TA TB 𝔽 Pre Ch : Type) (μ D : ℕ) :=
  S × TA × Option (Pre × TB × 𝔽 × Option (Ch × (Fin μ → Option ((Fin (D + 1) → 𝔽) × Option 𝔽))))

/-- **A CA proof**: `t_A`, `(γ, θ, τ)`, `t_B`, `σ_G`, the challenge, the round polynomials by
their coefficients and their challenges, `(y, y_η, g)`, and the rest of LNP22's proof. -/
structure CaProof (TA TB 𝔽 Pre Ch Pi : Type) (μ D : ℕ) where
  tA : TA
  pre : Pre
  tB : TB
  σG : 𝔽
  ch : Ch
  sc : Fin μ → Fin (D + 1) → 𝔽
  ζ : Fin μ → 𝔽
  v : 𝔽
  vη : 𝔽
  g : 𝔽
  πi : Pi

variable {X Y : Type} [DecidableEq X] [SampleableType Y]

section Arg

variable {q d : ℕ} [NeZero d] [Fact q.Prime] {h : ℕ} {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽]
  {n m L ℓ μ' μ'' κ n' nη kF κA r s k : ℕ} {Wit' TA TB Pi Tape S₁ S₂ : Type}
  (ca : CaParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF)

/-- `caLUStmt`'s parameters: forget the key. -/
abbrev πC (pp : CaPP q h d m n κA r s k n' nη) :
    FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d (HLParams q d κA (mWCA n m d) r s k) :=
  (pp.1, pp.2.hl)

/-- The `R^LU_CA` statement of a CA statement. -/
noncomputable def CaParams.cLU (_ca : CaParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF)
    (pp : CaPP q h d m n κA r s k n' nη)
    (x : CALLA.Stmt (Fin h → ZMod q)) :=
  caLUStmt (𝔽 := 𝔽) n m L ℓ (πC pp) x

/-- **LNP22's statement `x_0''(ζ, y, g, y_η)`**, with the key of `pp`. -/
noncomputable def CaParams.cx0 (pp : CaPP q h d m n κA r s k n' nη)
    (x : CALLA.Stmt (Fin h → ZMod q)) (ζ : Fin (μ' + μ'') → 𝔽) (v g vη : 𝔽) :
    CaCns q d n m κA r s k n' nη kF :=
  x0'' (negacyclic q d) ca.bF ca.ηp (ca.cLU pp x) ca.hp pp.2.key ζ v g vη

/-- **The honest weights** `1/(γ − f_i)`, with `η_L` at the reserved row. -/
noncomputable def CaParams.cη (_ca : CaParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF)
    (x : CALLA.Stmt (Fin h → ZMod q))
    (w : List (EntryCA q d m ℓ (L / ℓ))) (pr : CAPre 𝔽 (256 / ℓ)) (ηL : 𝔽) :
    (Fin μ' → Bool) → 𝔽 :=
  etaHon n (caDataL n x w).a pr.2.2 pr.1 ηL

/-- **The long message** `m`: the masks and `G` (`writeE`), then the weights (`writeEta`). -/
noncomputable def CaParams.cm (lc : CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) (η : (Fin μ' → Bool) → 𝔽) :
    Fin (0 + n' + nη) → Rq q d :=
  Fin.append (Fin.append Fin.elim0 (writeE (negacyclic q d) ca.bF ca.hp lc.1.1 lc.1.2.1 lc.1.2.2))
    (writeEta (negacyclic q d) ca.bF ca.ηp η)

/-- The digits `z` of a witness. -/
noncomputable def CaParams.cz (pp : CaPP q h d m n κA r s k n' nη)
    (x : CALLA.Stmt (Fin h → ZMod q)) (w : List (EntryCA q d m ℓ (L / ℓ))) :
    Fin (NCA n m L ℓ d) → ZMod q :=
  zOf (negacyclic q d) (ca.cLU pp x) (encodeCA n m ℓ (L / ℓ) w) Fin.elim0

/-- **The honest polynomial of the sum-check**, `Q_CA + εG`, at the challenges. -/
noncomputable def CaParams.cQ (pp : CaPP q h d m n κA r s k n' nη)
    (x : CALLA.Stmt (Fin h → ZMod q)) (w : List (EntryCA q d m ℓ (L / ℓ)))
    (lc : CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) (pr : CAPre 𝔽 (256 / ℓ)) (l : CaCh 𝔽 n h μ' μ'') :
    MvPolynomial (Fin (μ' + μ'')) 𝔽 :=
  Qca ca.hp.L (ca.cLU pp x).tab ca.hp.α₀ (ca.cz pp x w) lc.1.1 (ca.cLU pp x).φ lc.1.2.1
    lc.1.2.2 (sgnV fun i : Fin n => sgnAt x i) (entV n) (ca.cη x w pr lc.2)
    (evV (L / ℓ) (algebraMap (ZMod q) 𝔽 (2 ^ ℓ)) pr.2.1) (fpV (L / ℓ) pr.1) pr.2.2 l.1 l.2.1
    (l.2.2.1 : 𝔽) l.2.2.2.1 l.2.2.2.2

/-- The honest `y = z̃(ζ)`. -/
noncomputable def CaParams.cv (pp : CaPP q h d m n κA r s k n' nη)
    (x : CALLA.Stmt (Fin h → ZMod q)) (w : List (EntryCA q d m ℓ (L / ℓ)))
    (lc : CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) (ζ : Fin (μ' + μ'') → 𝔽) : 𝔽 :=
  eval ζ (ca.hp.L.ztil (ca.cz pp x w) lc.1.1 ca.hp.α₀)

/-- The honest `y_η = η̃(ζ')`. -/
noncomputable def CaParams.cvη (x : CALLA.Stmt (Fin h → ZMod q))
    (w : List (EntryCA q d m ℓ (L / ℓ))) (lc : CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))
    (pr : CAPre 𝔽 (256 / ℓ)) (ζ : Fin (μ' + μ'') → 𝔽) : 𝔽 :=
  eval (rowF ζ) (mle (ca.cη x w pr lc.2))

/-- The honest `g = G(ζ)`. -/
noncomputable def CaParams.cg (_ca : CaParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF)
    (lc : CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) (ζ : Fin (μ' + μ'') → 𝔽) :
    𝔽 :=
  eval ζ (libra lc.1.2.1 lc.1.2.2)

/-- The final check of `fig:ca-protocol` on a proof's messages: the sum-check rounds and
`g(ζ) + ε·g = u_μ` (`AcceptsCA`). -/
def CaParams.acc (pp : CaPP q h d m n κA r s k n' nη) (x : CALLA.Stmt (Fin h → ZMod q))
    (pr : CAPre 𝔽 (256 / ℓ)) (σG : 𝔽) (l : CaCh 𝔽 n h μ' μ'')
    (sc : Fin (μ' + μ'') → Fin (DCA q ℓ + 1) → 𝔽) (ζ : Fin (μ' + μ'') → 𝔽) (v vη g : 𝔽) : Prop :=
  AcceptsCA ca.hp.L (ca.cLU pp x).tab (ca.cLU pp x).φ (ca.cLU pp x).H σG
    (sgnV fun i : Fin n => sgnAt x i) (entV n)
    (evV (L / ℓ) (algebraMap (ZMod q) 𝔽 (2 ^ ℓ)) pr.2.1) (fpV (L / ℓ) pr.1) pr.2.2 l.1 l.2.1
    (l.2.2.1 : 𝔽) l.2.2.2.1 l.2.2.2.2 (scStrat sc) ζ v vη g

/-- The CA statements and witnesses. -/
abbrev CaSt (q d h m ℓ L : ℕ) :=
  CALLA.Stmt (Fin h → ZMod q) × List (EntryCA q d m ℓ (L / ℓ))

/-- The CA rounds' data: `σ_G`, the challenge, the round polynomials, the challenges `ζ`, and
`(y, y_η, g)`. -/
abbrev CaData (𝔽 Ch : Type) (μ D : ℕ) :=
  𝔽 × Ch × (Fin μ → Fin (D + 1) → 𝔽) × (Fin μ → 𝔽) × 𝔽 × 𝔽 × 𝔽

variable (cp : CaCP q d n m h κA r s k n' nη kF Wit' TA TB Pi X Y Tape S₁ S₂)
  (enc : CaIn (CALLA.Stmt (Fin h → ZMod q)) TA TB 𝔽 (CAPre 𝔽 (256 / ℓ)) (CaCh 𝔽 n h μ' μ'')
    (μ' + μ'') (DCA q ℓ) → X)
  [SampleableType (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))]

/-- **Stage `m`** of the honest prover without restarts: the early challenge from the query
`(𝕩, t_A)`, the lookup coins and the reserved weight, and `m` with the honest weights. It reads
the statement and witness of its state only. -/
noncomputable def caChB
    (σ : CaSt q d h m ℓ L × CAPre 𝔽 (256 / ℓ) × CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) (tA : TA) :
    OracleComp (spec X Y) ((Fin (0 + n' + nη) → Rq q d) ×
      (CaSt q d h m ℓ L × CAPre 𝔽 (256 / ℓ) × CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))) := do
  let yp ← FS.hashQ (enc (σ.1.1, tA, none))
  let lc ← $ᵗ (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))
  pure (ca.cm lc (ca.cη σ.1.1 σ.1.2 (ca.pre yp) lc.2), (σ.1, ca.pre yp, lc))

/-- **The CA rounds** of the honest prover, after `cm`: `σ_G`, the challenge query, the
sum-check on `Q_CA + εG`, `(y, y_η, g)`; it returns LNP22's statement `x_0''(ζ, y, g, y_η)` and
the data. -/
noncomputable def caChC (pp : CaPP q h d m n κA r s k n' nη)
    (σ : CaSt q d h m ℓ L × CAPre 𝔽 (256 / ℓ) × CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) (tA : TA)
    (tB : TB) :
    OracleComp (spec X Y) (CaCns q d n m κA r s k n' nη kF ×
      CaData 𝔽 (CaCh 𝔽 n h μ' μ'') (μ' + μ'') (DCA q ℓ)) := do
  let x := σ.1.1
  let w := σ.1.2
  let pr := σ.2.1
  let lc := σ.2.2
  let σG := hsum (libra lc.1.2.1 lc.1.2.2)
  let yl ← FS.hashQ (enc (x, tA, some (pr, tB, σG, none)))
  let ch := ca.lk yl
  let a ← scProve (honest (ca.cQ pp x w lc pr ch))
    (fun pf => enc (x, tA, some (pr, tB, σG, some (ch, pf)))) ca.ζ (μ' + μ'')
  let v := ca.cv pp x w lc a.2
  let vη := ca.cvη x w lc pr a.2
  let g := ca.cg lc a.2
  pure (ca.cx0 pp x a.2 v g vη, (σG, ch, a.1, a.2, v, vη, g))

/-- The CA proofs of the argument. -/
abbrev CaPf (TA TB 𝔽 Pi : Type) [Field 𝔽] (q n h ℓ μ' μ'' : ℕ) [NeZero q] :=
  CaProof TA TB 𝔽 (CAPre 𝔽 (256 / ℓ)) (CaCh 𝔽 n h μ' μ'') Pi (μ' + μ'') (DCA q ℓ)

open Classical in
/-- **One attempt** (`fig:ca-protocol`): commit to the limbs, hash the early query; if a weight
is undefined, end the attempt (`none`); else commit to `m`, run the CA rounds and LNP22's
prover. -/
noncomputable def caAtt (pp : CaPP q h d m n κA r s k n' nη) (x : CALLA.Stmt (Fin h → ZMod q))
    (w : List (EntryCA q d m ℓ (L / ℓ))) (t : Tape) :
    OracleComp (spec X Y) (Option (CaPf TA TB 𝔽 Pi q n h ℓ μ' μ'')) := do
  let c₁ := cp.commitA pp (encodeCA n m ℓ (L / ℓ) w) t
  let yp ← FS.hashQ (enc (x, c₁.1, none))
  if WeightsDefined (caDataL n x w) (ca.pre yp).2.2 (ca.pre yp).1 then
    let lc ← $ᵗ (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))
    let c₂ := cp.commitB pp c₁.2 (ca.cm lc (ca.cη x w (ca.pre yp) lc.2))
    let c ← caChC ca enc pp ((x, w), ca.pre yp, lc) c₁.1 c₂.1
    let πi ← cp.prove pp c₂.2 c.1
    pure (some ⟨c₁.1, ca.pre yp, c₂.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1,
      c.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2, πi⟩)
  else pure none

/-- **The restarts**: the attempts on the tapes `ts` in turn, until one ends with a proof; `⊥`
(`none`) if none does. -/
noncomputable def caRetry (pp : CaPP q h d m n κA r s k n' nη) (x : CALLA.Stmt (Fin h → ZMod q))
    (w : List (EntryCA q d m ℓ (L / ℓ))) :
    (T : ℕ) → (Fin T → Tape) → OracleComp (spec X Y) (Option (CaPf TA TB 𝔽 Pi q n h ℓ μ' μ''))
  | 0, _ => pure none
  | T + 1, ts => caAtt ca cp enc pp x w (ts 0) >>= fun o =>
      o.elim (caRetry pp x w T (Fin.tail ts)) fun π => pure (some π)

/-- **The honest prover** (`fig:ca-protocol`): the first attempt on the first tape, then at most
`T` restarts. -/
noncomputable def caProve (T : ℕ) (pp : CaPP q h d m n κA r s k n' nη)
    (x : CALLA.Stmt (Fin h → ZMod q)) (w : List (EntryCA q d m ℓ (L / ℓ)))
    (t : Tape × (Fin T → Tape)) :
    OracleComp (spec X Y) (Option (CaPf TA TB 𝔽 Pi q n h ℓ μ' μ'')) :=
  caAtt ca cp enc pp x w t.1 >>= fun o => o.elim (caRetry ca cp enc pp x w T t.2) fun π =>
    pure (some π)

open Classical in
/-- **The verifier's outer checks**: the statement has `n` entries, the carried challenges are the
hashes of their inputs, and the sum-check and the final check pass (`CaParams.acc`). -/
noncomputable def caOuter (pp : CaPP q h d m n κA r s k n' nη) (x : CALLA.Stmt (Fin h → ZMod q))
    (π : CaPf TA TB 𝔽 Pi q n h ℓ μ' μ'') : OracleComp (spec X Y) Bool := do
  let yp ← FS.hashQ (enc (x, π.tA, none))
  let yl ← FS.hashQ (enc (x, π.tA, some (π.pre, π.tB, π.σG, none)))
  let ys ← askAll (fun j => enc (x, π.tA, some (π.pre, π.tB, π.σG, some (π.ch, pfx π.sc π.ζ j))))
    (μ' + μ'')
  pure (decide (x.length = n ∧ ca.pre yp = π.pre ∧ ca.lk yl = π.ch ∧
    (∀ j, (ys j).map ca.ζ = some (π.ζ j)) ∧ ca.acc pp x π.pre π.σG π.ch π.sc π.ζ π.v π.vη π.g))

/-- **LNP22's statement for a CA proof**: `cm` and `x_0''(ζ, y, g, y_η)`; for `⊥`, default
commitments and `x_0''` at zeros (a dummy, which the outer checks reject anyway). -/
noncomputable def CaParams.caLSt [Inhabited TA] [Inhabited TB] (pp : CaPP q h d m n κA r s k n' nη)
    (x : CALLA.Stmt (Fin h → ZMod q)) (o : Option (CaPf TA TB 𝔽 Pi q n h ℓ μ' μ'')) :
    TA × TB × CaCns q d n m κA r s k n' nη kF :=
  o.elim (default, default, ca.cx0 pp x 0 0 0 0) fun π => (π.tA, π.tB, ca.cx0 pp x π.ζ π.v π.g π.vη)

/-- LNP22's proof in a CA proof (a default one for `⊥`). -/
def caPi [Inhabited Pi] (o : Option (CaPf TA TB 𝔽 Pi q n h ℓ μ' μ'')) : Pi :=
  o.elim default fun π => π.πi

/-- The outer checks of a CA proof; `⊥` fails them. -/
noncomputable def caOuterO (pp : CaPP q h d m n κA r s k n' nη)
    (x : CALLA.Stmt (Fin h → ZMod q)) (o : Option (CaPf TA TB 𝔽 Pi q n h ℓ μ' μ'')) :
    OracleComp (spec X Y) Bool :=
  o.elim (pure false) (caOuter ca enc pp x)

/-- **The verifier** (`fig:ca-protocol`): LNP22's verifier on `x_0''(ζ, y, g, y_η)` for `cm`, then
the outer checks (`caOuter`), so that the run up to LNP22's verdict is LNP22's
knowledge-soundness game. It rejects `⊥`, which fails the outer checks (LNP22's verifier then
runs on a dummy statement, which changes nothing). -/
noncomputable def caVerify [Inhabited TA] [Inhabited TB] [Inhabited Pi]
    (pp : CaPP q h d m n κA r s k n' nη) (x : CALLA.Stmt (Fin h → ZMod q))
    (o : Option (CaPf TA TB 𝔽 Pi q n h ℓ μ' μ'')) : OracleComp (spec X Y) Bool := do
  let ok ← cp.verify pp (ca.caLSt pp x o) (caPi o)
  let b ← caOuterO ca enc pp x o
  pure (b && ok)

/-- **The CA argument** for `R^LU_CA` at exactly `n` entries (`thm:ca-protocol`), with at most `T`
restarts. `R^LU_CA` has no norm constraints, so its honest pairs are its pairs. -/
noncomputable def caArg [Inhabited TA] [Inhabited TB] [Inhabited Pi] (ν T : ℕ) :
    TArgument (CaPP q h d m n κA r s k n' nη) (CALLA.Stmt (Fin h → ZMod q))
      (List (EntryCA q d m ℓ (L / ℓ))) (Option (CaPf TA TB 𝔽 Pi q n h ℓ μ' μ'')) X Y
      (Tape × (Fin T → Tape)) where
  R pp x w := x.length = n ∧ RCALU ν L m ℓ pp x w
  Rh pp x w := x.length = n ∧ RCALU ν L m ℓ pp x w
  Rh_sub _ _ _ h := h
  tapeD := cp.tapeD.bind fun t => (piD cp.tapeD T).map fun u => (t, u)
  prove pp x w t := caProve ca cp enc T pp x w t
  verify pp x o := caVerify ca cp enc pp x o

end Arg

end CALLA.CP
