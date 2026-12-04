import CALLA.CP.CA.ZKLaw
import CALLA.CP.CA.KS

/-! # `thm:ca-protocol`, zero-knowledge (`app:ca-security`)

The simulator (`caSim`) is the paper's: it samples `t_A` uniformly, computes the early challenge
with `H`, samples `t_B` uniformly, then `σ_G` and the round polynomials as the sum-check simulator
does, computes the challenge and the rounds' challenges with `H`, samples `y` and `y_η` uniformly,
computes `g` from the final check, and runs LNP22's simulator on `x_0''`.

The proof follows `app:ca-security`: the games of `fig:zk-hybrids` for the lookup argument, with
a game added at each end.
- **The real game and `Game_0`** (`caG0`): the prover never restarts, and the game returns `0`
  unless every weight is defined at the first attempt (`Good`). They differ by at most
  `Pr[¬Good]` (`caNG`, the hiding game of `caGoodRed` with real commitments).
- **`Game_0 → Game_1`**: LNP22's proof simulated, `cp.zkAdv` of `caZKRed`.
- **`Game_1 → Game_2`**: `(t_A, t_B)` uniform, `cp.hideAdv` of `caHideRed`.
- **`Game_2 → Game_4`** (`caG4`, still guarded by `Good`): the CA messages simulated. Unless `𝒜`'s
  first stage cached a point with the uniform `t_A` (`Q₁/#𝔽`), the early query and the CA rounds
  are fresh; with defined weights the honest CA data has the simulator's law at a good `ζ`
  (`CaParams.datR_law_eq`), and a bad `ζ` costs `ε_mask`.
- **`Game_4` and the simulated game** differ by `Pr[¬Good]` with a uniform `t_A`, at most
  `Q₁/#𝔽 + n/#𝔽`; so is `Pr[¬Good]` with real commitments, up to `cp.hideAdv` of `caGoodRed`.

Adding up: `Adv_LNP22 + 2 Adv_MLWE + ε_mask + (2n + 3Q₁)/#𝔽`, the paper's bound with `n ≤ ν`
entries. -/

open OracleComp OracleSpec ENNReal

namespace CALLA.CP

open Hyper LNP22 MvPolynomial CALLA.Arith

/-- The zero-knowledge adversaries against the CA argument. -/
abbrev CaZKAdv (X Y TA TB 𝔽 Pi : Type) [Field 𝔽] (q h d m n κA r s k n' nη ℓ L μ' μ'' : ℕ)
    [NeZero q] :=
  CALLA.ZKAdv (CaPP q h d m n κA r s k n' nη) (CALLA.Stmt (Fin h → ZMod q))
    (List (EntryCA q d m ℓ (L / ℓ))) (Option (CaPf TA TB 𝔽 Pi q n h ℓ μ' μ'')) X Y

/-- A CA proof from `t_A`, `(θ, τ, ψ)`, `t_B`, the CA data and LNP22's proof. -/
def caMk {TA TB 𝔽 Pi Ch : Type} {ℓ μ D : ℕ} (tA : TA) (pr : CAPre 𝔽 (256 / ℓ)) (tB : TB)
    (dat : CaData 𝔽 Ch μ D) (πi : Pi) :
    CaProof TA TB 𝔽 (CAPre 𝔽 (256 / ℓ)) Ch Pi μ D :=
  ⟨tA, pr, tB, dat.1, dat.2.1, dat.2.2.1, dat.2.2.2.1, dat.2.2.2.2.1, dat.2.2.2.2.2.1,
    dat.2.2.2.2.2.2, πi⟩

variable {X Y : Type} [DecidableEq X] [SampleableType Y]

section Defs

variable {q d : ℕ} [NeZero d] [Fact q.Prime] {h : ℕ} {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽]
  {n m L ℓ μ' μ'' κ n' nη kF κA r s k : ℕ} {Wit' TA TB Pi Tape S₁ S₂ STape : Type}
  (ca : CaParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF)
  (cp : CaCP q d n m h κA r s k n' nη kF Wit' TA TB Pi X Y Tape S₁ S₂)
  (enc : CaIn (CALLA.Stmt (Fin h → ZMod q)) TA TB 𝔽 (CAPre 𝔽 (256 / ℓ)) (CaCh 𝔽 n h μ' μ'')
    (μ' + μ'') (DCA q ℓ) → X)

/-- The honest pairs of the CA argument: `n` entries and `R^LU_CA`. -/
def CaHonest (ν : ℕ) (pp : CaPP q h d m n κA r s k n' nη) (x : CALLA.Stmt (Fin h → ZMod q))
    (w : List (EntryCA q d m ℓ (L / ℓ))) : Prop :=
  x.length = n ∧ RCALU ν L m ℓ pp x w

variable (n) in
/-- **`Good`**: every weight is defined at `(θ, τ, ψ)`. -/
def CaGood (x : CALLA.Stmt (Fin h → ZMod q)) (w : List (EntryCA q d m ℓ (L / ℓ)))
    (pr : CAPre 𝔽 (256 / ℓ)) : Prop :=
  WeightsDefined (caDataL n x w) pr.2.2 pr.1

variable [Fintype 𝔽] [SampleableType 𝔽]

/-- **The simulator after `(t_A, (θ, τ, ψ), t_B)`**: uniform `σ_G` and higher coefficients; the
challenge and the rounds' challenges from `H`; uniform `y` and `y_η`; `g` from the final check;
LNP22's simulator on `x_0''(ζ, y, g, y_η)`. -/
noncomputable def caSimRest
    (sim : Sim (CaPP q h d m n κA r s k n' nη) TA TB (CaCns q d n m κA r s k n' nη kF) Pi X Y STape)
    (pp : CaPP q h d m n κA r s k n' nη) (x : CALLA.Stmt (Fin h → ZMod q)) (st : STape)
    (tA : TA) (tB : TB) (pr : CAPre 𝔽 (256 / ℓ)) :
    RO X Y (Option (CaPf TA TB 𝔽 Pi q n h ℓ μ' μ'')) := do
  let σa ← (liftM ($ᵗ (𝔽 × (Fin (μ' + μ'') → Fin (DCA q ℓ) → 𝔽)) :
    ProbComp (𝔽 × (Fin (μ' + μ'') → Fin (DCA q ℓ) → 𝔽))) : RO X Y _)
  let yl ← runRO (FS.hashQ (enc (x, tA, some (pr, tB, σa.1, none))))
  let ch := ca.lk yl
  let a ← runRO (scProve (simStrat (ca.u₀ pp x ch σa.1) σa.2)
    (fun pf => enc (x, tA, some (pr, tB, σa.1, some (ch, pf)))) ca.ζ (μ' + μ''))
  let v ← (liftM ($ᵗ 𝔽 : ProbComp 𝔽) : RO X Y 𝔽)
  let vη ← (liftM ($ᵗ 𝔽 : ProbComp 𝔽) : RO X Y 𝔽)
  let g := (finalClaim (ca.u₀ pp x ch σa.1) (simStrat (ca.u₀ pp x ch σa.1) σa.2) a.2 -
    ca.qcaOf pp x pr ch a.2 v vη) / (ch.2.2.1 : 𝔽)
  let πi ← sim.simP pp (tA, tB, ca.cx0 pp x a.2 v g vη) st
  pure (some (caMk tA pr tB (σa.1, ch, a.1, a.2, v, vη, g) πi))

variable [SampleableType TA] [SampleableType TB]

/-- **The simulator** (`app:ca-security`): uniform `t_A`, the early challenge from `H`, uniform
`t_B`, then `caSimRest`. It programs `H` only inside LNP22's simulator. -/
noncomputable def caSim
    (sim : Sim (CaPP q h d m n κA r s k n' nη) TA TB (CaCns q d n m κA r s k n' nη kF) Pi X Y
      STape) :
    TSimulator (CaPP q h d m n κA r s k n' nη) (CALLA.Stmt (Fin h → ZMod q))
      (Option (CaPf TA TB 𝔽 Pi q n h ℓ μ' μ'')) X Y STape :=
  fun pp x st => do
    let tA ← (liftM ($ᵗ TA : ProbComp TA) : RO X Y TA)
    let yp ← runRO (FS.hashQ (enc (x, tA, none)))
    let tB ← (liftM ($ᵗ TB : ProbComp TB) : RO X Y TB)
    caSimRest ca enc sim pp x st tA tB (ca.pre yp)

variable [SampleableType (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))]

/-- The CA prover's state with a default early challenge and coins. -/
noncomputable def caσ₀ : CAPre 𝔽 (256 / ℓ) × CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ) :=
  Classical.arbitrary _

open Classical in
/-- **LNP22's zero-knowledge adversary** (`Game_0 → Game_1`): it runs `𝒜`'s first stage, commits to
the limbs, hashes the early query, samples the coins and commits to `m`, runs the CA rounds (the
constraints are `x_0''`), and gives `𝒜` the CA proof around LNP22's proof if the pair is honest
and every weight is defined. -/
noncomputable def caZKRed (ν : ℕ)
    (B : CaZKAdv X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ L μ' μ'') :
    CP.ZKAdv (CaPP q h d m n κA r s k n' nη) (Fin (mWCA n m d) → Rq q d)
      (Fin (0 + n' + nη) → Rq q d) (CaCns q d n m κA r s k n' nη kF) TA TB Pi X Y where
  S₁ := CaPP q h d m n κA r s k n' nη ×
    (CaSt q d h m ℓ L × CAPre 𝔽 (256 / ℓ) × CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) × B.St
  S₂ := CaPP q h d m n κA r s k n' nη ×
    (CaSt q d h m ℓ L × CAPre 𝔽 (256 / ℓ) × CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) × B.St × TA
  S₃ := (CaPP q h d m n κA r s k n' nη ×
    (CaSt q d h m ℓ L × CAPre 𝔽 (256 / ℓ) × CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) × B.St × TA × TB) ×
    CaData 𝔽 (CaCh 𝔽 n h μ' μ'') (μ' + μ'') (DCA q ℓ)
  chooseA pp := do
    let o ← B.choose pp
    pure (encodeCA n m ℓ (L / ℓ) o.2.1, (pp, ((o.1, o.2.1), caσ₀), o.2.2))
  chooseB s₁ tA := do
    let b ← caChB ca enc s₁.2.1 tA
    pure (b.1, (s₁.1, b.2, s₁.2.2, tA))
  chooseC s₂ tB := do
    let c ← caChC ca enc s₂.1 s₂.2.1 s₂.2.2.2 tB
    pure (c.1, ((s₂.1, s₂.2.1, s₂.2.2.1, s₂.2.2.2, tB), c.2))
  guess s₃ πi :=
    if CaHonest ν s₃.1.1 s₃.1.2.1.1.1 s₃.1.2.1.1.2 ∧
        CaGood n s₃.1.2.1.1.1 s₃.1.2.1.1.2 s₃.1.2.1.2.1 then
      B.guess s₃.1.2.2.1 (some (caMk s₃.1.2.2.2.1 s₃.1.2.1.2.1 s₃.1.2.2.2.2 s₃.2 πi))
    else pure false

open Classical in
/-- **The adversary against hiding** (`Game_1 → Game_2`): as `caZKRed`, with LNP22's simulator (on
its own tape) in place of LNP22's prover. -/
noncomputable def caHideRed (ν : ℕ)
    (sim : Sim (CaPP q h d m n κA r s k n' nη) TA TB (CaCns q d n m κA r s k n' nη kF) Pi X Y
      STape)
    (B : CaZKAdv X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ L μ' μ'') :
    HideAdv (CaPP q h d m n κA r s k n' nη) (Fin (mWCA n m d) → Rq q d)
      (Fin (0 + n' + nη) → Rq q d) TA TB X Y where
  RT := STape
  tapeD := sim.tapeD
  S₁ := CaPP q h d m n κA r s k n' nη × STape ×
    (CaSt q d h m ℓ L × CAPre 𝔽 (256 / ℓ) × CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) × B.St
  S₂ := CaPP q h d m n κA r s k n' nη × STape ×
    (CaSt q d h m ℓ L × CAPre 𝔽 (256 / ℓ) × CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) × B.St × TA
  chooseA pp rt := do
    let o ← runRO (B.choose pp)
    pure (encodeCA n m ℓ (L / ℓ) o.2.1, (pp, rt, ((o.1, o.2.1), caσ₀), o.2.2))
  chooseB s₁ tA := do
    let b ← runRO (caChB ca enc s₁.2.2.1 tA)
    pure (b.1, (s₁.1, s₁.2.1, b.2, s₁.2.2.2, tA))
  guess s₂ tB :=
    if CaHonest ν s₂.1 s₂.2.2.1.1.1 s₂.2.2.1.1.2 ∧
        CaGood n s₂.2.2.1.1.1 s₂.2.2.1.1.2 s₂.2.2.1.2.1 then do
      let c ← runRO (caChC ca enc s₂.1 s₂.2.2.1 s₂.2.2.2.2 tB)
      let πi ← sim.simP s₂.1 (s₂.2.2.2.2, tB, c.1) s₂.2.1
      runRO (B.guess s₂.2.2.2.1 (some (caMk s₂.2.2.2.2 s₂.2.2.1.2.1 tB c.2 πi)))
    else pure false

open Classical in
/-- **The adversary against hiding that reads `¬Good`** (`app:ca-security`): it runs `𝒜`'s first
stage, commits to the limbs, hashes the early query, and outputs whether the pair is honest and
some weight is undefined. -/
noncomputable def caGoodRed (ν : ℕ)
    (B : CaZKAdv X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ L μ' μ'') :
    HideAdv (CaPP q h d m n κA r s k n' nη) (Fin (mWCA n m d) → Rq q d)
      (Fin (0 + n' + nη) → Rq q d) TA TB X Y where
  RT := Unit
  tapeD := PMF.pure ()
  S₁ := CaPP q h d m n κA r s k n' nη × CaSt q d h m ℓ L
  S₂ := Bool
  chooseA pp _ := do
    let o ← runRO (B.choose pp)
    pure (encodeCA n m ℓ (L / ℓ) o.2.1, (pp, (o.1, o.2.1)))
  chooseB s₁ tA := do
    let yp ← runRO (FS.hashQ (enc (s₁.2.1, tA, none)))
    pure (fun _ => 0, decide (CaHonest ν s₁.1 s₁.2.1 s₁.2.2 ∧
      ¬ CaGood (𝔽 := 𝔽) n s₁.2.1 s₁.2.2 (ca.pre yp)))
  guess s₂ _ := pure s₂

variable [Inhabited TA] [Inhabited TB] [Inhabited Pi]

open Classical in
/-- **`Game_0`** (`app:ca-security`): the real game without restarts, which returns `0` unless every
weight is defined at the first attempt. -/
noncomputable def caG0 (setup : ProbComp (CaPP q h d m n κA r s k n' nη)) (ν : ℕ)
    (B : CaZKAdv X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ L μ' μ'') (t : Tape) : ProbComp Bool :=
  game (do
    let pp ← (liftM setup : RO X Y _)
    let (x, w, st) ← runRO (B.choose pp)
    if CaHonest ν pp x w then do
      let o ← runRO (caAtt ca cp enc pp x w t)
      o.elim (pure false) fun π => runRO (B.guess st (some π))
    else pure false)

open Classical in
/-- **`Game_4`** (`app:ca-security`): the simulated game, which returns `0` unless every weight is
defined at the simulated `t_A`. -/
noncomputable def caG4 (setup : ProbComp (CaPP q h d m n κA r s k n' nη)) (ν : ℕ)
    (sim : Sim (CaPP q h d m n κA r s k n' nη) TA TB (CaCns q d n m κA r s k n' nη kF) Pi X Y
      STape)
    (B : CaZKAdv X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ L μ' μ'') (st₀ : STape) :
    ProbComp Bool :=
  game (do
    let pp ← (liftM setup : RO X Y _)
    let (x, w, st) ← runRO (B.choose pp)
    if CaHonest ν pp x w then do
      let tA ← (liftM ($ᵗ TA : ProbComp TA) : RO X Y TA)
      let yp ← runRO (FS.hashQ (enc (x, tA, none)))
      let tB ← (liftM ($ᵗ TB : ProbComp TB) : RO X Y TB)
      if CaGood n x w (ca.pre yp) then do
        let π ← caSimRest ca enc sim pp x st₀ tA tB (ca.pre yp)
        runRO (B.guess st π)
      else pure false
    else pure false)

end Defs

/-! ## The tails after the CA rounds -/

/-- Averages over two nested laws are an average over their bind. -/
theorem tsum_mul_pmfBind {α γ : Type} (p : PMF α) (K : α → PMF γ) (Φ : γ → ℝ≥0∞) :
    ∑' a, p a * ∑' c, (K a) c * Φ c = ∑' c, (p.bind K) c * Φ c := by
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun c => tsum_congr fun a => by ring

section Tails

variable {q d : ℕ} [NeZero d] [Fact q.Prime] {h : ℕ} {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽]
  [Fintype 𝔽] [SampleableType 𝔽] [Fintype Y] [Nonempty Y]
  {n m L ℓ μ' μ'' κ n' nη kF κA r s k : ℕ} {Wit' TA TB Pi STape : Type}
  (ca : CaParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF)
  (enc : CaIn (CALLA.Stmt (Fin h → ZMod q)) TA TB 𝔽 (CAPre 𝔽 (256 / ℓ)) (CaCh 𝔽 n h μ' μ'')
    (μ' + μ'') (DCA q ℓ) → X)

/-- **The continuation after the CA rounds**: LNP22's simulator on `x_0''`, then `𝒜`'s guess,
from the cache `c`. -/
noncomputable def caTailΨ
    (sim : Sim (CaPP q h d m n κA r s k n' nη) TA TB (CaCns q d n m κA r s k n' nη kF) Pi X Y
      STape)
    (B : CaZKAdv X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ L μ' μ'')
    (pp : CaPP q h d m n κA r s k n' nη) (x : CALLA.Stmt (Fin h → ZMod q)) (st : B.St)
    (rt : STape) (tA : TA) (pr : CAPre 𝔽 (256 / ℓ)) (tB : TB)
    (dat : CaData 𝔽 (CaCh 𝔽 n h μ' μ'') (μ' + μ'') (DCA q ℓ)) (c : (hSpec X Y).QueryCache) :
    ℝ≥0∞ :=
  Pr[= true | (do
    let πi ← sim.simP pp (tA, tB, ca.cx0 pp x dat.2.2.2.1 dat.2.2.2.2.1 dat.2.2.2.2.2.2
      dat.2.2.2.2.2.1) rt
    runRO (B.guess st (some (caMk tA pr tB dat πi)))).run' c]

/-- **The cache after the CA rounds of `dat`**, from `c₁`, with the answers `ylk` and `ys`. -/
noncomputable def caDatCache (x : CALLA.Stmt (Fin h → ZMod q)) (tA : TA) (pr : CAPre 𝔽 (256 / ℓ))
    (tB : TB) (c₁ : (hSpec X Y).QueryCache)
    (dat : CaData 𝔽 (CaCh 𝔽 n h μ' μ'') (μ' + μ'') (DCA q ℓ)) (ylk : Y)
    (ys : Fin (μ' + μ'') → Y) : (hSpec X Y).QueryCache :=
  cacheFrom (fun pf => enc (x, tA, some (pr, tB, dat.1, some (dat.2.1, pf)))) dat.2.2.1 dat.2.2.2.1
    ys (c₁.cacheQuery (enc (x, tA, some (pr, tB, dat.1, none))) ylk) (μ' + μ'')

/-- **The CA rounds of `t_A` are fresh** in the cache `c₁`: no challenge or round point with `t_A`
is cached. -/
def CaFresh (tA : TA) (c₁ : (hSpec X Y).QueryCache) : Prop :=
  ∀ a, a.2.1 = tA → a.2.2 ≠ none → c₁ (enc a) = none

omit [Fintype 𝔽] [SampleableType 𝔽] in
/-- **The real tail, with fresh rounds** (`Game_2`): the honest CA rounds for the coins `lc`,
LNP22's simulator and `𝒜`'s guess are `caTailΨ` on the honest data, averaged over the answers
drawn up front. -/
theorem caRealTail_eq (henc : Function.Injective enc)
    (sim : Sim (CaPP q h d m n κA r s k n' nη) TA TB (CaCns q d n m κA r s k n' nη kF) Pi X Y
      STape)
    (B : CaZKAdv X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ L μ' μ'')
    (pp : CaPP q h d m n κA r s k n' nη) (x : CALLA.Stmt (Fin h → ZMod q))
    (w : List (EntryCA q d m ℓ (L / ℓ))) (st : B.St) (rt : STape) (tA : TA)
    (pr : CAPre 𝔽 (256 / ℓ)) (tB : TB) (c₁ : (hSpec X Y).QueryCache) (hfr : CaFresh enc tA c₁)
    (lc : CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) :
    Pr[= true | (do
      let c ← runRO (caChC ca enc pp ((x, w), pr, lc) tA tB)
      let πi ← sim.simP pp (tA, tB, c.1) rt
      runRO (B.guess st (some (caMk tA pr tB c.2 πi)))).run' c₁] =
    ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] *
      ∑' ys, Pr[= ys | ($ᵗ (Fin (μ' + μ'') → Y) : ProbComp _)] *
        caTailΨ ca sim B pp x st rt tA pr tB
          (ca.datR pp x w lc pr (ca.lk ylk) fun i => ca.ζ (ys i))
          (caDatCache enc x tA pr tB c₁ (ca.datR pp x w lc pr (ca.lk ylk) fun i => ca.ζ (ys i))
            ylk ys) := by
  set σG := hsum (libra lc.1.2.1 lc.1.2.2)
  set Pf : CaCh 𝔽 n h μ' μ'' → Strategy 𝔽 (μ' + μ'') := fun ch => honest (ca.cQ pp x w lc pr ch)
  set chpt := enc (x, tA, some (pr, tB, σG, none))
  set rpt : CaCh 𝔽 n h μ' μ'' →
      (Fin (μ' + μ'') → Option ((Fin (DCA q ℓ + 1) → 𝔽) × Option 𝔽)) → X :=
    fun ch pf => enc (x, tA, some (pr, tB, σG, some (ch, pf)))
  have hfr' := rounds_fresh ca.lk chpt rpt Pf ca.ζ c₁ (hfr _ rfl (by simp))
    (fun ch pf => hfr _ rfl (by simp))
    (fun ch pf hh => by simpa [rpt, chpt] using henc hh)
    (fun ch pf pf' hh => by simpa [rpt] using henc hh)
  set post : Y × ((Fin (μ' + μ'') → Fin (DCA q ℓ + 1) → 𝔽) × (Fin (μ' + μ'') → 𝔽)) →
      CaCns q d n m κA r s k n' nη kF × CaData 𝔽 (CaCh 𝔽 n h μ' μ'') (μ' + μ'') (DCA q ℓ) :=
    fun z => (ca.cx0 pp x z.2.2 (ca.cv pp x w lc z.2.2) (ca.cg lc z.2.2) (ca.cvη x w lc pr z.2.2),
      (σG, ca.lk z.1, z.2.1, z.2.2, ca.cv pp x w lc z.2.2, ca.cvη x w lc pr z.2.2, ca.cg lc z.2.2))
  set Rd : OracleComp (spec X Y)
      (Y × ((Fin (μ' + μ'') → Fin (DCA q ℓ + 1) → 𝔽) × (Fin (μ' + μ'') → 𝔽))) :=
    do
      let ylk ← FS.hashQ chpt
      let a ← scProve (Pf (ca.lk ylk)) (rpt (ca.lk ylk)) ca.ζ (μ' + μ'')
      pure (ylk, a)
  have hC : caChC ca enc pp ((x, w), pr, lc) tA tB = Rd >>= fun z => pure (post z) := by
    simp only [caChC, Rd, bind_assoc, pure_bind]
    rfl
  set kf : CaCns q d n m κA r s k n' nη kF × CaData 𝔽 (CaCh 𝔽 n h μ' μ'') (μ' + μ'') (DCA q ℓ) →
      RO X Y Bool := fun c => do
    let πi ← sim.simP pp (tA, tB, c.1) rt
    runRO (B.guess st (some (caMk tA pr tB c.2 πi)))
  have hrun : ∀ c₂ : (hSpec X Y).QueryCache,
      (runRO (Rd >>= fun z => pure (post z)) >>= kf).run' c₂ =
        Prod.fst <$> ((runRO Rd).run c₂ >>= fun z => (kf (post z.1)).run z.2) := by
    intro c₂
    rw [StateT.run'_eq, StateT.run_bind, runRO_bind, StateT.run_bind, bind_assoc]
    simp [runRO_pure, StateT.run_pure]
  change Pr[= true | (runRO (caChC ca enc pp ((x, w), pr, lc) tA tB) >>= kf).run' c₁] = _
  rw [hC, hrun, probOutput_def, evalDist_map, evalDist_bind, hfr', ← evalDist_bind, ← evalDist_map,
    ← probOutput_def]
  simp only [bind_assoc, pure_bind, map_bind]
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun ylk => congrArg _ ?_
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun ys => congrArg _ ?_
  simp only [caTailΨ, StateT.run'_eq, scOf_full, ζOf_full, post, kf, CaParams.datR, caDatCache, Pf,
    rpt, chpt, σG]

omit [Fintype 𝔽] in
/-- **The simulator's tail, with fresh rounds** (`Game_4`): `caSimRest` and `𝒜`'s guess are
`caTailΨ` on the simulated data, averaged over `σ_G`, the higher coefficients, the answers, `y`
and `y_η`. -/
theorem caSimTail_eq (henc : Function.Injective enc)
    (sim : Sim (CaPP q h d m n κA r s k n' nη) TA TB (CaCns q d n m κA r s k n' nη kF) Pi X Y
      STape)
    (B : CaZKAdv X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ L μ' μ'')
    (pp : CaPP q h d m n κA r s k n' nη) (x : CALLA.Stmt (Fin h → ZMod q)) (st : B.St)
    (rt : STape) (tA : TA) (tB : TB) (pr : CAPre 𝔽 (256 / ℓ)) (c₁ : (hSpec X Y).QueryCache)
    (hfr : CaFresh enc tA c₁) :
    Pr[= true | (caSimRest ca enc sim pp x rt tA tB pr >>= fun π => runRO (B.guess st π)).run' c₁] =
    ∑' σa, Pr[= σa | ($ᵗ (𝔽 × (Fin (μ' + μ'') → Fin (DCA q ℓ) → 𝔽)) : ProbComp _)] *
      ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] *
        ∑' ys, Pr[= ys | ($ᵗ (Fin (μ' + μ'') → Y) : ProbComp _)] *
          ∑' v, Pr[= v | ($ᵗ 𝔽 : ProbComp 𝔽)] * ∑' vη, Pr[= vη | ($ᵗ 𝔽 : ProbComp 𝔽)] *
            caTailΨ ca sim B pp x st rt tA pr tB
              (ca.datS pp x pr σa v vη (ca.lk ylk) fun i => ca.ζ (ys i))
              (caDatCache enc x tA pr tB c₁
                (ca.datS pp x pr σa v vη (ca.lk ylk) fun i => ca.ζ (ys i))
                ylk ys) := by
  simp only [caSimRest, bind_assoc]
  rw [StateT.run'_eq, StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc]
  simp only [pure_bind, map_bind]
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun σa => congrArg _ ?_
  rw [← StateT.run'_eq]
  set Pf : CaCh 𝔽 n h μ' μ'' → Strategy 𝔽 (μ' + μ'') :=
    fun ch => simStrat (ca.u₀ pp x ch σa.1) σa.2 with hPf
  set chpt := enc (x, tA, some (pr, tB, σa.1, none))
  set rpt : CaCh 𝔽 n h μ' μ'' →
      (Fin (μ' + μ'') → Option ((Fin (DCA q ℓ + 1) → 𝔽) × Option 𝔽)) → X :=
    fun ch pf => enc (x, tA, some (pr, tB, σa.1, some (ch, pf)))
  refine (probOutput_rounds_fresh ca.lk chpt rpt Pf ca.ζ c₁ (hfr _ rfl (by simp))
    (fun ch pf => hfr _ rfl (by simp))
    (fun ch pf hh => by simpa [rpt, chpt] using henc hh)
    (fun ch pf pf' hh => by simpa [rpt] using henc hh)
    (fun z => do
      let v ← (liftM ($ᵗ 𝔽 : ProbComp 𝔽) : RO X Y 𝔽)
      let vη ← (liftM ($ᵗ 𝔽 : ProbComp 𝔽) : RO X Y 𝔽)
      let πi ← sim.simP pp (tA, tB, ca.cx0 pp x z.2.2 v
        ((finalClaim (ca.u₀ pp x (ca.lk z.1) σa.1) (Pf (ca.lk z.1)) z.2.2 -
          ca.qcaOf pp x pr (ca.lk z.1) z.2.2 v vη) / ((ca.lk z.1).2.2.1 : 𝔽)) vη) rt
      runRO (B.guess st (some (caMk tA pr tB (σa.1, ca.lk z.1, z.2.1, z.2.2, v, vη,
        (finalClaim (ca.u₀ pp x (ca.lk z.1) σa.1) (Pf (ca.lk z.1)) z.2.2 -
          ca.qcaOf pp x pr (ca.lk z.1) z.2.2 v vη) / ((ca.lk z.1).2.2.1 : 𝔽)) πi))))).trans ?_
  refine tsum_congr fun ylk => congrArg _ ?_
  refine tsum_congr fun ys => congrArg _ ?_
  rw [StateT.run'_eq, StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc]
  simp only [pure_bind, map_bind]
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun v => congrArg _ ?_
  rw [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc]
  simp only [pure_bind, map_bind]
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun vη => congrArg _ ?_
  simp only [caTailΨ, StateT.run'_eq, scOf_full, ζOf_full, CaParams.datS, caDatCache, Pf, rpt, chpt]

omit [DecidableEq X] in
/-- **The real and simulated CA tails are `ε_mask`-close** (`Game_2 → Game_4`), for any
continuation `Φ ≤ 1` of the CA data and the answers, when the pair is honest and every weight is
defined: at a good `ζ` the data have one law (`CaParams.datR_law_eq`); `ζ` is uniform (`hζU`) and
bad with probability at most `ε_mask`. -/
theorem caTails_close [DecidableEq 𝔽] {ν : ℕ}
    (Sh : CAShape n m (L / ℓ) (256 / ℓ) (d / ℓ) μ' μ'' κ) (hℓd : ℓ ∣ d) (hd : d ∣ 256)
    (hL : L ≤ d) (hL' : ca.hp.L = caLayout Sh) (hα₀ : ca.hp.α₀ ∈ tabCA q ℓ) (h2 : (2 : 𝔽) ≠ 0)
    (pp : CaPP q h d m n κA r s k n' nη) (x : CALLA.Stmt (Fin h → ZMod q))
    (w : List (EntryCA q d m ℓ (L / ℓ))) (hx : x.length = n) (hR : RCALU ν L m ℓ pp x w)
    (pr : CAPre 𝔽 (256 / ℓ)) (hW : WeightsDefined (caDataL n x w) pr.2.2 pr.1)
    (hζU : (PMF.uniformOfFintype Y).map ca.ζ = PMF.uniformOfFintype 𝔽)
    [SampleableType (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))]
    (Φ : Y → (Fin (μ' + μ'') → Y) → CaData 𝔽 (CaCh 𝔽 n h μ' μ'') (μ' + μ'') (DCA q ℓ) → ℝ≥0∞)
    (hΦ : ∀ ylk ys dat, Φ ylk ys dat ≤ 1) :
    (∑' lc, Pr[= lc | ($ᵗ (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) : ProbComp _)] *
        ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] *
          ∑' ys, Pr[= ys | ($ᵗ (Fin (μ' + μ'') → Y) : ProbComp _)] *
            Φ ylk ys (ca.datR pp x w lc pr (ca.lk ylk) fun i => ca.ζ (ys i))) ≤
      (∑' σa, Pr[= σa | ($ᵗ (𝔽 × (Fin (μ' + μ'') → Fin (DCA q ℓ) → 𝔽)) : ProbComp _)] *
        ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] *
          ∑' ys, Pr[= ys | ($ᵗ (Fin (μ' + μ'') → Y) : ProbComp _)] *
            ∑' v, Pr[= v | ($ᵗ 𝔽 : ProbComp 𝔽)] * ∑' vη, Pr[= vη | ($ᵗ 𝔽 : ProbComp 𝔽)] *
              Φ ylk ys (ca.datS pp x pr σa v vη (ca.lk ylk) fun i => ca.ζ (ys i))) +
        εMask (μ' + μ'') κ kF q 𝔽 ∧
    (∑' σa, Pr[= σa | ($ᵗ (𝔽 × (Fin (μ' + μ'') → Fin (DCA q ℓ) → 𝔽)) : ProbComp _)] *
        ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] *
          ∑' ys, Pr[= ys | ($ᵗ (Fin (μ' + μ'') → Y) : ProbComp _)] *
            ∑' v, Pr[= v | ($ᵗ 𝔽 : ProbComp 𝔽)] * ∑' vη, Pr[= vη | ($ᵗ 𝔽 : ProbComp 𝔽)] *
              Φ ylk ys (ca.datS pp x pr σa v vη (ca.lk ylk) fun i => ca.ζ (ys i))) ≤
      (∑' lc, Pr[= lc | ($ᵗ (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) : ProbComp _)] *
        ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] *
          ∑' ys, Pr[= ys | ($ᵗ (Fin (μ' + μ'') → Y) : ProbComp _)] *
            Φ ylk ys (ca.datR pp x w lc pr (ca.lk ylk) fun i => ca.ζ (ys i))) +
        εMask (μ' + μ'') κ kF q 𝔽 := by
  classical
  set A : Y → (Fin (μ' + μ'') → Y) → ℝ≥0∞ := fun ylk ys =>
    ∑' lc, Pr[= lc | ($ᵗ (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) : ProbComp _)] *
      Φ ylk ys (ca.datR pp x w lc pr (ca.lk ylk) fun i => ca.ζ (ys i)) with hAdef
  set Bv : Y → (Fin (μ' + μ'') → Y) → ℝ≥0∞ := fun ylk ys =>
    ∑' σa, Pr[= σa | ($ᵗ (𝔽 × (Fin (μ' + μ'') → Fin (DCA q ℓ) → 𝔽)) : ProbComp _)] *
      ∑' v, Pr[= v | ($ᵗ 𝔽 : ProbComp 𝔽)] * ∑' vη, Pr[= vη | ($ᵗ 𝔽 : ProbComp 𝔽)] *
        Φ ylk ys (ca.datS pp x pr σa v vη (ca.lk ylk) fun i => ca.ζ (ys i)) with hBdef
  set I : (Fin (μ' + μ'') → Y) → ℝ≥0∞ := fun ys =>
    if ca.hp.L.Good q (fun i => ca.ζ (ys i)) then 0 else 1 with hIdef
  have hAB : ∀ ylk ys, A ylk ys ≤ Bv ylk ys + I ys ∧ Bv ylk ys ≤ A ylk ys + I ys := by
    intro ylk ys
    by_cases hg : ca.hp.L.Good q (fun i => ca.ζ (ys i))
    · have hEq : A ylk ys = Bv ylk ys := by
        have hA' : A ylk ys = ∑' z, ((PMF.uniformOfFintype (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))).map
            fun lc => ca.datR pp x w lc pr (ca.lk ylk) fun i => ca.ζ (ys i)) z * Φ ylk ys z := by
          simp only [hAdef, probOutput_uniform_eq]
          exact tsum_mul_comp _ _ _
        have hB' : Bv ylk ys = ∑' z, ((PMF.uniformOfFintype
            (𝔽 × (Fin (μ' + μ'') → Fin (DCA q ℓ) → 𝔽))).bind fun σa =>
              (PMF.uniformOfFintype 𝔽).bind fun v => (PMF.uniformOfFintype 𝔽).map fun vη =>
                ca.datS pp x pr σa v vη (ca.lk ylk) fun i => ca.ζ (ys i)) z * Φ ylk ys z := by
          simp only [hBdef, probOutput_uniform_eq]
          rw [← tsum_mul_pmfBind]
          refine tsum_congr fun σa => congrArg _ ?_
          rw [← tsum_mul_pmfBind]
          refine tsum_congr fun v => congrArg _ ?_
          exact tsum_mul_comp _ _ _
        rw [hA', hB', ca.datR_law_eq Sh hℓd hd hL hL' hα₀ h2 pp x w hx hR pr hW _ hg]
      simp [hIdef, hg, hEq]
    · have hA1 : A ylk ys ≤ 1 := tsum_prob_mul_le_one _ _ fun _ => hΦ _ _ _
      have hB1 : Bv ylk ys ≤ 1 := tsum_prob_mul_le_one _ _ fun _ =>
        tsum_prob_mul_le_one _ _ fun _ => tsum_prob_mul_le_one _ _ fun _ => hΦ _ _ _
      simp only [hIdef, hg, if_false]
      exact ⟨hA1.trans le_add_self, hB1.trans le_add_self⟩
  have hbad : ∑' ys, Pr[= ys | ($ᵗ (Fin (μ' + μ'') → Y) : ProbComp _)] * I ys ≤
      εMask (μ' + μ'') κ kF q 𝔽 := by
    have hk : Module.finrank (ZMod q) 𝔽 = kF := by
      rw [Module.finrank_eq_card_basis ca.bF, Fintype.card_fin]
    calc ∑' ys, Pr[= ys | ($ᵗ (Fin (μ' + μ'') → Y) : ProbComp _)] * I ys
        = Pr[fun ys : Fin (μ' + μ'') → Y => ¬ ca.hp.L.Good q (fun i => ca.ζ (ys i)) |
            ($ᵗ (Fin (μ' + μ'') → Y) : ProbComp _)] := by
          rw [probEvent_eq_tsum_ite]
          refine tsum_congr fun ys => ?_
          by_cases hg : ca.hp.L.Good q (fun i => ca.ζ (ys i)) <;> simp [hIdef, hg]
      _ = (PMF.uniformOfFintype (Fin (μ' + μ'') → 𝔽)).toOuterMeasure {ζ | ¬ ca.hp.L.Good q ζ} := by
          rw [LNP22.probEvent_uniform, ← uniform_map_coord ca.ζ hζU, PMF.toOuterMeasure_map_apply]
          rfl
      _ ≤ ((μ' + μ'' - κ : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 +
            ((2 * q ^ (kF - 2) : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ κ :=
          ca.hp.L.prob_not_good_le hk
      _ ≤ εMask (μ' + μ'') κ kF q 𝔽 := by
          unfold εMask
          gcongr
          exact_mod_cast Nat.sub_le (μ' + μ'') κ
  have hreal : (∑' lc, Pr[= lc | ($ᵗ (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) : ProbComp _)] *
      ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] *
        ∑' ys, Pr[= ys | ($ᵗ (Fin (μ' + μ'') → Y) : ProbComp _)] *
          Φ ylk ys (ca.datR pp x w lc pr (ca.lk ylk) fun i => ca.ζ (ys i))) =
      ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] *
        ∑' ys, Pr[= ys | ($ᵗ (Fin (μ' + μ'') → Y) : ProbComp _)] * A ylk ys :=
    tsum3_comm _ _ _ _
  have hsim : (∑' σa, Pr[= σa | ($ᵗ (𝔽 × (Fin (μ' + μ'') → Fin (DCA q ℓ) → 𝔽)) : ProbComp _)] *
      ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] *
        ∑' ys, Pr[= ys | ($ᵗ (Fin (μ' + μ'') → Y) : ProbComp _)] *
          ∑' v, Pr[= v | ($ᵗ 𝔽 : ProbComp 𝔽)] * ∑' vη, Pr[= vη | ($ᵗ 𝔽 : ProbComp 𝔽)] *
            Φ ylk ys (ca.datS pp x pr σa v vη (ca.lk ylk) fun i => ca.ζ (ys i))) =
      ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] *
        ∑' ys, Pr[= ys | ($ᵗ (Fin (μ' + μ'') → Y) : ProbComp _)] * Bv ylk ys :=
    tsum3_comm _ _ _ _
  have hstep : ∀ F G : Y → (Fin (μ' + μ'') → Y) → ℝ≥0∞, (∀ ylk ys, F ylk ys ≤ G ylk ys + I ys) →
      ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] *
        ∑' ys, Pr[= ys | ($ᵗ (Fin (μ' + μ'') → Y) : ProbComp _)] * F ylk ys ≤
      ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] *
        ∑' ys, Pr[= ys | ($ᵗ (Fin (μ' + μ'') → Y) : ProbComp _)] * G ylk ys +
        εMask (μ' + μ'') κ kF q 𝔽 := by
    intro F G hFG
    calc _ ≤ ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] *
          (∑' ys, Pr[= ys | ($ᵗ (Fin (μ' + μ'') → Y) : ProbComp _)] * G ylk ys +
            ∑' ys, Pr[= ys | ($ᵗ (Fin (μ' + μ'') → Y) : ProbComp _)] * I ys) :=
          ENNReal.tsum_le_tsum fun ylk => mul_le_mul' le_rfl (by
            rw [← ENNReal.tsum_add]
            exact ENNReal.tsum_le_tsum fun ys => by
              rw [← mul_add]; exact mul_le_mul' le_rfl (hFG _ _))
      _ = _ + ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] *
            ∑' ys, Pr[= ys | ($ᵗ (Fin (μ' + μ'') → Y) : ProbComp _)] * I ys := by
          simp_rw [mul_add]; rw [ENNReal.tsum_add]
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          rw [ENNReal.tsum_mul_right]
          exact (mul_le_of_le_one_left' tsum_probOutput_le_one).trans hbad
  rw [hreal, hsim]
  exact ⟨hstep A Bv fun ylk ys => (hAB ylk ys).1, hstep Bv A fun ylk ys => (hAB ylk ys).2⟩

end Tails

/-! ## One prefix: the early query, `Game_2 → Game_4`, and `¬Good` -/

section Prefix

variable {q d : ℕ} [NeZero d] [Fact q.Prime] {h : ℕ} {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽]
  [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽] [Fintype Y] [Nonempty Y]
  {n m L ℓ μ' μ'' κ n' nη kF κA r s k : ℕ} {Wit' TA TB Pi STape : Type}
  [SampleableType TA] [SampleableType TB]
  (ca : CaParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF)
  (enc : CaIn (CALLA.Stmt (Fin h → ZMod q)) TA TB 𝔽 (CAPre 𝔽 (256 / ℓ)) (CaCh 𝔽 n h μ' μ'')
    (μ' + μ'') (DCA q ℓ) → X)

/-- `t_A` is **bad** for the cache `c₀`: some cached point contains it. -/
def CaBadTA (c₀ : (hSpec X Y).QueryCache) (tA : TA) : Prop :=
  ∃ p, c₀ p ≠ none ∧ caPtA enc (some tA) p

omit [Fintype Y] [Nonempty Y] [SampleableType Y] [NeZero d] [DecidableEq 𝔽]
  [SampleableType 𝔽] [SampleableType TB] [Algebra (ZMod q) 𝔽] in
/-- **The bad event** (`app:ca-security`): a uniform `t_A` is in some point of a cache with at most
`Q₁` points with probability at most `Q₁/#𝔽`. -/
theorem ca_prob_bad_le (henc : Function.Injective enc)
    (hTA : ∀ t : TA, Pr[= t | ($ᵗ TA : ProbComp TA)] ≤ (Fintype.card 𝔽 : ℝ≥0∞)⁻¹) (Q₁ : ℕ)
    (c₀ : (hSpec X Y).QueryCache) (L₀ : List X) (hL : L₀.length ≤ Q₁)
    (hc : ∀ p, c₀ p ≠ none → p ∈ L₀) :
    Pr[fun tA => CaBadTA enc c₀ tA | ($ᵗ TA : ProbComp TA)] ≤
      Q₁ * (Fintype.card 𝔽 : ℝ≥0∞)⁻¹ := by
  classical
  calc _ ≤ Pr[fun tA => ∃ p ∈ L₀.toFinset, caPtA enc (some tA) p | ($ᵗ TA : ProbComp TA)] :=
        probEvent_mono fun tA _ ⟨p, hp, hpt⟩ => ⟨p, List.mem_toFinset.mpr (hc p hp), hpt⟩
    _ ≤ ∑ p ∈ L₀.toFinset, Pr[fun tA => caPtA enc (some tA) p | ($ᵗ TA : ProbComp TA)] :=
        probEvent_exists_finset_le_sum _ _ _
    _ ≤ ∑ _p ∈ L₀.toFinset, (Fintype.card 𝔽 : ℝ≥0∞)⁻¹ := Finset.sum_le_sum fun p _ => by
        by_cases hh : ∃ a, enc a = p
        · obtain ⟨a₀, ha₀⟩ := hh
          calc _ ≤ Pr[fun tA => tA = a₀.2.1 | ($ᵗ TA : ProbComp TA)] :=
                probEvent_mono fun tA _ ⟨tA', a, htA, ha, hat⟩ => by
                  obtain rfl := Option.some_injective _ htA
                  obtain rfl := henc (ha.trans ha₀.symm)
                  exact hat.symm
            _ = Pr[= a₀.2.1 | ($ᵗ TA : ProbComp TA)] := probEvent_eq_eq_probOutput _ _
            _ ≤ _ := hTA _
        · refine le_trans (le_of_eq (probEvent_eq_zero fun tA _ ⟨_, a, _, ha, _⟩ =>
            hh ⟨a, ha⟩)) zero_le
    _ ≤ Q₁ * (Fintype.card 𝔽 : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast (List.toFinset_card_le L₀).trans hL

omit [Fintype Y] [Nonempty Y] [NeZero d] [Fintype 𝔽] [DecidableEq 𝔽]
  [SampleableType 𝔽] [SampleableType TA] [SampleableType TB] [Algebra (ZMod q) 𝔽] [SampleableType Y]
  in
/-- **For a good `t_A`, the early query is fresh**, and after it the CA rounds of `t_A` are. -/
theorem caFresh_of_good (henc : Function.Injective enc) (x : CALLA.Stmt (Fin h → ZMod q)) (tA : TA)
    (c₀ : (hSpec X Y).QueryCache) (hg : ¬ CaBadTA enc c₀ tA) :
    c₀ (enc (x, tA, none)) = none ∧
      ∀ yp, CaFresh enc tA (c₀.cacheQuery (enc (x, tA, none)) yp) := by
  have hnone : ∀ a, a.2.1 = tA → c₀ (enc a) = none := fun a ha => by
    by_contra hh
    exact hg ⟨enc a, hh, tA, a, rfl, rfl, ha⟩
  refine ⟨hnone _ rfl, fun yp a ha hs => ?_⟩
  have hne : enc a ≠ enc (x, tA, none) := fun he => hs (by rw [henc he])
  rw [QueryCache.cacheQuery_of_ne _ _ hne]
  exact hnone a ha

omit [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽] [SampleableType TA] [SampleableType TB]
  [NeZero d] [Algebra (ZMod q) 𝔽] [Fintype Y] [Nonempty Y] in
/-- **A fresh query, then any continuation**: averaged over a uniform answer, with the cache that
holds it. -/
theorem probOutput_hashQ_fresh (pt : X) (c₀ : (hSpec X Y).QueryCache) (hpt : c₀ pt = none)
    (K : Y → RO X Y Bool) :
    Pr[= true | (runRO (FS.hashQ pt) >>= K).run' c₀] =
      ∑' y, Pr[= y | ($ᵗ Y : ProbComp Y)] * Pr[= true | (K y).run' (c₀.cacheQuery pt y)] := by
  rw [StateT.run'_eq, StateT.run_bind, FS.runRO_hashQ_none _ _ hpt, bind_map_left, map_bind,
    probOutput_bind_eq_tsum]
  rfl

omit [DecidableEq X] [SampleableType Y] [Fintype Y] [Nonempty Y] [NeZero d] [Fact q.Prime]
  [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽] [SampleableType TA] [SampleableType TB]
  [Algebra (ZMod q) 𝔽] in
/-- A uniform draw lifted into the game, then any continuation. -/
theorem probOutput_liftM_bind {α : Type} [SampleableType α] (K : α → RO X Y Bool)
    (c : (hSpec X Y).QueryCache) :
    Pr[= true | ((liftM ($ᵗ α : ProbComp α) : RO X Y α) >>= K).run' c] =
      ∑' a, Pr[= a | ($ᵗ α : ProbComp α)] * Pr[= true | (K a).run' c] := by
  rw [StateT.run'_eq, StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc]
  simp only [pure_bind, map_bind]
  rw [probOutput_bind_eq_tsum]
  rfl

variable [SampleableType (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))]

open Classical in
/-- **`Game_2` after `𝒜`'s first stage, at `t_A`**: the early query, the coins, uniform `t_B`, and,
if every weight is defined, the honest CA rounds, LNP22's simulator and `𝒜`'s guess. -/
noncomputable def caRealP
    (sim : Sim (CaPP q h d m n κA r s k n' nη) TA TB (CaCns q d n m κA r s k n' nη kF) Pi X Y
      STape)
    (B : CaZKAdv X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ L μ' μ'')
    (pp : CaPP q h d m n κA r s k n' nη) (x : CALLA.Stmt (Fin h → ZMod q))
    (w : List (EntryCA q d m ℓ (L / ℓ))) (st : B.St) (rt : STape) (tA : TA) : RO X Y Bool := do
  let yp ← runRO (FS.hashQ (enc (x, tA, none)))
  let lc ← (liftM ($ᵗ (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) : ProbComp _) : RO X Y _)
  let tB ← (liftM ($ᵗ TB : ProbComp TB) : RO X Y TB)
  if CaGood n x w (ca.pre yp) then do
    let c ← runRO (caChC ca enc pp ((x, w), ca.pre yp, lc) tA tB)
    let πi ← sim.simP pp (tA, tB, c.1) rt
    runRO (B.guess st (some (caMk tA (ca.pre yp) tB c.2 πi)))
  else pure false

open Classical in
/-- **`Game_4` after `𝒜`'s first stage, at `t_A`**: the early query, uniform `t_B`, and, if every
weight is defined, `caSimRest` and `𝒜`'s guess. -/
noncomputable def caSimP
    (sim : Sim (CaPP q h d m n κA r s k n' nη) TA TB (CaCns q d n m κA r s k n' nη kF) Pi X Y
      STape)
    (B : CaZKAdv X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ L μ' μ'')
    (pp : CaPP q h d m n κA r s k n' nη) (x : CALLA.Stmt (Fin h → ZMod q))
    (w : List (EntryCA q d m ℓ (L / ℓ))) (st : B.St) (rt : STape) (tA : TA) : RO X Y Bool := do
  let yp ← runRO (FS.hashQ (enc (x, tA, none)))
  let tB ← (liftM ($ᵗ TB : ProbComp TB) : RO X Y TB)
  if CaGood n x w (ca.pre yp) then
    caSimRest ca enc sim pp x rt tA tB (ca.pre yp) >>= fun π => runRO (B.guess st π)
  else pure false

/-- **The simulated game after `𝒜`'s first stage, at `t_A`**: as `caSimP`, unguarded. -/
noncomputable def caSimP'
    (sim : Sim (CaPP q h d m n κA r s k n' nη) TA TB (CaCns q d n m κA r s k n' nη kF) Pi X Y
      STape)
    (B : CaZKAdv X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ L μ' μ'')
    (pp : CaPP q h d m n κA r s k n' nη) (x : CALLA.Stmt (Fin h → ZMod q)) (st : B.St)
    (rt : STape) (tA : TA) : RO X Y Bool := do
  let yp ← runRO (FS.hashQ (enc (x, tA, none)))
  let tB ← (liftM ($ᵗ TB : ProbComp TB) : RO X Y TB)
  caSimRest ca enc sim pp x rt tA tB (ca.pre yp) >>= fun π => runRO (B.guess st π)

/-- **One prefix, `Game_2 → Game_4`** (`app:ca-security`): after `𝒜`'s first stage, from its
cache with at most `Q₁` points, the real and the simulated continuations, both guarded by
`Good`, are `ε_mask + Q₁/#𝔽`-close. -/
theorem caPrefix_close (henc : Function.Injective enc)
    (hTA : ∀ t : TA, Pr[= t | ($ᵗ TA : ProbComp TA)] ≤ (Fintype.card 𝔽 : ℝ≥0∞)⁻¹) {ν : ℕ}
    (Sh : CAShape n m (L / ℓ) (256 / ℓ) (d / ℓ) μ' μ'' κ) (hℓd : ℓ ∣ d) (hd : d ∣ 256)
    (hL : L ≤ d) (hL' : ca.hp.L = caLayout Sh) (hα₀ : ca.hp.α₀ ∈ tabCA q ℓ) (h2 : (2 : 𝔽) ≠ 0)
    (hζU : (PMF.uniformOfFintype Y).map ca.ζ = PMF.uniformOfFintype 𝔽)
    (sim : Sim (CaPP q h d m n κA r s k n' nη) TA TB (CaCns q d n m κA r s k n' nη kF) Pi X Y
      STape)
    (B : CaZKAdv X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ L μ' μ'')
    (pp : CaPP q h d m n κA r s k n' nη) (x : CALLA.Stmt (Fin h → ZMod q))
    (w : List (EntryCA q d m ℓ (L / ℓ))) (hx : x.length = n) (hR : RCALU ν L m ℓ pp x w)
    (st : B.St) (rt : STape) (c₀ : (hSpec X Y).QueryCache) (Q₁ : ℕ) (L₀ : List X)
    (hL₀ : L₀.length ≤ Q₁) (hc : ∀ p, c₀ p ≠ none → p ∈ L₀) :
    (∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] *
        Pr[= true | (caRealP ca enc sim B pp x w st rt tA).run' c₀]) ≤
      (∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] *
        Pr[= true | (caSimP ca enc sim B pp x w st rt tA).run' c₀]) +
        (εMask (μ' + μ'') κ kF q 𝔽 + Q₁ * (Fintype.card 𝔽 : ℝ≥0∞)⁻¹) ∧
    (∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] *
        Pr[= true | (caSimP ca enc sim B pp x w st rt tA).run' c₀]) ≤
      (∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] *
        Pr[= true | (caRealP ca enc sim B pp x w st rt tA).run' c₀]) +
        (εMask (μ' + μ'') κ kF q 𝔽 + Q₁ * (Fintype.card 𝔽 : ℝ≥0∞)⁻¹) := by
  classical
  set ε := εMask (μ' + μ'') κ kF q 𝔽
  set bad : TA → ℝ≥0∞ := fun tA => if CaBadTA enc c₀ tA then 1 else 0 with hbad
  set Rv : TA → ℝ≥0∞ := fun tA => Pr[= true | (caRealP ca enc sim B pp x w st rt tA).run' c₀]
    with hRv
  set Sv : TA → ℝ≥0∞ := fun tA => Pr[= true | (caSimP ca enc sim B pp x w st rt tA).run' c₀]
    with hSv
  have hper : ∀ tA, Rv tA ≤ Sv tA + ε + bad tA ∧ Sv tA ≤ Rv tA + ε + bad tA := by
    intro tA
    by_cases hb : CaBadTA enc c₀ tA
    · simp only [hbad, hb, if_true]
      exact ⟨probOutput_le_one.trans le_add_self, probOutput_le_one.trans le_add_self⟩
    simp only [hbad, hb, if_false, add_zero]
    obtain ⟨hpt, hfr⟩ := caFresh_of_good enc henc x tA c₀ hb
    set c₁ : Y → (hSpec X Y).QueryCache := fun yp => c₀.cacheQuery (enc (x, tA, none)) yp
    -- per early answer
    have hyp : ∀ yp,
        Pr[= true | (do
          let lc ← (liftM ($ᵗ (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) : ProbComp _) : RO X Y _)
          let tB ← (liftM ($ᵗ TB : ProbComp TB) : RO X Y TB)
          if CaGood n x w (ca.pre yp) then do
            let c ← runRO (caChC ca enc pp ((x, w), ca.pre yp, lc) tA tB)
            let πi ← sim.simP pp (tA, tB, c.1) rt
            runRO (B.guess st (some (caMk tA (ca.pre yp) tB c.2 πi)))
          else pure false).run' (c₁ yp)] ≤
          Pr[= true | (do
            let tB ← (liftM ($ᵗ TB : ProbComp TB) : RO X Y TB)
            if CaGood n x w (ca.pre yp) then
              caSimRest ca enc sim pp x rt tA tB (ca.pre yp) >>= fun π => runRO (B.guess st π)
            else pure false).run' (c₁ yp)] + ε ∧
        Pr[= true | (do
            let tB ← (liftM ($ᵗ TB : ProbComp TB) : RO X Y TB)
            if CaGood n x w (ca.pre yp) then
              caSimRest ca enc sim pp x rt tA tB (ca.pre yp) >>= fun π => runRO (B.guess st π)
            else pure false).run' (c₁ yp)] ≤
          Pr[= true | (do
            let lc ← (liftM ($ᵗ (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) : ProbComp _) : RO X Y _)
            let tB ← (liftM ($ᵗ TB : ProbComp TB) : RO X Y TB)
            if CaGood n x w (ca.pre yp) then do
              let c ← runRO (caChC ca enc pp ((x, w), ca.pre yp, lc) tA tB)
              let πi ← sim.simP pp (tA, tB, c.1) rt
              runRO (B.guess st (some (caMk tA (ca.pre yp) tB c.2 πi)))
            else pure false).run' (c₁ yp)] + ε := by
      intro yp
      rw [probOutput_liftM_bind, probOutput_liftM_bind]
      simp_rw [probOutput_liftM_bind]
      by_cases hg : CaGood n x w (ca.pre yp)
      swap
      · simp [hg]
      simp only [hg, if_true]
      -- swap the coins and `t_B` on the real side
      have hswap : ∑' lc, Pr[= lc | ($ᵗ (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) : ProbComp _)] *
          ∑' tB, Pr[= tB | ($ᵗ TB : ProbComp TB)] * Pr[= true | (do
            let c ← runRO (caChC ca enc pp ((x, w), ca.pre yp, lc) tA tB)
            let πi ← sim.simP pp (tA, tB, c.1) rt
            runRO (B.guess st (some (caMk tA (ca.pre yp) tB c.2 πi)))).run' (c₁ yp)] =
          ∑' tB, Pr[= tB | ($ᵗ TB : ProbComp TB)] *
            ∑' lc, Pr[= lc | ($ᵗ (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) : ProbComp _)] *
              Pr[= true | (do
                let c ← runRO (caChC ca enc pp ((x, w), ca.pre yp, lc) tA tB)
                let πi ← sim.simP pp (tA, tB, c.1) rt
                runRO (B.guess st (some (caMk tA (ca.pre yp) tB c.2 πi)))).run' (c₁ yp)] := by
        simp_rw [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun tB => tsum_congr fun lc => by ring
      rw [hswap]
      have hcl : ∀ tB, (∑' lc, Pr[= lc | ($ᵗ (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) : ProbComp _)] *
            Pr[= true | (do
              let c ← runRO (caChC ca enc pp ((x, w), ca.pre yp, lc) tA tB)
              let πi ← sim.simP pp (tA, tB, c.1) rt
              runRO (B.guess st (some (caMk tA (ca.pre yp) tB c.2 πi)))).run' (c₁ yp)]) ≤
            Pr[= true | (caSimRest ca enc sim pp x rt tA tB (ca.pre yp) >>= fun π =>
              runRO (B.guess st π)).run' (c₁ yp)] + ε ∧
          Pr[= true | (caSimRest ca enc sim pp x rt tA tB (ca.pre yp) >>= fun π =>
              runRO (B.guess st π)).run' (c₁ yp)] ≤
            (∑' lc, Pr[= lc | ($ᵗ (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) : ProbComp _)] *
              Pr[= true | (do
                let c ← runRO (caChC ca enc pp ((x, w), ca.pre yp, lc) tA tB)
                let πi ← sim.simP pp (tA, tB, c.1) rt
                runRO (B.guess st (some (caMk tA (ca.pre yp) tB c.2 πi)))).run' (c₁ yp)]) + ε := by
        intro tB
        have hR' := fun lc => caRealTail_eq ca enc henc sim B pp x w st rt tA (ca.pre yp) tB (c₁ yp)
          (hfr yp) lc
        have hS' := caSimTail_eq ca enc henc sim B pp x st rt tA tB (ca.pre yp) (c₁ yp) (hfr yp)
        simp only [hR', hS']
        exact caTails_close ca Sh hℓd hd hL hL' hα₀ h2 pp x w hx hR (ca.pre yp) hg hζU
          (fun ylk ys dat => caTailΨ ca sim B pp x st rt tA (ca.pre yp) tB dat
            (caDatCache enc x tA (ca.pre yp) tB (c₁ yp) dat ylk ys))
          (fun _ _ _ => probOutput_le_one)
      exact ⟨(ENNReal.tsum_le_tsum fun tB => mul_le_mul' le_rfl (hcl tB).1).trans
          (tsum_pr_add_const_le _ _ _),
        (ENNReal.tsum_le_tsum fun tB => mul_le_mul' le_rfl (hcl tB).2).trans
          (tsum_pr_add_const_le _ _ _)⟩
    have hRv' : Rv tA = ∑' yp, Pr[= yp | ($ᵗ Y : ProbComp Y)] * Pr[= true | (do
        let lc ← (liftM ($ᵗ (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) : ProbComp _) : RO X Y _)
        let tB ← (liftM ($ᵗ TB : ProbComp TB) : RO X Y TB)
        if CaGood n x w (ca.pre yp) then do
          let c ← runRO (caChC ca enc pp ((x, w), ca.pre yp, lc) tA tB)
          let πi ← sim.simP pp (tA, tB, c.1) rt
          runRO (B.guess st (some (caMk tA (ca.pre yp) tB c.2 πi)))
        else pure false).run' (c₁ yp)] := probOutput_hashQ_fresh _ _ hpt _
    have hSv' : Sv tA = ∑' yp, Pr[= yp | ($ᵗ Y : ProbComp Y)] * Pr[= true | (do
        let tB ← (liftM ($ᵗ TB : ProbComp TB) : RO X Y TB)
        if CaGood n x w (ca.pre yp) then
          caSimRest ca enc sim pp x rt tA tB (ca.pre yp) >>= fun π => runRO (B.guess st π)
        else pure false).run' (c₁ yp)] := probOutput_hashQ_fresh _ _ hpt _
    rw [hRv', hSv']
    exact ⟨(ENNReal.tsum_le_tsum fun yp => mul_le_mul' le_rfl (hyp yp).1).trans
        (tsum_pr_add_const_le _ _ _),
      (ENNReal.tsum_le_tsum fun yp => mul_le_mul' le_rfl (hyp yp).2).trans
        (tsum_pr_add_const_le _ _ _)⟩
  have hbadsum : ∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] * bad tA ≤
      Q₁ * (Fintype.card 𝔽 : ℝ≥0∞)⁻¹ := by
    refine le_trans (le_of_eq ?_) (ca_prob_bad_le enc henc hTA Q₁ c₀ L₀ hL₀ hc)
    rw [probEvent_eq_tsum_ite]
    refine tsum_congr fun tA => ?_
    by_cases hb : CaBadTA enc c₀ tA <;> simp [hbad, hb]
  constructor
  · calc _ ≤ ∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] * (Sv tA + ε + bad tA) :=
          ENNReal.tsum_le_tsum fun tA => mul_le_mul' le_rfl (hper tA).1
      _ ≤ _ := (tsum_pr_add_le _ _ _ _).trans (by
          rw [add_assoc]; exact add_le_add le_rfl (add_le_add le_rfl hbadsum))
  · calc _ ≤ ∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] * (Rv tA + ε + bad tA) :=
          ENNReal.tsum_le_tsum fun tA => mul_le_mul' le_rfl (hper tA).2
      _ ≤ _ := (tsum_pr_add_le _ _ _ _).trans (by
          rw [add_assoc]; exact add_le_add le_rfl (add_le_add le_rfl hbadsum))

omit [DecidableEq X] [Fintype Y] [Nonempty Y] [NeZero d] [Fact q.Prime] [Fintype 𝔽]
  [DecidableEq 𝔽] [SampleableType 𝔽] [SampleableType TA] [SampleableType TB] [Algebra (ZMod q) 𝔽]
  [SampleableType (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))] [SampleableType Y] in
/-- **Paying for an event of a first game step**: off the event `E` of its output, the first
continuation is at most the second. -/
theorem probOutput_RO_bind_le_add_event {α : Type} (oa : RO X Y α) (K K' : α → RO X Y Bool)
    (E : α → Prop) (c₀ : (hSpec X Y).QueryCache)
    (hK : ∀ a c, ¬ E a → Pr[= true | (K a).run' c] ≤ Pr[= true | (K' a).run' c]) :
    Pr[= true | (oa >>= K).run' c₀] ≤ Pr[= true | (oa >>= K').run' c₀] + Pr[E | oa.run' c₀] := by
  rw [StateT.run'_eq, StateT.run'_eq, StateT.run_bind, StateT.run_bind, map_bind, map_bind,
    StateT.run'_eq, probEvent_map]
  exact probOutput_bind_le_add_event _ _ _ true (fun p : α × (hSpec X Y).QueryCache => E p.1)
    fun (p : α × (hSpec X Y).QueryCache) _ hp => by
      simpa [StateT.run'_eq] using hK p.1 p.2 hp

omit [SampleableType TB] [SampleableType (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))] in
omit [DecidableEq X] [Fintype Y] [Nonempty Y] [NeZero d] [Fact q.Prime] [Fintype 𝔽]
  [DecidableEq 𝔽] [SampleableType 𝔽] [SampleableType TA] [SampleableType TB] [Algebra (ZMod q) 𝔽]
  [SampleableType (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))] [SampleableType Y] in
/-- A first game step, then continuations that compare at every output. -/
theorem probOutput_RO_bind_mono {α : Type} (oa : RO X Y α) (K K' : α → RO X Y Bool)
    (c₀ : (hSpec X Y).QueryCache)
    (hK : ∀ a c, Pr[= true | (K a).run' c] ≤ Pr[= true | (K' a).run' c]) :
    Pr[= true | (oa >>= K).run' c₀] ≤ Pr[= true | (oa >>= K').run' c₀] := by
  have hh := probOutput_RO_bind_le_add_event oa K K' (fun _ => False) c₀ fun a c _ => hK a c
  simpa using hh

omit [SampleableType TB] [SampleableType (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))] in
/-- **An undefined weight at a uniform `t_A`** (`app:ca-security`, `Pr[¬Good]`): from a cache with
at most `Q₁` points, the early answer at `(𝕩, t_A)` for a uniform `t_A` leaves a weight undefined
with probability at most `Q₁/#𝔽 + n/#𝔽`: unless `t_A` is in a cached point, the early query is
fresh and its answer uniform. -/
theorem caNotGood_le (henc : Function.Injective enc)
    (hTA : ∀ t : TA, Pr[= t | ($ᵗ TA : ProbComp TA)] ≤ (Fintype.card 𝔽 : ℝ≥0∞)⁻¹)
    (hpre : (PMF.uniformOfFintype Y).map ca.pre = preP 𝔽 (256 / ℓ))
    (x : CALLA.Stmt (Fin h → ZMod q)) (w : List (EntryCA q d m ℓ (L / ℓ)))
    (c₀ : (hSpec X Y).QueryCache) (Q₁ : ℕ) (L₀ : List X) (hL₀ : L₀.length ≤ Q₁)
    (hc : ∀ p, c₀ p ≠ none → p ∈ L₀) :
    ∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] *
        Pr[fun yp => ¬ CaGood n x w (ca.pre yp) |
          (runRO (FS.hashQ (Y := Y) (enc (x, tA, none)))).run' c₀] ≤
      Q₁ * (Fintype.card 𝔽 : ℝ≥0∞)⁻¹ + (n : ℝ≥0∞) / Fintype.card 𝔽 := by
  classical
  set bad : TA → ℝ≥0∞ := fun tA => if CaBadTA enc c₀ tA then 1 else 0 with hbad
  have hper : ∀ tA, Pr[fun yp => ¬ CaGood n x w (ca.pre yp) |
      (runRO (FS.hashQ (Y := Y) (enc (x, tA, none)))).run' c₀] ≤
      bad tA + (n : ℝ≥0∞) / Fintype.card 𝔽 := by
    intro tA
    by_cases hb : CaBadTA enc c₀ tA
    · simp only [hbad, hb, if_true]
      exact probEvent_le_one.trans le_self_add
    simp only [hbad, hb, if_false, zero_add]
    obtain ⟨hpt, -⟩ := caFresh_of_good enc henc x tA c₀ hb
    have hb' := prob_preP_not_weightsDefined_le (𝔽 := 𝔽) (caDataL n x w)
    rw [← hpre, PMF.toOuterMeasure_map_apply] at hb'
    rw [StateT.run'_eq, FS.runRO_hashQ_none _ _ hpt, Functor.map_map, probEvent_map,
      LNP22.probEvent_uniform]
    exact hb'
  have hbadsum : ∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] * bad tA ≤
      Q₁ * (Fintype.card 𝔽 : ℝ≥0∞)⁻¹ := by
    refine le_trans (le_of_eq ?_) (ca_prob_bad_le enc henc hTA Q₁ c₀ L₀ hL₀ hc)
    rw [probEvent_eq_tsum_ite]
    refine tsum_congr fun tA => ?_
    by_cases hb : CaBadTA enc c₀ tA <;> simp [hbad, hb]
  calc _ ≤ ∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] * (bad tA + (n : ℝ≥0∞) / Fintype.card 𝔽) :=
        ENNReal.tsum_le_tsum fun tA => mul_le_mul' le_rfl (hper tA)
    _ ≤ _ := by
        simp_rw [mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
        exact add_le_add hbadsum (mul_le_of_le_one_left' tsum_probOutput_le_one)

omit [Fintype 𝔽] [DecidableEq 𝔽] [Fintype Y] [Nonempty Y] [SampleableType TA]
  [SampleableType (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))] in
/-- **Dropping the guard of `Game_4`** (`app:ca-security`): the guarded simulated continuation is
at most the unguarded one, which is at most the guarded one plus `Pr[¬Good]`. -/
theorem caSimP_guard
    (sim : Sim (CaPP q h d m n κA r s k n' nη) TA TB (CaCns q d n m κA r s k n' nη kF) Pi X Y
      STape)
    (B : CaZKAdv X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ L μ' μ'')
    (pp : CaPP q h d m n κA r s k n' nη) (x : CALLA.Stmt (Fin h → ZMod q))
    (w : List (EntryCA q d m ℓ (L / ℓ))) (st : B.St) (rt : STape) (tA : TA)
    (c₀ : (hSpec X Y).QueryCache) :
    Pr[= true | (caSimP ca enc sim B pp x w st rt tA).run' c₀] ≤
        Pr[= true | (caSimP' ca enc sim B pp x st rt tA).run' c₀] ∧
      Pr[= true | (caSimP' ca enc sim B pp x st rt tA).run' c₀] ≤
        Pr[= true | (caSimP ca enc sim B pp x w st rt tA).run' c₀] +
          Pr[fun yp => ¬ CaGood n x w (ca.pre yp) |
            (runRO (FS.hashQ (Y := Y) (enc (x, tA, none)))).run' c₀] := by
  classical
  set Kg : Y → RO X Y Bool := fun yp => (liftM ($ᵗ TB : ProbComp TB) : RO X Y TB) >>= fun tB =>
    if CaGood n x w (ca.pre yp) then
      caSimRest ca enc sim pp x rt tA tB (ca.pre yp) >>= fun π => runRO (B.guess st π)
    else pure false with hKg
  set Ku : Y → RO X Y Bool := fun yp => (liftM ($ᵗ TB : ProbComp TB) : RO X Y TB) >>= fun tB =>
    caSimRest ca enc sim pp x rt tA tB (ca.pre yp) >>= fun π => runRO (B.guess st π) with hKu
  have hS : caSimP ca enc sim B pp x w st rt tA = runRO (FS.hashQ (enc (x, tA, none))) >>= Kg := rfl
  have hS' : caSimP' ca enc sim B pp x st rt tA = runRO (FS.hashQ (enc (x, tA, none))) >>= Ku := rfl
  rw [hS, hS']
  have hmono : ∀ yp c, Pr[= true | (Kg yp).run' c] ≤ Pr[= true | (Ku yp).run' c] := by
    intro yp c
    by_cases hg : CaGood n x w (ca.pre yp)
    · simp [hKg, hKu, hg]
    · rw [hKg, hKu]
      dsimp only
      rw [probOutput_liftM_bind, probOutput_liftM_bind]
      exact ENNReal.tsum_le_tsum fun tB => mul_le_mul' le_rfl (by simp [hg])
  constructor
  · have hh := probOutput_RO_bind_le_add_event (runRO (FS.hashQ (Y := Y) (enc (x, tA, none)))) Kg Ku
      (fun _ => False) c₀ fun yp c _ => hmono yp c
    simpa using hh
  · exact probOutput_RO_bind_le_add_event _ Ku Kg _ c₀ fun yp c hg => by
      simp [hKg, hKu, not_not.mp hg]

end Prefix

/-! ## The games, unfolded -/

section Games

variable {q d : ℕ} [NeZero d] [Fact q.Prime] {h : ℕ} {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽]
  [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽]
  {n m L ℓ μ' μ'' κ n' nη kF κA r s k : ℕ} {Wit' TA TB Pi Tape S₁ S₂ STape : Type}
  [SampleableType TA] [SampleableType TB]
  (ca : CaParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF)
  (cp : CaCP q d n m h κA r s k n' nη kF Wit' TA TB Pi X Y Tape S₁ S₂)
  (enc : CaIn (CALLA.Stmt (Fin h → ZMod q)) TA TB 𝔽 (CAPre 𝔽 (256 / ℓ)) (CaCh 𝔽 n h μ' μ'')
    (μ' + μ'') (DCA q ℓ) → X)
  [SampleableType (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))]

omit [DecidableEq 𝔽] [Fintype 𝔽] in
open Classical in
/-- **`Game_2`, the hiding game with uniform commitments**, unfolded: `Setup`, `𝒜`'s first stage,
then, for an honest pair, uniform `t_A` and `caRealP`. -/
theorem caHide_true_eq (setup : ProbComp (CaPP q h d m n κA r s k n' nη)) (ν : ℕ)
    (sim : Sim (CaPP q h d m n κA r s k n' nη) TA TB (CaCns q d n m κA r s k n' nη kF) Pi X Y
      STape)
    (B : CaZKAdv X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ L μ' μ'') (t : Tape) (rt : STape) :
    Pr[= true | cp.hideGame setup (caHideRed ca enc ν sim B) true (t, rt)] =
      ∑' pp, Pr[= pp | setup] * ∑' oc, Pr[= oc | (runRO (B.choose pp)).run ∅] *
        (if CaHonest ν pp oc.1.1 oc.1.2.1 then
          ∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] *
            Pr[= true | (caRealP ca enc sim B pp oc.1.1 oc.1.2.1 oc.1.2.2 rt tA).run' oc.2]
        else 0) := by
  simp only [CPArg.hideGame, game, caHideRed, if_true]
  rw [StateT.run'_eq, StateT.run_bind]
  rw [show StateT.run (liftM setup : RO X Y (CaPP q h d m n κA r s k n' nη)) ∅ =
    setup >>= fun pp => pure (pp, ∅) from rfl]
  simp only [bind_assoc, pure_bind, map_bind, StateT.run_bind]
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun pp => congrArg _ ?_
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun oc => congrArg _ ?_
  by_cases hh : CaHonest ν pp oc.1.1 oc.1.2.1
  · rw [if_pos hh]
    simp only [StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
    rw [probOutput_bind_eq_tsum]
    refine tsum_congr fun tA => congrArg _ ?_
    have hl : (liftM ($ᵗ (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))) : OracleComp (spec X Y) _) =
        liftComp ($ᵗ (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))) (spec X Y) := rfl
    simp only [caRealP, caChB, runRO_bind, StateT.run'_eq, StateT.run_bind, bind_assoc, map_bind,
      hl, runRO_liftComp_eq]
    simp only [runRO_pure, StateT.run_pure, pure_bind, hh, true_and, StateT.run_monadLift,
      monadLift_self, bind_assoc]
  · rw [if_neg hh]
    have hl : (liftM ($ᵗ (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))) : OracleComp (spec X Y) _) =
        liftComp ($ᵗ (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))) (spec X Y) := rfl
    simp only [StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind, caChB, runRO_bind,
      StateT.run_bind, hl, runRO_liftComp_eq, runRO_pure, StateT.run_pure, hh, false_and,
      if_false]
    refine probOutput_bind_eq_zero _ _ fun _ _ => probOutput_bind_eq_zero _ _ fun _ _ =>
      probOutput_bind_eq_zero _ _ fun _ _ => probOutput_bind_eq_zero _ _ fun _ _ => ?_
    simp

omit [DecidableEq 𝔽] [Fintype 𝔽] [SampleableType (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))] in
open Classical in
/-- **`Game_4`**, unfolded: `Setup`, `𝒜`'s first stage, then, for an honest pair, uniform `t_A` and
`caSimP`. -/
theorem caG4_eq [Inhabited TA] [Inhabited TB] [Inhabited Pi]
    (setup : ProbComp (CaPP q h d m n κA r s k n' nη)) (ν : ℕ)
    (sim : Sim (CaPP q h d m n κA r s k n' nη) TA TB (CaCns q d n m κA r s k n' nη kF) Pi X Y
      STape)
    (B : CaZKAdv X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ L μ' μ'') (rt : STape) :
    Pr[= true | caG4 ca enc setup ν sim B rt] =
      ∑' pp, Pr[= pp | setup] * ∑' oc, Pr[= oc | (runRO (B.choose pp)).run ∅] *
        (if CaHonest ν pp oc.1.1 oc.1.2.1 then
          ∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] *
            Pr[= true | (caSimP ca enc sim B pp oc.1.1 oc.1.2.1 oc.1.2.2 rt tA).run' oc.2]
        else 0) := by
  simp only [caG4, game]
  rw [StateT.run'_eq, StateT.run_bind]
  rw [show StateT.run (liftM setup : RO X Y (CaPP q h d m n κA r s k n' nη)) ∅ =
    setup >>= fun pp => pure (pp, ∅) from rfl]
  simp only [bind_assoc, pure_bind, map_bind, StateT.run_bind]
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun pp => congrArg _ ?_
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun oc => congrArg _ ?_
  by_cases hh : CaHonest ν pp oc.1.1 oc.1.2.1
  · rw [if_pos hh, if_pos hh]
    simp only [bind_assoc, StateT.run_bind, StateT.run_monadLift, monadLift_self, pure_bind,
      map_bind]
    rw [probOutput_bind_eq_tsum]
    refine tsum_congr fun tA => congrArg _ ?_
    simp only [caSimP, StateT.run'_eq, StateT.run_bind, StateT.run_monadLift, monadLift_self,
      bind_assoc, pure_bind, map_bind]
  · rw [if_neg hh, if_neg hh]
    simp

omit [DecidableEq 𝔽] [Fintype 𝔽] in
open Classical in
/-- **The simulated game**, unfolded: `Setup`, `𝒜`'s first stage, then, for an honest pair,
uniform `t_A` and `caSimP'`. -/
theorem caSimT_eq [Inhabited TA] [Inhabited TB] [Inhabited Pi]
    (setup : ProbComp (CaPP q h d m n κA r s k n' nη)) (ν T : ℕ)
    (sim : Sim (CaPP q h d m n κA r s k n' nη) TA TB (CaCns q d n m κA r s k n' nη kF) Pi X Y
      STape)
    (B : CaZKAdv X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ L μ' μ'') (rt : STape) :
    Pr[= true | zkGameSimT setup (caArg ca cp enc ν T) (caSim ca enc sim) B rt] =
      ∑' pp, Pr[= pp | setup] * ∑' oc, Pr[= oc | (runRO (B.choose pp)).run ∅] *
        (if CaHonest ν pp oc.1.1 oc.1.2.1 then
          ∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] *
            Pr[= true | (caSimP' ca enc sim B pp oc.1.1 oc.1.2.2 rt tA).run' oc.2]
        else 0) := by
  simp only [zkGameSimT, game]
  rw [StateT.run'_eq, StateT.run_bind]
  rw [show StateT.run (liftM setup : RO X Y (CaPP q h d m n κA r s k n' nη)) ∅ =
    setup >>= fun pp => pure (pp, ∅) from rfl]
  simp only [bind_assoc, pure_bind, map_bind, StateT.run_bind]
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun pp => congrArg _ ?_
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun oc => congrArg _ ?_
  by_cases hh : CaHonest ν pp oc.1.1 oc.1.2.1
  · have hh' : (caArg ca cp enc ν T).Rh pp oc.1.1 oc.1.2.1 := hh
    rw [if_pos hh', if_pos hh]
    simp only [caSim, bind_assoc, StateT.run_bind, StateT.run_monadLift, monadLift_self, pure_bind,
      map_bind]
    rw [probOutput_bind_eq_tsum]
    refine tsum_congr fun tA => congrArg _ ?_
    simp only [caSimP', StateT.run'_eq, StateT.run_bind, StateT.run_monadLift, monadLift_self,
      bind_assoc, pure_bind, map_bind]
  · have hh' : ¬ (caArg ca cp enc ν T).Rh pp oc.1.1 oc.1.2.1 := hh
    rw [if_neg hh', if_neg hh]
    simp

omit [DecidableEq 𝔽] [Fintype 𝔽] [SampleableType 𝔽] [SampleableType TA] [SampleableType TB] in
open Classical in
/-- **The real game**, unfolded: `Setup`, `𝒜`'s first stage, then, for an honest pair, the CA
prover (with its restarts) and `𝒜`'s guess. -/
theorem caReal_eq [Inhabited TA] [Inhabited TB] [Inhabited Pi]
    (setup : ProbComp (CaPP q h d m n κA r s k n' nη)) (ν T : ℕ)
    (B : CaZKAdv X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ L μ' μ'') (t : Tape × (Fin T → Tape)) :
    Pr[= true | zkGameRealT setup (caArg ca cp enc ν T) B t] =
      ∑' pp, Pr[= pp | setup] * ∑' oc, Pr[= oc | (runRO (B.choose pp)).run ∅] *
        (if CaHonest ν pp oc.1.1 oc.1.2.1 then
          Pr[= true | (runRO (caProve ca cp enc T pp oc.1.1 oc.1.2.1 t) >>= fun π =>
            runRO (B.guess oc.1.2.2 π)).run' oc.2]
        else 0) := by
  simp only [zkGameRealT, game]
  rw [StateT.run'_eq, StateT.run_bind]
  rw [show StateT.run (liftM setup : RO X Y (CaPP q h d m n κA r s k n' nη)) ∅ =
    setup >>= fun pp => pure (pp, ∅) from rfl]
  simp only [bind_assoc, pure_bind, map_bind, StateT.run_bind]
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun pp => congrArg _ ?_
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun oc => congrArg _ ?_
  by_cases hh : CaHonest ν pp oc.1.1 oc.1.2.1
  · have hh' : (caArg ca cp enc ν T).Rh pp oc.1.1 oc.1.2.1 := hh
    rw [if_pos hh', if_pos hh]
    simp only [caArg, StateT.run'_eq, StateT.run_bind, map_bind]
  · have hh' : ¬ (caArg ca cp enc ν T).Rh pp oc.1.1 oc.1.2.1 := hh
    rw [if_neg hh', if_neg hh]
    simp

omit [DecidableEq 𝔽] [Fintype 𝔽] [SampleableType 𝔽] [SampleableType TA] [SampleableType TB] in
open Classical in
/-- **`Game_0`**, unfolded. -/
theorem caG0_eq [Inhabited TA] [Inhabited TB] [Inhabited Pi]
    (setup : ProbComp (CaPP q h d m n κA r s k n' nη)) (ν : ℕ)
    (B : CaZKAdv X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ L μ' μ'') (t : Tape) :
    Pr[= true | caG0 ca cp enc setup ν B t] =
      ∑' pp, Pr[= pp | setup] * ∑' oc, Pr[= oc | (runRO (B.choose pp)).run ∅] *
        (if CaHonest ν pp oc.1.1 oc.1.2.1 then
          Pr[= true | (runRO (caAtt ca cp enc pp oc.1.1 oc.1.2.1 t) >>= fun o =>
            o.elim (pure false) fun π => runRO (B.guess oc.1.2.2 (some π))).run' oc.2]
        else 0) := by
  simp only [caG0, game]
  rw [StateT.run'_eq, StateT.run_bind]
  rw [show StateT.run (liftM setup : RO X Y (CaPP q h d m n κA r s k n' nη)) ∅ =
    setup >>= fun pp => pure (pp, ∅) from rfl]
  simp only [bind_assoc, pure_bind, map_bind, StateT.run_bind]
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun pp => congrArg _ ?_
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun oc => congrArg _ ?_
  by_cases hh : CaHonest ν pp oc.1.1 oc.1.2.1
  · rw [if_pos hh, if_pos hh]
    simp only [StateT.run'_eq, StateT.run_bind, map_bind]
  · rw [if_neg hh, if_neg hh]
    simp

omit [DecidableEq 𝔽] [Fintype 𝔽] [SampleableType 𝔽]
  [SampleableType (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))] in
open Classical in
/-- **`Pr[¬Good]`, the hiding game of `caGoodRed`**, unfolded: `Setup`, `𝒜`'s first stage, `t_A`
real (`b = false`) or uniform (`b = true`), and the event that the pair is honest and some weight
is undefined at the early answer. -/
theorem caGood_hide_eq (setup : ProbComp (CaPP q h d m n κA r s k n' nη)) (ν : ℕ)
    (B : CaZKAdv X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ L μ' μ'') (t : Tape) (b : Bool) :
    Pr[= true | cp.hideGame setup (caGoodRed ca enc ν B) b (t, ())] =
      ∑' pp, Pr[= pp | setup] * ∑' oc, Pr[= oc | (runRO (B.choose pp)).run ∅] *
        (if CaHonest ν pp oc.1.1 oc.1.2.1 then
          (if b then ∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] *
              Pr[fun yp => ¬ CaGood n oc.1.1 oc.1.2.1 (ca.pre yp) |
                (runRO (FS.hashQ (Y := Y) (enc (oc.1.1, tA, none)))).run' oc.2]
            else Pr[fun yp => ¬ CaGood n oc.1.1 oc.1.2.1 (ca.pre yp) |
              (runRO (FS.hashQ (Y := Y) (enc (oc.1.1,
                (cp.commitA pp (encodeCA n m ℓ (L / ℓ) oc.1.2.1) t).1, none)))).run' oc.2])
        else 0) := by
  simp only [CPArg.hideGame, game, caGoodRed]
  rw [StateT.run'_eq, StateT.run_bind]
  rw [show StateT.run (liftM setup : RO X Y (CaPP q h d m n κA r s k n' nη)) ∅ =
    setup >>= fun pp => pure (pp, ∅) from rfl]
  simp only [bind_assoc, pure_bind, map_bind, StateT.run_bind]
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun pp => congrArg _ ?_
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun oc => congrArg _ ?_
  cases b with
  | true =>
    simp only [if_true, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind, map_bind,
      StateT.run_bind, StateT.run_pure]
    by_cases hh : CaHonest ν pp oc.1.1 oc.1.2.1
    · rw [if_pos hh, probOutput_bind_eq_tsum]
      refine tsum_congr fun tA => congrArg _ ?_
      rw [StateT.run'_eq, probEvent_map, probEvent_eq_tsum_ite, probOutput_bind_eq_tsum]
      refine tsum_congr fun a => ?_
      rw [probOutput_bind_of_const ($ᵗ TB)
        (r := if ¬ CaGood n oc.1.1 oc.1.2.1 (ca.pre a.1) then 1 else 0) fun _ _ => by
          by_cases hg : CaGood n oc.1.1 oc.1.2.1 (ca.pre a.1) <;> simp [hh, hg]]
      by_cases hg : CaGood n oc.1.1 oc.1.2.1 (ca.pre a.1) <;> simp [hg]
    · rw [if_neg hh]
      refine probOutput_bind_eq_zero _ _ fun _ _ => probOutput_bind_eq_zero _ _ fun _ _ =>
        probOutput_bind_eq_zero _ _ fun _ _ => ?_
      simp [hh]
  | false =>
    simp only [Bool.false_eq_true, if_false, StateT.run_bind, map_bind,
      StateT.run_pure]
    by_cases hh : CaHonest ν pp oc.1.1 oc.1.2.1
    · rw [if_pos hh, StateT.run'_eq, probEvent_map, probEvent_eq_tsum_ite, probOutput_bind_eq_tsum]
      refine tsum_congr fun a => ?_
      by_cases hg : CaGood n oc.1.1 oc.1.2.1 (ca.pre a.1) <;> simp [hh, hg]
    · rw [if_neg hh]
      refine probOutput_bind_eq_zero _ _ fun _ _ => ?_
      simp [hh]

omit [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType TA] [SampleableType TB] [SampleableType 𝔽] in
open Classical in
/-- **The restarts cost `Pr[¬Good]`** (`app:ca-security`): after `𝒜`'s first stage, the real
continuation (with restarts) is at most `Game_0`'s (none) plus the probability that a weight is
undefined at the first attempt, and at least `Game_0`'s. -/
theorem caRestart_le [Inhabited TA] [Inhabited TB] [Inhabited Pi] (T : ℕ)
    (B : CaZKAdv X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ L μ' μ'')
    (pp : CaPP q h d m n κA r s k n' nη) (x : CALLA.Stmt (Fin h → ZMod q))
    (w : List (EntryCA q d m ℓ (L / ℓ))) (st : B.St) (t : Tape × (Fin T → Tape))
    (c₀ : (hSpec X Y).QueryCache) :
    Pr[= true | (runRO (caProve ca cp enc T pp x w t) >>= fun π =>
        runRO (B.guess st π)).run' c₀] ≤
      Pr[= true | (runRO (caAtt ca cp enc pp x w t.1) >>= fun o =>
          o.elim (pure false) fun π => runRO (B.guess st (some π))).run' c₀] +
        Pr[fun yp => ¬ CaGood n x w (ca.pre yp) | (runRO (FS.hashQ (Y := Y)
          (enc (x, (cp.commitA pp (encodeCA n m ℓ (L / ℓ) w) t.1).1, none)))).run' c₀] ∧
    Pr[= true | (runRO (caAtt ca cp enc pp x w t.1) >>= fun o =>
        o.elim (pure false) fun π => runRO (B.guess st (some π))).run' c₀] ≤
      Pr[= true | (runRO (caProve ca cp enc T pp x w t) >>= fun π =>
        runRO (B.guess st π)).run' c₀] := by
  simp only [caProve, caAtt, runRO_bind, bind_assoc]
  constructor
  · refine probOutput_RO_bind_le_add_event _ _ _ _ c₀ fun yp c hg => le_of_eq ?_
    have hg' : CaGood n x w (ca.pre yp) := not_not.mp hg
    simp only [CaGood] at hg'
    simp only [hg', if_true, runRO_bind, runRO_pure, bind_assoc, pure_bind, Option.elim]
  · refine probOutput_RO_bind_mono _ _ _ c₀ fun yp c => ?_
    by_cases hg : WeightsDefined (caDataL n x w) (ca.pre yp).2.2 (ca.pre yp).1
    · refine le_of_eq ?_
      simp only [hg, if_true, runRO_bind, runRO_pure, bind_assoc, pure_bind, Option.elim]
    · refine le_trans (le_of_eq ?_) zero_le
      simp [hg, runRO_pure, StateT.run_pure]

omit [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽] [SampleableType TA] [SampleableType TB]
  [SampleableType (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))] in
/-- **The honest CA rounds give an honest triple of LNP22** (as in `CP.caprot_complete`). -/
theorem caRh_of_honest {ν : ℕ} (hℓd : ℓ ∣ d) (hd : d ∣ 256) (hL : L ≤ d)
    (setup : ProbComp (CaPP q h d m n κA r s k n' nη))
    (hRh : ∀ pp ∈ support setup, ∀ x (w : List (EntryCA q d m ℓ (L / ℓ)))
      (mb : Fin (0 + n' + nη) → Rq q d) (ζ : Fin (μ' + μ'') → 𝔽) (v g vη : 𝔽), x.length = n →
      RCALU ν L m ℓ pp x w →
      LNP22.Rel (negacyclic q d) 1 (ca.cx0 pp x ζ v g vη) (encodeCA n m ℓ (L / ℓ) w) mb →
      cp.Rh pp (encodeCA n m ℓ (L / ℓ) w) mb (ca.cx0 pp x ζ v g vη))
    (pp : CaPP q h d m n κA r s k n' nη) (hpp : pp ∈ support setup)
    (x : CALLA.Stmt (Fin h → ZMod q))
    (w : List (EntryCA q d m ℓ (L / ℓ))) (hon : CaHonest ν pp x w) (pr : CAPre 𝔽 (256 / ℓ))
    (lc : CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) (tA : TA) (tB : TB) (c₀ : (hSpec X Y).QueryCache) (z)
    (hz : z ∈ support ((runRO (caChC ca enc pp ((x, w), pr, lc) tA tB)).run c₀)) :
    cp.Rh pp (encodeCA n m ℓ (L / ℓ) w) (ca.cm lc (ca.cη x w pr lc.2)) z.1.1 := by
  obtain ⟨-, yl, sc, ζ, hz1, -⟩ := caChC_cache ca enc pp _ tA tB c₀ hz
  rw [hz1]
  exact hRh pp hpp x w _ ζ _ _ _ hon.1 hon.2 (ca.rel_cx0 hℓd hd hL pp x w hon.1 hon.2 lc pr ζ)

omit [DecidableEq 𝔽] [Fintype 𝔽] [SampleableType TA] [SampleableType TB] in
open Classical in
/-- **`Game_0` is LNP22's real game** for `caZKRed` (`fig:zk-hybrids`). -/
theorem caG0_eq_cpFalse [Inhabited TA] [Inhabited TB] [Inhabited Pi]
    (setup : ProbComp (CaPP q h d m n κA r s k n' nη)) (ν : ℕ)
    (sim : Sim (CaPP q h d m n κA r s k n' nη) TA TB (CaCns q d n m κA r s k n' nη kF) Pi X Y
      STape)
    (hℓd : ℓ ∣ d) (hd : d ∣ 256) (hL : L ≤ d)
    (hRh : ∀ pp ∈ support setup, ∀ x (w : List (EntryCA q d m ℓ (L / ℓ)))
      (mb : Fin (0 + n' + nη) → Rq q d) (ζ : Fin (μ' + μ'') → 𝔽) (v g vη : 𝔽), x.length = n →
      RCALU ν L m ℓ pp x w →
      LNP22.Rel (negacyclic q d) 1 (ca.cx0 pp x ζ v g vη) (encodeCA n m ℓ (L / ℓ) w) mb →
      cp.Rh pp (encodeCA n m ℓ (L / ℓ) w) mb (ca.cx0 pp x ζ v g vη))
    (B : CaZKAdv X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ L μ' μ'') (t : Tape) (s₀ : STape) :
    Pr[= true | caG0 ca cp enc setup ν B t] =
      Pr[= true | cp.zkGame setup sim (caZKRed ca enc ν B) false (t, s₀)] := by
  simp only [caG0, CPArg.zkGame, game, caZKRed]
  rw [StateT.run'_eq, StateT.run_bind, StateT.run'_eq, StateT.run_bind]
  rw [show StateT.run (liftM setup : RO X Y (CaPP q h d m n κA r s k n' nη)) ∅ =
    setup >>= fun pp => pure (pp, ∅) from rfl]
  simp only [bind_assoc, pure_bind, map_bind, StateT.run_bind]
  refine probOutput_bind_congr fun pp hpp => ?_
  simp only [runRO_bind, runRO_pure, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
  refine probOutput_bind_congr fun oc hoc => ?_
  by_cases hh : CaHonest ν pp oc.1.1 oc.1.2.1
  · rw [if_pos hh]
    simp only [caAtt, caChB, runRO_bind, StateT.run_bind, bind_assoc, map_bind, runRO_pure,
      StateT.run_pure, pure_bind]
    refine probOutput_bind_congr fun yp _ => ?_
    by_cases hg : CaGood n oc.1.1 oc.1.2.1 (ca.pre yp.1)
    · have hg' : WeightsDefined (caDataL n oc.1.1 oc.1.2.1) (ca.pre yp.1).2.2 (ca.pre yp.1).1 := hg
      simp only [hg', if_true, runRO_bind, StateT.run_bind, bind_assoc, runRO_pure,
        StateT.run_pure, pure_bind]
      refine probOutput_bind_congr fun lc _ => ?_
      refine probOutput_bind_congr fun cc hcc => ?_
      rw [if_pos (caRh_of_honest ca cp enc hℓd hd hL setup hRh pp hpp oc.1.1 oc.1.2.1 hh
        (ca.pre yp.1) lc.1
        _ _
        _ cc hcc)]
      simp only [Bool.false_eq_true, if_false, hh, hg, and_self, if_true, StateT.run_bind,
        map_bind, Option.elim]
      rfl
    · have hg' : ¬ WeightsDefined (caDataL n oc.1.1 oc.1.2.1) (ca.pre yp.1).2.2 (ca.pre yp.1).1 :=
        hg
      simp only [hg', if_false, runRO_pure, StateT.run_pure, pure_bind, Option.elim]
      simp only [map_pure, probOutput_pure, Bool.true_eq_false, if_false]
      symm
      refine probOutput_bind_eq_zero _ _ fun lc _ => probOutput_bind_eq_zero _ _ fun cc _ => ?_
      simp only [Bool.false_eq_true, if_false]
      split_ifs with h1 h2
      · exact absurd h2.2 hg
      · simp only [StateT.run_bind, map_bind]
        refine probOutput_bind_eq_zero _ _ fun _ _ => ?_
        simp [StateT.run_pure, runRO_pure]
      · simp [StateT.run_pure]
  · rw [if_neg hh]
    simp only [StateT.run_pure, map_pure, probOutput_pure, Bool.true_eq_false, if_false]
    symm
    simp only [caChB, runRO_bind, StateT.run_bind, bind_assoc, runRO_pure,
      StateT.run_pure, pure_bind]
    refine probOutput_bind_eq_zero _ _ fun yp _ => probOutput_bind_eq_zero _ _ fun lc _ =>
      probOutput_bind_eq_zero _ _ fun cc _ => ?_
    simp only [Bool.false_eq_true, if_false]
    split_ifs with h1 h2
    · exact absurd h2.1 hh
    · simp only [StateT.run_bind, map_bind]
      refine probOutput_bind_eq_zero _ _ fun _ _ => ?_
      simp [StateT.run_pure, runRO_pure]
    · simp [StateT.run_pure]

omit [DecidableEq 𝔽] [Fintype 𝔽] in
open Classical in
/-- **`Game_1` is the hiding game with real commitments** for `caHideRed`: LNP22's simulated game
uses the prover's tape only through `(t_A, t_B)`. -/
theorem caCpTrue_eq_hideFalse [Inhabited TA] [Inhabited TB] [Inhabited Pi]
    (setup : ProbComp (CaPP q h d m n κA r s k n' nη)) (ν : ℕ)
    (sim : Sim (CaPP q h d m n κA r s k n' nη) TA TB (CaCns q d n m κA r s k n' nη kF) Pi X Y
      STape)
    (hℓd : ℓ ∣ d) (hd : d ∣ 256) (hL : L ≤ d)
    (hRh : ∀ pp ∈ support setup, ∀ x (w : List (EntryCA q d m ℓ (L / ℓ)))
      (mb : Fin (0 + n' + nη) → Rq q d) (ζ : Fin (μ' + μ'') → 𝔽) (v g vη : 𝔽), x.length = n →
      RCALU ν L m ℓ pp x w →
      LNP22.Rel (negacyclic q d) 1 (ca.cx0 pp x ζ v g vη) (encodeCA n m ℓ (L / ℓ) w) mb →
      cp.Rh pp (encodeCA n m ℓ (L / ℓ) w) mb (ca.cx0 pp x ζ v g vη))
    (B : CaZKAdv X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ L μ' μ'') (t : Tape) (rt : STape) :
    Pr[= true | cp.zkGame setup sim (caZKRed ca enc ν B) true (t, rt)] =
      Pr[= true | cp.hideGame setup (caHideRed ca enc ν sim B) false (t, rt)] := by
  simp only [CPArg.zkGame, CPArg.hideGame, game, caZKRed, caHideRed, if_true, Bool.false_eq_true,
    if_false]
  rw [StateT.run'_eq, StateT.run_bind, StateT.run'_eq, StateT.run_bind]
  rw [show StateT.run (liftM setup : RO X Y (CaPP q h d m n κA r s k n' nη)) ∅ =
    setup >>= fun pp => pure (pp, ∅) from rfl]
  simp only [bind_assoc, pure_bind, map_bind, StateT.run_bind]
  refine probOutput_bind_congr fun pp hpp => ?_
  simp only [runRO_bind, runRO_pure, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
  refine probOutput_bind_congr fun oc hoc => ?_
  simp only [caChB, runRO_bind, StateT.run_bind, bind_assoc, runRO_pure,
    StateT.run_pure, pure_bind]
  refine probOutput_bind_congr fun yp _ => ?_
  refine probOutput_bind_congr fun lc _ => ?_
  by_cases hhg : CaHonest ν pp oc.1.1 oc.1.2.1 ∧ CaGood n oc.1.1 oc.1.2.1 (ca.pre yp.1)
  · rw [if_pos hhg]
    simp only [StateT.run_bind, map_bind]
    refine probOutput_bind_congr fun cc hcc => ?_
    rw [if_pos (caRh_of_honest ca cp enc hℓd hd hL setup hRh pp hpp oc.1.1 oc.1.2.1 hhg.1
      (ca.pre yp.1) lc.1 _
      _ _ cc hcc)]
    simp only [hhg, and_self, if_true, StateT.run_bind, map_bind]
  · rw [if_neg hhg]
    simp only [StateT.run_pure, map_pure, probOutput_pure, Bool.true_eq_false, if_false]
    refine probOutput_bind_eq_zero _ _ fun cc _ => ?_
    split_ifs with h1
    · simp only [StateT.run_bind, map_bind]
      refine probOutput_bind_eq_zero _ _ fun _ _ => ?_
      simp [StateT.run_pure, runRO_pure]
    · simp [StateT.run_pure]

end Games

/-! ## Sums over the prefixes -/

/-- **Sums over `Setup` and `𝒜`'s first stage** of a bound that holds on the support. -/
theorem tsum_choose_le {PP α : Type} (setup : ProbComp PP) (oc : PP → ProbComp α)
    (F G H : PP → α → ℝ≥0∞) (hFG : ∀ pp, ∀ o ∈ support (oc pp), F pp o ≤ G pp o + H pp o) :
    ∑' pp, Pr[= pp | setup] * ∑' o, Pr[= o | oc pp] * F pp o ≤
      ∑' pp, Pr[= pp | setup] * ∑' o, Pr[= o | oc pp] * G pp o +
        ∑' pp, Pr[= pp | setup] * ∑' o, Pr[= o | oc pp] * H pp o := by
  calc _ ≤ ∑' pp, Pr[= pp | setup] *
        (∑' o, Pr[= o | oc pp] * G pp o + ∑' o, Pr[= o | oc pp] * H pp o) :=
        ENNReal.tsum_le_tsum fun pp => mul_le_mul' le_rfl (by
          rw [← ENNReal.tsum_add]
          refine ENNReal.tsum_le_tsum fun o => ?_
          by_cases ho : o ∈ support (oc pp)
          · rw [← mul_add]; exact mul_le_mul' le_rfl (hFG pp o ho)
          · simp [probOutput_eq_zero_of_not_mem_support ho])
    _ = _ := by simp_rw [mul_add]; rw [ENNReal.tsum_add]

/-- A bound `δ` on the support bounds the sum. -/
theorem tsum_choose_const_le {PP α : Type} (setup : ProbComp PP) (oc : PP → ProbComp α)
    (H : PP → α → ℝ≥0∞) (δ : ℝ≥0∞) (hH : ∀ pp, ∀ o ∈ support (oc pp), H pp o ≤ δ) :
    ∑' pp, Pr[= pp | setup] * ∑' o, Pr[= o | oc pp] * H pp o ≤ δ := by
  calc _ ≤ ∑' pp, Pr[= pp | setup] * δ :=
        ENNReal.tsum_le_tsum fun pp => mul_le_mul' le_rfl (by
          calc _ ≤ ∑' o, Pr[= o | oc pp] * δ := ENNReal.tsum_le_tsum fun o => by
                by_cases ho : o ∈ support (oc pp)
                · exact mul_le_mul' le_rfl (hH pp o ho)
                · simp [probOutput_eq_zero_of_not_mem_support ho]
            _ ≤ δ := by
                rw [ENNReal.tsum_mul_right]
                exact mul_le_of_le_one_left' tsum_probOutput_le_one)
    _ ≤ δ := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_of_le_one_left' tsum_probOutput_le_one

theorem mixPr_mono {T : Type} (D : PMF T) (g g' : T → ProbComp Bool) (b : Bool)
    (hg : ∀ t, Pr[= b | g t] ≤ Pr[= b | g' t]) : mixPr D g b ≤ mixPr D g' b :=
  ENNReal.tsum_le_tsum fun t => mul_le_mul' le_rfl (hg t)

theorem mixPr_le_add₂ {T : Type} (D : PMF T) (g g₁ g₂ : T → ProbComp Bool) (b : Bool)
    (hg : ∀ t, Pr[= b | g t] ≤ Pr[= b | g₁ t] + Pr[= b | g₂ t]) :
    mixPr D g b ≤ mixPr D g₁ b + mixPr D g₂ b := by
  unfold mixPr
  calc _ ≤ ∑' t, D t * (Pr[= b | g₁ t] + Pr[= b | g₂ t]) :=
        ENNReal.tsum_le_tsum fun t => mul_le_mul' le_rfl (hg t)
    _ = _ := by simp_rw [mul_add]; rw [ENNReal.tsum_add]

theorem mixPr_le_const {T : Type} (D : PMF T) (g : T → ProbComp Bool) (b : Bool) (δ : ℝ≥0∞)
    (hg : ∀ t, Pr[= b | g t] ≤ δ) : mixPr D g b ≤ δ := by
  unfold mixPr
  calc _ ≤ ∑' t, D t * δ := ENNReal.tsum_le_tsum fun t => mul_le_mul' le_rfl (hg t)
    _ = δ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

section Thm

variable {q d : ℕ} [NeZero d] [Fact q.Prime] {h : ℕ} {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽]
  [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽] [Fintype Y] [Nonempty Y]
  {n m L ℓ μ' μ'' κ n' nη kF κA r s k : ℕ} {Wit' TA TB Pi Tape S₁ S₂ STape : Type}
  [Inhabited TA] [Inhabited TB] [Inhabited Pi] [SampleableType TA] [SampleableType TB]
  (ca : CaParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF)
  (cp : CaCP q d n m h κA r s k n' nη kF Wit' TA TB Pi X Y Tape S₁ S₂)
  (enc : CaIn (CALLA.Stmt (Fin h → ZMod q)) TA TB 𝔽 (CAPre 𝔽 (256 / ℓ)) (CaCh 𝔽 n h μ' μ'')
    (μ' + μ'') (DCA q ℓ) → X)
  [SampleableType (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))]

omit [DecidableEq 𝔽] [Fintype Y] [Nonempty Y] [Fintype 𝔽] [SampleableType 𝔽] in
open Classical in
/-- **The real game against `Game_0`** at one prover tape: `Game_0 ≤ real ≤ Game_0 + Pr[¬Good]`. -/
theorem caReal_le (setup : ProbComp (CaPP q h d m n κA r s k n' nη)) (ν T : ℕ)
    (B : CaZKAdv X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ L μ' μ'') (t : Tape × (Fin T → Tape)) :
    Pr[= true | zkGameRealT setup (caArg ca cp enc ν T) B t] ≤
        Pr[= true | caG0 ca cp enc setup ν B t.1] +
          Pr[= true | cp.hideGame setup (caGoodRed ca enc ν B) false (t.1, ())] ∧
      Pr[= true | caG0 ca cp enc setup ν B t.1] ≤
        Pr[= true | zkGameRealT setup (caArg ca cp enc ν T) B t] := by
  rw [caReal_eq ca cp enc setup ν T B t, caG0_eq ca cp enc setup ν B t.1,
    caGood_hide_eq ca cp enc setup ν B t.1 false]
  simp only [Bool.false_eq_true, if_false]
  constructor
  · refine tsum_choose_le _ _ _ _ _ fun pp o _ => ?_
    by_cases hh : CaHonest ν pp o.1.1 o.1.2.1
    · simp only [hh, if_true]
      exact (caRestart_le ca cp enc T B pp o.1.1 o.1.2.1 o.1.2.2 t o.2).1
    · simp [hh]
  · refine ENNReal.tsum_le_tsum fun pp => mul_le_mul' le_rfl
      (ENNReal.tsum_le_tsum fun o => mul_le_mul' le_rfl ?_)
    by_cases hh : CaHonest ν pp o.1.1 o.1.2.1
    · simp only [hh, if_true]
      exact (caRestart_le ca cp enc T B pp o.1.1 o.1.2.1 o.1.2.2 t o.2).2
    · simp [hh]

open Classical in
/-- **`Game_2` against `Game_4`** at one pair of tapes: `ε_mask + Q₁/#𝔽`-close. -/
theorem caHideG4_close (setup : ProbComp (CaPP q h d m n κA r s k n' nη)) (ν : ℕ)
    (Sh : CAShape n m (L / ℓ) (256 / ℓ) (d / ℓ) μ' μ'' κ) (hℓd : ℓ ∣ d) (hd : d ∣ 256)
    (hL : L ≤ d) (hL' : ca.hp.L = caLayout Sh) (hα₀ : ca.hp.α₀ ∈ tabCA q ℓ) (h2 : (2 : 𝔽) ≠ 0)
    (sim : Sim (CaPP q h d m n κA r s k n' nη) TA TB (CaCns q d n m κA r s k n' nη kF) Pi X Y
      STape)
    (henc : Function.Injective enc)
    (hζU : (PMF.uniformOfFintype Y).map ca.ζ = PMF.uniformOfFintype 𝔽)
    (hTA : ∀ t : TA, Pr[= t | ($ᵗ TA : ProbComp TA)] ≤ (Fintype.card 𝔽 : ℝ≥0∞)⁻¹)
    (B : CaZKAdv X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ L μ' μ'')
    (Q₁ : ℕ) (hQ₁ : ∀ pp, IsQueryBoundP (B.choose pp) IsHQuery Q₁) (t : Tape) (rt : STape) :
    Pr[= true | cp.hideGame setup (caHideRed ca enc ν sim B) true (t, rt)] ≤
        Pr[= true | caG4 ca enc setup ν sim B rt] +
          (εMask (μ' + μ'') κ kF q 𝔽 + Q₁ * (Fintype.card 𝔽 : ℝ≥0∞)⁻¹) ∧
      Pr[= true | caG4 ca enc setup ν sim B rt] ≤
        Pr[= true | cp.hideGame setup (caHideRed ca enc ν sim B) true (t, rt)] +
          (εMask (μ' + μ'') κ kF q 𝔽 + Q₁ * (Fintype.card 𝔽 : ℝ≥0∞)⁻¹) := by
  rw [caHide_true_eq ca cp enc setup ν sim B t rt, caG4_eq ca enc setup ν sim B rt]
  set δ := εMask (μ' + μ'') κ kF q 𝔽 + Q₁ * (Fintype.card 𝔽 : ℝ≥0∞)⁻¹
  have hpre : ∀ pp, ∀ o ∈ support ((runRO (B.choose pp)).run ∅),
      CaHonest ν pp o.1.1 o.1.2.1 →
      (∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] *
          Pr[= true | (caRealP ca enc sim B pp o.1.1 o.1.2.1 o.1.2.2 rt tA).run' o.2]) ≤
        (∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] *
          Pr[= true | (caSimP ca enc sim B pp o.1.1 o.1.2.1 o.1.2.2 rt tA).run' o.2]) + δ ∧
      (∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] *
          Pr[= true | (caSimP ca enc sim B pp o.1.1 o.1.2.1 o.1.2.2 rt tA).run' o.2]) ≤
        (∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] *
          Pr[= true | (caRealP ca enc sim B pp o.1.1 o.1.2.1 o.1.2.2 rt tA).run' o.2]) + δ := by
    intro pp o ho hh
    obtain ⟨L₀, hL₀, hLp⟩ := runRO_cache_list (B.choose pp) Q₁ (hQ₁ pp) ∅ o ho
    exact caPrefix_close ca enc henc hTA Sh hℓd hd hL hL' hα₀ h2 hζU sim B pp o.1.1 o.1.2.1 hh.1
      hh.2 o.1.2.2 rt o.2 Q₁ L₀ hL₀ fun p hp => (hLp p hp).resolve_left (by simp)
  constructor
  · refine (tsum_choose_le _ _ _ _ (fun _ _ => δ) fun pp o ho => ?_).trans
      (add_le_add le_rfl (tsum_choose_const_le _ _ _ δ fun _ _ _ => le_rfl))
    by_cases hh : CaHonest ν pp o.1.1 o.1.2.1
    · simp only [hh, if_true]; exact (hpre pp o ho hh).1
    · simp [hh]
  · refine (tsum_choose_le _ _ _ _ (fun _ _ => δ) fun pp o ho => ?_).trans
      (add_le_add le_rfl (tsum_choose_const_le _ _ _ δ fun _ _ _ => le_rfl))
    by_cases hh : CaHonest ν pp o.1.1 o.1.2.1
    · simp only [hh, if_true]; exact (hpre pp o ho hh).2
    · simp [hh]

open Classical in
/-- **`Game_4` against the simulated game** at one simulator tape: dropping the guard costs
`Q₁/#𝔽 + n/#𝔽`. -/
theorem caG4Sim_close (setup : ProbComp (CaPP q h d m n κA r s k n' nη)) (ν T : ℕ)
    (sim : Sim (CaPP q h d m n κA r s k n' nη) TA TB (CaCns q d n m κA r s k n' nη kF) Pi X Y
      STape)
    (henc : Function.Injective enc)
    (hpre : (PMF.uniformOfFintype Y).map ca.pre = preP 𝔽 (256 / ℓ))
    (hTA : ∀ t : TA, Pr[= t | ($ᵗ TA : ProbComp TA)] ≤ (Fintype.card 𝔽 : ℝ≥0∞)⁻¹)
    (B : CaZKAdv X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ L μ' μ'')
    (Q₁ : ℕ) (hQ₁ : ∀ pp, IsQueryBoundP (B.choose pp) IsHQuery Q₁) (rt : STape) :
    Pr[= true | caG4 ca enc setup ν sim B rt] ≤
        Pr[= true | zkGameSimT setup (caArg ca cp enc ν T) (caSim ca enc sim) B rt] ∧
      Pr[= true | zkGameSimT setup (caArg ca cp enc ν T) (caSim ca enc sim) B rt] ≤
        Pr[= true | caG4 ca enc setup ν sim B rt] +
          (Q₁ * (Fintype.card 𝔽 : ℝ≥0∞)⁻¹ + (n : ℝ≥0∞) / Fintype.card 𝔽) := by
  rw [caG4_eq ca enc setup ν sim B rt, caSimT_eq ca cp enc setup ν T sim B rt]
  set δ := Q₁ * (Fintype.card 𝔽 : ℝ≥0∞)⁻¹ + (n : ℝ≥0∞) / Fintype.card 𝔽
  constructor
  · refine ENNReal.tsum_le_tsum fun pp => mul_le_mul' le_rfl
      (ENNReal.tsum_le_tsum fun o => mul_le_mul' le_rfl ?_)
    by_cases hh : CaHonest ν pp o.1.1 o.1.2.1
    · simp only [hh, if_true]
      exact ENNReal.tsum_le_tsum fun tA => mul_le_mul' le_rfl
        (caSimP_guard ca enc sim B pp o.1.1 o.1.2.1 o.1.2.2 rt tA o.2).1
    · simp [hh]
  · refine (tsum_choose_le _ _ _ _ (fun _ _ => δ) fun pp o ho => ?_).trans
      (add_le_add le_rfl (tsum_choose_const_le _ _ _ δ fun _ _ _ => le_rfl))
    by_cases hh : CaHonest ν pp o.1.1 o.1.2.1
    · simp only [hh, if_true]
      obtain ⟨L₀, hL₀, hLp⟩ := runRO_cache_list (B.choose pp) Q₁ (hQ₁ pp) ∅ o ho
      have hng := caNotGood_le ca enc henc hTA hpre o.1.1 o.1.2.1 o.2 Q₁ L₀ hL₀
        fun p hp => (hLp p hp).resolve_left (by simp)
      calc _ ≤ ∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] *
            (Pr[= true | (caSimP ca enc sim B pp o.1.1 o.1.2.1 o.1.2.2 rt tA).run' o.2] +
              Pr[fun yp => ¬ CaGood n o.1.1 o.1.2.1 (ca.pre yp) |
                (runRO (FS.hashQ (Y := Y) (enc (o.1.1, tA, none)))).run' o.2]) :=
            ENNReal.tsum_le_tsum fun tA => mul_le_mul' le_rfl
              (caSimP_guard ca enc sim B pp o.1.1 o.1.2.1 o.1.2.2 rt tA o.2).2
        _ = _ := by simp_rw [mul_add]; rw [ENNReal.tsum_add]
        _ ≤ _ := add_le_add le_rfl hng
    · simp [hh]

omit [Inhabited TA] [Inhabited TB] [Inhabited Pi]
  [SampleableType (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))] in
open Classical in
/-- **`Pr[¬Good]` at a uniform `t_A`** over the game: at most `Q₁/#𝔽 + n/#𝔽`. -/
theorem caNGu_le (setup : ProbComp (CaPP q h d m n κA r s k n' nη)) (ν : ℕ)
    (henc : Function.Injective enc)
    (hpre : (PMF.uniformOfFintype Y).map ca.pre = preP 𝔽 (256 / ℓ))
    (hTA : ∀ t : TA, Pr[= t | ($ᵗ TA : ProbComp TA)] ≤ (Fintype.card 𝔽 : ℝ≥0∞)⁻¹)
    (B : CaZKAdv X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ L μ' μ'')
    (Q₁ : ℕ) (hQ₁ : ∀ pp, IsQueryBoundP (B.choose pp) IsHQuery Q₁) (t : Tape) :
    Pr[= true | cp.hideGame setup (caGoodRed ca enc ν B) true (t, ())] ≤
      Q₁ * (Fintype.card 𝔽 : ℝ≥0∞)⁻¹ + (n : ℝ≥0∞) / Fintype.card 𝔽 := by
  rw [caGood_hide_eq ca cp enc setup ν B t true]
  simp only [if_true]
  refine tsum_choose_const_le _ _ _ _ fun pp o ho => ?_
  by_cases hh : CaHonest ν pp o.1.1 o.1.2.1
  · simp only [hh, if_true]
    obtain ⟨L₀, hL₀, hLp⟩ := runRO_cache_list (B.choose pp) Q₁ (hQ₁ pp) ∅ o ho
    exact caNotGood_le ca enc henc hTA hpre o.1.1 o.1.2.1 o.2 Q₁ L₀ hL₀
      fun p hp => (hLp p hp).resolve_left (by simp)
  · simp [hh]

/-- **Zero-knowledge of the CA argument** (`thm:ca-protocol`): against an adversary whose first
stage makes at most `Q₁` queries to `H`, the simulation advantage of `caSim` is at most
`Adv_LNP22 + 2 Adv_MLWE + ε_mask + (2n + 3Q₁)/#𝔽`, where `Adv_LNP22 = cp.zkAdv` of `caZKRed` and the
two `Adv_MLWE` are `cp.hideAdv` of `caHideRed` and of `caGoodRed`; the paper has `ν ≥ n`.
- The parameters fit `caLUStmt` (`Sh`, `hℓd`, `hd`, `hL`, `hL'`, `hα₀`, `h2`), as for
  completeness.
- The honest triples of LNP22 contain those of the CA argument (`hRh`, as for completeness).
- `enc` is injective; the decoders of `(θ, τ, ψ)` and of `ζ_j` are uniform (`hpre`, `hζU`).
- A uniform `t_A` takes each value with probability at most `1/#𝔽` (`hTA`). -/
theorem caprot_zk (setup : ProbComp (CaPP q h d m n κA r s k n' nη)) (ν T : ℕ)
    (Sh : CAShape n m (L / ℓ) (256 / ℓ) (d / ℓ) μ' μ'' κ) (hℓd : ℓ ∣ d) (hd : d ∣ 256)
    (hL : L ≤ d) (hL' : ca.hp.L = caLayout Sh) (hα₀ : ca.hp.α₀ ∈ tabCA q ℓ) (h2 : (2 : 𝔽) ≠ 0)
    (sim : Sim (CaPP q h d m n κA r s k n' nη) TA TB (CaCns q d n m κA r s k n' nη kF) Pi X Y
      STape)
    (hRh : ∀ pp ∈ support setup, ∀ x (w : List (EntryCA q d m ℓ (L / ℓ)))
      (mb : Fin (0 + n' + nη) → Rq q d) (ζ : Fin (μ' + μ'') → 𝔽) (v g vη : 𝔽), x.length = n →
      RCALU ν L m ℓ pp x w →
      LNP22.Rel (negacyclic q d) 1 (ca.cx0 pp x ζ v g vη) (encodeCA n m ℓ (L / ℓ) w) mb →
      cp.Rh pp (encodeCA n m ℓ (L / ℓ) w) mb (ca.cx0 pp x ζ v g vη))
    (henc : Function.Injective enc)
    (hpre : (PMF.uniformOfFintype Y).map ca.pre = preP 𝔽 (256 / ℓ))
    (hζU : (PMF.uniformOfFintype Y).map ca.ζ = PMF.uniformOfFintype 𝔽)
    (hTA : ∀ t : TA, Pr[= t | ($ᵗ TA : ProbComp TA)] ≤ (Fintype.card 𝔽 : ℝ≥0∞)⁻¹)
    (B : CaZKAdv X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ L μ' μ'')
    (Q₁ : ℕ) (hQ₁ : ∀ pp, IsQueryBoundP (B.choose pp) IsHQuery Q₁) :
    zkAdvT setup (caArg ca cp enc ν T) sim.tapeD (caSim ca enc sim) B ≤
      cp.zkAdv setup sim (caZKRed ca enc ν B) + cp.hideAdv setup (caHideRed ca enc ν sim B) +
        cp.hideAdv setup (caGoodRed ca enc ν B) + (εMask (μ' + μ'') κ kF q 𝔽).toReal +
        (2 * n + 3 * Q₁ : ℕ) / Fintype.card 𝔽 := by
  classical
  set F : ℝ≥0∞ := (Fintype.card 𝔽 : ℝ≥0∞) with hF
  set δ₁ : ℝ≥0∞ := εMask (μ' + μ'') κ kF q 𝔽 + Q₁ * F⁻¹ with hδ₁
  set δ₂ : ℝ≥0∞ := Q₁ * F⁻¹ + (n : ℝ≥0∞) / F with hδ₂
  set D := cp.tapeD.bind fun t => sim.tapeD.map fun u => (t, u) with hD
  set GR := mixPr (caArg ca cp enc ν T).tapeD (zkGameRealT setup (caArg ca cp enc ν T) B) true
  set GS := mixPr sim.tapeD (zkGameSimT setup (caArg ca cp enc ν T) (caSim ca enc sim) B) true
  set G0 := mixPr cp.tapeD (caG0 ca cp enc setup ν B) true
  set NGr := mixPr cp.tapeD (fun t => cp.hideGame setup (caGoodRed ca enc ν B) false (t, ())) true
  set NGu := mixPr cp.tapeD (fun t => cp.hideGame setup (caGoodRed ca enc ν B) true (t, ())) true
  set G1 := mixPr D (cp.zkGame setup sim (caZKRed ca enc ν B) true) true
  set H2 := mixPr D (cp.hideGame setup (caHideRed ca enc ν sim B) true) true
  set G4 := mixPr sim.tapeD (caG4 ca enc setup ν sim B) true
  -- the real game and `Game_0`
  have hRe1 : GR ≤ G0 + NGr := by
    have hh := mixPr_le_add₂ (caArg ca cp enc ν T).tapeD (zkGameRealT setup (caArg ca cp enc ν T) B)
      (fun t => caG0 ca cp enc setup ν B t.1)
      (fun t => cp.hideGame setup (caGoodRed ca enc ν B) false (t.1, ())) true
      fun t => (caReal_le ca cp enc setup ν T B t).1
    rwa [show (caArg ca cp enc ν T).tapeD = cp.tapeD.bind fun t =>
        (piD cp.tapeD T).map fun u => (t, u) from rfl,
      mixPr_prod_fst cp.tapeD (piD cp.tapeD T) (caG0 ca cp enc setup ν B) true,
      mixPr_prod_fst cp.tapeD (piD cp.tapeD T)
        (fun t => cp.hideGame setup (caGoodRed ca enc ν B) false (t, ())) true] at hh
  have hRe2 : G0 ≤ GR := by
    have hh := mixPr_mono (caArg ca cp enc ν T).tapeD (fun t => caG0 ca cp enc setup ν B t.1)
      (zkGameRealT setup (caArg ca cp enc ν T) B) true
      fun t => (caReal_le ca cp enc setup ν T B t).2
    rwa [show (caArg ca cp enc ν T).tapeD = cp.tapeD.bind fun t =>
        (piD cp.tapeD T).map fun u => (t, u) from rfl,
      mixPr_prod_fst cp.tapeD (piD cp.tapeD T) (caG0 ca cp enc setup ν B) true] at hh
  -- `Game_0 → Game_1 → Game_2`
  have h0 : G0 = mixPr D (cp.zkGame setup sim (caZKRed ca enc ν B) false) true := by
    show mixPr cp.tapeD (caG0 ca cp enc setup ν B) true = _
    rw [← mixPr_prod_fst cp.tapeD sim.tapeD (caG0 ca cp enc setup ν B) true]
    exact mixPr_congr _ _ fun ts =>
      caG0_eq_cpFalse ca cp enc setup ν sim hℓd hd hL hRh B ts.1 ts.2
  have h1 : G1 = mixPr D (cp.hideGame setup (caHideRed ca enc ν sim B) false) true :=
    mixPr_congr _ _ fun ts => caCpTrue_eq_hideFalse ca cp enc setup ν sim hℓd hd hL hRh B ts.1 ts.2
  -- `Game_2 → Game_4`
  have hG4 : G4 = mixPr D (fun ts => caG4 ca enc setup ν sim B ts.2) true :=
    (mixPr_prod_snd cp.tapeD sim.tapeD _ true).symm
  have hHG : H2 ≤ G4 + δ₁ := by
    rw [hG4]
    exact mixPr_le_add D _ _ true δ₁ fun ts => (caHideG4_close ca cp enc setup ν Sh hℓd hd hL hL'
      hα₀ h2 sim henc hζU hTA B Q₁ hQ₁ ts.1 ts.2).1
  have hGH : G4 ≤ H2 + δ₁ := by
    rw [hG4]
    exact mixPr_le_add D _ _ true δ₁ fun ts => (caHideG4_close ca cp enc setup ν Sh hℓd hd hL hL'
      hα₀ h2 sim henc hζU hTA B Q₁ hQ₁ ts.1 ts.2).2
  -- `Game_4` and the simulated game
  have hS1 : G4 ≤ GS := mixPr_mono sim.tapeD _ _ true fun rt =>
    (caG4Sim_close ca cp enc setup ν T sim henc hpre hTA B Q₁ hQ₁ rt).1
  have hS2 : GS ≤ G4 + δ₂ := mixPr_le_add sim.tapeD _ _ true δ₂ fun rt =>
    (caG4Sim_close ca cp enc setup ν T sim henc hpre hTA B Q₁ hQ₁ rt).2
  -- `Pr[¬Good]`
  have hNGu : NGu ≤ δ₂ := mixPr_le_const cp.tapeD _ true δ₂ fun t =>
    caNGu_le ca cp enc setup ν henc hpre hTA B Q₁ hQ₁ t
  -- the advantages
  have hzk : cp.zkAdv setup sim (caZKRed ca enc ν B) = |G0.toReal - G1.toReal| := by
    rw [h0]; rfl
  have hhide : cp.hideAdv setup (caHideRed ca enc ν sim B) = |G1.toReal - H2.toReal| := by
    rw [h1]; rfl
  have e1 : mixPr (cp.tapeD.bind fun t => (caGoodRed ca enc ν B).tapeD.map fun r => (t, r))
      (cp.hideGame setup (caGoodRed ca enc ν B) false) true = NGr :=
    mixPr_prod_fst cp.tapeD (PMF.pure ())
      (fun t => cp.hideGame setup (caGoodRed ca enc ν B) false (t, ())) true
  have e2 : mixPr (cp.tapeD.bind fun t => (caGoodRed ca enc ν B).tapeD.map fun r => (t, r))
      (cp.hideGame setup (caGoodRed ca enc ν B) true) true = NGu :=
    mixPr_prod_fst cp.tapeD (PMF.pure ())
      (fun t => cp.hideGame setup (caGoodRed ca enc ν B) true (t, ())) true
  have hgood : cp.hideAdv setup (caGoodRed ca enc ν B) = |NGr.toReal - NGu.toReal| := by
    unfold CPArg.hideAdv
    rw [e1, e2]
  -- to the reals
  have hFne : F ≠ 0 := by rw [hF]; exact_mod_cast Fintype.card_ne_zero
  have hFtop : F ≠ ⊤ := ENNReal.natCast_ne_top _
  have hεne : εMask (μ' + μ'') κ kF q 𝔽 ≠ ⊤ := by
    unfold εMask
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hFne,
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) ?_⟩
    exact pow_ne_zero _ (by exact_mod_cast (Fact.out : q.Prime).ne_zero)
  have hQne : (Q₁ : ℝ≥0∞) * F⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr hFne)
  have hnne : (n : ℝ≥0∞) / F ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hFne
  have hδ₁ne : δ₁ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hεne, hQne⟩
  have hδ₂ne : δ₂ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hQne, hnne⟩
  have hFR : F.toReal = (Fintype.card 𝔽 : ℝ) := by rw [hF, ENNReal.toReal_natCast]
  have hQR : ((Q₁ : ℝ≥0∞) * F⁻¹).toReal = Q₁ / Fintype.card 𝔽 := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, hFR, div_eq_mul_inv]
  have hnR : ((n : ℝ≥0∞) / F).toReal = n / Fintype.card 𝔽 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, hFR]
  have hδ₁R : δ₁.toReal = (εMask (μ' + μ'') κ kF q 𝔽).toReal + Q₁ / Fintype.card 𝔽 := by
    rw [hδ₁, ENNReal.toReal_add hεne hQne, hQR]
  have hδ₂R : δ₂.toReal = Q₁ / Fintype.card 𝔽 + n / Fintype.card 𝔽 := by
    rw [hδ₂, ENNReal.toReal_add hQne hnne, hQR, hnR]
  have hR : ∀ {a b c : ℝ≥0∞}, a ≠ ⊤ → b ≠ ⊤ → c ≠ ⊤ → a ≤ b + c →
      a.toReal ≤ b.toReal + c.toReal := fun ha hb hc hle => by
    rw [← ENNReal.toReal_add hb hc]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hb, hc⟩) hle
  have hR' : ∀ {a b : ℝ≥0∞}, b ≠ ⊤ → a ≤ b → a.toReal ≤ b.toReal :=
    fun hb hle => ENNReal.toReal_mono hb hle
  have hGRne : GR ≠ ⊤ := mixPr_ne_top _ _ _
  have hGSne : GS ≠ ⊤ := mixPr_ne_top _ _ _
  have hG0ne : G0 ≠ ⊤ := mixPr_ne_top _ _ _
  have hNGrne : NGr ≠ ⊤ := mixPr_ne_top _ _ _
  have hNGune : NGu ≠ ⊤ := mixPr_ne_top _ _ _
  have hH2ne : H2 ≠ ⊤ := mixPr_ne_top _ _ _
  have hG4ne : G4 ≠ ⊤ := mixPr_ne_top _ _ _
  have a1 := hR hGRne hG0ne hNGrne hRe1
  have a2 := hR' hGRne hRe2
  have a3 := hR hH2ne hG4ne hδ₁ne hHG
  have a4 := hR hG4ne hH2ne hδ₁ne hGH
  have a5 := hR' hGSne hS1
  have a6 := hR hGSne hG4ne hδ₂ne hS2
  have a7 := hR' hδ₂ne hNGu
  have b1 := abs_le.mp (le_of_eq hzk.symm)
  have b2 := abs_le.mp (le_of_eq hhide.symm)
  have b3 := abs_le.mp (le_of_eq hgood.symm)
  unfold zkAdvT
  rw [hδ₁R] at a3 a4
  rw [hδ₂R] at a6 a7
  push_cast
  rw [abs_sub_le_iff]
  constructor
  · have : (2 * (n : ℝ) + 3 * Q₁) / Fintype.card 𝔽 =
        2 * (n / Fintype.card 𝔽) + 3 * (Q₁ / Fintype.card 𝔽) := by ring
    rw [this]
    linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
  · have : (2 * (n : ℝ) + 3 * Q₁) / Fintype.card 𝔽 =
        2 * (n / Fintype.card 𝔽) + 3 * (Q₁ / Fintype.card 𝔽) := by ring
    rw [this]
    have hn0 : (0 : ℝ) ≤ n / Fintype.card 𝔽 := by positivity
    have hQ0 : (0 : ℝ) ≤ Q₁ / Fintype.card 𝔽 := by positivity
    have hg0 : 0 ≤ cp.hideAdv setup (caGoodRed ca enc ν B) := abs_nonneg _
    linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

end Thm

end CALLA.CP
