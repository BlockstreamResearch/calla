import CALLA.LNP22.CP.Hide
import CALLA.LNP22.ZK
import CALLA.FS.ZK

/-! # The simulator of the commit-then-prove LNP22 (`section:lnp22`)

- **The staged game** (`stagedP`): after `cm`, the prover sends `t_p` and reads `ψ` from `H`, sends
  `p̂` and reads `ϑ` from `H`, and finally outputs a transcript and the answer `y₂` of its round-2
  point, which it programs into `H`. A strategy (`CPStrat`) fixes `t_p`, `p̂` as a function of the
  first answer, and the outcome as a function of the first two; the simulator and the hybrids of
  `cp_zk` are staged games.
- **The simulator** (`cpSim`): a uniform `t_p`, `p̂ ← padD`, and `T` ideal attempts, each with the
  ideal rejection components, a uniform `t_Φ` and a uniform answer `y₂`; the first accepted one gives
  the transcript with `t_y` and `v` from the verifier's equations (`cmpl`), at the real `cm`. It uses
  no witness and no `ρ`. -/

open ENNReal Matrix OracleComp OracleSpec

namespace CALLA.LNP22

/-- **A strategy after `cm`**: `t_p`, `p̂` from the first answer, and the outcome (a transcript and
the answer of its round-2 point, or `none`) from the first two. -/
structure CPStrat (R Y : Type) (κ m r n s k : ℕ) where
  tp : Fin k → R
  ph : Y → Fin k → R
  out : Y → Y → Option (Transcript R κ m r n s k 0 × Y)

/-- The ideal rejection components of an attempt without projections: the responses `z`, `z_ρ` if
accepted. -/
abbrev CPCompsI (m r d : ℕ) :=
  (Fin 0 → Option (Fin 256 → ℤ)) × Option (Fin (m * d) → ℤ) × Option (Fin (r * d) → ℤ)

/-- **The simulator's tape**: `t_p`, `p̂`, and `T` ideal attempts with their `t_Φ` and answer. -/
structure CPSimTape (R Y : Type) (m r d k T : ℕ) where
  tp : Fin k → R
  ph : Fin k → R
  att : Fin T → CPCompsI m r d × R × Y

section Staged

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M : ℕ} (pa : CPParams Y R q d κ m r n s k N M) (Xo : Type) [Inhabited Y]

/-- The staged game's round-0 point. -/
def stP0 (cns : Stmt R d κ m r n s k N M 0) (tA : Fin κ → R) (tB : L n s → R) (tp : Fin k → R) :
    CPX Xo R Y d κ m r n s k N M :=
  (0, (Sum.inr (cns, ((tA, tB, tp), none)), fun _ => none))

/-- The staged game's round-1 point. -/
def stP1 (cns : Stmt R d κ m r n s k N M 0) (tA : Fin κ → R) (tB : L n s → R) (tp ph : Fin k → R)
    (y₀ : Y) : CPX Xo R Y d κ m r n s k N M :=
  (1, (Sum.inr (cns, ((tA, tB, tp), some (ph, none))), FS.before 1 ![y₀, default, default]))

/-- The round-2 point of a transcript, at the statement's `cm`. -/
def stP2 (cns : Stmt R d κ m r n s k N M 0) (tA : Fin κ → R) (tB : L n s → R)
    (tr : Transcript R κ m r n s k 0) (y₀ y₁ : Y) : CPX Xo R Y d κ m r n s k N M :=
  (2, (Sum.inr (cns, cpfx 2 { tr with tA := tA, tB := tB }), FS.before 2 ![y₀, y₁, default]))

variable [SampleableType Y] [DecidableEq (CPXc Xo R Y d κ m r n s k N M)]

/-- **The staged game**: `ψ` and `ϑ` read from `H` at the points of `t_p` and `p̂`, then the
strategy's outcome, whose round-2 point is programmed with its answer. -/
noncomputable def stagedP (cns : Stmt R d κ m r n s k N M 0) (tA : Fin κ → R) (tB : L n s → R)
    (σ : CPStrat R Y κ m r n s k) :
    RO (CPX Xo R Y d κ m r n s k N M) Y (CPProof R Y κ m r n s k) := do
  let y₀ ← runRO (FS.hashQ (stP0 Xo cns tA tB σ.tp))
  let y₁ ← runRO (FS.hashQ (stP1 Xo cns tA tB σ.tp (σ.ph y₀) y₀))
  (σ.out y₀ y₁).elim (pure none) fun o => do
    modify fun c => c.cacheQuery (stP2 Xo cns tA tB o.1 y₀ y₁) o.2
    pure (some (o.1, ![y₀, y₁, o.2]))

end Staged

section Sim

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M : ℕ} (pa : CPParams Y R q d κ m r n s k N M) {PP : Type} (Xo : Type)
  [Inhabited Y]

/-- **The simulator's outcome**: the first accepted ideal attempt's transcript, with `t_y` and `v`
from the verifier's equations at the real `cm`, `t_p`, `p̂`, its `t_Φ` and responses, and the
challenges of the answers `y₀`, `y₁` and its own `y₂`. -/
noncomputable def simOut (cns : Stmt R d κ m r n s k N M 0) (tA : Fin κ → R) (tB : L n s → R)
    {T : ℕ} (st : CPSimTape R Y m r d k T) (y₀ y₁ : Y) :
    Option (Transcript R κ m r n s k 0 × Y) :=
  FS.firstOf T fun j => (zOf (st.att j).1).map fun zz =>
    (cmpl Rg cns (chal3 pa.dc cns.mi ![y₀, y₁, (st.att j).2.2]) tA tB st.tp zz.1 st.ph
      (st.att j).2.1 (ofIntCoef Rg zz.2.1) (ofIntCoef Rg zz.2.2), (st.att j).2.2)

variable [Fintype R] [Fintype Y] [Nonempty Y] [SampleableType Y]
  [DecidableEq (CPXc Xo R Y d κ m r n s k N M)]

/-- The law of one ideal attempt: the ideal components, a uniform `t_Φ`, a uniform answer. -/
noncomputable def CPParams.simAttD : PMF (CPCompsI m r d × R × Y) :=
  (compsIdeal pa.st₀ pa.hσ pa.hσρ pa.hσi pa.Ms pa.Mz pa.Mρ).bind fun cz =>
    (PMF.uniformOfFintype R).bind fun tΦ => (PMF.uniformOfFintype Y).map fun y => (cz, tΦ, y)

/-- **The simulator of the commit-then-prove LNP22**: the staged game with a uniform `t_p`,
`p̂ ← padD` and the first accepted of `T` ideal attempts (`simOut`). -/
noncomputable def cpSim (T : ℕ) :
    CP.Sim PP (Fin κ → R) (L n s → R) (Stmt R d κ m r n s k N M 0) (CPProof R Y κ m r n s k)
      (CPX Xo R Y d κ m r n s k N M) Y (CPSimTape R Y m r d k T) where
  tapeD := (PMF.uniformOfFintype (Fin k → R)).bind fun tp => pa.padD.bind fun ph =>
    (pmfPi fun _ : Fin T => pa.simAttD).map fun att => ⟨tp, ph, att⟩
  simP _ x st := stagedP Xo x.2.2 x.1 x.2.1 ⟨st.tp, fun _ => st.ph, simOut Rg pa x.2.2 x.1 x.2.1 st⟩

end Sim

end CALLA.LNP22
