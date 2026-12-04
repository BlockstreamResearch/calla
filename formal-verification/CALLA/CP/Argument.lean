import CALLA.Core.Tape
import CALLA.FS.Cache

/-! # Commit-then-prove arguments (`section:lnp22`)

The lookup and CA arguments use LNP22 as a black box whose statement `𝕩_0'` contains the
commitment `cm = (t_A, t_B)`: the prover commits to `x` (`t_A`), then to `m` (`t_B`), possibly
after challenges on `t_A`, and finally proves constraints chosen after `cm`.

- **One hash domain.** The outer protocol (the lookup rounds) and LNP22 query the same random
  oracle `H : X → Y`. The outer protocol queries only the points of a set `D`, LNP22 none of them
  (`CPArg.Off`), so the two never share a point.
- **Completeness** (`CPArg.CompletenessErrorAvg`, `def:completeness` on average over `Setup`): the
  choosers of `x`, `m` and the constraints may query `H` at points of `D` only (they stand for the
  honest outer rounds), never at LNP22's.
- **Knowledge soundness** (`CPArg.ksAdv`): the game of `def:knowledge-soundness` for statements
  `(t_A, t_B, constraints)` and the relation `R`, against any prover; for LNP22 a witness is a
  relaxed opening of `cm` that satisfies the constraints.
- **Binding** (`CPArg.Binding`, `CPArg.BindingA`): two witnesses for one `t_A` (and one `t_B`)
  whose openings differ give a solution to a hard problem (for LNP22, MSIS for `[A ‖ A_ρ]`).
- **Zero-knowledge** (`CPArg.zkAdv`, `section:lnp22`): the adversary chooses `x`, then `m` after
  seeing `t_A`, then the constraints after seeing `cm`; the challenger computes `cm` with the `ρ` of
  its own tape, so the adversary never sees `ρ`. The simulator receives the real `cm` and the
  constraints, and produces the rest of the proof. -/

open OracleComp OracleSpec ENNReal

namespace CALLA.CP

variable {X Y : Type} [DecidableEq X] [SampleableType Y]

open Classical in
/-- `oa` queries `H` at no point of `D` (coins are allowed). -/
def Avoids {α : Type} (oa : OracleComp (spec X Y) α) (D : Set X) : Prop :=
  IsQueryBoundP oa (fun t => ∃ x ∈ D, t = Sum.inr x) 0

open Classical in
/-- `oa` queries `H` at points of `D` only. -/
def Within {α : Type} (oa : OracleComp (spec X Y) α) (D : Set X) : Prop :=
  IsQueryBoundP oa (fun t => ∃ x, x ∉ D ∧ t = Sum.inr x) 0

/-- **A commit-then-prove non-interactive argument.** The honest prover reads a tape drawn from
`tapeD` (for LNP22: `ρ`, the pads and the attempts' coins); `commitA` and `commitB` compute `t_A`
and `t_B` from it. -/
structure CPArg (PP XA MB Cns Wit TA TB Proof X Y Tape S₁ S₂ : Type) where
  /-- The knowledge relation: a witness for the commitment and the constraints. -/
  R : PP → TA × TB × Cns → Wit → Prop
  /-- The honest triples: short `x`, and `(x, m)` satisfies the constraints. -/
  Rh : PP → XA → MB → Cns → Prop
  /-- The opening that a witness gives: its `x̄` … -/
  openA : Wit → XA
  /-- … and its `m̄`. -/
  openB : Wit → MB
  tapeD : PMF Tape
  commitA : PP → XA → Tape → TA × S₁
  commitB : PP → S₁ → MB → TB × S₂
  prove : PP → S₂ → Cns → OracleComp (spec X Y) Proof
  verify : PP → TA × TB × Cns → Proof → OracleComp (spec X Y) Bool

variable {PP XA MB Cns Wit TA TB Proof Tape S₁ S₂ : Type}

/-- The argument's prover and verifier never query `H` at a point of `D`. -/
def CPArg.Off (cp : CPArg PP XA MB Cns Wit TA TB Proof X Y Tape S₁ S₂) (D : Set X) : Prop :=
  (∀ pp s cns, Avoids (cp.prove pp s cns) D) ∧ (∀ pp st π, Avoids (cp.verify pp st π) D)

/-- The completeness game at the tape `t`: `Setup`, the choosers of `x`, `m` and the
constraints around the commitments (they pass a state `St` along; the last one may also return
data `St'` that the game ignores), the honest proof, the verifier. -/
noncomputable def CPArg.completeGame (setup : ProbComp PP)
    (cp : CPArg PP XA MB Cns Wit TA TB Proof X Y Tape S₁ S₂) {St St' : Type}
    (chA : PP → OracleComp (spec X Y) (XA × St))
    (chB : PP → St → TA → OracleComp (spec X Y) (MB × St))
    (chC : PP → St → TA → TB → OracleComp (spec X Y) (Cns × St')) (t : Tape) : ProbComp Bool :=
  setup >>= fun pp => game (do
    let a ← runRO (chA pp)
    let c₁ := cp.commitA pp a.1 t
    let b ← runRO (chB pp a.2 c₁.1)
    let c₂ := cp.commitB pp c₁.2 b.1
    let c ← runRO (chC pp b.2 c₁.1 c₂.1)
    let π ← runRO (cp.prove pp c₂.2 c.1)
    runRO (cp.verify pp (c₁.1, c₂.1, c.1) π))

/-- **Completeness error at most `ε`** (`def:completeness`, on average over `Setup`): for choosers
that query `H` at points of `D` only and choose honest triples, the honest proof is rejected with
probability at most `ε`. -/
def CPArg.CompletenessErrorAvg (setup : ProbComp PP)
    (cp : CPArg PP XA MB Cns Wit TA TB Proof X Y Tape S₁ S₂) (D : Set X) (ε : ℝ≥0∞) : Prop :=
  ∀ (St St' : Type) (chA : PP → OracleComp (spec X Y) (XA × St))
    (chB : PP → St → TA → OracleComp (spec X Y) (MB × St))
    (chC : PP → St → TA → TB → OracleComp (spec X Y) (Cns × St')),
    (∀ pp, Within (chA pp) D) → (∀ pp σ tA, Within (chB pp σ tA) D) →
    (∀ pp σ tA tB, Within (chC pp σ tA tB) D) →
    (∀ pp ∈ support setup, ∀ t ∈ cp.tapeD.support, ∀ a ∈ support (chA pp),
      ∀ b ∈ support (chB pp a.2 (cp.commitA pp a.1 t).1),
      ∀ c ∈ support (chC pp b.2 (cp.commitA pp a.1 t).1
        (cp.commitB pp (cp.commitA pp a.1 t).2 b.1).1), cp.Rh pp a.1 b.1 c.1) →
    mixPr cp.tapeD (cp.completeGame setup chA chB chC) false ≤ ε

theorem CPArg.CompletenessErrorAvg.mono {setup : ProbComp PP}
    {cp : CPArg PP XA MB Cns Wit TA TB Proof X Y Tape S₁ S₂} {D : Set X} {ε ε' : ℝ≥0∞}
    (h : cp.CompletenessErrorAvg setup D ε) (hε : ε ≤ ε') : cp.CompletenessErrorAvg setup D ε' :=
  fun St St' chA chB chC hA hB hC hRh => (h St St' chA chB chC hA hB hC hRh).trans hε

/-- The argument for statements `(t_A, t_B, constraints)` and the relation `R`, for the
knowledge-soundness game (which never runs the honest prover, so `prove` is a placeholder). -/
def CPArg.toKS [Inhabited Proof] (cp : CPArg PP XA MB Cns Wit TA TB Proof X Y Tape S₁ S₂) :
    Argument PP (TA × TB × Cns) Wit Proof X Y where
  R := cp.R
  Rh := fun _ _ _ => False
  Rh_sub := fun _ _ _ h => h.elim
  prove _ _ _ := pure default
  verify := cp.verify

/-- **The knowledge error** of `E` against `𝒫*` (`def:knowledge-soundness`, `section:lnp22`): the
prover outputs `(t_A, t_B, constraints)` and a proof, adaptively. -/
noncomputable def CPArg.ksAdv [Inhabited Proof] (setup : ProbComp PP)
    (cp : CPArg PP XA MB Cns Wit TA TB Proof X Y Tape S₁ S₂)
    (E : Extractor PP (TA × TB × Cns) Wit Proof X Y) (P : Prover PP (TA × TB × Cns) Proof X Y) :
    ℝ≥0∞ :=
  CALLA.ksAdv setup cp.toKS E P

/-- **Binding for one commitment**: two witnesses for the same `(t_A, t_B)`, with any constraints,
whose openings differ give a solution `sol w w'` that `good` accepts. -/
def CPArg.Binding (cp : CPArg PP XA MB Cns Wit TA TB Proof X Y Tape S₁ S₂) {Sol : Type}
    (sol : PP → Wit → Wit → Option Sol) (good : PP → Sol → Prop) : Prop :=
  ∀ pp tA tB cns cns' w w', cp.R pp (tA, tB, cns) w → cp.R pp (tA, tB, cns') w' →
    (cp.openA w, cp.openB w) ≠ (cp.openA w', cp.openB w') → ∃ u, sol pp w w' = some u ∧ good pp u

/-- **Binding of `t_A`**: two witnesses for the same `t_A`, with any `t_B` and constraints, whose
`x̄` differ give a solution (the CA protocol's early challenge needs it). -/
def CPArg.BindingA (cp : CPArg PP XA MB Cns Wit TA TB Proof X Y Tape S₁ S₂) {Sol : Type}
    (sol : PP → Wit → Wit → Option Sol) (good : PP → Sol → Prop) : Prop :=
  ∀ pp tA tB tB' cns cns' w w', cp.R pp (tA, tB, cns) w → cp.R pp (tA, tB', cns') w' →
    cp.openA w ≠ cp.openA w' → ∃ u, sol pp w w' = some u ∧ good pp u

/-- A three-stage adversary against zero-knowledge (`section:lnp22`): it chooses `x`, then `m`
after seeing `t_A`, then the constraints after seeing `t_B`. -/
structure ZKAdv (PP XA MB Cns TA TB Proof X Y : Type) where
  S₁ : Type
  S₂ : Type
  S₃ : Type
  chooseA : PP → OracleComp (spec X Y) (XA × S₁)
  chooseB : S₁ → TA → OracleComp (spec X Y) (MB × S₂)
  chooseC : S₂ → TB → OracleComp (spec X Y) (Cns × S₃)
  guess : S₃ → Proof → OracleComp (spec X Y) Bool

/-- A simulator: from the real commitment and the constraints, the rest of the proof. It may
program `H`. -/
structure Sim (PP TA TB Cns Proof X Y STape : Type) where
  tapeD : PMF STape
  simP : PP → TA × TB × Cns → STape → RO X Y Proof

variable {STape : Type}

/-- **The zero-knowledge game** (`section:lnp22`) at the prover's tape `t` (which holds `ρ`) and
the simulator's tape `s`: the real proof for `b = false`, the simulated one for `b = true`;
`false` if the triple is not honest. Both sides compute `cm` from `t`. -/
noncomputable def CPArg.zkGame (setup : ProbComp PP)
    (cp : CPArg PP XA MB Cns Wit TA TB Proof X Y Tape S₁ S₂) (sim : Sim PP TA TB Cns Proof X Y STape)
    (B : ZKAdv PP XA MB Cns TA TB Proof X Y) (b : Bool) (ts : Tape × STape) : ProbComp Bool := by
  classical
  exact game (do
    let pp ← (liftM setup : RO X Y PP)
    let (xa, st₁) ← runRO (B.chooseA pp)
    let c₁ := cp.commitA pp xa ts.1
    let (mb, st₂) ← runRO (B.chooseB st₁ c₁.1)
    let c₂ := cp.commitB pp c₁.2 mb
    let (cns, st₃) ← runRO (B.chooseC st₂ c₂.1)
    if cp.Rh pp xa mb cns then
      let π ← if b then sim.simP pp (c₁.1, c₂.1, cns) ts.2 else runRO (cp.prove pp c₂.2 cns)
      runRO (B.guess st₃ π)
    else pure false)

/-- The joint law of the two tapes. -/
noncomputable def CPArg.tapes (cp : CPArg PP XA MB Cns Wit TA TB Proof X Y Tape S₁ S₂)
    (sim : Sim PP TA TB Cns Proof X Y STape) : PMF (Tape × STape) :=
  cp.tapeD.bind fun t => sim.tapeD.map fun s => (t, s)

/-- **The simulation advantage** `Adv_LNP22` (`section:lnp22`). -/
noncomputable def CPArg.zkAdv (setup : ProbComp PP)
    (cp : CPArg PP XA MB Cns Wit TA TB Proof X Y Tape S₁ S₂) (sim : Sim PP TA TB Cns Proof X Y STape)
    (B : ZKAdv PP XA MB Cns TA TB Proof X Y) : ℝ :=
  |(mixPr (cp.tapes sim) (cp.zkGame setup sim B false) true).toReal -
    (mixPr (cp.tapes sim) (cp.zkGame setup sim B true) true).toReal|

/-- **A two-stage adversary against hiding**, with its own tape: it chooses `x`, then `m` after
seeing `t_A`, and guesses after seeing `t_B`. Its stages run against the random oracle and may
program it (the commitment does not use `H`). -/
structure HideAdv (PP XA MB TA TB X Y : Type) where
  RT : Type
  tapeD : PMF RT
  S₁ : Type
  S₂ : Type
  chooseA : PP → RT → RO X Y (XA × S₁)
  chooseB : S₁ → TA → RO X Y (MB × S₂)
  guess : S₂ → TB → RO X Y Bool

/-- **The hiding game** (`app:def-commitments`) at the prover's tape `t` and the adversary's tape
`r`: the real `(t_A, t_B)` from `t` for `b = false`, uniform ones for `b = true`. -/
noncomputable def CPArg.hideGame [SampleableType TA] [SampleableType TB] (setup : ProbComp PP)
    (cp : CPArg PP XA MB Cns Wit TA TB Proof X Y Tape S₁ S₂) (B : HideAdv PP XA MB TA TB X Y)
    (b : Bool) (tr : Tape × B.RT) : ProbComp Bool :=
  game (do
    let pp ← (liftM setup : RO X Y PP)
    let a ← B.chooseA pp tr.2
    let c₁ := cp.commitA pp a.1 tr.1
    let tA ← if b then (liftM ($ᵗ TA : ProbComp TA) : RO X Y TA) else pure c₁.1
    let m ← B.chooseB a.2 tA
    let tB ← if b then (liftM ($ᵗ TB : ProbComp TB) : RO X Y TB) else
      pure (cp.commitB pp c₁.2 m.1).1
    B.guess m.2 tB)

/-- **The hiding advantage** `Adv_MLWE` of `thm:lookup` (`app:def-commitments`): real against
uniform `(t_A, t_B)`, for an adversary that chooses `m` after `t_A`. -/
noncomputable def CPArg.hideAdv [SampleableType TA] [SampleableType TB] (setup : ProbComp PP)
    (cp : CPArg PP XA MB Cns Wit TA TB Proof X Y Tape S₁ S₂) (B : HideAdv PP XA MB TA TB X Y) : ℝ :=
  |(mixPr (cp.tapeD.bind fun t => B.tapeD.map fun r => (t, r)) (cp.hideGame setup B false) true).toReal -
    (mixPr (cp.tapeD.bind fun t => B.tapeD.map fun r => (t, r)) (cp.hideGame setup B true) true).toReal|

/-- Sanity check: an adversary that never chooses an honest triple has no advantage. -/
theorem CPArg.zkAdv_eq_zero_of_not_honest (setup : ProbComp PP)
    (cp : CPArg PP XA MB Cns Wit TA TB Proof X Y Tape S₁ S₂) (sim : Sim PP TA TB Cns Proof X Y STape)
    (B : ZKAdv PP XA MB Cns TA TB Proof X Y) (h : ∀ pp xa mb cns, ¬ cp.Rh pp xa mb cns) :
    cp.zkAdv setup sim B = 0 := by
  have heq : ∀ ts, cp.zkGame setup sim B false ts = cp.zkGame setup sim B true ts := by
    intro ts
    simp [CPArg.zkGame, h]
  unfold CPArg.zkAdv
  rw [funext heq, sub_self, abs_zero]

end CALLA.CP
