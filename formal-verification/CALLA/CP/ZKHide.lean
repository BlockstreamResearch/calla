import CALLA.CP.Argument

/-! # The simulated zero-knowledge game as a hiding game

`CPArg.zkHideP`: a zero-knowledge adversary and a prover, run as an adversary against the hiding of
`cm` (its tape is the prover's); `CPArg.zkHide` with the simulator. With the real `cm`, its hiding game is the zero-knowledge
game's simulated side (`zkGame_true_eq_hideGame_false`); with uniform `t_A`, `t_B`, it is the
simulated side at a uniform `cm`. -/

open OracleComp OracleSpec ENNReal

namespace CALLA.CP

variable {X Y : Type} [DecidableEq X] [SampleableType Y]
  {PP XA MB Cns Wit TA TB Proof Tape S₁ S₂ STape : Type}

open Classical in
/-- **A zero-knowledge adversary with a prover, as a hiding adversary**: the adversary's three
choices around `t_A` and `t_B`, then, on an honest triple, the prover's proof (from `pp`, `x`, `m`,
`t_A`, `t_B`, the constraints and its tape `RT`) and the guess. -/
noncomputable def CPArg.zkHideP (cp : CPArg PP XA MB Cns Wit TA TB Proof X Y Tape S₁ S₂) {RT : Type}
    (RTD : PMF RT) (prv : PP → XA → MB → TA → TB → Cns → RT → RO X Y Proof)
    (B : ZKAdv PP XA MB Cns TA TB Proof X Y) : HideAdv PP XA MB TA TB X Y where
  RT := RT
  tapeD := RTD
  S₁ := PP × RT × XA × B.S₁
  S₂ := PP × RT × XA × MB × TA × B.S₂
  chooseA pp r := do
    let o ← runRO (B.chooseA pp)
    pure (o.1, (pp, r, o.1, o.2))
  chooseB s₁ tA := do
    let o ← runRO (B.chooseB s₁.2.2.2 tA)
    pure (o.1, (s₁.1, s₁.2.1, s₁.2.2.1, o.1, tA, o.2))
  guess s₂ tB := do
    let o ← runRO (B.chooseC s₂.2.2.2.2.2 tB)
    if cp.Rh s₂.1 s₂.2.2.1 s₂.2.2.2.1 o.1 then do
      let π ← prv s₂.1 s₂.2.2.1 s₂.2.2.2.1 s₂.2.2.2.2.1 tB o.1 s₂.2.1
      runRO (B.guess o.2 π)
    else pure false

/-- **The zero-knowledge adversary and the simulator as a hiding adversary** (`zkHideP` with the
simulator). -/
noncomputable def CPArg.zkHide (cp : CPArg PP XA MB Cns Wit TA TB Proof X Y Tape S₁ S₂)
    (sim : Sim PP TA TB Cns Proof X Y STape) (B : ZKAdv PP XA MB Cns TA TB Proof X Y) :
    HideAdv PP XA MB TA TB X Y :=
  cp.zkHideP sim.tapeD (fun pp _ _ tA tB cns r => sim.simP pp (tA, tB, cns) r) B

/-- **The simulated side of zero-knowledge is the hiding game with the real `cm`.** -/
theorem zkGame_true_eq_hideGame_false [SampleableType TA] [SampleableType TB]
    (setup : ProbComp PP) (cp : CPArg PP XA MB Cns Wit TA TB Proof X Y Tape S₁ S₂)
    (sim : Sim PP TA TB Cns Proof X Y STape) (B : ZKAdv PP XA MB Cns TA TB Proof X Y)
    (t : Tape) (r : STape) :
    Pr[= true | cp.zkGame setup sim B true (t, r)] =
      Pr[= true | cp.hideGame setup (cp.zkHide sim B) false (t, r)] := by
  simp only [CPArg.zkGame, CPArg.hideGame, CPArg.zkHide, CPArg.zkHideP, game, if_true,
    Bool.false_eq_true, if_false]
  rw [StateT.run'_eq, StateT.run_bind, StateT.run'_eq, StateT.run_bind]
  simp only [bind_assoc, pure_bind, map_bind, StateT.run_bind]

/-- The same, averaged over the tapes. -/
theorem mixPr_zk_true_eq_hide_false [SampleableType TA] [SampleableType TB]
    (setup : ProbComp PP) (cp : CPArg PP XA MB Cns Wit TA TB Proof X Y Tape S₁ S₂)
    (sim : Sim PP TA TB Cns Proof X Y STape) (B : ZKAdv PP XA MB Cns TA TB Proof X Y) :
    mixPr (cp.tapes sim) (cp.zkGame setup sim B true) true =
      mixPr (cp.tapeD.bind fun t => (cp.zkHide sim B).tapeD.map fun r => (t, r))
        (cp.hideGame setup (cp.zkHide sim B) false) true := by
  unfold mixPr CPArg.tapes
  exact tsum_congr fun tr => by rw [zkGame_true_eq_hideGame_false]; rfl

end CALLA.CP
