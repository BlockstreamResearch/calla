import CALLA.Security.Correctness
import CALLA.Security.Soundness
import CALLA.Security.Confidentiality

/-! # `thm:generic` for the scheme of `thm:generic`

The headline theorems take any argument whose relations sit correctly around `R_CA`. Here they
are stated for `argCA C L prove verify`, the argument for `R_CA` with honest pairs `R_CA^χ` that
`thm:generic` is built from, as in `thm:generic`. `hM` says that the commitment's message
space contains the valid values, which `Spend` commits to. -/

open OracleComp OracleSpec ENNReal

namespace CALLA

variable {PP Id Rand Cm Proof X Y : Type} [DecidableEq Id] [DecidableEq X] [SampleableType Y]
  (setup : ProbComp PP) (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
  (prove : PP → Stmt Cm → Wit Id Rand → OracleComp (spec X Y) Proof)
  (verify : PP → Stmt Cm → Proof → OracleComp (spec X Y) Bool)

/-- `thm:generic`, correctness: `Π` is correct with error at most `ε_c`. -/
theorem generic_correctness (hM : ∀ v, Valid L v → C.M v) (ε : ℝ≥0∞)
    (hc : (argCA C L prove verify).CompletenessError setup ε) :
    ∀ pp ∈ support setup, ∀ (ins : List (Cm × (Val Id × Rand))) (outs : List (Val Id)),
      (∀ p ∈ ins, C.HonestOpening pp p.1 p.2) →
      (∀ v ∈ ins.map (·.2.1) ++ outs, Valid L v) →
      Balanced (ins.map (fun p => (false, p.2.1)) ++ outs.map (true, ·)) →
      Pr[= false | correctGame C (argCA C L prove verify) pp ins outs] ≤ ε :=
  correctness setup C L _ (fun _ _ _ h => h) hM ε hc

/-- `thm:generic`, soundness. -/
theorem generic_soundness (𝒜 : SoundAdv PP Id Rand Cm Proof X Y)
    (E : Extractor PP (Stmt Cm) (Wit Id Rand) Proof X Y) :
    soundAdv setup C L (argCA C L prove verify) 𝒜 (soundExt E) ≤
      ksAdv setup (argCA C L prove verify) E (proverOf 𝒜) +
        bindAdv setup C (bindRed (argCA C L prove verify) E 𝒜) :=
  soundness_bound setup C L _ (fun _ _ _ h => h) 𝒜 E

/-- `thm:generic`, confidentiality. -/
theorem generic_confidentiality (hM : ∀ v, Valid L v → C.M v) (𝒜 : ConfAdv PP Id Cm Proof X Y Rand)
    (sim : Simulator PP (Stmt Cm) Proof X Y) (ν : ℕ)
    (hν : ∀ pp, ∀ r ∈ support (𝒜.choose pp), r.1.length + r.2.1.length ≤ ν) (vS : Val Id)
    (hvS : Valid L vS) :
    confAdv setup C L (argCA C L prove verify) 𝒜 ≤
      2 * (zkAdv setup (argCA C L prove verify) sim (zkRed C L 𝒜) +
        ν * hideAdv setup C (hideRed C L 𝒜 sim ν vS)) :=
  conf_bound setup C L _ 𝒜 (fun _ _ _ h => h) hM sim ν hν vS hvS

end CALLA
