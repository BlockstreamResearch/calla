import CALLA.Core.Composition
import CALLA.Core.Scheme
import CALLA.Core.Tape

/-! # Composition and the scheme's argument, with honest coin tapes

- **`composeT`** (`lemma:arith-composition` for an argument whose prover reads a tape). It has the
  same completeness error, the same knowledge-soundness reduction through `lift`, and the same
  zero-knowledge advantage.
  - Completeness and knowledge soundness are those of `compose` tape by tape (`composeT_toArg`).
  - Zero-knowledge holds because every real and every simulated game is the corresponding game of
    the argument for `R'`, tape by tape (`evalDist_zkGame_compose`).
- **`argCAT`**: the argument for `R_CA` of `thm:generic`, with a tape. -/

open OracleComp OracleSpec ENNReal

namespace CALLA

variable {PP S W S' W' Proof X Y Tape STape : Type} [DecidableEq X] [SampleableType Y]
  {R Rh : PP → S → W → Prop}

/-- The argument for `R` of `lemma:arith-composition`, for a prover with a tape. -/
def composeT (A' : TArgument PP S' W' Proof X Y Tape) (ar : Arithmetization R Rh A'.R A'.Rh)
    (hsub : ∀ pp x w, Rh pp x w → R pp x w) : TArgument PP S W Proof X Y Tape where
  R := R
  Rh := Rh
  Rh_sub := hsub
  tapeD := A'.tapeD
  prove pp x w t := A'.prove pp (ar.map pp x) (ar.wit pp x w) t
  verify pp x π := A'.verify pp (ar.map pp x) π

omit [DecidableEq X] [SampleableType Y] in
/-- With the tape fixed, it is `compose`. -/
theorem composeT_toArg (A' : TArgument PP S' W' Proof X Y Tape)
    (ar : Arithmetization R Rh A'.R A'.Rh) (hsub : ∀ pp x w, Rh pp x w → R pp x w) (t : Tape) :
    (composeT A' ar hsub).toArg t = compose (A'.toArg t) ar hsub := rfl

variable (setup : ProbComp PP)

/-- Completeness carries over (`lemma:arith-composition`). -/
theorem composeT_complete (A' : TArgument PP S' W' Proof X Y Tape)
    (ar : Arithmetization R Rh A'.R A'.Rh) (hsub : ∀ pp x w, Rh pp x w → R pp x w) (ε : ℝ≥0∞)
    (hc : A'.CompletenessError setup ε) : (composeT A' ar hsub).CompletenessError setup ε :=
  fun pp hpp x w hw => hc pp hpp _ _ (ar.complete pp x w hw)

/-- Completeness on average over `Setup` carries over (`lemma:arith-composition`). -/
theorem composeT_completeAvg (A' : TArgument PP S' W' Proof X Y Tape)
    (ar : Arithmetization R Rh A'.R A'.Rh) (hsub : ∀ pp x w, Rh pp x w → R pp x w) (ε : ℝ≥0∞)
    (hc : A'.CompletenessErrorAvg setup ε) : (composeT A' ar hsub).CompletenessErrorAvg setup ε := by
  intro ch hch
  have h := hc (fun pp => (fun xw => (ar.map pp xw.1, ar.wit pp xw.1 xw.2)) <$> ch pp) (by
    intro pp hpp xw' hxw'
    simp only [support_map, Set.mem_image] at hxw'
    obtain ⟨xw, hxw, rfl⟩ := hxw'
    exact ar.complete pp _ _ (hch pp hpp xw hxw))
  simp only [bind_map_left] at h
  exact h

/-- Knowledge soundness carries over (`lemma:arith-composition`). The game never runs the honest
prover, so this is `compose_ks` at any tape. -/
theorem composeT_ks (A' : TArgument PP S' W' Proof X Y Tape)
    (ar : Arithmetization R Rh A'.R A'.Rh) (hsub : ∀ pp x w, Rh pp x w → R pp x w)
    (E' : Extractor PP S' W' Proof X Y) (P : Prover PP S Proof X Y) :
    ksAdvT setup (composeT A' ar hsub) (liftExt ar E') P ≤ ksAdvT setup A' E' (mapProver ar P) := by
  obtain ⟨t, -⟩ := A'.tapeD.support_nonempty
  rw [ksAdvT_eq_ksAdv _ _ _ _ t, ksAdvT_eq_ksAdv _ _ _ _ t]
  exact compose_ks setup (A'.toArg t) ar hsub E' P

/-- **Zero-knowledge carries over with the same advantage** (`lemma:arith-composition`), for the
simulator that runs `Sim'` on the translated statement with its own tape. -/
theorem composeT_zk (A' : TArgument PP S' W' Proof X Y Tape)
    (ar : Arithmetization R Rh A'.R A'.Rh) (hsub : ∀ pp x w, Rh pp x w → R pp x w)
    (simD : PMF STape) (sim' : TSimulator PP S' Proof X Y STape) (B : ZKAdv PP S W Proof X Y) :
    zkAdvT setup (composeT A' ar hsub) simD (fun pp x s => sim' pp (ar.map pp x) s) B =
      zkAdvT setup A' simD sim' (mapZK ar B) := by
  obtain ⟨t₀, -⟩ := A'.tapeD.support_nonempty
  obtain ⟨s₀, -⟩ := simD.support_nonempty
  have hr : ∀ t, Pr[= true | zkGameRealT setup (composeT A' ar hsub) B t] =
      Pr[= true | zkGameRealT setup A' (mapZK ar B) t] := fun t => by
    rw [zkGameRealT_eq setup _ B t (fun pp x => sim' pp (ar.map pp x) s₀),
      zkGameRealT_eq setup A' (mapZK ar B) t (fun pp x => sim' pp x s₀), probOutput_def,
      probOutput_def, composeT_toArg]
    exact evalDist_ext_iff.mp
      (evalDist_zkGame_compose setup (A'.toArg t) ar hsub (fun pp x => sim' pp x s₀) B false) true
  have hs : ∀ s', Pr[= true | zkGameSimT setup (composeT A' ar hsub)
      (fun pp x s => sim' pp (ar.map pp x) s) B s'] =
      Pr[= true | zkGameSimT setup A' sim' (mapZK ar B) s'] := fun s' => by
    rw [zkGameSimT_eq setup _ _ B s' t₀, zkGameSimT_eq setup A' sim' (mapZK ar B) s' t₀,
      probOutput_def, probOutput_def, composeT_toArg]
    exact evalDist_ext_iff.mp
      (evalDist_zkGame_compose setup (A'.toArg t₀) ar hsub (fun pp x => sim' pp x s') B true) true
  simp only [zkAdvT, mixPr, hr, hs]
  rfl

/-! ## The scheme's argument -/

variable {Id Rand Cm : Type} [DecidableEq Id]

/-- An argument for `R_CA` with honest pairs `R_CA^χ` (`thm:generic`), whose prover reads a
tape. -/
def argCAT (C : Commitment PP (Val Id) Rand Cm) (L : ℕ) (tapeD : PMF Tape)
    (prove : PP → Stmt Cm → Wit Id Rand → Tape → OracleComp (spec X Y) Proof)
    (verify : PP → Stmt Cm → Proof → OracleComp (spec X Y) Bool) :
    TArgument PP (Stmt Cm) (Wit Id Rand) Proof X Y Tape where
  R := RCA C L
  Rh := RCAh C L
  Rh_sub _ _ _ h := h.rca
  tapeD := tapeD
  prove := prove
  verify := verify

omit [DecidableEq X] [SampleableType Y] in
/-- With the tape fixed, it is `argCA`. -/
theorem argCAT_toArg (C : Commitment PP (Val Id) Rand Cm) (L : ℕ) (tapeD : PMF Tape)
    (prove : PP → Stmt Cm → Wit Id Rand → Tape → OracleComp (spec X Y) Proof)
    (verify : PP → Stmt Cm → Proof → OracleComp (spec X Y) Bool) (t : Tape) :
    (argCAT C L tapeD prove verify).toArg t = argCA C L (fun pp x w => prove pp x w t) verify := rfl

end CALLA
