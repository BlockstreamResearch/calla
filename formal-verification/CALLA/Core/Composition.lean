import CALLA.Core.GameTools
import CALLA.Core.Argument

/-! # Arithmetization and composition (`def:arithmetization`, `lemma:arith-composition`)

An arithmetization translates statements and witnesses of `(R°, R)` into those of `(R'°, R')`:
honest pairs go to honest pairs (completeness), and any witness of a translated statement lifts
back to a witness of the original (soundness). An argument for `R'` then gives one for `R`, with
the same completeness error, a knowledge-soundness reduction through `lift`, and the same
zero-knowledge advantage. -/

open OracleComp OracleSpec ENNReal

namespace CALLA

variable {PP S W S' W' Proof X Y : Type} [DecidableEq X] [SampleableType Y]

/-- An arithmetization of `(Rh, R)` into `(Rh', R')` (`def:arithmetization`). -/
structure Arithmetization (R Rh : PP → S → W → Prop) (R' Rh' : PP → S' → W' → Prop) where
  map : PP → S → S'
  wit : PP → S → W → W'
  lift : PP → S → W' → W
  complete : ∀ pp x w, Rh pp x w → Rh' pp (map pp x) (wit pp x w)
  sound : ∀ pp x w', R' pp (map pp x) w' → R pp x (lift pp x w')

variable {R Rh : PP → S → W → Prop}

/-- The same arithmetization, with the target's honest pairs restricted to the image of `map`. -/
def Arithmetization.onImage {R' Rh' : PP → S' → W' → Prop} (ar : Arithmetization R Rh R' Rh') :
    Arithmetization R Rh R' (fun pp x' w' => (∃ x, x' = ar.map pp x) ∧ Rh' pp x' w') where
  map := ar.map
  wit := ar.wit
  lift := ar.lift
  complete pp x w h := ⟨⟨x, rfl⟩, ar.complete pp x w h⟩
  sound := ar.sound

/-- The argument for `R` of `lemma:arith-composition`. -/
def compose (A' : Argument PP S' W' Proof X Y) (ar : Arithmetization R Rh A'.R A'.Rh)
    (hsub : ∀ pp x w, Rh pp x w → R pp x w) : Argument PP S W Proof X Y where
  R := R
  Rh := Rh
  Rh_sub := hsub
  prove pp x w := A'.prove pp (ar.map pp x) (ar.wit pp x w)
  verify pp x π := A'.verify pp (ar.map pp x) π

/-- The prover for `R'` that runs `𝒫*` and translates its statement. -/
def mapProver {R' Rh' : PP → S' → W' → Prop} (ar : Arithmetization R Rh R' Rh')
    (P : Prover PP S Proof X Y) : Prover PP S' Proof X Y :=
  fun pp => (fun r => (ar.map pp r.1, r.2)) <$> P pp

/-- The extractor for `R`: run the extractor for `R'` on `mapProver` and lift its witness. -/
def liftExt {R' Rh' : PP → S' → W' → Prop} (ar : Arithmetization R Rh R' Rh')
    (E' : Extractor PP S' W' Proof X Y) : Extractor PP S W Proof X Y :=
  fun P pp x π log => ar.lift pp x <$> E' (mapProver ar P) pp (ar.map pp x) π log

open scoped Classical in
/-- The adversary against the zero-knowledge of the argument for `R'`: it submits the translated
pair, and answers `false` if its own pair was not honest (then both of its games return
`false`). It decides membership in `R°`, here classically. In the paper honesty is a promise on
the adversary and no check is needed. With the game's explicit check, the reduction pays the cost
of deciding `R°`. -/
noncomputable def mapZK {R' Rh' : PP → S' → W' → Prop} (ar : Arithmetization R Rh R' Rh')
    (B : ZKAdv PP S W Proof X Y) : ZKAdv PP S' W' Proof X Y where
  St := Bool × B.St
  choose pp := (fun r => (ar.map pp r.1, ar.wit pp r.1 r.2.1, (decide (Rh pp r.1 r.2.1), r.2.2))) <$>
    B.choose pp
  guess st π := if st.1 then B.guess st.2 π else pure false

variable (setup : ProbComp PP)

/-- Completeness carries over (`lemma:arith-composition`). -/
theorem compose_complete (A' : Argument PP S' W' Proof X Y) (ar : Arithmetization R Rh A'.R A'.Rh)
    (hsub : ∀ pp x w, Rh pp x w → R pp x w) (ε : ℝ≥0∞) (hc : A'.CompletenessError setup ε) :
    (compose A' ar hsub).CompletenessError setup ε :=
  fun pp hpp x w hw => hc pp hpp _ _ (ar.complete pp x w hw)

/-- The common experiment of the two knowledge-soundness games of `compose_ks`. -/
noncomputable def ksExp (A' : Argument PP S' W' Proof X Y) (ar : Arithmetization R Rh A'.R A'.Rh)
    (E' : Extractor PP S' W' Proof X Y) (P : Prover PP S Proof X Y) :
    ProbComp (PP × ((S × Proof) × QueryLog (spec X Y)) × Bool × W') :=
  game (do
    let pp ← (liftM setup : RO X Y PP)
    let z ← runRO (withLog (P pp))
    let ok ← runRO (A'.verify pp (ar.map pp z.1.1) z.1.2)
    let w ← (liftM (E' (mapProver ar P) pp (ar.map pp z.1.1) z.1.2 z.2) : RO X Y W')
    pure (pp, z, ok, w))

/-- Knowledge soundness carries over (`lemma:arith-composition`): the knowledge error of
`liftExt E'` against `𝒫*` is at most that of `E'` against `mapProver 𝒫*`. -/
theorem compose_ks (A' : Argument PP S' W' Proof X Y) (ar : Arithmetization R Rh A'.R A'.Rh)
    (hsub : ∀ pp x w, Rh pp x w → R pp x w) (E' : Extractor PP S' W' Proof X Y)
    (P : Prover PP S Proof X Y) :
    ksAdv setup (compose A' ar hsub) (liftExt ar E') P ≤ ksAdv setup A' E' (mapProver ar P) := by
  classical
  have h1 : ksGame setup (compose A' ar hsub) (liftExt ar E') P =
      (fun ω => ω.2.2.1 && !decide (R ω.1 ω.2.1.1.1 (ar.lift ω.1 ω.2.1.1.1 ω.2.2.2))) <$>
        ksExp setup A' ar E' P := by
    rw [ksExp, ← game_map]
    simp only [ksGame, compose, liftExt, map_bind, map_pure, liftM_map, bind_map_left]
    rfl
  have h2 : ksGame setup A' E' (mapProver ar P) =
      (fun ω => ω.2.2.1 && !decide (A'.R ω.1 (ar.map ω.1 ω.2.1.1.1) ω.2.2.2)) <$>
        ksExp setup A' ar E' P := by
    rw [ksExp, ← game_map]
    simp only [ksGame, mapProver, withLog_map, runRO, simulateQ_map, bind_map_left, map_bind,
      map_pure]
  simp only [ksAdv, h1, h2, ← probEvent_eq_eq_probOutput, probEvent_map]
  refine probEvent_mono fun ω _ h => ?_
  simp only [Function.comp_apply, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not] at h ⊢
  exact ⟨h.1, fun h' => h.2 (ar.sound _ _ _ h')⟩

/-- Each zero-knowledge game of the composed argument is that of the argument for `R'`, run by
`mapZK`. -/
theorem evalDist_zkGame_compose (A' : Argument PP S' W' Proof X Y)
    (ar : Arithmetization R Rh A'.R A'.Rh) (hsub : ∀ pp x w, Rh pp x w → R pp x w)
    (sim' : Simulator PP S' Proof X Y) (B : ZKAdv PP S W Proof X Y) (b : Bool) :
    𝒟[zkGame setup (compose A' ar hsub) (fun pp x => sim' pp (ar.map pp x)) B b] =
      𝒟[zkGame setup A' sim' (mapZK ar B) b] := by
  classical
  simp only [zkGame, mapZK, runRO, simulateQ_map, bind_map_left]
  apply evalDist_game_congr
  intro pp r s
  by_cases h : Rh pp r.1 r.2.1
  · simp [h, ar.complete _ _ _ h, compose]
  · refine evalDist_ext fun y => ?_
    by_cases h' : A'.Rh pp (ar.map pp r.1) (ar.wit pp r.1 r.2.1) <;> cases b <;>
      simp [h, h', compose, StateT.run'_eq]

/-- Zero-knowledge carries over with the same advantage (`lemma:arith-composition`), for the
simulator that runs `Sim'` on the translated statement. -/
theorem compose_zk (A' : Argument PP S' W' Proof X Y) (ar : Arithmetization R Rh A'.R A'.Rh)
    (hsub : ∀ pp x w, Rh pp x w → R pp x w) (sim' : Simulator PP S' Proof X Y)
    (B : ZKAdv PP S W Proof X Y) :
    zkAdv setup (compose A' ar hsub) (fun pp x => sim' pp (ar.map pp x)) B =
      zkAdv setup A' sim' (mapZK ar B) := by
  simp only [zkAdv, ProbComp.boolDistAdvantage,
    evalDist_ext_iff.mp (evalDist_zkGame_compose setup A' ar hsub sim' B false) true,
    evalDist_ext_iff.mp (evalDist_zkGame_compose setup A' ar hsub sim' B true) true]

end CALLA
