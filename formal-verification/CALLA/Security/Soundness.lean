import CALLA.Core.GameTools
import CALLA.Core.Scheme

/-! # Soundness of `thm:generic` (`thm:generic`, soundness; `app:security`)

From an adversary `𝒜` against soundness we build the prover `𝒫* = proverOf 𝒜`, which outputs the
statement and proof of `𝒜`'s transaction. Its run is `𝒜`'s run with the output projected, so it
has the same transcript, and an extractor `𝓔_CA` for the argument gives the soundness extractor
`soundExt 𝓔_CA` (keep the extracted output openings). The binding adversary `bindRed` replays the
same experiment and returns the first input whose opening by `𝒜` and extracted opening carry
different values. -/

open OracleComp OracleSpec ENNReal

namespace CALLA

variable {PP Id Rand Cm Proof X Y : Type} [DecidableEq Id] [DecidableEq X] [SampleableType Y]

/-- `𝒫*`: run `𝒜` and output the statement and proof of its transaction. -/
def proverOf (𝒜 : SoundAdv PP Id Rand Cm Proof X Y) : Prover PP (Stmt Cm) Proof X Y :=
  fun pp => (fun r => (stmtOf r.1.1 r.1.2.1, r.1.2.2)) <$> 𝒜 pp

/-- `𝓔`: run `𝓔_CA` on `𝒫*` and keep the openings of the outputs. -/
def soundExt (E : Extractor PP (Stmt Cm) (Wit Id Rand) Proof X Y) :
    SoundExt PP Id Rand Cm Proof X Y :=
  fun 𝒜 pp tx log => (fun w => w.drop tx.1.length) <$>
    E (proverOf 𝒜) pp (stmtOf tx.1 tx.2.1) tx.2.2 log

/-- The first input whose two openings carry different values, with its commitment. -/
def firstDiff : List Cm → Wit Id Rand → Wit Id Rand →
    Option (Cm × (Val Id × Rand) × (Val Id × Rand))
  | cm :: cs, o :: os, w :: ws => if o.1 ≠ w.1 then some (cm, o, w) else firstDiff cs os ws
  | _, _, _ => none

/-- `𝓑` against binding: replay the soundness experiment with its own random oracle (running
`Verify` too, whose result it ignores, so that it performs exactly the steps of the soundness game)
and compare `𝒜`'s input openings with the extracted ones. -/
noncomputable def bindRed (A : Argument PP (Stmt Cm) (Wit Id Rand) Proof X Y)
    (E : Extractor PP (Stmt Cm) (Wit Id Rand) Proof X Y) (𝒜 : SoundAdv PP Id Rand Cm Proof X Y) :
    BindAdv PP (Val Id) Rand Cm :=
  fun pp => game (do
    let z ← runRO (withLog (𝒜 pp))
    let _ ← runRO (verifyTx A pp z.1.1)
    let w ← (liftM (E (proverOf 𝒜) pp (stmtOf z.1.1.1 z.1.1.2.1) z.1.1.2.2 z.2) :
      RO X Y (Wit Id Rand))
    return firstDiff z.1.1.1 z.1.2 w)

/-- If two lists of valid openings of the same inputs carry different values, `firstDiff` finds
an input with two valid openings to different values. -/
theorem firstDiff_win (C : Commitment PP (Val Id) Rand Cm) (pp : PP) :
    ∀ {ins : List Cm} {ops wt : Wit Id Rand},
      List.Forall₂ (C.ValidOpening pp) ins ops → List.Forall₂ (C.ValidOpening pp) ins wt →
      ops.map Prod.fst ≠ wt.map Prod.fst → bindWin C pp (firstDiff ins ops wt)
  | _, _, _, .nil, .nil, hne => absurd rfl hne
  | cm :: cs, o :: os, w :: ws, .cons ho hos, .cons hw hws, hne => by
    by_cases h : o.1 = w.1
    · have : os.map Prod.fst ≠ ws.map Prod.fst := fun he => hne (by simp [h, he])
      simpa [firstDiff, h] using firstDiff_win C pp hos hws this
    · simp only [firstDiff, ne_eq, h, not_false_eq_true, if_true]
      exact ⟨ho, hw, h⟩

/-- `firstDiff` only looks at as many openings as there are inputs. -/
theorem firstDiff_take : ∀ (ins : List Cm) (ops w : Wit Id Rand),
    firstDiff ins ops w = firstDiff ins ops (w.take ins.length)
  | [], _, _ => by simp [firstDiff]
  | _ :: _, [], _ => by simp [firstDiff]
  | _ :: _, _ :: _, [] => by simp [firstDiff]
  | cm :: cs, o :: os, w :: ws => by
    simp only [firstDiff, List.length_cons, List.take_succ_cons]
    rw [firstDiff_take cs os ws]

omit [DecidableEq Id] in
/-- The signed values of a pair depend on the witness only through its values. -/
theorem entries_eq_of_map_fst (x : Stmt Cm) (w w' : Wit Id Rand)
    (h : w.map Prod.fst = w'.map Prod.fst) : entries x w = entries x w' := by
  have e : ∀ v : Wit Id Rand, entries x v = List.zipWith (fun e a => (e.1, a)) x (v.map Prod.fst) :=
    fun v => by simp [entries, List.zipWith_map_right]
  rw [e, e, h]

omit [DecidableEq Id] in
/-- Valid openings that carry the values of a valid witness are valid with valid values. -/
theorem forall₂_valid_of_map_fst {C : Commitment PP (Val Id) Rand Cm} {pp : PP} {L : ℕ} :
    ∀ {ins : List Cm} {ops wt : Wit Id Rand},
      List.Forall₂ (C.ValidOpening pp) ins ops →
      List.Forall₂ (fun cm o => Valid L o.1 ∧ C.ValidOpening pp cm o) ins wt →
      ops.map Prod.fst = wt.map Prod.fst →
      List.Forall₂ (fun cm o => Valid L o.1 ∧ C.ValidOpening pp cm o) ins ops
  | _, _, _, .nil, .nil, _ => .nil
  | _, o :: _, w :: _, .cons ho hos, .cons hw hws, he => by
    simp only [List.map_cons, List.cons.injEq] at he
    exact .cons ⟨he.1 ▸ hw.1, ho⟩ (forall₂_valid_of_map_fst hos hws he.2)

/-- The case analysis of `app:security`: if the inputs are valid and the extracted witness is in
`R_CA` but the openings of `𝒜` with the extracted output openings do not open the transaction,
some input has two valid openings with different values. -/
theorem sound_split (C : Commitment PP (Val Id) Rand Cm) (L : ℕ) (pp : PP) (tx : Tx Cm Proof)
    (ops w : Wit Id Rand) (hin : InputsValid C pp tx.1 ops)
    (hR : RCA C L pp (stmtOf tx.1 tx.2.1) w) (hno : ¬ Opens C L pp tx ops (w.drop tx.1.length)) :
    bindWin C pp (firstDiff tx.1 ops w) := by
  obtain ⟨hF, hB⟩ := hR
  set n := tx.1.length
  have hlen : (tx.1.map ((false, ·) : Cm → Bool × Cm)).length = n := by simp [n]
  have hF1 := List.forall₂_take n hF
  have hF2 := List.forall₂_drop n hF
  simp only [stmtOf, List.take_left' hlen, List.drop_left' hlen, List.forall₂_map_left_iff]
    at hF1 hF2
  rw [firstDiff_take]
  refine firstDiff_win C pp hin (hF1.imp fun _ _ h => h.2) fun hmap => hno ?_
  refine ⟨List.rel_append ?_ ?_, ?_⟩
  · simpa [stmtOf, List.forall₂_map_left_iff] using forall₂_valid_of_map_fst hin hF1 hmap
  · simpa [List.forall₂_map_left_iff] using hF2
  · have : (ops ++ w.drop n).map Prod.fst = w.map Prod.fst := by
      rw [List.map_append, hmap, ← List.map_append, List.take_append_drop]
    rw [entries_eq_of_map_fst _ _ _ this]; exact hB

section Coupling

variable (setup : ProbComp PP) (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
  (A : Argument PP (Stmt Cm) (Wit Id Rand) Proof X Y)
  (𝒜 : SoundAdv PP Id Rand Cm Proof X Y) (E : Extractor PP (Stmt Cm) (Wit Id Rand) Proof X Y)

/-- The common experiment of the three games: `pp`, the logged run of `𝒜`, `Verify`'s verdict
and the extracted witness. -/
noncomputable def soundExp :
    ProbComp (PP × ((Tx Cm Proof × Wit Id Rand) × QueryLog (spec X Y)) × Bool × Wit Id Rand) :=
  game (do
    let pp ← (liftM setup : RO X Y PP)
    let z ← runRO (withLog (𝒜 pp))
    let ok ← runRO (verifyTx A pp z.1.1)
    let w ← (liftM (E (proverOf 𝒜) pp (stmtOf z.1.1.1 z.1.1.2.1) z.1.1.2.2 z.2) :
      RO X Y (Wit Id Rand))
    pure (pp, z, ok, w))

open scoped Classical in
theorem soundGame_eq : soundGame setup C L A 𝒜 (soundExt E) =
    (fun ω => ω.2.2.1 && decide (InputsValid C ω.1 ω.2.1.1.1.1 ω.2.1.1.2) &&
      !decide (Opens C L ω.1 ω.2.1.1.1 ω.2.1.1.2 (ω.2.2.2.drop ω.2.1.1.1.1.length))) <$>
      soundExp setup A 𝒜 E := by
  rw [soundExp, ← game_map]
  simp only [soundGame, soundExt, map_bind, map_pure, liftM_map, bind_map_left]

omit [DecidableEq Id] in
open scoped Classical in
theorem ksGame_eq : ksGame setup A E (proverOf 𝒜) =
    (fun ω => ω.2.2.1 && !decide (A.R ω.1 (stmtOf ω.2.1.1.1.1 ω.2.1.1.1.2.1) ω.2.2.2)) <$>
      soundExp setup A 𝒜 E := by
  rw [soundExp, ← game_map]
  simp only [ksGame, proverOf, withLog_map, runRO, simulateQ_map, bind_map_left, map_bind,
    map_pure, verifyTx]

open scoped Classical in
theorem bindGame_eq : bindGame setup C (bindRed A E 𝒜) =
    (fun ω => decide (bindWin C ω.1 (firstDiff ω.2.1.1.1.1 ω.2.1.1.2 ω.2.2.2))) <$>
      soundExp setup A 𝒜 E := by
  simp only [bindGame, bindRed, soundExp, game, StateT.run'_eq, StateT.run_bind, run_liftM,
    bind_map_left, map_bind, map_pure, bind_assoc, pure_bind, StateT.run_pure]

end Coupling

/-- **Soundness** (`thm:generic`): `Adv^Sound_{𝒜,𝓔} ≤ κ + Adv^Bind_𝓑`, where `κ` is the
knowledge error of `𝓔_CA` against `𝒫* = proverOf 𝒜`, for an argument whose relation is
contained in `R_CA`. -/
theorem soundness_bound (setup : ProbComp PP) (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
    (A : Argument PP (Stmt Cm) (Wit Id Rand) Proof X Y)
    (hR : ∀ pp x w, A.R pp x w → RCA C L pp x w)
    (𝒜 : SoundAdv PP Id Rand Cm Proof X Y) (E : Extractor PP (Stmt Cm) (Wit Id Rand) Proof X Y) :
    soundAdv setup C L A 𝒜 (soundExt E) ≤
      ksAdv setup A E (proverOf 𝒜) + bindAdv setup C (bindRed A E 𝒜) := by
  classical
  simp only [soundAdv, ksAdv, bindAdv, soundGame_eq, ksGame_eq, bindGame_eq,
    ← probEvent_eq_eq_probOutput, probEvent_map]
  refine (probEvent_mono fun ω _ h => ?_).trans (probEvent_or_le _ _ _)
  simp only [Function.comp_apply, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨hok, hin⟩, hno⟩ := h
  by_cases hrca : RCA C L ω.1 (stmtOf ω.2.1.1.1.1 ω.2.1.1.1.2.1) ω.2.2.2
  · exact Or.inr (sound_split C L ω.1 ω.2.1.1.1 ω.2.1.1.2 ω.2.2.2 hin hrca hno)
  · exact Or.inl ⟨hok, fun hA => hrca (hR _ _ _ hA)⟩

omit [DecidableEq Id] [DecidableEq X] [SampleableType Y] in
/-- `𝒫*` makes exactly the queries of `𝒜` (`thm:generic`: "makes the same queries"). -/
theorem proverOf_queryBound (𝒜 : SoundAdv PP Id Rand Cm Proof X Y) (pp : PP) (Q : ℕ)
    (h : IsQueryBoundP (𝒜 pp) IsHQuery Q) : IsQueryBoundP (proverOf 𝒜 pp) IsHQuery Q := by
  simpa [proverOf, isQueryBoundP_map_iff] using h

end CALLA
