import CALLA.Core.Commitment
import CALLA.Core.Argument

/-! # The confidential assets scheme of `thm:generic` and its games

Values, the relation `R_CA` (`sec:definitions`), the scheme `Π` of `thm:generic`, and the
games of `sec:definitions`, `def:soundness` and `def:confidentiality`.

A transaction lists its input commitments, its output commitments and a proof. Its statement
lists the inputs with sign `σ = false` (the paper's `0`) and the outputs with `σ = true`
(`1`). -/

open OracleComp OracleSpec ENNReal

namespace CALLA

/-! ## Values and the relation `R_CA` -/

/-- A value `v = (u, id)`: an amount and an asset identifier. -/
abbrev Val (Id : Type) := ℕ × Id

/-- A value is valid if its amount lies in `[0, 2^L)`. -/
def Valid {Id : Type} (L : ℕ) (v : Val Id) : Prop := v.1 < 2 ^ L

/-- The signed amount `(-1)^σ u`. -/
def signed {Id : Type} (σ : Bool) (v : Val Id) : ℤ := if σ then -(v.1 : ℤ) else v.1

/-- Entries `(σᵢ, vᵢ)` are balanced if, for every identifier, the signed amounts of its entries
sum to zero over `ℤ`. -/
def Balanced {Id : Type} [DecidableEq Id] (e : List (Bool × Val Id)) : Prop :=
  ∀ id, ((e.filter fun p => p.2.2 = id).map fun p => signed p.1 p.2).sum = 0

/-- Statements: signed commitments. -/
abbrev Stmt (Cm : Type) := List (Bool × Cm)

/-- Witnesses: openings. -/
abbrev Wit (Id Rand : Type) := List (Val Id × Rand)

variable {PP Id Rand Cm Proof X Y : Type} [DecidableEq Id]

/-- The signed values of a statement–witness pair. -/
def entries (x : Stmt Cm) (w : Wit Id Rand) : List (Bool × Val Id) :=
  List.zipWith (fun e o => (e.1, o.1)) x w

/-- `R_CA` (`sec:definitions`): range checks, valid openings and balance. -/
def RCA (C : Commitment PP (Val Id) Rand Cm) (L : ℕ) (pp : PP) (x : Stmt Cm)
    (w : Wit Id Rand) : Prop :=
  List.Forall₂ (fun e o => Valid L o.1 ∧ C.ValidOpening pp e.2 o) x w ∧ Balanced (entries x w)

/-- `R_CA^χ`: the honest pairs, with randomness in the support of `χ`. -/
def RCAh (C : Commitment PP (Val Id) Rand Cm) (L : ℕ) (pp : PP) (x : Stmt Cm)
    (w : Wit Id Rand) : Prop :=
  List.Forall₂ (fun e o => Valid L o.1 ∧ C.HonestOpening pp e.2 o) x w ∧ Balanced (entries x w)

theorem RCAh.rca {C : Commitment PP (Val Id) Rand Cm} {L : ℕ} {pp : PP} {x : Stmt Cm}
    {w : Wit Id Rand} (h : RCAh C L pp x w) : RCA C L pp x w :=
  ⟨h.1.imp fun _ _ h => ⟨h.1, h.2.valid⟩, h.2⟩

/-- An argument for `R_CA` with honest pairs `R_CA^χ`. -/
def argCA (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
    (prove : PP → Stmt Cm → Wit Id Rand → OracleComp (spec X Y) Proof)
    (verify : PP → Stmt Cm → Proof → OracleComp (spec X Y) Bool) :
    Argument PP (Stmt Cm) (Wit Id Rand) Proof X Y where
  R := RCA C L
  Rh := RCAh C L
  Rh_sub _ _ _ h := h.rca
  prove := prove
  verify := verify

/-! ## The scheme `Π` (`thm:generic`) -/

/-- A transaction: input commitments, output commitments and a proof. -/
abbrev Tx (Cm Proof : Type) := List Cm × List Cm × Proof

/-- The statement of a transaction: inputs with `σ = false`, outputs with `σ = true`. -/
def stmtOf (ins outs : List Cm) : Stmt Cm := ins.map (false, ·) ++ outs.map (true, ·)

/-- Honest openings for the given values, with fresh randomness from `χ`. -/
def sampleOps (C : Commitment PP (Val Id) Rand Cm) (vs : List (Val Id)) :
    ProbComp (Wit Id Rand) :=
  vs.mapM fun v => (v, ·) <$> C.χ

/-- Commit to each opening. -/
def commitAll (C : Commitment PP (Val Id) Rand Cm) (pp : PP) (ops : Wit Id Rand) : List Cm :=
  ops.map fun o => C.com pp o.1 o.2

/-- `Spend` (`thm:generic`): sample the output randomness from `χ`, commit, and prove the
whole transaction. Returns the transaction and the output openings. -/
def spend (C : Commitment PP (Val Id) Rand Cm)
    (A : Argument PP (Stmt Cm) (Wit Id Rand) Proof X Y) (pp : PP)
    (ins : List (Cm × (Val Id × Rand))) (outs : List (Val Id)) :
    OracleComp (spec X Y) (Tx Cm Proof × Wit Id Rand) := do
  let ops' ← liftComp (sampleOps C outs) (spec X Y)
  let cms' := commitAll C pp ops'
  let π ← A.prove pp (stmtOf (ins.map (·.1)) cms') (ins.map (·.2) ++ ops')
  return ((ins.map (·.1), cms', π), ops')

/-- `Verify` (`thm:generic`). -/
def verifyTx (A : Argument PP (Stmt Cm) (Wit Id Rand) Proof X Y) (pp : PP)
    (tx : Tx Cm Proof) : OracleComp (spec X Y) Bool :=
  A.verify pp (stmtOf tx.1 tx.2.1) tx.2.2

variable [DecidableEq X] [SampleableType Y]

/-! ## Correctness (`sec:definitions`) -/

open scoped Classical in
/-- `Correct_Π(pp)`: the transaction is accepted, and every output opening is honest, carries
the requested value and opens its commitment. -/
noncomputable def correctGame (C : Commitment PP (Val Id) Rand Cm)
    (A : Argument PP (Stmt Cm) (Wit Id Rand) Proof X Y) (pp : PP)
    (ins : List (Cm × (Val Id × Rand))) (outs : List (Val Id)) : ProbComp Bool :=
  game (do
    let (tx, ops') ← runRO (spend C A pp ins outs)
    let ok ← runRO (verifyTx A pp tx)
    return (ok && decide (List.Forall₂ (fun cm o => C.HonestOpening pp cm o) tx.2.1 ops' ∧
      ops'.map Prod.fst = outs)))

/-! ## Soundness (`def:soundness`) -/

/-- An adversary against soundness: a transaction and openings of its inputs. -/
abbrev SoundAdv (PP Id Rand Cm Proof X Y : Type) :=
  PP → OracleComp (spec X Y) (Tx Cm Proof × Wit Id Rand)

/-- An extractor for soundness: it receives the adversary, the transaction and the transcript of
the adversary's run, and outputs openings of the outputs. As for `Extractor`, black-box use and
efficiency are side conditions, not enforced by the type. -/
abbrev SoundExt (PP Id Rand Cm Proof X Y : Type) :=
  SoundAdv PP Id Rand Cm Proof X Y → PP → Tx Cm Proof → QueryLog (spec X Y) →
    ProbComp (Wit Id Rand)

/-- Every input pair `(cmᵢ, opᵢ)` is valid, one opening per input. -/
def InputsValid (C : Commitment PP (Val Id) Rand Cm) (pp : PP) (ins : List Cm)
    (ops : Wit Id Rand) : Prop :=
  List.Forall₂ (fun cm o => C.ValidOpening pp cm o) ins ops

/-- The openings `(opᵢ)ᵢ, (op'ⱼ)ⱼ` open `tx`: all pairs valid, all values valid, balanced. -/
def Opens (C : Commitment PP (Val Id) Rand Cm) (L : ℕ) (pp : PP) (tx : Tx Cm Proof)
    (ops ops' : Wit Id Rand) : Prop :=
  RCA C L pp (stmtOf tx.1 tx.2.1) (ops ++ ops')

open scoped Classical in
/-- The soundness game (`def:soundness`). -/
noncomputable def soundGame (setup : ProbComp PP) (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
    (A : Argument PP (Stmt Cm) (Wit Id Rand) Proof X Y) (𝒜 : SoundAdv PP Id Rand Cm Proof X Y)
    (E : SoundExt PP Id Rand Cm Proof X Y) : ProbComp Bool :=
  game (do
    let pp ← (liftM setup : RO X Y PP)
    let ((tx, ops), log) ← runRO (withLog (𝒜 pp))
    let ok ← runRO (verifyTx A pp tx)
    let ops' ← (liftM (E 𝒜 pp tx log) : RO X Y (Wit Id Rand))
    return (ok && decide (InputsValid C pp tx.1 ops) && !decide (Opens C L pp tx ops ops')))

/-- `Adv^Sound_{𝒜,𝓔,Π}` (`def:soundness`). -/
noncomputable def soundAdv (setup : ProbComp PP) (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
    (A : Argument PP (Stmt Cm) (Wit Id Rand) Proof X Y) (𝒜 : SoundAdv PP Id Rand Cm Proof X Y)
    (E : SoundExt PP Id Rand Cm Proof X Y) : ℝ≥0∞ :=
  Pr[= true | soundGame setup C L A 𝒜 E]

/-! ## Confidentiality (`def:confidentiality`, `fig:ca-conf-game`) -/

/-- An adversary against confidentiality. It outputs the values of both transactions in pairs,
so both have the same number of inputs and of outputs, and later receives the transaction and
the openings of the outputs whose two values agree. -/
structure ConfAdv (PP Id Cm Proof X Y : Type) (Rand : Type) where
  St : Type
  choose : PP → OracleComp (spec X Y) (List (Val Id × Val Id) × List (Val Id × Val Id) × St)
  guess : St → Tx Cm Proof → Wit Id Rand → OracleComp (spec X Y) Bool

/-- The `b`-side of a pair of values. -/
def pick {Id : Type} (b : Bool) (p : Val Id × Val Id) : Val Id := if b then p.2 else p.1

/-- The signed values of side `b`. -/
def sideEntries (b : Bool) (ins outs : List (Val Id × Val Id)) : List (Bool × Val Id) :=
  ins.map (fun p => (false, pick b p)) ++ outs.map (fun p => (true, pick b p))

/-- The asserts of `Conf`: all values valid, both transactions balanced. -/
def ConfOK (L : ℕ) (ins outs : List (Val Id × Val Id)) : Prop :=
  (∀ p ∈ ins ++ outs, Valid L p.1 ∧ Valid L p.2) ∧
    Balanced (sideEntries false ins outs) ∧ Balanced (sideEntries true ins outs)

open scoped Classical in
/-- The output openings that `𝒜` receives: those whose two values agree, in order. -/
noncomputable def revealed (outs : List (Val Id × Val Id)) (ops' : Wit Id Rand) : Wit Id Rand :=
  ((outs.zip ops').filter fun p => p.1.1 = p.1.2).map Prod.snd

open scoped Classical in
/-- `Conf^{b,𝒜}_Π` (`fig:ca-conf-game`). -/
noncomputable def confGame (setup : ProbComp PP) (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
    (A : Argument PP (Stmt Cm) (Wit Id Rand) Proof X Y) (𝒜 : ConfAdv PP Id Cm Proof X Y Rand)
    (b : Bool) : ProbComp Bool :=
  game (do
    let pp ← (liftM setup : RO X Y PP)
    let (ins, outs, st) ← runRO (𝒜.choose pp)
    if ConfOK L ins outs then
      let insOps ← (liftM (sampleOps C (ins.map (pick b))) : RO X Y (Wit Id Rand))
      let insC := insOps.map fun o => (C.com pp o.1 o.2, o)
      let (tx, ops') ← runRO (spend C A pp insC (outs.map (pick b)))
      runRO (𝒜.guess st tx (revealed outs ops'))
    else pure false)

/-- `Adv^Conf_{𝒜,Π}` (`def:confidentiality`). -/
noncomputable def confAdv (setup : ProbComp PP) (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
    (A : Argument PP (Stmt Cm) (Wit Id Rand) Proof X Y)
    (𝒜 : ConfAdv PP Id Cm Proof X Y Rand) : ℝ :=
  (confGame setup C L A 𝒜 false).boolDistAdvantage (confGame setup C L A 𝒜 true)

/-! ## Basic facts -/

/-- Balance only has to be checked at the identifiers that occur. -/
theorem balanced_iff_mem (e : List (Bool × Val Id)) :
    Balanced e ↔
      ∀ id ∈ e.map (·.2.2), ((e.filter fun p => p.2.2 = id).map fun p => signed p.1 p.2).sum = 0 := by
  refine ⟨fun h id _ => h id, fun h id => ?_⟩
  by_cases hid : id ∈ e.map (·.2.2)
  · exact h id hid
  · have : (e.filter fun p => p.2.2 = id) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp hpid
      exact hid (List.mem_map.2 ⟨p, hp, by simpa using hpid⟩)
    simp [this]

omit [DecidableEq Id] in
theorem inputsValid_length {C : Commitment PP (Val Id) Rand Cm} {pp : PP} {ins : List Cm}
    {ops : Wit Id Rand} (h : InputsValid C pp ins ops) : ins.length = ops.length :=
  h.length_eq

omit [DecidableEq Id] in
/-- The openings that `sampleOps` produces carry the requested values and honest randomness. -/
theorem mem_support_sampleOps (C : Commitment PP (Val Id) Rand Cm) :
    ∀ (vs : List (Val Id)) (ops : Wit Id Rand), ops ∈ support (sampleOps C vs) →
      ops.map Prod.fst = vs ∧ ∀ o ∈ ops, o.2 ∈ support C.χ
  | [], ops, h => by simp [sampleOps] at h; subst h; simp
  | v :: vs, ops, h => by
    simp only [sampleOps, List.mapM_cons, support_bind, support_map, Set.mem_iUnion,
      Set.mem_image, support_pure, Set.mem_singleton_iff] at h
    obtain ⟨o, ⟨ρ, hρ, rfl⟩, os, hos, rfl⟩ := h
    obtain ⟨h1, h2⟩ := mem_support_sampleOps C vs os hos
    refine ⟨by simp [h1], ?_⟩
    intro o ho
    rcases List.mem_cons.1 ho with rfl | ho
    · exact hρ
    · exact h2 o ho

/-- The deterministic core of correctness: for honest inputs and valid, balanced values in the
message space, the witness that `Spend` proves is an honest pair of `R_CA^χ`, whatever randomness it samples. -/
theorem spend_witness_honest (C : Commitment PP (Val Id) Rand Cm) (L : ℕ) (pp : PP)
    (ins : List (Cm × (Val Id × Rand))) (outs : List (Val Id))
    (hins : ∀ p ∈ ins, C.HonestOpening pp p.1 p.2)
    (hval : ∀ v ∈ ins.map (·.2.1) ++ outs, Valid L v)
    (hbal : Balanced (ins.map (fun p => (false, p.2.1)) ++ outs.map (true, ·)))
    (hM : ∀ v, Valid L v → C.M v)
    (ops' : Wit Id Rand) (hops : ops' ∈ support (sampleOps C outs)) :
    RCAh C L pp (stmtOf (ins.map (·.1)) (commitAll C pp ops')) (ins.map (·.2) ++ ops') := by
  obtain ⟨hfst, hρ⟩ := mem_support_sampleOps C outs ops' hops
  refine ⟨List.rel_append ?_ ?_, ?_⟩
  · simp only [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
      List.forall₂_same]
    intro p hp
    exact ⟨hval _ (List.mem_append_left _ (List.mem_map_of_mem hp)), hins p hp⟩
  · simp only [commitAll, List.map_map, List.forall₂_map_left_iff, List.forall₂_same]
    intro o ho
    have hv : Valid L o.1 := hval _ (List.mem_append_right _ (by
      rw [← hfst]; exact List.mem_map_of_mem ho))
    exact ⟨hv, hM _ hv, rfl, hρ o ho⟩
  · have : entries (stmtOf (ins.map (·.1)) (commitAll C pp ops')) (ins.map (·.2) ++ ops') =
        ins.map (fun p => (false, p.2.1)) ++ outs.map (true, ·) := by
      rw [← hfst]
      simp [entries, stmtOf, commitAll, List.zipWith_append, List.zipWith_map_left,
        List.zipWith_map_right, List.zipWith_self]
    rw [this]; exact hbal


end CALLA
