import CALLA.Core.Oracle
import VCVio.CryptoFoundations.SecExp

/-! # Non-interactive arguments in the random oracle model (`app:def-nizk`)

An argument proves membership in `R` but is honest-complete and zero-knowledge only on its
honest pairs `R° ⊆ R` (`def:nizk`). Both relations may depend on the public parameters.

* **Completeness** is a hypothesis about the scheme (`def:completeness`): the worst case
  over `pp` in the support of `Setup` and honest pairs for that `pp`.
* **Knowledge soundness** (`def:knowledge-soundness`) is an advantage `ksAdv E P*` of a given prover
  against a given extractor. The extractor receives the prover and the transcript of the run
  that produced `(x, π)`: its queries with their answers, coin flips included. This is the
  access that forking needs, left implicit in the paper. Black-box use and efficiency of the
  extractor are not enforced by the types (see `Extractor`).
* **Zero-knowledge** (`def:zero-knowledge`) is an advantage `zkAdv Sim 𝓑`. The simulator runs in the
  game monad, so it reads and writes the oracle's cache: this is how it programs `H`. The game
  returns `false` when `𝓑` submits a pair outside `R°_pp`.

Security statements never assume a bound on these advantages for all adversaries; they bound
one advantage by others, for explicitly constructed reductions. -/

open OracleComp OracleSpec ENNReal

namespace CALLA

/-- A non-interactive argument for `R` with honest pairs `Rh ⊆ R` (`def:nizk`). -/
structure Argument (PP Stmt Wit Proof X Y : Type) where
  R : PP → Stmt → Wit → Prop
  Rh : PP → Stmt → Wit → Prop
  Rh_sub : ∀ pp x w, Rh pp x w → R pp x w
  prove : PP → Stmt → Wit → OracleComp (spec X Y) Proof
  verify : PP → Stmt → Proof → OracleComp (spec X Y) Bool

variable {PP Stmt Wit Proof X Y : Type} [DecidableEq X] [SampleableType Y]

/-- Completeness error at most `ε` (`def:completeness`): for every `pp` in the support of
`Setup` and every honest pair for it, an honest proof is rejected with probability at most `ε`. -/
def Argument.CompletenessError (setup : ProbComp PP) (A : Argument PP Stmt Wit Proof X Y)
    (ε : ℝ≥0∞) : Prop :=
  ∀ pp ∈ support setup, ∀ x w, A.Rh pp x w →
    Pr[= false | game (runRO (A.prove pp x w >>= A.verify pp x))] ≤ ε

/-! ## Knowledge soundness (`def:knowledge-soundness`) -/

/-- A malicious prover `𝒫*`. -/
abbrev Prover (PP Stmt Proof X Y : Type) := PP → OracleComp (spec X Y) (Stmt × Proof)

/-- An extractor: it receives the prover, the statement and proof, and the transcript of the
prover's run (its queries with the answers, coin flips included), which is what forking needs.
The prover is passed as a value, so this type does not force black-box use, and nothing bounds
the extractor's running time: like running times elsewhere, both are side conditions on the
extractor `𝓔` for which a knowledge error is assumed. `soundness_bound` holds for every `𝓔`, with
the soundness extractor using `𝓔` only through the prover `proverOf 𝒜`, so it is black-box or
efficient whenever `𝓔` is. An extractor that forks until it succeeds, in expected polynomial
time, is represented here only in a form truncated to a bounded number of attempts. -/
abbrev Extractor (PP Stmt Wit Proof X Y : Type) :=
  Prover PP Stmt Proof X Y → PP → Stmt → Proof → QueryLog (spec X Y) → ProbComp Wit

open scoped Classical in
/-- The knowledge-soundness game: `𝒫*` outputs an accepting proof, and the extractor fails to
produce a witness in `R` (`def:knowledge-soundness`). -/
noncomputable def ksGame (setup : ProbComp PP) (A : Argument PP Stmt Wit Proof X Y)
    (E : Extractor PP Stmt Wit Proof X Y) (P : Prover PP Stmt Proof X Y) : ProbComp Bool :=
  game (do
    let pp ← (liftM setup : RO X Y PP)
    let ((x, π), log) ← runRO (withLog (P pp))
    let ok ← runRO (A.verify pp x π)
    let w ← (liftM (E P pp x π log) : RO X Y Wit)
    return (ok && !decide (A.R pp x w)))

/-- The knowledge error of `E` against `𝒫*` (`def:knowledge-soundness`). -/
noncomputable def ksAdv (setup : ProbComp PP) (A : Argument PP Stmt Wit Proof X Y)
    (E : Extractor PP Stmt Wit Proof X Y) (P : Prover PP Stmt Proof X Y) : ℝ≥0∞ :=
  Pr[= true | ksGame setup A E P]

/-! ## Zero-knowledge (`def:zero-knowledge`) -/

/-- A two-phase adversary against zero-knowledge. -/
structure ZKAdv (PP Stmt Wit Proof X Y : Type) where
  St : Type
  choose : PP → OracleComp (spec X Y) (Stmt × Wit × St)
  guess : St → Proof → OracleComp (spec X Y) Bool

/-- A simulator: it sees the oracle's cache and may program it. -/
abbrev Simulator (PP Stmt Proof X Y : Type) := PP → Stmt → RO X Y Proof

open scoped Classical in
/-- `ZK^{b,𝓑}` (`def:zero-knowledge`): a real proof for `b = false`, a simulated one for `b = true`;
`false` if the submitted pair is not honest. -/
noncomputable def zkGame (setup : ProbComp PP) (A : Argument PP Stmt Wit Proof X Y)
    (sim : Simulator PP Stmt Proof X Y) (B : ZKAdv PP Stmt Wit Proof X Y) (b : Bool) :
    ProbComp Bool :=
  game (do
    let pp ← (liftM setup : RO X Y PP)
    let (x, w, st) ← runRO (B.choose pp)
    if A.Rh pp x w then
      let π ← if b then sim pp x else runRO (A.prove pp x w)
      runRO (B.guess st π)
    else pure false)

/-- `Adv^ZK_𝓑 = |Pr[ZK⁰ = 1] − Pr[ZK¹ = 1]|` (`def:zero-knowledge`). -/
noncomputable def zkAdv (setup : ProbComp PP) (A : Argument PP Stmt Wit Proof X Y)
    (sim : Simulator PP Stmt Proof X Y) (B : ZKAdv PP Stmt Wit Proof X Y) : ℝ :=
  (zkGame setup A sim B false).boolDistAdvantage (zkGame setup A sim B true)

/-- Sanity check: an adversary that never submits an honest pair has no advantage. -/
theorem zkAdv_eq_zero_of_not_honest (setup : ProbComp PP) (A : Argument PP Stmt Wit Proof X Y)
    (sim : Simulator PP Stmt Proof X Y) (B : ZKAdv PP Stmt Wit Proof X Y)
    (h : ∀ pp x w st, (x, w, st) ∈ support (B.choose pp) → ¬ A.Rh pp x w) :
    zkAdv setup A sim B = 0 := by
  have key : ∀ b, Pr[= true | zkGame setup A sim B b] = 0 := by
    intro b
    apply probOutput_eq_zero_of_not_mem_support
    simp only [zkGame, game, StateT.run'_eq, StateT.run_bind, support_map, support_bind]
    simp only [Set.mem_image, Set.mem_iUnion, not_exists, not_and]
    rintro s ⟨⟨pp, c⟩, -, ⟨⟨x, w, st⟩, c'⟩, hr, hs⟩ hs1
    rw [if_neg (h pp x w st (mem_support_runRO_run _ _ _ hr))] at hs
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hs
    simp [hs] at hs1
  simp [zkAdv, ProbComp.boolDistAdvantage, key]

end CALLA
