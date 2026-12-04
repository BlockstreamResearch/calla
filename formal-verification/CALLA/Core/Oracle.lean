import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
import VCVio.OracleComp.QueryTracking.LoggingOracle

/-! # Oracles of the classical random oracle model

Every algorithm in the paper may flip coins and query the random oracle `H : X → Y`
(`def:nizk`). We model this by the oracle specification
`spec X Y = unifSpec + (X →ₒ Y)` and run computations with `roImpl`, which forwards coin flips
unchanged and answers `H` lazily: a fresh uniform value on the first query to a point, the
cached value afterwards. A bare `randomOracle` would cache coin flips too, so that two flips
of the same coin always agreed; `game_liftComp` checks that this does not happen here. -/

open OracleComp OracleSpec

namespace CALLA

/-- The random oracle `H : X → Y`. -/
abbrev hSpec (X Y : Type) : OracleSpec X := X →ₒ Y

/-- Coins and the random oracle. -/
abbrev spec (X Y : Type) := unifSpec + hSpec X Y

/-- The game monad: probabilistic computations with the oracle's cache as state. -/
abbrev RO (X Y : Type) := StateT (hSpec X Y).QueryCache ProbComp

variable {X Y : Type} [DecidableEq X] [SampleableType Y]

/-- Coins are forwarded, `H` is a lazily sampled random oracle. -/
noncomputable def roImpl : QueryImpl (spec X Y) (RO X Y) :=
  unifFwdImpl (hSpec X Y) + randomOracle (spec := hSpec X Y)

/-- Run an oracle algorithm against the random oracle, threading its cache. -/
noncomputable def runRO {α : Type} (oa : OracleComp (spec X Y) α) : RO X Y α :=
  simulateQ roImpl oa

theorem runRO_bind {α β : Type} (a : OracleComp (spec X Y) α) (f : α → OracleComp (spec X Y) β) :
    runRO (a >>= f) = runRO a >>= fun x => runRO (f x) :=
  simulateQ_bind _ _ _

theorem runRO_pure {α : Type} (a : α) : runRO (pure a : OracleComp (spec X Y) α) = pure a :=
  simulateQ_pure _ _

/-- Run a sequence from a cache: the first part's final cache starts the second. -/
theorem run'_runRO_bind {α β : Type} (A : OracleComp (spec X Y) α) (f : α → OracleComp (spec X Y) β)
    (s : (hSpec X Y).QueryCache) :
    (runRO (A >>= f)).run' s = (runRO A).run s >>= fun p => (runRO (f p.1)).run' p.2 := by
  rw [runRO_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  rfl

/-- A game: start from the empty cache and forget the final one. -/
noncomputable def game {α : Type} (g : RO X Y α) : ProbComp α := g.run' ∅

/-- Run an oracle algorithm and record its queries with their answers: the transcript that a
forking extractor receives (`def:knowledge-soundness`). -/
noncomputable def withLog {α : Type} (oa : OracleComp (spec X Y) α) :
    OracleComp (spec X Y) (α × QueryLog (spec X Y)) :=
  (simulateQ (spec X Y).loggingOracle oa).run

/-- A lifted coin-only computation runs without touching the cache. -/
theorem runRO_liftComp {α : Type} (p : ProbComp α) (s : (hSpec X Y).QueryCache) :
    (runRO (liftComp p (spec X Y))).run s = (fun a => (a, s)) <$> p := by
  unfold runRO roImpl
  rw [roSim.simulateQ_liftComp]
  exact unifFwdImpl.simulateQ_run p s

/-- Coins are not cached: a coin-only computation has its own distribution in a game. -/
theorem game_liftComp {α : Type} (p : ProbComp α) :
    𝒟[game (runRO (X := X) (Y := Y) (liftComp p (spec X Y)))] = 𝒟[p] := by
  rw [game, StateT.run'_eq, runRO_liftComp, Functor.map_map]
  simp

omit [DecidableEq X] [SampleableType Y] in
/-- Post-processing the output does not change the transcript. -/
theorem withLog_map {α β : Type} (f : α → β) (oa : OracleComp (spec X Y) α) :
    withLog (f <$> oa) = (fun r => (f r.1, r.2)) <$> withLog oa := by
  simp [withLog, simulateQ_map]

/-- Recording the transcript does not change the run. -/
theorem runRO_withLog_fst {α : Type} (oa : OracleComp (spec X Y) α) :
    Prod.fst <$> runRO (withLog oa) = runRO oa := by
  unfold runRO withLog
  rw [← simulateQ_map, loggingOracle.fst_map_run_simulateQ]

/-- An output of a simulated run is an output the algorithm can produce for some oracle. -/
theorem mem_support_runRO_run {α : Type} (oa : OracleComp (spec X Y) α)
    (s : (hSpec X Y).QueryCache) (z : α × (hSpec X Y).QueryCache)
    (hz : z ∈ support ((runRO oa).run s)) : z.1 ∈ support oa := by
  apply support_simulateQ_run'_subset roImpl oa s
  simp only [StateT.run'_eq, support_map]
  exact ⟨z, hz, rfl⟩

end CALLA
