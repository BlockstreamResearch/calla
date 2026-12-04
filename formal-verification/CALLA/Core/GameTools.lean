import CALLA.Core.Oracle
import VCVio.OracleComp.Constructions.SampleableType
import VCVio.OracleComp.QueryTracking.SubSpec

/-! # Tools for comparing games

* Coin-only steps of an oracle algorithm run as plain liftings in the game monad.
* Games that agree on every reachable intermediate value have the same distribution.
* The probability that a reduction which flips a fair bit `b` and outputs `b xor r` returns
  `true`, in terms of the games it simulates. -/

open OracleComp OracleSpec ENNReal

namespace CALLA

variable {X Y : Type} [DecidableEq X] [SampleableType Y]

/-- A coin-only step of an oracle algorithm is a plain lifting in the game monad. -/
theorem runRO_liftComp_eq {α : Type} (p : ProbComp α) :
    runRO (X := X) (Y := Y) (liftComp p (spec X Y)) = (liftM p : RO X Y α) := by
  apply StateT.ext
  intro s
  rw [runRO_liftComp]
  simp

omit [DecidableEq X] [SampleableType Y] in
/-- Running `liftM p >>= f` from state `s` samples `p` first, leaving the state untouched. -/
theorem run_liftM_bind {α β : Type} (p : ProbComp α) (f : α → RO X Y β)
    (s : (hSpec X Y).QueryCache) :
    ((liftM p : RO X Y α) >>= f).run s = p >>= fun a => (f a).run s := by
  simp

omit [DecidableEq X] [SampleableType Y] in
/-- Two continuations that agree in distribution on every reachable intermediate value and
state give the same distribution. -/
theorem evalDist_run_bind_congr {α β : Type} (m : RO X Y α) (f g : α → RO X Y β)
    (s : (hSpec X Y).QueryCache)
    (h : ∀ z ∈ support (m.run s), 𝒟[(f z.1).run z.2] = 𝒟[(g z.1).run z.2]) :
    𝒟[(m >>= f).run s] = 𝒟[(m >>= g).run s] := by
  rw [StateT.run_bind, StateT.run_bind]
  exact evalDist_bind_congr fun z hz => h z hz

/-- A game never fails, so `false` has the remaining probability. -/
theorem probOutput_false_eq (p : ProbComp Bool) :
    Pr[= false | p] = 1 - Pr[= true | p] := by
  have h := probOutput_true_add_false p
  simp only [probFailure_eq_zero, tsub_zero] at h
  rw [← h, ENNReal.add_sub_cancel_left probOutput_ne_top]

/-- Flip a fair bit `b`, run `G b` and output `b xor r`. -/
theorem probOutput_coin_xor (G : Bool → ProbComp Bool) :
    Pr[= true | do let b ← $ᵗ Bool; let r ← G b; pure (xor b r)] =
      (Pr[= true | G false] + (1 - Pr[= true | G true])) / 2 := by
  rw [probOutput_bind_eq_tsum, tsum_fintype, Fintype.sum_bool]
  simp only [probOutput_uniformSample, Fintype.card_bool]
  simp only [bind_pure_comp, probOutput_map_eq_tsum_ite]
  simp [probOutput_false_eq, div_eq_mul_inv]
  ring

/-- Pick a uniform step `k < ν` and run `G k`. -/
theorem probOutput_uniformFin_bind (ν : ℕ) (G : ℕ → ProbComp Bool) :
    Pr[= true | do let k ← $[0..ν]; G k] =
      (∑ k ∈ Finset.range (ν + 1), Pr[= true | G k]) / (ν + 1) := by
  rw [probOutput_bind_eq_tsum, tsum_fintype]
  simp only [ProbComp.probOutput_uniformFin]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => Pr[= true | G k]), div_eq_mul_inv,
    mul_comm]

omit [DecidableEq X] [SampleableType Y] in
/-- Running a lifted coin-only computation leaves the state untouched. -/
@[simp] theorem run_liftM {α : Type} (p : ProbComp α) (s : (hSpec X Y).QueryCache) :
    (liftM p : RO X Y α).run s = (fun a => (a, s)) <$> p := by
  simp [liftM, monadLift, MonadLift.monadLift]


omit [DecidableEq X] [SampleableType Y] in
/-- Two games with the same setup and first phase agree if their tails agree in distribution
from every reachable value and state. -/
theorem evalDist_game_congr {PP R : Type} (setup : ProbComp PP) (m : PP → RO X Y R)
    (P Q : PP → R → RO X Y Bool)
    (h : ∀ pp r s, 𝒟[(P pp r).run' s] = 𝒟[(Q pp r).run' s]) :
    𝒟[game (do let pp ← (liftM setup : RO X Y PP); let r ← m pp; P pp r)] =
      𝒟[game (do let pp ← (liftM setup : RO X Y PP); let r ← m pp; Q pp r)] := by
  simp only [game, StateT.run'_eq, StateT.run_bind, map_bind]
  refine evalDist_bind_congr' _ fun z => evalDist_bind_congr' _ fun w => ?_
  simpa [StateT.run'_eq] using h z.1 w.1 w.2

omit [DecidableEq X] [SampleableType Y] in
/-- `run'` form of `run_liftM_bind`. -/
theorem run'_liftM_bind {α : Type} (p : ProbComp α) (f : α → RO X Y Bool)
    (s : (hSpec X Y).QueryCache) :
    ((liftM p : RO X Y α) >>= f).run' s = p >>= fun a => (f a).run' s := by
  simp [StateT.run'_eq]

/-- As `evalDist_game_congr`, for a first phase run against the random oracle: the tails need
only agree on the outputs that the algorithm can produce. -/
theorem evalDist_game_congr_runRO {PP R : Type} (setup : ProbComp PP)
    (oa : PP → OracleComp (spec X Y) R) (P Q : PP → R → RO X Y Bool)
    (h : ∀ pp r, r ∈ support (oa pp) → ∀ s, 𝒟[(P pp r).run' s] = 𝒟[(Q pp r).run' s]) :
    𝒟[game (do let pp ← (liftM setup : RO X Y PP); let r ← runRO (oa pp); P pp r)] =
      𝒟[game (do let pp ← (liftM setup : RO X Y PP); let r ← runRO (oa pp); Q pp r)] := by
  simp only [game, StateT.run'_eq, StateT.run_bind, map_bind]
  refine evalDist_bind_congr' _ fun z => evalDist_bind_congr fun w hw => ?_
  simpa [StateT.run'_eq] using h z.1 w.1 (mem_support_runRO_run _ _ _ hw) w.2

/-- `probOutput_coin_xor` over the reals. -/
theorem probOutput_coin_xor_toReal (G : Bool → ProbComp Bool) :
    (Pr[= true | do let b ← $ᵗ Bool; let r ← G b; pure (xor b r)]).toReal =
      ((Pr[= true | G false]).toReal + (1 - (Pr[= true | G true]).toReal)) / 2 := by
  rw [probOutput_coin_xor, ENNReal.toReal_div, ENNReal.toReal_add probOutput_ne_top
    (ENNReal.sub_ne_top ENNReal.one_ne_top), ENNReal.toReal_sub_of_le probOutput_le_one
    ENNReal.one_ne_top]
  simp

/-- Adding the probabilities of two continuations of the same experiment. -/
theorem probOutput_bind_add {α β : Type} (p : ProbComp α) (f g h : α → ProbComp β) (y : β)
    (H : ∀ x ∈ support p, Pr[= y | f x] + Pr[= y | g x] = Pr[= y | h x]) :
    Pr[= y | p >>= f] + Pr[= y | p >>= g] = Pr[= y | p >>= h] := by
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum, probOutput_bind_eq_tsum,
    ← ENNReal.tsum_add]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ support p
  · rw [← mul_add, H x hx]
  · rw [probOutput_eq_zero_of_not_mem_support hx]; simp

/-- `probOutput_uniformFin_bind` over the reals. -/
theorem probOutput_uniformFin_bind_toReal (ν : ℕ) (G : ℕ → ProbComp Bool) :
    (Pr[= true | do let k ← $[0..ν]; G k]).toReal =
      (∑ k ∈ Finset.range (ν + 1), (Pr[= true | G k]).toReal) / (ν + 1) := by
  rw [probOutput_uniformFin_bind, ENNReal.toReal_div, ENNReal.toReal_sum
    (fun _ _ => probOutput_ne_top)]
  norm_cast

/-- A query to the random oracle `H` (not a coin flip). -/
def IsHQuery {X : Type} (t : ℕ ⊕ X) : Prop := t.isRight = true

instance {X : Type} : DecidablePred (IsHQuery (X := X)) := fun t => by
  unfold IsHQuery; infer_instance

/-- A coin-only computation makes no query that satisfies `False`. -/
theorem isQueryBoundP_false {α : Type} (oa : ProbComp α) :
    IsQueryBoundP oa (fun _ => False) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t mx ih => exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl id, fun u => ih u⟩

omit [DecidableEq X] [SampleableType Y] in
/-- Coin flips are not queries to `H`: a lifted coin-only computation makes none. -/
theorem liftComp_isQueryBoundP_H {α : Type} (oa : ProbComp α) :
    IsQueryBoundP (liftComp oa (spec X Y)) IsHQuery 0 :=
  IsQueryBoundP.liftComp_subSpec (p := fun _ => False) (fun t => by
    simp [IsHQuery]; rfl) (isQueryBoundP_false oa)

omit [DecidableEq X] [SampleableType Y] in
/-- Post-processing the output of a game. -/
theorem game_map {α β : Type} (f : α → β) (g : RO X Y α) : game (f <$> g) = f <$> game g := by
  simp [game, StateT.run'_eq]

omit [DecidableEq X] [SampleableType Y] in
/-- Lifting commutes with post-processing. -/
theorem liftM_map {α β : Type} (f : α → β) (p : ProbComp α) :
    (liftM (f <$> p) : RO X Y β) = f <$> (liftM p : RO X Y α) := by
  apply StateT.ext; intro s; simp

/-! ## Computations as `PMF`s, and averages over them -/

/-- A computation's law as a `PMF` over `Option` (`none` for failure, which never happens). -/
noncomputable def probT {α : Type} (g : ProbComp α) : PMF (Option α) := (𝒟[g]).toPMF

/-- The event `some true`, as a `PMF Bool`. -/
noncomputable def boolOf (p : PMF (Option Bool)) : PMF Bool := p.map fun o => decide (o = some true)

theorem probT_none {α : Type} (g : ProbComp α) : probT g none = 0 := by
  have : Pr[⊥ | g] = 0 := by simp
  rw [probFailure_def] at this
  exact this

theorem probT_some {α : Type} (g : ProbComp α) (a : α) : probT g (some a) = Pr[= a | g] := by
  rw [probOutput_def, SPMF.apply_eq_toPMF_some]
  rfl

theorem boolOf_true (p : PMF (Option Bool)) : boolOf p true = p (some true) := by
  rw [boolOf, PMF.map_apply, tsum_fintype]
  simp

theorem boolOf_probT_true (g : ProbComp Bool) : boolOf (probT g) true = Pr[= true | g] := by
  rw [boolOf_true, probT_some]

/-- **The bridge**: the probability of `true` after a bind, as a `PMF` expression. -/
theorem probOutput_bind_probT {α : Type} (a : ProbComp α) (f : α → ProbComp Bool) :
    Pr[= true | a >>= f] =
      ((probT a).bind fun o => o.elim (PMF.pure false) fun x => boolOf (probT (f x))) true := by
  rw [PMF.bind_apply, tsum_option _ ENNReal.summable, probOutput_bind_eq_tsum, probT_none, zero_mul,
    zero_add]
  refine tsum_congr fun x => ?_
  rw [probT_some]
  simp only [Option.elim_some, boolOf_probT_true]

theorem probT_pure {α : Type} (a : α) : probT (pure a : ProbComp α) = PMF.pure (some a) := by
  ext o
  rcases o with _ | a'
  · rw [probT_none, PMF.pure_apply_of_ne _ _ (by simp)]
  · rcases Classical.em (a' = a) with h | h
    · subst h; rw [probT_some, probOutput_pure_self, PMF.pure_apply_self]
    · rw [probT_some, probOutput_eq_zero_of_not_mem_support (by simp [h]),
        PMF.pure_apply_of_ne _ _ (fun e => h (Option.some_injective _ e))]

/-- **The law of a bind**: the first computation's law, then the second's on `some`. -/
theorem probT_bind {α β : Type} (a : ProbComp α) (f : α → ProbComp β) :
    probT (a >>= f) = (probT a).bind fun o => o.elim (PMF.pure none) fun x => probT (f x) := by
  ext o
  rw [PMF.bind_apply, tsum_option _ ENNReal.summable, probT_none, zero_mul, zero_add]
  rcases o with _ | b
  · rw [probT_none]
    refine (ENNReal.tsum_eq_zero.mpr fun x => ?_).symm
    simp only [Option.elim_some, probT_none, mul_zero]
  · rw [probT_some, probOutput_bind_eq_tsum]
    refine tsum_congr fun x => ?_
    simp only [Option.elim_some, probT_some]

theorem boolOf_probT_pure (b : Bool) : boolOf (probT (pure b : ProbComp Bool)) = PMF.pure b := by
  rw [boolOf, probT_pure, PMF.pure_map]
  cases b <;> rfl

/-- Averaging a pointwise bound. -/
theorem tsum_avg_le {U : Type} (μ : ProbComp U) (P₁ P₂ B : U → ℝ≥0∞)
    (h : ∀ u, P₁ u ≤ P₂ u + B u) :
    ∑' u, Pr[= u | μ] * P₁ u ≤ ∑' u, Pr[= u | μ] * P₂ u + ∑' u, Pr[= u | μ] * B u := by
  rw [← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun u => by rw [← mul_add]; exact mul_le_mul_right (h u) _

theorem tsum_probOutput_pure_mul {α : Type} (a : α) (f : α → ℝ≥0∞) :
    ∑' q, Pr[= q | (pure a : ProbComp α)] * f q = f a := by
  rw [tsum_eq_single a]
  · rw [probOutput_pure_self, one_mul]
  · intro q hq
    rw [probOutput_eq_zero_of_not_mem_support (by simp [hq]), zero_mul]

theorem tsum_probOutput_bind_mul {α β : Type} (a : ProbComp α) (g : α → ProbComp β)
    (f : β → ℝ≥0∞) :
    ∑' q, Pr[= q | a >>= g] * f q = ∑' y, Pr[= y | a] * ∑' q, Pr[= q | g y] * f q := by
  simp_rw [probOutput_bind_eq_tsum, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun y => tsum_congr fun q => by ring

/-- Compare two averages over a computation on its support. -/
theorem tsum_probOutput_mul_le {α : Type} (g : ProbComp α) (f f' : α → ℝ≥0∞)
    (h : ∀ q ∈ support g, f q ≤ f' q) :
    ∑' q, Pr[= q | g] * f q ≤ ∑' q, Pr[= q | g] * f' q := by
  refine ENNReal.tsum_le_tsum fun q => ?_
  by_cases hq : q ∈ support g
  · exact mul_le_mul_right (h q hq) _
  · rw [probOutput_eq_zero_of_not_mem_support hq, zero_mul, zero_mul]

theorem tsum_probOutput_mul_le_one {α : Type} (g : ProbComp α) (f : α → ℝ≥0∞)
    (h : ∀ q, f q ≤ 1) : ∑' q, Pr[= q | g] * f q ≤ 1 :=
  (ENNReal.tsum_le_tsum fun q => mul_le_of_le_one_right' (h q)).trans tsum_probOutput_le_one

end CALLA
