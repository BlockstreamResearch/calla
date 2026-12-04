import CALLA.CP.Lookup.Complete
import CALLA.FS.Unique
import CALLA.FS.KSPrep
import CALLA.FS.Valid
import CALLA.Hyper.SumCheckRounds
import CALLA.LNP22.KS

/-! # Knowledge soundness of the lookup argument (`thm:lookup`, `app:lookup-ks`)

The extractor runs LNP22's extractor on the prover that runs `𝒫*` and outputs `(cm, x_0')` and
LNP22's proof (`luInner`), and returns the limbs of the opening (`luExt`). The experiment runs `𝒫*`,
the verifier and the extractor (`luExp`); it returns the first query that contains the proof's
`(t_A, t_B)` and the opening, when the outcome is valid (`luOut`). Three events:

1. **not valid**: LNP22's knowledge error for the inner prover (`cp.ksAdv`);
2. **valid, the opening is not `o*_j`**: `lemma:sc-unique` (`FS.sc_unique_all`), then the binding
   of the commitment: an MSIS solution (`luBind`);
3. **valid, the opening is `o*_j`**: some challenge or round answer is bad for `o*_j`
   (`hyper_extract`, `sumcheck_rounds_sound`), and `o*_j` is fixed before every query of the proof
   (`FS.ctxFirst_eq`): `(Q_H + 1)·ε_LU` (`FS.probEvent_hit_le_pred`). -/

open OracleComp OracleSpec ENNReal

namespace CALLA.CP

open Hyper LNP22 MvPolynomial

/-- **`ε_LU`** (`thm:lookup`): `(μ + 1)/#𝔽 + (μ(β + 2) + 2)/#𝔽`. -/
noncomputable def εLU (μ β : ℕ) (𝔽 : Type) [Fintype 𝔽] : ℝ≥0∞ :=
  ((μ + 1 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 + ((μ * (β + 2) + 2 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽

/-- **The bad answers add up to `ε_LU` per query** (`app:lookup-ks`): with `Q + 1` challenge and
`Q + μ ≤ (Q + 1)·μ` round queries, `1/(#𝔽 − 1) ≤ 2/#𝔽`, and `μ ≥ 1`. -/
theorem hit_le_εLU (F μ β Q : ℕ) (hF : 2 ≤ F) (hμ : 1 ≤ μ) :
    ((Q + 1 : ℕ) : ℝ≥0∞) * (1 / F + μ / F + 1 / ((F - 1 : ℕ) : ℝ≥0∞)) +
        ((Q + μ : ℕ) : ℝ≥0∞) * (((β + 2 : ℕ) : ℝ≥0∞) / F) ≤
      ((Q : ℝ≥0∞) + 1) * (((μ + 1 : ℕ) : ℝ≥0∞) / F + ((μ * (β + 2) + 2 : ℕ) : ℝ≥0∞) / F) := by
  have h1 : (1 : ℝ≥0∞) / ((F - 1 : ℕ) : ℝ≥0∞) ≤ 2 / F := by
    calc (1 : ℝ≥0∞) / ((F - 1 : ℕ) : ℝ≥0∞) = (2 * 1) / (2 * ((F - 1 : ℕ) : ℝ≥0∞)) :=
          (ENNReal.mul_div_mul_left _ _ two_ne_zero ENNReal.ofNat_ne_top).symm
      _ ≤ 2 / F := by
          rw [mul_one]
          exact ENNReal.div_le_div_left (by exact_mod_cast (by omega : F ≤ 2 * (F - 1))) _
  have h2 : (1 : ℝ≥0∞) / F + μ / F = ((μ + 1 : ℕ) : ℝ≥0∞) / F := by
    rw [ENNReal.div_add_div_same]; push_cast; ring
  have h3 : ((Q + μ : ℕ) : ℝ≥0∞) * (((β + 2 : ℕ) : ℝ≥0∞) / F) ≤
      ((Q : ℝ≥0∞) + 1) * (((μ * (β + 2) : ℕ) : ℝ≥0∞) / F) := by
    rw [← mul_div_assoc, ← mul_div_assoc]
    refine ENNReal.div_le_div_right ?_ _
    have hq : Q + μ ≤ (Q + 1) * μ := by nlinarith
    have : (Q + μ) * (β + 2) ≤ (Q + 1) * (μ * (β + 2)) :=
      (Nat.mul_le_mul_right _ hq).trans (le_of_eq (by ring))
    exact_mod_cast this
  have h4 : ((μ * (β + 2) + 2 : ℕ) : ℝ≥0∞) / F = ((μ * (β + 2) : ℕ) : ℝ≥0∞) / F + 2 / F := by
    rw [ENNReal.div_add_div_same]; push_cast; ring
  calc _ ≤ ((Q : ℝ≥0∞) + 1) * (((μ + 1 : ℕ) : ℝ≥0∞) / F + 2 / F) +
        ((Q : ℝ≥0∞) + 1) * (((μ * (β + 2) : ℕ) : ℝ≥0∞) / F) := by
        refine add_le_add ?_ h3
        rw [← h2]
        simp only [Nat.cast_add, Nat.cast_one]
        exact mul_le_mul' le_rfl (add_le_add le_rfl h1)
    _ = _ := by rw [h4, ← mul_add]; congr 1; ring

section Count

variable {X Y : Type} [DecidableEq X] [SampleableType Y]

omit [DecidableEq X] [SampleableType Y] in
open Classical in
theorem qb_withLog {α : Type} (oa : OracleComp (spec X Y) α) (A : X → Prop) (b : ℕ) :
    IsQueryBoundP (withLog oa) (fun t => ∃ x, A x ∧ t = Sum.inr x) b ↔
      IsQueryBoundP oa (fun t => ∃ x, A x ∧ t = Sum.inr x) b := by
  unfold withLog
  exact (isQueryBoundP_iff_of_map_eq (p := fun t => ∃ x, A x ∧ t = Sum.inr x)
    (loggingOracle.fst_map_run_simulateQ oa))

omit [DecidableEq X] [SampleableType Y] in
open Classical in
theorem qb_liftComp {α : Type} (oa : ProbComp α) (A : X → Prop) :
    IsQueryBoundP (liftComp oa (spec X Y)) (fun t => ∃ x, A x ∧ t = Sum.inr x) 0 := by
  refine IsQueryBoundP.of_imp (fun t ht => ?_) (within_liftComp (Y := Y) oa {x | ¬ A x})
  obtain ⟨x, hx, rfl⟩ := ht
  exact ⟨x, fun h => h hx, rfl⟩

omit [DecidableEq X] [SampleableType Y] in
open Classical in
theorem qb_hashQ (A : X → Prop) (x : X) (b : ℕ) (hb : A x → 0 < b) :
    IsQueryBoundP (FS.hashQ (Y := Y) x) (fun t => ∃ x, A x ∧ t = Sum.inr x) b := by
  classical
  rw [show FS.hashQ (Y := Y) x = (FS.hashQ x >>= pure) from (bind_pure _).symm]
  refine (isQueryBoundP_query_bind_iff (spec := spec X Y) _ _ _ _).mpr ⟨?_, fun _ =>
    isQueryBoundP_pure _ _ _⟩
  by_cases h : A x
  · exact Or.inr (hb h)
  · refine Or.inl ?_
    rintro ⟨x', hx', he⟩
    cases he
    exact h hx'

omit [DecidableEq X] [SampleableType Y] in
open Classical in
/-- The verifier's queries: at most `c` each to the points of `A`. -/
theorem qb_askAll {μ : ℕ} (pts : Fin μ → X) (A : X → Prop) (c : ℕ) (hc : ∀ i, A (pts i) → 0 < c) :
    ∀ j, IsQueryBoundP (askAll (Y := Y) pts j) (fun t => ∃ x, A x ∧ t = Sum.inr x) (j * c)
  | 0 => isQueryBoundP_pure _ _ _
  | j + 1 => by
    refine (isQueryBoundP_bind (m := c + 0) (qb_askAll pts A c hc j) fun ys _ => ?_).mono
      (le_of_eq (by ring))
    split_ifs with h
    · exact isQueryBoundP_bind (qb_hashQ A _ c (hc _)) fun _ _ => isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _

end Count

section Games

variable {X Y : Type} [DecidableEq X] [SampleableType Y]

theorem runRO_map {α β : Type} (f : α → β) (oa : OracleComp (spec X Y) α) :
    runRO (f <$> oa) = f <$> runRO oa := by
  unfold runRO; exact simulateQ_map _ _ _

/-- **A step whose output is not used drops out** of an event. -/
theorem probEvent_bind_drop {α β γ δ : Type} (mx : ProbComp α) (my : ProbComp β) (f : α → β → γ)
    (g : β → δ) (q : γ → Prop) (q' : δ → Prop) (h : ∀ a b, q (f a b) ↔ q' (g b)) :
    Pr[q | mx >>= fun a => my >>= fun b => pure (f a b)] = Pr[q' | my >>= fun b => pure (g b)] := by
  classical
  rw [probEvent_bind_of_const mx (r := Pr[q' | my >>= fun b => pure (g b)]) fun a _ => ?_]
  · simp
  · rw [probEvent_bind_eq_tsum, probEvent_bind_eq_tsum]
    refine tsum_congr fun b => congrArg _ ?_
    simp only [probEvent_pure, h]

/-- **An event of a game's output is an event of the run with its history.** -/
theorem probEvent_runRO_runH {α : Type} (oa : OracleComp (spec X Y) α) (F : α → Prop) :
    Pr[F | (runRO oa).run' ∅] = Pr[fun r => F r.1 | FS.runH oa ∅ []] := by
  rw [StateT.run'_eq, probEvent_map, probEvent_def, ← FS.runH_fst oa ∅ [], ← probEvent_def,
    probEvent_map]
  rfl

/-- **The verifier's answers are cached**: after `askAll`, every queried point holds the answer
it read. -/
theorem askAll_support {μ : ℕ} (pts : Fin μ → X) :
    ∀ j (s : (hSpec X Y).QueryCache) (z : (Fin μ → Option Y) × (hSpec X Y).QueryCache),
      z ∈ support ((runRO (askAll pts j)).run s) →
        s ≤ z.2 ∧ ∀ i : Fin μ, (i : ℕ) < j → ∃ y, z.1 i = some y ∧ z.2 (pts i) = some y
  | 0, s, z, hz => by
    simp only [askAll, runRO_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨le_rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | j + 1, s, z, hz => by
    simp only [askAll] at hz
    obtain ⟨a, ha, hz⟩ := mem_support_runRO_bind hz
    obtain ⟨hle, hih⟩ := askAll_support pts j s a ha
    split_ifs at hz with h
    · obtain ⟨b, hb, hz⟩ := mem_support_runRO_bind hz
      simp only [runRO_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      obtain ⟨hb1, hb2⟩ := hashQ_cached hb
      refine ⟨hle.trans hb2, fun i hi => ?_⟩
      by_cases hij : i = ⟨j, h⟩
      · subst hij
        exact ⟨b.1, by simp, hb1⟩
      · have hi' : (i : ℕ) < j := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | h'
          · exact h'
          · exact absurd (Fin.ext h') hij
        obtain ⟨y, hy1, hy2⟩ := hih i hi'
        exact ⟨y, by simp [Function.update_of_ne hij, hy1], QueryCache.le_def.mp hb2 hy2⟩
    · simp only [runRO_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨hle, fun i _ => hih i (by have := i.isLt; omega)⟩

end Games

section Defs

variable {X Y : Type} [DecidableEq X] [SampleableType Y]
  {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] [Fact q.Prime] {kF : ℕ}
  {μ κ N n' κA m nr n s k N₀ M K J : ℕ}
  {PP Wit' TA TB Pi Tape S₁ S₂ : Type}
  (lp : LuParams Y 𝔽 q d μ κ N n' kF J)
  (cp : LuCP R d κA m nr n n' s k N₀ M K kF PP Wit' TA TB Pi X Y Tape S₁ S₂)
  (enc : LuIn (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) TA TB 𝔽 μ (lp.tab.card + 2) J → X)

/-- LNP22's statements: `cm` and the constraints. -/
abbrev LuCns (R : Type) [CommRing R] (d κA m nr n n' s k N₀ M K kF : ℕ) (TA TB : Type) :=
  TA × TB × LNP22.Stmt R d κA m nr (n + n') s k N₀ (M + (kF + kF)) K

/-- **LNP22's statement for a lookup proof**: `cm` and `x_0'(ζ, v, g)`. -/
noncomputable def luSt (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
    (π : LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) : LuCns R d κA m nr n n' s k N₀ M K kF TA TB :=
  (π.tA, π.tB, x0' Rg lp.bF lp.hp (x.luOf lp.tab) x.pp' π.ζ π.v π.g)

/-- **The inner prover** (`app:lookup-ks`): it runs `𝒫*` and outputs `(cm, x_0')` and LNP22's
proof. -/
noncomputable def luInner
    (P : Prover PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y) :
    Prover PP (LuCns R d κA m nr n n' s k N₀ M K kF TA TB) Pi X Y :=
  fun pp => (fun xπ => (luSt Rg lp xπ.1 xπ.2, xπ.2.πi)) <$> P pp

/-- The opening `(x̄, m̄)` of a witness of LNP22. -/
def luOpen (w : Wit') : (Fin m → R) × (Fin (n + n') → R) := (cp.openA w, cp.openB w)

/-- The limbs `(x̄, m̄_u)` of an opening. -/
def luLimbs (o : (Fin m → R) × (Fin (n + n') → R)) : (Fin m → R) × (Fin n → R) :=
  (o.1, fun i => o.2 (Fin.castAdd n' i))

/-- The rest `e` of `m̄`: the masks and `G`. -/
def luE (o : (Fin m → R) × (Fin (n + n') → R)) : Fin n' → R := fun i => o.2 (Fin.natAdd n i)

/-- **The extractor** (`app:lookup-ks`): LNP22's extractor on the inner prover, then the limbs of
the opening. -/
noncomputable def luExt (E : Extractor PP (LuCns R d κA m nr n n' s k N₀ M K kF TA TB) Wit' Pi X Y) :
    Extractor PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) ((Fin m → R) × (Fin n → R))
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y :=
  fun P pp x π log => (fun w => luLimbs (luOpen cp w)) <$> E (luInner Rg lp P) pp (luSt Rg lp x π) π.πi log

/-- The experiment's outcome: the statement, the proof, LNP22's verdict, the outer checks' verdict,
and the witness LNP22's extractor returns. -/
abbrev LuOut (R 𝔽 : Type) [CommRing R] [Field 𝔽] (q d κA m nr n n' s k N₀ M K N J μ D : ℕ)
    (TA TB Pi Wit' : Type) :=
  LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J × LuProof TA TB 𝔽 Pi μ D J × Bool × Bool × Wit'

/-- **The experiment of `app:lookup-ks`**: `𝒫*`, the verifier (LNP22's, then the outer checks),
then the extractor on `𝒫*`'s log. -/
noncomputable def luExp (E : Extractor PP (LuCns R d κA m nr n n' s k N₀ M K kF TA TB) Wit' Pi X Y)
    (P : Prover PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y) (pp : PP) :
    OracleComp (spec X Y) (LuOut R 𝔽 q d κA m nr n n' s k N₀ M K N J μ (lp.tab.card + 2) TA TB Pi Wit') := do
  let a ← withLog (P pp)
  let ok ← cp.verify pp (luSt Rg lp a.1.1 a.1.2) a.1.2.πi
  let b ← luOuter lp enc a.1.1 a.1.2
  let w ← liftComp (E (luInner Rg lp P) pp (luSt Rg lp a.1.1 a.1.2) a.1.2.πi a.2) (spec X Y)
  pure (a.1.1, a.1.2, ok, b, w)

/-- The outer points that contain `(t_A, t_B)`. -/
def PtOf (tA : TA) (tB : TB) (p : X) : Prop := ∃ a, enc a = p ∧ a.2.1 = tA ∧ a.2.2.1 = tB

open Classical in
/-- **What the experiment returns** (`app:lookup-ks`): if the outcome is valid (both verdicts, and
LNP22's witness), the first query that contains the proof's `(t_A, t_B)`, and the opening. -/
noncomputable def luOut (E : Extractor PP (LuCns R d κA m nr n n' s k N₀ M K kF TA TB) Wit' Pi X Y)
    (P : Prover PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y) (pp : PP)
    (r : FS.HRun X Y (LuOut R 𝔽 q d κA m nr n n' s k N₀ M K N J μ (lp.tab.card + 2) TA TB Pi Wit')) :
    Option (ℕ × ((Fin m → R) × (Fin (n + n') → R))) :=
  if r.1.2.2.1 = true ∧ r.1.2.2.2.1 = true ∧ cp.R pp (luSt Rg lp r.1.1 r.1.2.1) r.1.2.2.2.2 then
    (FS.firstIdx (luExp Rg lp cp enc E P pp) (PtOf lp enc r.1.2.1.tA r.1.2.1.tB) r.2.2).map
      fun j => (j, luOpen cp r.1.2.2.2.2)
  else none

/-! ## The bad answers for an opening (`app:bad-challenges`) -/

/-- **The challenge `(λ, ξ, ε)` is bad** for the opening `o`, the statement `x` and `σ_G`
(`lemma:sc-bad`, first bound). -/
def lkBadO (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) (o : (Fin m → R) × (Fin (n + n') → R))
    (σG : 𝔽) (l : (Fin J → 𝔽) × (Fin μ → 𝔽) × 𝔽ˣ) : Prop :=
  LookBad1 lp.hp.L lp.tab lp.hp.α₀ (zOf Rg (x.luOf lp.tab) o.1 (luLimbs o).2)
    (maskOf Rg lp.hp (luE o)) (x.luOf lp.tab).φ (x.luOf lp.tab).H
    (gOf Rg lp.bF lp.hp (luE o) none) (fun i j => gOf Rg lp.bF lp.hp (luE o) (some (i, j))) σG
    l.1 l.2.1 l.2.2

/-- The sum-check polynomial `Q + εG` of the opening `o`, for the challenge `l`. -/
noncomputable def qO (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
    (o : (Fin m → R) × (Fin (n + n') → R)) (l : (Fin J → 𝔽) × (Fin μ → 𝔽) × 𝔽ˣ) :
    MvPolynomial (Fin μ) 𝔽 :=
  Qε lp.hp.L lp.tab lp.hp.α₀ (zOf Rg (x.luOf lp.tab) o.1 (luLimbs o).2) (maskOf Rg lp.hp (luE o))
    (x.luOf lp.tab).φ (gOf Rg lp.bF lp.hp (luE o) none)
    (fun i j => gOf Rg lp.bF lp.hp (luE o) (some (i, j))) l.1 l.2.1 l.2.2

/-- **Round `i` is bad at the challenge `v`** (`lemma:sc-bad`, second bound): the sent polynomial
`s` differs from the true one along `ζ`, and agrees with it at `v`. -/
def roundBadAt {μ : ℕ} (g : MvPolynomial (Fin μ) 𝔽) (sp : Polynomial 𝔽) (ζ : Fin μ → 𝔽) (i : Fin μ)
    (v : 𝔽) : Prop :=
  sp ≠ roundsAlong (honest g) ζ i ∧ sp.eval v = (roundsAlong (honest g) ζ i).eval v

omit [SampleableType Y] in
/-- **An accepted proof whose opening is not a witness has a bad challenge** (`lemma:sc-bad`, second
part, with `hyper_extract`): the challenge `(λ, ξ, ε)` is bad for the opening, or some round is. -/
theorem lu_bad_of_extract (γ : ℝ) (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
    (π : LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) (o : (Fin m → R) × (Fin (n + n') → R))
    (hrel : LNP22.Rel Rg γ (x0' Rg lp.bF lp.hp (x.luOf lp.tab) x.pp' π.ζ π.v π.g) o.1 o.2)
    (hacc : Accepts lp.hp.L lp.tab (x.luOf lp.tab).φ (x.luOf lp.tab).H π.σG π.ch.1 π.ch.2.1
      π.ch.2.2 (scStrat π.sc) π.ζ π.v π.g)
    (hnot : ¬ RelLU Rg γ (x.luOf lp.tab) (luLimbs o).1 (luLimbs o).2) :
    lkBadO Rg lp x o π.σG π.ch ∨
      ∃ i, roundBadAt (qO Rg lp x o π.ch) (polyOf (π.sc i)) π.ζ i (π.ζ i) := by
  have hrel' : LNP22.Rel Rg γ (x0' Rg lp.bF lp.hp (x.luOf lp.tab) x.pp' π.ζ π.v π.g) o.1
      (Fin.append (luLimbs o).2 (luE o)) := by
    rwa [show Fin.append (luLimbs o).2 (luE o) = o.2 from Fin.append_castAdd_natAdd]
  rcases hyper_extract Rg lp.bF γ (x.luOf lp.tab) lp.hp x.pp' o.1 (luLimbs o).2 (luE o) π.σG
      π.ch.1 π.ch.2.1 π.ch.2.2 (scStrat π.sc) π.ζ π.v π.g hrel' hacc with h | ⟨hok, h⟩
  · exact absurd h hnot
  rcases h with h1 | ⟨-, h2⟩ | ⟨-, h3⟩ | ⟨h4, h5⟩
  · exact Or.inl ⟨hok, Or.inl h1⟩
  · exact Or.inl ⟨hok, Or.inr (Or.inl h2)⟩
  · exact Or.inl ⟨hok, Or.inr (Or.inr h3)⟩
  · refine Or.inr ?_
    by_contra hall
    push Not at hall
    exact sumcheck_rounds_sound (qO Rg lp x o π.ch) _ (fun i => polyOf (π.sc i)) π.ζ
      (fun h => h4 h.symm) (fun i hi => hall i hi) h5.1 h5.2

/-- The challenge-kind points: outer points with no challenge in them. -/
def ChPt (p : X) : Prop := ∃ a, enc a = p ∧ a.2.2.2.2.1 = none

/-- The round-kind points: outer points with a challenge in them. -/
def RdPt (p : X) : Prop := ∃ a ch, enc a = p ∧ a.2.2.2.2.1 = some ch

omit [DecidableEq X] [SampleableType Y] [NeZero d] [Algebra (ZMod q) R] in
open Classical in
/-- **The outer checks query one challenge-kind point.** -/
theorem qb_luOuter_ch (henc : Function.Injective enc) (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
    (π : LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) :
    IsQueryBoundP (luOuter lp enc x π) (fun t => ∃ p, ChPt lp enc p ∧ t = Sum.inr p) 1 := by
  classical
  unfold luOuter
  refine (isQueryBoundP_bind (qb_hashQ _ _ 1 fun _ => Nat.one_pos) fun _ _ =>
    isQueryBoundP_bind (qb_askAll _ _ 0 ?_ μ) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by simp)
  rintro i ⟨a, ha, hch⟩
  obtain rfl := henc ha
  simp at hch

omit [DecidableEq X] [SampleableType Y] [NeZero d] [Algebra (ZMod q) R] in
open Classical in
/-- **The outer checks query `μ` round-kind points.** -/
theorem qb_luOuter_rd (henc : Function.Injective enc) (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
    (π : LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) :
    IsQueryBoundP (luOuter lp enc x π) (fun t => ∃ p, RdPt lp enc p ∧ t = Sum.inr p) μ := by
  classical
  unfold luOuter
  refine (isQueryBoundP_bind (qb_hashQ _ _ 0 ?_) fun _ _ =>
    isQueryBoundP_bind (qb_askAll _ _ 1 (fun _ _ => Nat.one_pos) μ) fun _ _ =>
      isQueryBoundP_pure _ _ 0).mono (by simp)
  rintro ⟨a, ch, ha, hch⟩
  obtain rfl := henc ha
  simp at hch

omit [DecidableEq X] [SampleableType Y] in
open Classical in
/-- **The experiment's queries of a kind** `A` of outer points: at most `Q` from `𝒫*` and `b` from
the outer checks; LNP22's verifier and the extractor make none. -/
theorem qb_luExp (hoff : ∀ pp st π, Avoids (cp.verify pp st π) (Set.range enc))
    (E : Extractor PP (LuCns R d κA m nr n n' s k N₀ M K kF TA TB) Wit' Pi X Y)
    (P : Prover PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y) (Q : ℕ)
    (hQ : ∀ pp, IsQueryBoundP (P pp) IsHQuery Q) (pp : PP) (A : X → Prop)
    (hA : ∀ p, A p → p ∈ Set.range enc) (b : ℕ)
    (hb : ∀ (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (π : LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J),
      IsQueryBoundP (luOuter lp enc x π) (fun t => ∃ p, A p ∧ t = Sum.inr p) b) :
    IsQueryBoundP (luExp Rg lp cp enc E P pp) (fun t => ∃ p, A p ∧ t = Sum.inr p) (Q + b) := by
  classical
  unfold luExp
  have hP : IsQueryBoundP (withLog (P pp)) (fun t => ∃ p, A p ∧ t = Sum.inr p) Q := by
    rw [qb_withLog]
    refine IsQueryBoundP.of_imp (fun t ht => ?_) (hQ pp)
    obtain ⟨p, -, rfl⟩ := ht
    rfl
  refine (isQueryBoundP_bind hP fun a _ => isQueryBoundP_bind (n := 0) ?_ fun _ _ =>
    isQueryBoundP_bind (hb _ _) fun _ _ => isQueryBoundP_bind (qb_liftComp _ _) fun _ _ =>
      isQueryBoundP_pure _ _ 0).mono (by simp)
  have h := hoff pp (luSt Rg lp a.1.1 a.1.2) a.1.2.πi
  unfold Avoids at h
  refine IsQueryBoundP.of_imp (fun t ht => ?_) h
  obtain ⟨p, hp, rfl⟩ := ht
  exact ⟨p, hA p hp, rfl⟩

omit [NeZero d] [Algebra (ZMod q) R] in
/-- **Accepted outer checks**: the cache holds the challenge and the round answers that the proof
carries, and the sum-check and the final check pass. -/
theorem luOuter_accept (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
    (π : LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) (c₀ : (hSpec X Y).QueryCache)
    (z : Bool × (hSpec X Y).QueryCache) (hz : z ∈ support ((runRO (luOuter lp enc x π)).run c₀))
    (h1 : z.1 = true) :
    c₀ ≤ z.2 ∧ (∃ y, z.2 (enc (x, π.tA, π.tB, π.σG, none, fun _ => none)) = some y ∧ lp.lk y = π.ch) ∧
      (∀ i, ∃ y, z.2 (enc (x, π.tA, π.tB, π.σG, some π.ch, pfx π.sc π.ζ i)) = some y ∧
        lp.ζ y = π.ζ i) ∧
      Accepts lp.hp.L lp.tab (x.luOf lp.tab).φ (x.luOf lp.tab).H π.σG π.ch.1 π.ch.2.1 π.ch.2.2
        (scStrat π.sc) π.ζ π.v π.g := by
  classical
  unfold luOuter at hz
  obtain ⟨a, ha, hz⟩ := mem_support_runRO_bind hz
  obtain ⟨b, hb, hz⟩ := mem_support_runRO_bind hz
  simp only [runRO_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  obtain ⟨ha1, ha2⟩ := hashQ_cached ha
  obtain ⟨hb1, hb2⟩ := askAll_support _ μ a.2 b hb
  simp only [decide_eq_true_eq] at h1
  obtain ⟨hlk, hζ, hacc⟩ := h1
  refine ⟨ha2.trans hb1, ⟨a.1, QueryCache.le_def.mp hb1 ha1, hlk⟩, fun i => ?_, hacc⟩
  obtain ⟨y, hy1, hy2⟩ := hb2 i i.isLt
  refine ⟨y, hy2, ?_⟩
  have := hζ i
  rw [hy1] at this
  simpa using this

/-- **An accepted run of the experiment**: its final cache holds the challenge and the round
answers that the proof carries, and the sum-check and the final check pass. -/
theorem luExp_accept (E : Extractor PP (LuCns R d κA m nr n n' s k N₀ M K kF TA TB) Wit' Pi X Y)
    (P : Prover PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y) (pp : PP)
    (r : FS.HRun X Y (LuOut R 𝔽 q d κA m nr n n' s k N₀ M K N J μ (lp.tab.card + 2) TA TB Pi Wit'))
    (hr : r ∈ support (FS.runH (luExp Rg lp cp enc E P pp) ∅ [])) (hb : r.1.2.2.2.1 = true) :
    (∃ y, r.2.1 (enc (r.1.1, r.1.2.1.tA, r.1.2.1.tB, r.1.2.1.σG, none, fun _ => none)) = some y ∧
        lp.lk y = r.1.2.1.ch) ∧
      (∀ i, ∃ y, r.2.1 (enc (r.1.1, r.1.2.1.tA, r.1.2.1.tB, r.1.2.1.σG, some r.1.2.1.ch,
        pfx r.1.2.1.sc r.1.2.1.ζ i)) = some y ∧ lp.ζ y = r.1.2.1.ζ i) ∧
      Accepts lp.hp.L lp.tab (r.1.1.luOf lp.tab).φ (r.1.1.luOf lp.tab).H r.1.2.1.σG r.1.2.1.ch.1
        r.1.2.1.ch.2.1 r.1.2.1.ch.2.2 (scStrat r.1.2.1.sc) r.1.2.1.ζ r.1.2.1.v r.1.2.1.g := by
  have hr' : (r.1, r.2.1) ∈ support ((runRO (luExp Rg lp cp enc E P pp)).run ∅) := by
    rw [← mem_support_iff_of_evalDist_eq (FS.runH_fst _ ∅ []), support_map]
    exact ⟨r, hr, rfl⟩
  unfold luExp at hr'
  obtain ⟨a, -, hr'⟩ := mem_support_runRO_bind hr'
  obtain ⟨b, -, hr'⟩ := mem_support_runRO_bind hr'
  obtain ⟨c, hc, hr'⟩ := mem_support_runRO_bind hr'
  obtain ⟨e, he, hr'⟩ := mem_support_runRO_bind hr'
  simp only [runRO_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr'
  rw [runRO_liftComp, support_map] at he
  obtain ⟨w, -, rfl⟩ := he
  rcases r with ⟨⟨x, π, ok, bb, w'⟩, cache, hist⟩
  simp only [Prod.mk.injEq] at hr'
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ := hr'
  obtain ⟨-, h1, h2, h3⟩ := luOuter_accept lp enc _ _ _ c hc hb
  exact ⟨h1, h2, h3⟩

omit [SampleableType Y] in
open Classical in
/-- **What a valid run returns**: both verdicts, LNP22's witness, the first query with the proof's
`(t_A, t_B)`, and the witness's opening. -/
theorem luOut_eq_some (E : Extractor PP (LuCns R d κA m nr n n' s k N₀ M K kF TA TB) Wit' Pi X Y)
    (P : Prover PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y) (pp : PP)
    (r : FS.HRun X Y (LuOut R 𝔽 q d κA m nr n n' s k N₀ M K N J μ (lp.tab.card + 2) TA TB Pi Wit'))
    (j : ℕ) (o : (Fin m → R) × (Fin (n + n') → R)) (h : luOut Rg lp cp enc E P pp r = some (j, o)) :
    r.1.2.2.1 = true ∧ r.1.2.2.2.1 = true ∧ cp.R pp (luSt Rg lp r.1.1 r.1.2.1) r.1.2.2.2.2 ∧
      FS.firstIdx (luExp Rg lp cp enc E P pp) (PtOf lp enc r.1.2.1.tA r.1.2.1.tB) r.2.2 = some j ∧
      o = luOpen cp r.1.2.2.2.2 := by
  unfold luOut at h
  split_ifs at h with hv
  · obtain ⟨j', hj', he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨hv.1, hv.2.1, hv.2.2, hj', rfl⟩

/-- **LNP22's knowledge-soundness experiment for the inner prover**: `𝒫*`, LNP22's verifier, LNP22's
extractor. -/
noncomputable def luInnerExp
    (E : Extractor PP (LuCns R d κA m nr n n' s k N₀ M K kF TA TB) Wit' Pi X Y)
    (P : Prover PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y) (pp : PP) :
    OracleComp (spec X Y) (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J ×
      LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J × Bool × Wit') := do
  let a ← withLog (P pp)
  let ok ← cp.verify pp (luSt Rg lp a.1.1 a.1.2) a.1.2.πi
  let w ← liftComp (E (luInner Rg lp P) pp (luSt Rg lp a.1.1 a.1.2) a.1.2.πi a.2) (spec X Y)
  pure (a.1.1, a.1.2, ok, w)

/-- The extractor fails on an accepted proof: both verdicts, and the limbs are not a witness. -/
def LuFail (γ : ℝ)
    (o : LuOut R 𝔽 q d κA m nr n n' s k N₀ M K N J μ (lp.tab.card + 2) TA TB Pi Wit') : Prop :=
  o.2.2.2.1 = true ∧ o.2.2.1 = true ∧
    ¬ RelLU Rg γ (o.1.luOf lp.tab) (luLimbs (luOpen cp o.2.2.2.2)).1 (luLimbs (luOpen cp o.2.2.2.2)).2

open Classical in
/-- **The lookup argument's knowledge-soundness game is the experiment.** -/
theorem ksGameT_luArg [SampleableType (LCoin 𝔽 q μ κ (lp.tab.card + 2))] (setup : ProbComp PP) (γ : ℝ) (hγ : 1 ≤ γ)
    (fam : PP → LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J → Prop)
    (E : Extractor PP (LuCns R d κA m nr n n' s k N₀ M K kF TA TB) Wit' Pi X Y)
    (P : Prover PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y) :
    𝒟[ksGameT setup (luArg Rg lp cp enc γ hγ fam) (luExt Rg lp cp E) P] =
      𝒟[setup >>= fun pp =>
        (fun o : LuOut R 𝔽 q d κA m nr n n' s k N₀ M K N J μ (lp.tab.card + 2) TA TB Pi Wit' =>
          o.2.2.2.1 && o.2.2.1 && !decide (RelLU Rg γ (o.1.luOf lp.tab) (luLimbs (luOpen cp o.2.2.2.2)).1
            (luLimbs (luOpen cp o.2.2.2.2)).2)) <$> (runRO (luExp Rg lp cp enc E P pp)).run' ∅] := by
  rw [ksGameT, game, StateT.run'_eq, StateT.run_bind]
  rw [show StateT.run (liftM setup : RO X Y PP) ∅ = setup >>= fun pp => pure (pp, ∅) from rfl]
  simp only [bind_assoc, pure_bind, map_bind, StateT.run_bind]
  rw [evalDist_bind, evalDist_bind]
  congr 1; funext pp
  simp only [luExp, luArg, luVerify, luExt, runRO_bind, StateT.run'_eq, StateT.run_bind, map_bind,
    bind_assoc]
  simp only [runRO_pure, StateT.run_pure, runRO_liftComp, StateT.run_monadLift, luSt, pure_bind,
    map_pure, bind_map_left, liftM]
  simp only [monadLift_self, bind_assoc, bind_map_left, pure_bind]
  congr! 1

open Classical in
/-- **LNP22's knowledge-soundness game for the inner prover is the inner experiment.** -/
theorem ksGame_luInner [Inhabited Pi] (setup : ProbComp PP)
    (E : Extractor PP (LuCns R d κA m nr n n' s k N₀ M K kF TA TB) Wit' Pi X Y)
    (P : Prover PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y) :
    𝒟[ksGame setup cp.toKS E (luInner Rg lp P)] =
      𝒟[setup >>= fun pp => (fun o : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J ×
        LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J × Bool × Wit' =>
          o.2.2.1 && !decide (cp.R pp (luSt Rg lp o.1 o.2.1) o.2.2.2)) <$>
        (runRO (luInnerExp Rg lp cp E P pp)).run' ∅] := by
  rw [ksGame, game, StateT.run'_eq, StateT.run_bind]
  rw [show StateT.run (liftM setup : RO X Y PP) ∅ = setup >>= fun pp => pure (pp, ∅) from rfl]
  simp only [bind_assoc, pure_bind, map_bind, StateT.run_bind]
  rw [evalDist_bind, evalDist_bind]
  congr 1; funext pp
  simp only [luInnerExp, luInner, withLog_map, CPArg.toKS, runRO_bind, StateT.run'_eq,
    StateT.run_bind, map_bind]
  simp only [runRO_map, StateT.run_map, bind_map_left]
  simp only [runRO_pure, StateT.run_pure, runRO_liftComp, StateT.run_monadLift, luSt,
    map_pure, bind_map_left, liftM]
  simp only [monadLift_self, bind_assoc, pure_bind]
  congr! 1

/-- **The outer checks drop out of LNP22's event** (`app:lookup-ks`, event 1). -/
theorem probEvent_luExp_inner
    (E : Extractor PP (LuCns R d κA m nr n n' s k N₀ M K kF TA TB) Wit' Pi X Y)
    (P : Prover PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y) (pp : PP) :
    Pr[fun o => o.2.2.1 = true ∧ ¬ cp.R pp (luSt Rg lp o.1 o.2.1) o.2.2.2.2 |
      (runRO (luExp Rg lp cp enc E P pp)).run' ∅] =
    Pr[fun o => o.2.2.1 = true ∧ ¬ cp.R pp (luSt Rg lp o.1 o.2.1) o.2.2.2 |
      (runRO (luInnerExp Rg lp cp E P pp)).run' ∅] := by
  simp only [luExp, luInnerExp, runRO_bind, StateT.run'_eq, StateT.run_bind, map_bind, runRO_pure,
    StateT.run_pure, runRO_liftComp, bind_map_left, map_pure]
  rw [probEvent_bind_eq_tsum, probEvent_bind_eq_tsum]
  refine tsum_congr fun a => congrArg _ ?_
  rw [probEvent_bind_eq_tsum, probEvent_bind_eq_tsum]
  refine tsum_congr fun b => congrArg _ ?_
  exact probEvent_bind_drop _ _ _ _ _ _ fun _ _ => Iff.rfl

/-- **The knowledge error, as runs of the experiment.** -/
theorem ksAdvT_luArg [SampleableType (LCoin 𝔽 q μ κ (lp.tab.card + 2))] (setup : ProbComp PP) (γ : ℝ) (hγ : 1 ≤ γ)
    (fam : PP → LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J → Prop)
    (E : Extractor PP (LuCns R d κA m nr n n' s k N₀ M K kF TA TB) Wit' Pi X Y)
    (P : Prover PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y) :
    ksAdvT setup (luArg Rg lp cp enc γ hγ fam) (luExt Rg lp cp E) P =
      ∑' pp, Pr[= pp | setup] *
        Pr[fun r => LuFail Rg lp cp γ r.1 | FS.runH (luExp Rg lp cp enc E P pp) ∅ []] := by
  classical
  unfold ksAdvT
  rw [probOutput_def, ksGameT_luArg, ← probOutput_def, probOutput_bind_eq_tsum]
  refine tsum_congr fun pp => congrArg _ ?_
  rw [← probEvent_eq_eq_probOutput, probEvent_map, ← probEvent_runRO_runH]
  congr 1
  funext o
  simp [LuFail, and_assoc]

/-- **LNP22's knowledge error for the inner prover, as runs of the experiment.** -/
theorem ksAdv_luInner [Inhabited Pi] (setup : ProbComp PP)
    (E : Extractor PP (LuCns R d κA m nr n n' s k N₀ M K kF TA TB) Wit' Pi X Y)
    (P : Prover PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y) :
    cp.ksAdv setup E (luInner Rg lp P) =
      ∑' pp, Pr[= pp | setup] * Pr[fun r => r.1.2.2.1 = true ∧
        ¬ cp.R pp (luSt Rg lp r.1.1 r.1.2.1) r.1.2.2.2.2 | FS.runH (luExp Rg lp cp enc E P pp) ∅ []] := by
  classical
  unfold CPArg.ksAdv CALLA.ksAdv
  rw [probOutput_def, ksGame_luInner, ← probOutput_def, probOutput_bind_eq_tsum]
  refine tsum_congr fun pp => congrArg _ ?_
  rw [← probEvent_eq_eq_probOutput, probEvent_map, ← probEvent_runRO_runH (luExp Rg lp cp enc E P pp)
    (fun o => o.2.2.1 = true ∧ ¬ cp.R pp (luSt Rg lp o.1 o.2.1) o.2.2.2.2), probEvent_luExp_inner]
  congr 1
  funext o
  simp

section Star

variable [Fintype R] [DecidableEq R]

/-- **`o*` for a query** (`app:lookup-ks`): the most likely opening at the first query, up to the
`j`-th, that contains `(t_A, t_B)`, read off the `j`-th context `c`. -/
noncomputable def luStar (E : Extractor PP (LuCns R d κA m nr n n' s k N₀ M K kF TA TB) Wit' Pi X Y)
    (P : Prover PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y) (pp : PP) (j : ℕ)
    (c : FS.Ctx X Y (LuOut R 𝔽 q d κA m nr n n' s k N₀ M K N J μ (lp.tab.card + 2) TA TB Pi Wit'))
    (tA : TA) (tB : TB) : (Fin m → R) × (Fin (n + n') → R) :=
  FS.starO (luOut Rg lp cp enc E P pp)
    (FS.ctxFirst (luExp Rg lp cp enc E P pp) (PtOf lp enc tA tB) j c).1
    (FS.ctxFirst (luExp Rg lp cp enc E P pp) (PtOf lp enc tA tB) j c).2

/-- **The bad answers at a challenge query**: the query `enc (x, t_A, t_B, σ_G, none, _)` at the
`j`-th context `c`, and `(λ, ξ, ε)` bad for `o*` of `(t_A, t_B)`. -/
def chBad (E : Extractor PP (LuCns R d κA m nr n n' s k N₀ M K kF TA TB) Wit' Pi X Y)
    (P : Prover PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y) (pp : PP) (j : ℕ)
    (c : FS.Ctx X Y (LuOut R 𝔽 q d κA m nr n n' s k N₀ M K N J μ (lp.tab.card + 2) TA TB Pi Wit')) :
    Set Y :=
  {y | ∃ a, enc a = c.pt ∧ a.2.2.2.2.1 = none ∧
    lkBadO Rg lp a.1 (luStar Rg lp cp enc E P pp j c a.2.1 a.2.2.1) a.2.2.2.1 (lp.lk y)}

/-- **The bad answers at a round query**: the query of round `i`,
`enc (x, t_A, t_B, σ_G, some ch, pfx sc ζ i)`, at the `j`-th context `c`, and round `i` bad for
`o*` of `(t_A, t_B)` and `ch`. -/
def rdBad (E : Extractor PP (LuCns R d κA m nr n n' s k N₀ M K kF TA TB) Wit' Pi X Y)
    (P : Prover PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y) (pp : PP) (j : ℕ)
    (c : FS.Ctx X Y (LuOut R 𝔽 q d κA m nr n n' s k N₀ M K N J μ (lp.tab.card + 2) TA TB Pi Wit')) :
    Set Y :=
  {y | ∃ a ch i sc ζ, enc a = c.pt ∧ a.2.2.2.2.1 = some ch ∧ a.2.2.2.2.2 = pfx sc ζ i ∧
    roundBadAt (qO Rg lp a.1 (luStar Rg lp cp enc E P pp j c a.2.1 a.2.2.1) ch) (polyOf (sc i)) ζ i
      (lp.ζ y)}

variable [Fintype Y] [Nonempty Y] [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽]

omit [Fintype R] [DecidableEq R] [Fact q.Prime] in
/-- A uniform answer's event through a decoder with the law `ν` is an event of `ν`. -/
theorem probEvent_uniform_map {α : Type} (f : Y → α) (ν : PMF α)
    (hf : (PMF.uniformOfFintype Y).map f = ν) (B : α → Prop) :
    Pr[fun y => B (f y) | ($ᵗ Y : ProbComp Y)] = ν.toOuterMeasure {a | B a} := by
  rw [LNP22.probEvent_uniform, ← hf, PMF.toOuterMeasure_map_apply]
  rfl

omit [DecidableEq R] in
/-- **A challenge answer is bad with probability at most `1/#𝔽 + μ/#𝔽 + 1/(#𝔽 − 1)`**
(`lemma:sc-bad`, first bound), whatever the context. -/
theorem prob_chBad_le (henc : Function.Injective enc)
    (hlkU : (PMF.uniformOfFintype Y).map lp.lk =
      PMF.uniformOfFintype ((Fin J → 𝔽) × (Fin μ → 𝔽) × 𝔽ˣ))
    (E : Extractor PP (LuCns R d κA m nr n n' s k N₀ M K kF TA TB) Wit' Pi X Y)
    (P : Prover PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y) (pp : PP) (j : ℕ)
    (c : FS.Ctx X Y (LuOut R 𝔽 q d κA m nr n n' s k N₀ M K N J μ (lp.tab.card + 2) TA TB Pi Wit')) :
    Pr[fun y => y ∈ chBad Rg lp cp enc E P pp j c | ($ᵗ Y : ProbComp Y)] ≤
      1 / Fintype.card 𝔽 + μ / Fintype.card 𝔽 + 1 / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞) := by
  by_cases h : ∃ a, enc a = c.pt
  · obtain ⟨a₀, ha₀⟩ := h
    calc _ ≤ Pr[fun y => lkBadO Rg lp a₀.1 (luStar Rg lp cp enc E P pp j c a₀.2.1 a₀.2.2.1)
          a₀.2.2.2.1 (lp.lk y) | ($ᵗ Y : ProbComp Y)] := probEvent_mono fun y _ hy => by
          obtain ⟨a, ha, -, hb⟩ := hy
          obtain rfl := henc (ha.trans ha₀.symm)
          exact hb
      _ = _ := probEvent_uniform_map lp.lk _ hlkU (fun l => lkBadO Rg lp a₀.1
          (luStar Rg lp cp enc E P pp j c a₀.2.1 a₀.2.2.1) a₀.2.2.2.1 l)
      _ ≤ _ := prob_lookBad1_le _ _ _ _ _ _ _ _ _ _
  · refine le_trans (le_of_eq (probEvent_eq_zero fun y _ hy => ?_)) zero_le
    obtain ⟨a, ha, -⟩ := hy
    exact h ⟨a, ha⟩

omit [DecidableEq R] in
/-- **A round answer is bad with probability at most `(#𝒯 + 2)/#𝔽`** (`lemma:sc-bad`, second
bound), whatever the context: the input fixes the round, its polynomial, the earlier challenges
and the challenge `(λ, ξ, ε)`. -/
theorem prob_rdBad_le (henc : Function.Injective enc)
    (hζU : (PMF.uniformOfFintype Y).map lp.ζ = PMF.uniformOfFintype 𝔽)
    (E : Extractor PP (LuCns R d κA m nr n n' s k N₀ M K kF TA TB) Wit' Pi X Y)
    (P : Prover PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y) (pp : PP) (j : ℕ)
    (c : FS.Ctx X Y (LuOut R 𝔽 q d κA m nr n n' s k N₀ M K N J μ (lp.tab.card + 2) TA TB Pi Wit')) :
    Pr[fun y => y ∈ rdBad Rg lp cp enc E P pp j c | ($ᵗ Y : ProbComp Y)] ≤
      ((lp.tab.card + 2 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 := by
  by_cases h : ∃ a ch i sc ζ, enc a = c.pt ∧ a.2.2.2.2.1 = some ch ∧ a.2.2.2.2.2 = pfx sc ζ i
  · obtain ⟨a₀, ch₀, i₀, sc₀, ζ₀, ha₀, hch₀, hpf₀⟩ := h
    set g := qO Rg lp a₀.1 (luStar Rg lp cp enc E P pp j c a₀.2.1 a₀.2.2.1) ch₀
    calc _ ≤ Pr[fun y => roundBadAt g (polyOf (sc₀ i₀)) ζ₀ i₀ (lp.ζ y) | ($ᵗ Y : ProbComp Y)] :=
          probEvent_mono fun y _ hy => by
            obtain ⟨a, ch, i, sc, ζ, ha, hch, hpf, hb⟩ := hy
            obtain rfl := henc (ha.trans ha₀.symm)
            rw [hch₀] at hch
            obtain rfl := Option.some_injective _ hch
            obtain ⟨rfl, hsc, hζ⟩ := pfx_inj (hpf.symm.trans hpf₀)
            have hra : roundsAlong (honest g) ζ i = roundsAlong (honest g) ζ₀ i :=
              roundsAlong_congr _ _ _ _ hζ
            rw [roundBadAt, hra, hsc] at hb
            exact hb
      _ = _ := probEvent_uniform_map lp.ζ _ hζU (fun v => roundBadAt g (polyOf (sc₀ i₀)) ζ₀ i₀ v)
      _ ≤ _ := prob_eval_eq_le _ _ (natDegree_polyOf_le _)
          (natDegree_roundsAlong_le _ (degreeOf_lookQ_le _ _ _ _ _ _ _ _ _ _) _ _)
  · refine le_trans (le_of_eq (probEvent_eq_zero fun y _ hy => ?_)) zero_le
    obtain ⟨a, ch, i, sc, ζ, ha, hch, hpf, -⟩ := hy
    exact h ⟨a, ch, i, sc, ζ, ha, hch, hpf⟩

/-- **The adversary against binding** (`app:lookup-ks`, event 2): `Setup` from `[A ‖ A_ρ]` (`S`),
the rerun adversary of `lemma:sc-unique` on the experiment, and the solution `sol` of the two
witnesses. -/
noncomputable def luBind (E : Extractor PP (LuCns R d κA m nr n n' s k N₀ M K kF TA TB) Wit' Pi X Y)
    (P : Prover PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y) {Mat ι : Type}
    (S : Mat → ProbComp PP) (sol : PP → Wit' → Wit' → Option (ι → R)) (Mt : Mat) :
    PMF (Option (ι → R)) :=
  (FS.lawP (S Mt)).bind fun pp =>
    (FS.rerunAdv (luExp Rg lp cp enc E P pp) (luOut Rg lp cp enc E P pp)).map fun z =>
      z.bind fun rr => sol pp rr.1.1.2.2.2.2 rr.2.1.2.2.2.2

end Star

end Defs

section Thm

variable {X Y : Type} [DecidableEq X] [SampleableType Y] [Fintype Y] [Nonempty Y]
  {R : Type} [CommRing R] [Fintype R] [DecidableEq R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R]
  (Rg : CTRing q d R)
  {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽] [Algebra (ZMod q) 𝔽]
  [Fact q.Prime] {kF : ℕ}
  {μ κ N n' κA m nr n s k N₀ M K J : ℕ}
  {PP Wit' TA TB Pi Tape S₁ S₂ : Type} [Inhabited Pi]
  (lp : LuParams Y 𝔽 q d μ κ N n' kF J)
  (cp : LuCP R d κA m nr n n' s k N₀ M K kF PP Wit' TA TB Pi X Y Tape S₁ S₂)
  (enc : LuIn (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) TA TB 𝔽 μ (lp.tab.card + 2) J → X)
  [SampleableType (LCoin 𝔽 q μ κ (lp.tab.card + 2))]

omit [Fintype Y] [Nonempty Y] [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽] [Inhabited Pi]
  [SampleableType (LCoin 𝔽 q μ κ (lp.tab.card + 2))] in
/-- **Two runs of the rerun adversary with different openings break binding** (`app:lookup-ks`,
event 2): both runs are valid and share the context at the first query with their `(t_A, t_B)`,
so the commitments agree, and `sol` of the two witnesses is an MSIS solution. -/
theorem rerunAdv_diff_le (henc : Function.Injective enc) {ι : Type} [Fintype ι] {κM : ℕ} (β : ℝ)
    (Mat : PP → Matrix (Fin κM) ι R) (sol : PP → Wit' → Wit' → Option (ι → R))
    (hbind : cp.Binding sol fun pp u => LNP22.IsMSIS Rg β (Mat pp) u)
    (E : Extractor PP (LuCns R d κA m nr n n' s k N₀ M K kF TA TB) Wit' Pi X Y)
    (P : Prover PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y) (pp : PP) :
    (FS.rerunAdv (luExp Rg lp cp enc E P pp) (luOut Rg lp cp enc E P pp)).toOuterMeasure
        (FS.DiffRuns (luOut Rg lp cp enc E P pp)) ≤
      ((FS.rerunAdv (luExp Rg lp cp enc E P pp) (luOut Rg lp cp enc E P pp)).map fun z =>
        z.bind fun rr => sol pp rr.1.1.2.2.2.2 rr.2.1.2.2.2.2).toOuterMeasure
          {z | ∃ u, z = some u ∧ LNP22.IsMSIS Rg β (Mat pp) u} := by
  rw [PMF.toOuterMeasure_map_apply]
  refine PMF.toOuterMeasure_mono _ fun z ⟨hzD, hzs⟩ => ?_
  obtain ⟨r, r', j, o, o', rfl, hr, hr', hne⟩ := hzD
  obtain ⟨-, -, j₁, o₁, o₁', c, y, y', h1, h1', hc, hc'⟩ := FS.mem_support_rerunAdv _ _ r r' hzs
  rw [hr] at h1; rw [hr'] at h1'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some_injective _ h1)
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some_injective _ h1')
  obtain ⟨-, -, hR, hj, rfl⟩ := luOut_eq_some Rg lp cp enc E P pp r j o hr
  obtain ⟨-, -, hR', hj', rfl⟩ := luOut_eq_some Rg lp cp enc E P pp r' j o' hr'
  obtain ⟨c₁, y₁, hc₁, a, ha, htA, htB⟩ := FS.firstIdx_spec _ _ _ j hj
  obtain ⟨c₂, y₂, hc₂, a', ha', htA', htB'⟩ := FS.firstIdx_spec _ _ _ j hj'
  rw [hc] at hc₁; rw [hc'] at hc₂
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some_injective _ hc₁)
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some_injective _ hc₂)
  obtain rfl := henc (ha.trans ha'.symm)
  unfold luSt at hR hR'
  rw [← htA, ← htB] at hR
  rw [← htA', ← htB'] at hR'
  obtain ⟨u, hu, hgood⟩ := hbind pp _ _ _ _ _ _ hR hR' hne
  exact ⟨u, by simpa using hu, hgood⟩

open Classical in
omit [Fintype Y] [Nonempty Y] [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽] [Inhabited Pi]
  [Fact q.Prime] in
/-- **An average over `Setup` of MSIS solutions is an MSIS advantage** when `Setup` draws the
matrix uniformly first (`LNP22.probEvent_sol_le_msis` for adversaries given as laws). -/
theorem sum_msis_le {ι : Type} [Fintype ι] [DecidableEq ι] {κM : ℕ} (β : ℝ)
    (Mat : PP → Matrix (Fin κM) ι R) (setup : ProbComp PP) (S : Matrix (Fin κM) ι R → ProbComp PP)
    (hS : FS.lawP setup = (PMF.uniformOfFintype _).bind fun Mt => FS.lawP (S Mt))
    (hA : ∀ Mt, ∀ pp ∈ support (S Mt), Mat pp = Mt) (B : PP → PMF (Option (ι → R))) :
    ∑' pp, Pr[= pp | setup] *
        (B pp).toOuterMeasure {z | ∃ u, z = some u ∧ LNP22.IsMSIS Rg β (Mat pp) u} ≤
      msisAdv Rg β fun Mt => (FS.lawP (S Mt)).bind B := by
  have hL : ∀ pp, Pr[= pp | setup] =
      ∑' Mt, PMF.uniformOfFintype (Matrix (Fin κM) ι R) Mt * FS.lawP (S Mt) pp := fun pp => by
    rw [← FS.lawP_apply, hS, PMF.bind_apply]
  simp_rw [hL, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm, msisAdv, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun Mt => ?_
  rw [map_decide_true, PMF.toOuterMeasure_bind_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun pp => ?_
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ?_
  by_cases hpp : pp ∈ support (S Mt)
  · rw [hA Mt pp hpp]
  · rw [FS.lawP_apply, probOutput_eq_zero_of_not_mem_support hpp, zero_mul, zero_mul]

omit [Inhabited Pi] [SampleableType (LCoin 𝔽 q μ κ (lp.tab.card + 2))] in
open Classical in
/-- **The three events at fixed public parameters** (`app:lookup-ks`): the extractor fails on an
accepted proof only if LNP22's outcome is not valid, or the opening is not `o*_j` of its first
query, or some challenge or round answer is bad for `o*_j`. -/
theorem luFail_le (γ : ℝ) (henc : Function.Injective enc)
    (hoff : ∀ pp st π, Avoids (cp.verify pp st π) (Set.range enc))
    (hRel : ∀ pp (c : LuCns R d κA m nr n n' s k N₀ M K kF TA TB) w, cp.R pp c w →
      LNP22.Rel Rg γ c.2.2 (cp.openA w) (cp.openB w))
    (hlkU : (PMF.uniformOfFintype Y).map lp.lk =
      PMF.uniformOfFintype ((Fin J → 𝔽) × (Fin μ → 𝔽) × 𝔽ˣ))
    (hζU : (PMF.uniformOfFintype Y).map lp.ζ = PMF.uniformOfFintype 𝔽)
    (E : Extractor PP (LuCns R d κA m nr n n' s k N₀ M K kF TA TB) Wit' Pi X Y)
    (P : Prover PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y)
    (Q : ℕ) (hQ : ∀ pp, IsQueryBoundP (P pp) IsHQuery Q) (pp : PP) :
    Pr[fun r => LuFail Rg lp cp γ r.1 | FS.runH (luExp Rg lp cp enc E P pp) ∅ []] ≤
      Pr[fun r => r.1.2.2.1 = true ∧ ¬ cp.R pp (luSt Rg lp r.1.1 r.1.2.1) r.1.2.2.2.2 |
          FS.runH (luExp Rg lp cp enc E P pp) ∅ []] +
        ((FS.rerunAdv (luExp Rg lp cp enc E P pp) (luOut Rg lp cp enc E P pp)).toOuterMeasure
          (FS.DiffRuns (luOut Rg lp cp enc E P pp)) +
        (((Q + 1 : ℕ) : ℝ≥0∞) * (1 / Fintype.card 𝔽 + μ / Fintype.card 𝔽 +
            1 / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞)) +
          ((Q + μ : ℕ) : ℝ≥0∞) * (((lp.tab.card + 2 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽))) := by
  set oa := luExp Rg lp cp enc E P pp
  set out := luOut Rg lp cp enc E P pp
  have core : ∀ r ∈ support (FS.runH oa ∅ []), LuFail Rg lp cp γ r.1 →
      (r.1.2.2.1 = true ∧ ¬ cp.R pp (luSt Rg lp r.1.1 r.1.2.1) r.1.2.2.2.2) ∨
      ((∃ j o c y, out r = some (j, o) ∧ FS.replayN j r.2.2 oa ∅ [] = some (c, y) ∧
          o ≠ FS.starO out j c) ∨
        ((∃ j c y, FS.replayN j r.2.2 oa ∅ [] = some (c, y) ∧ y ∈ chBad Rg lp cp enc E P pp j c) ∨
          (∃ j c y, FS.replayN j r.2.2 oa ∅ [] = some (c, y) ∧
            y ∈ rdBad Rg lp cp enc E P pp j c))) := by
    rintro ⟨⟨x, π, ok, b, w⟩, cache, hist⟩ hr ⟨hb, hok, hnot⟩
    dsimp only at hb hok hnot ⊢
    by_cases hR : cp.R pp (luSt Rg lp x π) w
    swap
    · exact Or.inl ⟨hok, hR⟩
    refine Or.inr ?_
    obtain ⟨⟨yc, hyc, hlk⟩, hrounds, hacc⟩ := luExp_accept Rg lp cp enc E P pp _ hr hb
    dsimp only at hyc hlk hrounds hacc
    obtain ⟨jc, cc, hcc, hresc, hptc, hrepc⟩ := FS.fresh_ctx oa _ hr _ yc hyc
    have hAc : PtOf lp enc π.tA π.tB cc.pt :=
      ⟨(x, π.tA, π.tB, π.σG, none, fun _ => none), hptc.symm, rfl, rfl⟩
    obtain ⟨j₀, c₀, y₀, hfirst, hrep₀, hctxc⟩ :=
      FS.ctxFirst_eq oa (PtOf lp enc π.tA π.tB) jc cc hcc yc _ hresc hAc
    have hout : out ((x, π, ok, b, w), cache, hist) = some (j₀, luOpen cp w) := by
      show luOut Rg lp cp enc E P pp _ = _
      unfold luOut
      rw [if_pos ⟨hok, hb, hR⟩]
      simp only
      rw [hfirst]
      rfl
    by_cases hst : luOpen cp w = FS.starO out j₀ c₀
    swap
    · exact Or.inl ⟨j₀, luOpen cp w, c₀, y₀, hout, hrep₀, hst⟩
    refine Or.inr ?_
    -- `o*` read off any query of the proof is the first query's
    have hstar : ∀ j c y, Sum.inr c ∈ support (FS.upTo j oa ∅ []) →
        ((x, π, ok, b, w), cache, hist) ∈ support (FS.resume c y) →
        PtOf lp enc π.tA π.tB c.pt → luStar Rg lp cp enc E P pp j c π.tA π.tB = luOpen cp w := by
      intro j c y hc hres hA
      obtain ⟨j₁, c₁, y₁, hfirst₁, hrep₁, hctx₁⟩ :=
        FS.ctxFirst_eq oa (PtOf lp enc π.tA π.tB) j c hc y _ hres hA
      rw [hfirst] at hfirst₁
      obtain rfl := Option.some_injective _ hfirst₁
      rw [hrep₀] at hrep₁
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some_injective _ hrep₁)
      unfold luStar
      rw [hctx₁]
      exact hst.symm
    have hrel : LNP22.Rel Rg γ (x0' Rg lp.bF lp.hp (x.luOf lp.tab) x.pp' π.ζ π.v π.g)
        (luOpen cp w).1 (luOpen cp w).2 := hRel pp (luSt Rg lp x π) w hR
    rcases lu_bad_of_extract Rg lp γ x π (luOpen cp w) hrel hacc hnot with hl | ⟨i, hi⟩
    · refine Or.inl ⟨jc, cc, yc, hrepc, (x, π.tA, π.tB, π.σG, none, fun _ => none), hptc.symm, rfl, ?_⟩
      rw [hstar jc cc yc hcc hresc hAc, hlk]
      exact hl
    · obtain ⟨yi, hyi, hζi⟩ := hrounds i
      obtain ⟨ji, ci, hci, hresi, hpti, hrepi⟩ := FS.fresh_ctx oa _ hr _ yi hyi
      have hAi : PtOf lp enc π.tA π.tB ci.pt :=
        ⟨(x, π.tA, π.tB, π.σG, some π.ch, pfx π.sc π.ζ i), hpti.symm, rfl, rfl⟩
      refine Or.inr ⟨ji, ci, yi, hrepi, (x, π.tA, π.tB, π.σG, some π.ch, pfx π.sc π.ζ i), π.ch, i,
        π.sc, π.ζ, hpti.symm, rfl, rfl, ?_⟩
      rw [hstar ji ci yi hci hresi hAi, hζi]
      exact hi
  calc _ ≤ Pr[fun r => (r.1.2.2.1 = true ∧ ¬ cp.R pp (luSt Rg lp r.1.1 r.1.2.1) r.1.2.2.2.2) ∨
        ((∃ j o c y, out r = some (j, o) ∧ FS.replayN j r.2.2 oa ∅ [] = some (c, y) ∧
            o ≠ FS.starO out j c) ∨
          ((∃ j c y, FS.replayN j r.2.2 oa ∅ [] = some (c, y) ∧
              y ∈ chBad Rg lp cp enc E P pp j c) ∨
            (∃ j c y, FS.replayN j r.2.2 oa ∅ [] = some (c, y) ∧
              y ∈ rdBad Rg lp cp enc E P pp j c))) | FS.runH oa ∅ []] :=
        probEvent_mono fun r hr hF => core r hr hF
    _ ≤ _ := by
        refine (probEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
        refine (probEvent_or_le _ _ _).trans (add_le_add (FS.sc_unique_all oa out) ?_)
        refine (probEvent_or_le _ _ _).trans (add_le_add ?_ ?_)
        · refine FS.probEvent_hit_le_pred oa ∅ (ChPt lp enc) (Q + 1)
            ((qb_luExp Rg lp cp enc hoff E P Q hQ pp _ (fun p ⟨a, ha, _⟩ => ⟨a, ha⟩) 1
              (qb_luOuter_ch lp enc henc)).mono le_rfl) _ _ (fun j c hc => ?_)
            (fun j c _ => prob_chBad_le Rg lp cp enc henc hlkU E P pp j c)
          refine Set.eq_empty_of_forall_notMem fun y hy => hc ?_
          obtain ⟨a, ha, hn, -⟩ := hy
          exact ⟨a, ha, hn⟩
        · refine FS.probEvent_hit_le_pred oa ∅ (RdPt lp enc) (Q + μ)
            ((qb_luExp Rg lp cp enc hoff E P Q hQ pp _ (fun p ⟨a, _, ha, _⟩ => ⟨a, ha⟩) μ
              (qb_luOuter_rd lp enc henc)).mono le_rfl) _ _ (fun j c hc => ?_)
            (fun j c _ => prob_rdBad_le Rg lp cp enc henc hζU E P pp j c)
          refine Set.eq_empty_of_forall_notMem fun y hy => hc ?_
          obtain ⟨a, ch, -, -, -, ha, hch, -⟩ := hy
          exact ⟨a, ch, ha, hch⟩

/-- **Knowledge soundness of the lookup argument** (`thm:lookup`): against a prover with at most
`Q` queries to `H`,
`ksAdvT ≤ ε^FS_LNP22 + (Q + 1)·ε_LU + ε_bind`, where `ε^FS_LNP22` is LNP22's knowledge error for the
inner prover (`cp.ksAdv`) and `ε_bind` the MSIS advantage of the binding adversary `luBind`.
- `enc` is injective, and LNP22's verifier never queries `H` at its points (`hoff`).
- A witness of LNP22 gives an opening of `x_0'` with slack `γ` (`hRel`), and two witnesses for the
  same `(t_A, t_B)` with different openings give an MSIS solution for `Mat pp` (`hbind`).
- `Setup` draws `Mat pp` uniformly first (`hS`, `hA`, as `LNP22.cp_ks`).
- The decoders of `(λ, ξ, ε)` and of `ζ_j` are uniform (`hlkU`, `hζU`), and `μ ≥ 1`. -/
theorem lookup_ks (setup : ProbComp PP) (γ : ℝ) (hγ : 1 ≤ γ)
    (fam : PP → LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J → Prop)
    (henc : Function.Injective enc)
    (hoff : ∀ pp st π, Avoids (cp.verify pp st π) (Set.range enc))
    (hRel : ∀ pp (c : LuCns R d κA m nr n n' s k N₀ M K kF TA TB) w, cp.R pp c w →
      LNP22.Rel Rg γ c.2.2 (cp.openA w) (cp.openB w))
    {ι : Type} [Fintype ι] [DecidableEq ι] {κM : ℕ} (β : ℝ) (Mat : PP → Matrix (Fin κM) ι R)
    (sol : PP → Wit' → Wit' → Option (ι → R))
    (hbind : cp.Binding sol fun pp u => LNP22.IsMSIS Rg β (Mat pp) u)
    (S : Matrix (Fin κM) ι R → ProbComp PP)
    (hS : FS.lawP setup = (PMF.uniformOfFintype _).bind fun Mt => FS.lawP (S Mt))
    (hA : ∀ Mt, ∀ pp ∈ support (S Mt), Mat pp = Mt)
    (hlkU : (PMF.uniformOfFintype Y).map lp.lk =
      PMF.uniformOfFintype ((Fin J → 𝔽) × (Fin μ → 𝔽) × 𝔽ˣ))
    (hζU : (PMF.uniformOfFintype Y).map lp.ζ = PMF.uniformOfFintype 𝔽) (hμ : 1 ≤ μ)
    (E : Extractor PP (LuCns R d κA m nr n n' s k N₀ M K kF TA TB) Wit' Pi X Y)
    (P : Prover PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y)
    (Q : ℕ) (hQ : ∀ pp, IsQueryBoundP (P pp) IsHQuery Q) :
    ksAdvT setup (luArg Rg lp cp enc γ hγ fam) (luExt Rg lp cp E) P ≤
      cp.ksAdv setup E (luInner Rg lp P) + (Q + 1) * εLU μ lp.tab.card 𝔽 +
        msisAdv Rg β (luBind Rg lp cp enc E P S sol) := by
  classical
  have hF2 : 2 ≤ Fintype.card 𝔽 := Fintype.one_lt_card
  set C : ℝ≥0∞ := ((Q + 1 : ℕ) : ℝ≥0∞) * (1 / Fintype.card 𝔽 + μ / Fintype.card 𝔽 +
      1 / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞)) +
    ((Q + μ : ℕ) : ℝ≥0∞) * (((lp.tab.card + 2 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽) with hC
  set B : PP → PMF (Option (ι → R)) := fun pp =>
    (FS.rerunAdv (luExp Rg lp cp enc E P pp) (luOut Rg lp cp enc E P pp)).map fun z =>
      z.bind fun rr => sol pp rr.1.1.2.2.2.2 rr.2.1.2.2.2.2 with hB
  have hD : ∑' pp, Pr[= pp | setup] *
      (FS.rerunAdv (luExp Rg lp cp enc E P pp) (luOut Rg lp cp enc E P pp)).toOuterMeasure
        (FS.DiffRuns (luOut Rg lp cp enc E P pp)) ≤ msisAdv Rg β (luBind Rg lp cp enc E P S sol) :=
    (ENNReal.tsum_le_tsum fun pp => mul_le_mul' le_rfl
      (rerunAdv_diff_le Rg lp cp enc henc β Mat sol hbind E P pp)).trans
      (sum_msis_le Rg β Mat setup S hS hA B)
  have hCs : ∑' pp, Pr[= pp | setup] * C ≤ C := by
    rw [ENNReal.tsum_mul_right]
    exact mul_le_of_le_one_left' tsum_probOutput_le_one
  rw [ksAdvT_luArg, ksAdv_luInner Rg lp cp enc]
  calc _ ≤ ∑' pp, Pr[= pp | setup] *
        (Pr[fun r => r.1.2.2.1 = true ∧ ¬ cp.R pp (luSt Rg lp r.1.1 r.1.2.1) r.1.2.2.2.2 |
            FS.runH (luExp Rg lp cp enc E P pp) ∅ []] +
          ((FS.rerunAdv (luExp Rg lp cp enc E P pp) (luOut Rg lp cp enc E P pp)).toOuterMeasure
            (FS.DiffRuns (luOut Rg lp cp enc E P pp)) + C)) :=
        ENNReal.tsum_le_tsum fun pp => mul_le_mul' le_rfl
          (luFail_le Rg lp cp enc γ henc hoff hRel hlkU hζU E P Q hQ pp)
    _ = ∑' pp, Pr[= pp | setup] *
          Pr[fun r => r.1.2.2.1 = true ∧ ¬ cp.R pp (luSt Rg lp r.1.1 r.1.2.1) r.1.2.2.2.2 |
            FS.runH (luExp Rg lp cp enc E P pp) ∅ []] +
        (∑' pp, Pr[= pp | setup] *
          (FS.rerunAdv (luExp Rg lp cp enc E P pp) (luOut Rg lp cp enc E P pp)).toOuterMeasure
            (FS.DiffRuns (luOut Rg lp cp enc E P pp)) + ∑' pp, Pr[= pp | setup] * C) := by
        simp_rw [mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_add]
    _ ≤ _ := by
        rw [add_assoc]
        refine add_le_add le_rfl ?_
        rw [add_comm]
        exact add_le_add ((hCs.trans (le_of_eq hC)).trans
          (hit_le_εLU _ μ lp.tab.card Q hF2 hμ)) hD

end Thm

end CALLA.CP
