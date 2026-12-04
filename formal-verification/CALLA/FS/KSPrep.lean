import CALLA.FS.Hit
import CALLA.FS.Chain

/-! # The knowledge-soundness game as one run with history

Knowledge soundness of the chained transform (`FS/KS.lean`) reasons about one run: the prover,
then the verifier, against the lazy random oracle, with its history (`runH`).

- **Runs compose** (`runH_bind`): a run of `oa >>= f` is a run of `oa`, then a run of `f` from
  where it ended.
- **The game is such a run** (`ksGameT_eq`). The knowledge-soundness game of any argument is
  `Setup`, a run of the prover with its history, a run of the verifier from there, then the
  extractor on the prover's history. The prover's history is the game's log (`withLog_runH`).
- **The verifier's history** (`runH_askRounds_hist`). The verifier queries the rounds' points in
  order, so its history is those points with its answers. In an accepted chained proof, the answers
  are the ones the proof carries (`verEntries`). -/

open OracleComp OracleSpec ENNReal

namespace CALLA.FS

section Bind

variable {X Y : Type} [DecidableEq X] [SampleableType Y]

/-- **Runs compose**: a run of `oa >>= f` is a run of `oa`, then a run of `f` from where it ended. -/
theorem runH_bind {α β : Type} (oa : OracleComp (spec X Y) α) (f : α → OracleComp (spec X Y) β) :
    ∀ (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)),
      𝒟[runH (oa >>= f) s h] = 𝒟[runH oa s h >>= fun r => runH (f r.1) r.2.1 r.2.2] := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro s h; simp [runH_pure]
  | query_bind t k ih =>
    intro s h
    rw [bind_assoc]
    rcases t with n | x
    · rw [runH_inl, runH_inl, bind_assoc, evalDist_bind, evalDist_bind]
      congr 1; funext u
      exact ih u s _
    · cases hs : s x with
      | some y =>
        rw [runH_inr_some x _ s h y hs, runH_inr_some x k s h y hs]
        exact ih y s _
      | none =>
        rw [runH_inr_none x _ s h hs, runH_inr_none x k s h hs, bind_assoc, evalDist_bind,
          evalDist_bind]
        congr 1; funext u
        exact ih u _ _

end Bind

section Game

variable {PP Stmt Wit Proof X Y Tape : Type} [DecidableEq X] [SampleableType Y]

open Classical in
/-- **The knowledge-soundness game is one run with history**: `Setup`, the prover with its
history, the verifier from where it ended, then the extractor on the prover's history. -/
theorem ksGameT_eq (setup : ProbComp PP) (A : TArgument PP Stmt Wit Proof X Y Tape)
    (E : Extractor PP Stmt Wit Proof X Y) (Pv : Prover PP Stmt Proof X Y) :
    𝒟[ksGameT setup A E Pv] = 𝒟[do
      let pp ← setup
      let r₁ ← runH (Pv pp) ∅ []
      let r₂ ← runH (A.verify pp r₁.1.1 r₁.1.2) r₁.2.1 r₁.2.2
      let w ← E Pv pp r₁.1.1 r₁.1.2 r₁.2.2
      pure (r₂.1 && !decide (A.R pp r₁.1.1 w))] := by
  rw [ksGameT, game, StateT.run'_eq, StateT.run_bind]
  rw [show StateT.run (liftM setup : RO X Y PP) ∅ = setup >>= fun pp => pure (pp, ∅) from rfl]
  simp only [bind_assoc, pure_bind, map_bind, StateT.run_bind]
  rw [evalDist_bind, evalDist_bind]
  congr 1; funext pp
  have h1 := withLog_runH (Pv pp) ∅ []
  rw [evalDist_bind, evalDist_bind (runH (Pv pp) ∅ []), ← h1, evalDist_map, bind_map_left]
  congr 1; funext a
  have h2 := runH_fst (A.verify pp a.1.1.1 a.1.1.2) a.2 ([] ++ a.1.2)
  simp only [List.nil_append] at h2 ⊢
  have key : ∀ (m : ProbComp (Bool × (hSpec X Y).QueryCache × QueryLog (spec X Y)))
      (G : Bool → SPMF Bool),
      (𝒟[m] >>= fun x => G x.1) = (𝒟[(fun r => (r.1, r.2.1)) <$> m] >>= fun p => G p.1) := by
    intro m G; rw [evalDist_map, bind_map_left]
  rw [evalDist_bind (runH _ _ _)]
  refine Eq.trans ?_ (key _ (fun b => 𝒟[do
    let w ← E Pv pp a.1.1.1 a.1.1.2 a.1.2
    pure (b && !decide (A.R pp a.1.1.1 w))])).symm
  rw [h2, evalDist_bind]
  congr 1; funext b
  simp [StateT.run_monadLift]

end Game

section Verifier

variable {X Y : Type} [DecidableEq X] [SampleableType Y] [Inhabited Y] {r : ℕ}

/-- The verifier's queries with the answers `ys`, for the rounds before `k`. -/
def roundEntries (q : Fin r → X) (ys : Fin r → Y) : ℕ → QueryLog (spec (Fin r × X) Y)
  | 0 => []
  | k + 1 => roundEntries q ys k ++
      if hk : k < r then [⟨Sum.inr (⟨k, hk⟩, q ⟨k, hk⟩), ys ⟨k, hk⟩⟩] else []

omit [DecidableEq X] [SampleableType Y] [Inhabited Y] in
theorem roundEntries_congr (q : Fin r → X) (ys ys' : Fin r → Y) :
    ∀ k, (∀ i : Fin r, (i : ℕ) < k → ys i = ys' i) → roundEntries q ys k = roundEntries q ys' k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [roundEntries]
    rw [roundEntries_congr q ys ys' k fun i hi => h i (by omega)]
    split_ifs with hk
    · rw [h ⟨k, hk⟩ (by simp)]
    · rfl

/-- **The verifier's history**: it queries the rounds' points in order, with its answers. -/
theorem runH_askRounds_hist (q : Fin r → X) :
    ∀ k, k ≤ r → ∀ (s : (hSpec (Fin r × X) Y).QueryCache) (h : QueryLog (spec (Fin r × X) Y)),
      ∀ z ∈ support (runH (askRounds (fun i _ => q i) k) s h),
        z.2.2 = h ++ roundEntries q z.1 k := by
  intro k
  induction k with
  | zero =>
    intro _ s h z hz
    simp only [askRounds] at hz
    rw [runH_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp [roundEntries]
  | succ k ih =>
    intro hk s h z hz
    have hk' : k < r := by omega
    simp only [askRounds, dif_pos hk'] at hz
    rw [mem_support_iff_of_evalDist_eq (runH_bind _ _ s h), support_bind, Set.mem_iUnion₂] at hz
    obtain ⟨z₁, hz₁, hz⟩ := hz
    have h₁ := ih (by omega) s h z₁ hz₁
    rw [mem_support_iff_of_evalDist_eq (runH_bind _ _ _ _), support_bind, Set.mem_iUnion₂] at hz
    obtain ⟨z₂, hz₂, hz⟩ := hz
    rw [runH_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rw [show (hashQ (⟨k, hk'⟩, q ⟨k, hk'⟩) : OracleComp (spec (Fin r × X) Y) Y) =
      (liftM (OracleSpec.query (spec := spec (Fin r × X) Y) (Sum.inr (⟨k, hk'⟩, q ⟨k, hk'⟩)))
        >>= fun y : (spec (Fin r × X) Y).Range (Sum.inr (⟨k, hk'⟩, q ⟨k, hk'⟩)) =>
          (pure y : OracleComp (spec (Fin r × X) Y) Y)) from rfl] at hz₂
    have hz₂' : z₂.2.2 = QueryLog.logQuery z₁.2.2 (Sum.inr (⟨k, hk'⟩, q ⟨k, hk'⟩)) z₂.1 := by
      cases hs : z₁.2.1 (⟨k, hk'⟩, q ⟨k, hk'⟩) with
      | some y =>
        rw [runH_inr_some _ _ _ _ y hs, runH_pure, support_pure, Set.mem_singleton_iff] at hz₂
        subst hz₂; rfl
      | none =>
        rw [runH_inr_none _ _ _ _ hs, support_bind, Set.mem_iUnion₂] at hz₂
        obtain ⟨y, -, hz₂⟩ := hz₂
        rw [runH_pure, support_pure, Set.mem_singleton_iff] at hz₂
        subst hz₂; rfl
    show z₂.2.2 = h ++ roundEntries q (Function.update z₁.1 ⟨k, hk'⟩ z₂.1) (k + 1)
    rw [hz₂', h₁, roundEntries, dif_pos hk', QueryLog.logQuery, QueryLog.singleton,
      List.append_assoc, Function.update_self]
    congr 2
    refine roundEntries_congr q _ _ k fun i hi => ?_
    rw [Function.update_of_ne (fun e => by rw [e] at hi; exact lt_irrefl _ hi)]

end Verifier

section Accept

variable {PP Stmt Wit Coin Tr X X₀ Y : Type} {r : ℕ} [DecidableEq X] [DecidableEq Y]
  [SampleableType Y] [Inhabited Y] (P : FSProt PP Stmt Wit Coin Tr X X₀ Y r)

/-- **The verifier's entries of a chained proof**: its points, with the answers the proof carries. -/
noncomputable def verEntries (pp : PP) (x : Stmt) (t : Tr × (Fin r → Y)) :
    QueryLog (spec (Fin r × (X × (Fin r → Option Y))) Y) :=
  roundEntries (fun i => P.chain.preOf pp x t i) t.2 r

/-- **An accepting verifier's history** is the proof's points with the answers it carries. -/
theorem verify_hist_accept (pp : PP) (x : Stmt) (t : Tr × (Fin r → Y))
    (s : (hSpec (Fin r × (X × (Fin r → Option Y))) Y).QueryCache)
    (h : QueryLog (spec (Fin r × (X × (Fin r → Option Y))) Y)) :
    ∀ z ∈ support (runH (fsVerify P.chain pp x (some t)) s h), z.1 = true →
      z.2.2 = h ++ verEntries P pp x t := by
  intro z hz hacc
  simp only [fsVerify] at hz
  rw [mem_support_iff_of_evalDist_eq (runH_bind _ _ s h), support_bind, Set.mem_iUnion₂] at hz
  obtain ⟨z₁, hz₁, hz⟩ := hz
  rw [runH_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  have h₁ := runH_askRounds_hist (fun i => P.chain.preOf pp x t i) r le_rfl s h z₁ hz₁
  have hys := ((FSProt.chain_check_iff P pp x z₁.1 t).mp hacc).1
  rw [h₁, hys]
  rfl

end Accept

end CALLA.FS
