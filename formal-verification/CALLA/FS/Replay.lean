import CALLA.FS.Cache

/-! # Replaying a run against the lazy random oracle

The replay extractor of knowledge soundness (`FS/KS.lean`) forks a run at a query to `H`. Here
`oa : OracleComp (spec X Y) α` runs against the lazy random oracle, as `runRO` does, and keeps
its **history**: every query with its answer, in order, coins and cached `H` queries included.
The history is the query log of `withLog`.

- **The run with its history** (`runH`). Its cache and output are `runRO`'s (`runH_fst`).
- **The context at the `j`-th fresh `H` query** (`upTo`). It holds the cache, the history so far,
  the point queried, and the continuation. "Fresh" means uncached: coin flips and cached points do
  not count.
- **The decomposition** (`runH_eq_upTo`). A run is the context at its `j`-th fresh query, then a
  uniform answer, then the continuation (`resume`). A run with fewer fresh queries ends in the
  `done` branch.
- **Replay** (`replayTo`, `upTo_ctx`). Replaying a context's history gives the context back, and
  that history extends every earlier context's (`upTo_ctx_earlier`). -/

open OracleComp OracleSpec ENNReal

namespace CALLA.FS

variable {X Y : Type} [DecidableEq X] [SampleableType Y]

/-- The context at a fresh query to `H`: the cache, the history so far, the point, the
continuation. -/
structure Ctx (X Y α : Type) where
  cache : (hSpec X Y).QueryCache
  hist : QueryLog (spec X Y)
  pt : X
  k : Y → OracleComp (spec X Y) α

/-- **A run with its history**: coins are sampled, `H` is lazily sampled, and every query is
appended to the history with its answer. -/
noncomputable def runH {α : Type} : OracleComp (spec X Y) α → (hSpec X Y).QueryCache →
    QueryLog (spec X Y) → ProbComp (α × (hSpec X Y).QueryCache × QueryLog (spec X Y))
  | .pure a, s, h => pure (a, s, h)
  | .queryBind (Sum.inl n) k, s, h => do
      let u ← (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1)))
      runH (k u) s ((QueryLog.logQuery h (Sum.inl n) u))
  | .queryBind (Sum.inr x) k, s, h =>
      match s x with
      | some y => runH (k y) s ((QueryLog.logQuery h (Sum.inr x) y))
      | none => do
          let y ← $ᵗ Y
          runH (k y) (s.cacheQuery x y) ((QueryLog.logQuery h (Sum.inr x) y))

/-- **The context at the `j`-th fresh `H` query**, or the end of the run if there are fewer. -/
noncomputable def upTo {α : Type} : ℕ → OracleComp (spec X Y) α → (hSpec X Y).QueryCache →
    QueryLog (spec X Y) →
    ProbComp ((α × (hSpec X Y).QueryCache × QueryLog (spec X Y)) ⊕ Ctx X Y α)
  | _, .pure a, s, h => pure (Sum.inl (a, s, h))
  | j, .queryBind (Sum.inl n) k, s, h => do
      let u ← (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1)))
      upTo j (k u) s ((QueryLog.logQuery h (Sum.inl n) u))
  | j, .queryBind (Sum.inr x) k, s, h =>
      match s x with
      | some y => upTo j (k y) s ((QueryLog.logQuery h (Sum.inr x) y))
      | none => match j with
        | 0 => pure (Sum.inr ⟨s, h, x, k⟩)
        | j + 1 => do
            let y ← $ᵗ Y
            upTo j (k y) (s.cacheQuery x y) ((QueryLog.logQuery h (Sum.inr x) y))

/-- The run from a context, with the answer `y` at its point. -/
noncomputable def resume {α : Type} (c : Ctx X Y α) (y : Y) :
    ProbComp (α × (hSpec X Y).QueryCache × QueryLog (spec X Y)) :=
  runH (c.k y) (c.cache.cacheQuery c.pt y) ((QueryLog.logQuery c.hist (Sum.inr c.pt) y))

section Steps

variable {α : Type}

omit [DecidableEq X] [SampleableType Y] in
/-- A query to `H` followed by `k` is the constructor `queryBind`, as the recursions match it. -/
theorem qb_inr (x : X) (k : (spec X Y).Range (Sum.inr x) → OracleComp (spec X Y) α) :
    (liftM (OracleSpec.query (spec := spec X Y) (Sum.inr x)) >>= k) =
      OracleComp.queryBind (Sum.inr x) k := rfl

omit [DecidableEq X] [SampleableType Y] in
/-- A coin flip followed by `k` is the constructor `queryBind`. -/
theorem qb_inl (n : ℕ) (k : (spec X Y).Range (Sum.inl n) → OracleComp (spec X Y) α) :
    (liftM (OracleSpec.query (spec := spec X Y) (Sum.inl n)) >>= k) =
      OracleComp.queryBind (Sum.inl n) k := rfl

theorem runH_pure (a : α) (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)) :
    runH (pure a : OracleComp (spec X Y) α) s h = pure (a, s, h) := rfl

theorem runH_inl (n : ℕ) (k : (spec X Y).Range (Sum.inl n) → OracleComp (spec X Y) α)
    (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)) :
    runH ((liftM (OracleSpec.query (spec := spec X Y) (Sum.inl n))) >>= k) s h =
      (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>= fun u =>
        runH (k u) s ((QueryLog.logQuery h (Sum.inl n) u)) := rfl

theorem runH_inr_some (x : X) (k : (spec X Y).Range (Sum.inr x) → OracleComp (spec X Y) α)
    (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)) (y : Y) (hs : s x = some y) :
    runH ((liftM (OracleSpec.query (spec := spec X Y) (Sum.inr x))) >>= k) s h =
      runH (k y) s ((QueryLog.logQuery h (Sum.inr x) y)) := by
  rw [qb_inr x k, runH, hs]

theorem runH_inr_none (x : X) (k : (spec X Y).Range (Sum.inr x) → OracleComp (spec X Y) α)
    (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)) (hs : s x = none) :
    runH ((liftM (OracleSpec.query (spec := spec X Y) (Sum.inr x))) >>= k) s h =
      ($ᵗ Y) >>= fun y => runH (k y) (s.cacheQuery x y) ((QueryLog.logQuery h (Sum.inr x) y)) := by
  rw [qb_inr x k, runH, hs]

theorem upTo_pure (j : ℕ) (a : α) (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)) :
    upTo j (pure a : OracleComp (spec X Y) α) s h = pure (Sum.inl (a, s, h)) := rfl

theorem upTo_inl (j n : ℕ) (k : (spec X Y).Range (Sum.inl n) → OracleComp (spec X Y) α)
    (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)) :
    upTo j ((liftM (OracleSpec.query (spec := spec X Y) (Sum.inl n))) >>= k) s h =
      (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>= fun u =>
        upTo j (k u) s ((QueryLog.logQuery h (Sum.inl n) u)) := rfl

theorem upTo_inr_some (j : ℕ) (x : X) (k : (spec X Y).Range (Sum.inr x) → OracleComp (spec X Y) α)
    (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)) (y : Y) (hs : s x = some y) :
    upTo j ((liftM (OracleSpec.query (spec := spec X Y) (Sum.inr x))) >>= k) s h =
      upTo j (k y) s ((QueryLog.logQuery h (Sum.inr x) y)) := by
  rw [qb_inr x k, upTo.eq_def]
  dsimp only
  rw [hs]

theorem upTo_zero_inr_none (x : X) (k : (spec X Y).Range (Sum.inr x) → OracleComp (spec X Y) α)
    (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)) (hs : s x = none) :
    upTo 0 ((liftM (OracleSpec.query (spec := spec X Y) (Sum.inr x))) >>= k) s h =
      pure (Sum.inr (⟨s, h, x, k⟩ : Ctx X Y α)) := by
  rw [qb_inr x k, upTo.eq_def]
  dsimp only
  rw [hs]

theorem upTo_succ_inr_none (j : ℕ) (x : X)
    (k : (spec X Y).Range (Sum.inr x) → OracleComp (spec X Y) α)
    (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)) (hs : s x = none) :
    upTo (j + 1) ((liftM (OracleSpec.query (spec := spec X Y) (Sum.inr x))) >>= k) s h =
      ($ᵗ Y) >>= fun y =>
        upTo j (k y) (s.cacheQuery x y) ((QueryLog.logQuery h (Sum.inr x) y)) := by
  rw [qb_inr x k, upTo.eq_def]
  dsimp only
  rw [hs]

end Steps

/-- **The run with its history has `runRO`'s output and cache.** -/
theorem runH_fst {α : Type} (oa : OracleComp (spec X Y) α) :
    ∀ (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)),
      𝒟[(fun r => (r.1, r.2.1)) <$> runH oa s h] = 𝒟[(runRO oa).run s] := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro s h; simp [runH_pure, runRO]
  | query_bind t k ih =>
    intro s h
    rw [runRO_query_bind]
    rcases t with n | x
    · rw [runH_inl, roImpl_inl_run, map_bind, evalDist_bind, bind_map_left, evalDist_bind]
      congr 1; funext u
      exact ih u s _
    · cases hs : s x with
      | some y =>
        rw [runH_inr_some x k s h y hs, roImpl_inr_run_some x s y hs, pure_bind]
        exact ih y s _
      | none =>
        rw [runH_inr_none x k s h hs, roImpl_inr_run_none x s hs, map_bind, evalDist_bind,
          bind_map_left, evalDist_bind]
        congr 1; funext u
        exact ih u _ _

/-- **The decomposition at the `j`-th fresh query**: a run is the context there, a uniform answer
at its point, and the continuation. -/
theorem runH_eq_upTo {α : Type} (oa : OracleComp (spec X Y) α) :
    ∀ (j : ℕ) (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)),
      𝒟[runH oa s h] = 𝒟[upTo j oa s h >>= Sum.elim pure fun c => ($ᵗ Y) >>= resume c] := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro j s h; simp [runH_pure, upTo_pure]
  | query_bind t k ih =>
    intro j s h
    rcases t with n | x
    · rw [runH_inl, upTo_inl, bind_assoc, evalDist_bind, evalDist_bind]
      congr 1; funext u
      exact ih u j s _
    · cases hs : s x with
      | some y =>
        rw [runH_inr_some x k s h y hs, upTo_inr_some j x k s h y hs]
        exact ih y j s _
      | none =>
        rcases j with _ | j
        · rw [runH_inr_none x k s h hs, upTo_zero_inr_none x k s h hs, pure_bind]
          rfl
        · rw [runH_inr_none x k s h hs, upTo_succ_inr_none j x k s h hs, bind_assoc,
            evalDist_bind, evalDist_bind]
          congr 1; funext u
          exact ih u j _ _

/-- **No `Q`-th fresh query**: with at most `Q` queries to `H`, the run ends in the `done` branch
of `upTo j` for every `j ≥ Q`. -/
theorem upTo_done_of_bound {α : Type} (oa : OracleComp (spec X Y) α) :
    ∀ (Q : ℕ), IsQueryBoundP oa IsHQuery Q → ∀ j, Q ≤ j → ∀ (s : (hSpec X Y).QueryCache)
      (h : QueryLog (spec X Y)), ∀ o ∈ support (upTo j oa s h), o.isLeft := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro Q _ j _ s h o ho
    rw [upTo_pure, support_pure, Set.mem_singleton_iff] at ho
    rw [ho]; rfl
  | query_bind t k ih =>
    intro Q hQ j hj s h o ho
    rw [isQueryBoundP_query_bind_iff] at hQ
    rcases t with n | x
    · have hpt : ¬ IsHQuery (Sum.inl n : ℕ ⊕ X) := by simp [IsHQuery]
      rw [upTo_inl, support_bind, Set.mem_iUnion₂] at ho
      obtain ⟨u, -, ho⟩ := ho
      have := hQ.2 u
      rw [if_neg hpt] at this
      exact ih u Q this j hj s _ o ho
    · have hpt : IsHQuery (Sum.inr x : ℕ ⊕ X) := by simp [IsHQuery]
      have hQ0 : 0 < Q := hQ.1.resolve_left (not_not.mpr hpt)
      have hb : ∀ u, IsQueryBoundP (k u) IsHQuery (Q - 1) := fun u => by
        have := hQ.2 u; rwa [if_pos hpt] at this
      cases hs : s x with
      | some y =>
        rw [upTo_inr_some j x k s h y hs] at ho
        exact ih y (Q - 1) (hb y) j (by omega) s _ o ho
      | none =>
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [upTo_succ_inr_none j' x k s h hs, support_bind, Set.mem_iUnion₂] at ho
        obtain ⟨u, -, ho⟩ := ho
        exact ih u (Q - 1) (hb u) j' (by omega) _ _ o ho

/-! ## Replay -/

/-- **Replay from a log** until the first fresh query to `p`, which gives the context.
- A coin flip, or a fresh query to another point, takes its answer from the next log entry.
- A cached point is answered from the replay's own cache; the next entry must be a query to that
  point, and its answer is ignored.
- The fresh query to `p` uses up no entry.
- It fails when an entry's query differs from the run's, or when the log ends first. -/
noncomputable def replayTo {α : Type} (p : X) : QueryLog (spec X Y) → OracleComp (spec X Y) α →
    (hSpec X Y).QueryCache → QueryLog (spec X Y) → Option (Ctx X Y α)
  | _, .pure _, _, _ => none
  | L, .queryBind (Sum.inl n) k, s, h =>
      match L with
      | ⟨Sum.inl n', u⟩ :: L' =>
        if hn : n' = n then
          replayTo p L' (k (hn ▸ u)) s (QueryLog.logQuery h (Sum.inl n) (hn ▸ u))
        else none
      | _ => none
  | L, .queryBind (Sum.inr x) k, s, h =>
      match s x with
      | some y' =>
        match L with
        | ⟨Sum.inr x', _⟩ :: L' =>
          if x' = x then replayTo p L' (k y') s (QueryLog.logQuery h (Sum.inr x) y') else none
        | _ => none
      | none =>
        if x = p then some ⟨s, h, x, k⟩ else
        match L with
        | ⟨Sum.inr x', y⟩ :: L' =>
          if x' = x then
            replayTo p L' (k y) (s.cacheQuery x y) (QueryLog.logQuery h (Sum.inr x) y)
          else none
        | _ => none

/-- **The context at the `j`-th fresh query**: its cache extends the start, its point is uncached,
and replaying its history, followed by anything, gives it back. -/
theorem upTo_ctx {α : Type} (oa : OracleComp (spec X Y) α) :
    ∀ (j : ℕ) (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)) (c : Ctx X Y α),
      Sum.inr c ∈ support (upTo j oa s h) →
        s ≤ c.cache ∧ c.cache c.pt = none ∧
          ∃ L₀, c.hist = h ++ L₀ ∧ ∀ L, replayTo c.pt (L₀ ++ L) oa s h = some c := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro j s h c hc
    rw [upTo_pure, support_pure, Set.mem_singleton_iff] at hc
    exact absurd hc Sum.inr_ne_inl
  | query_bind t k ih =>
    intro j s h c hc
    rcases t with n | x
    · rw [upTo_inl, support_bind, Set.mem_iUnion₂] at hc
      obtain ⟨u, -, hc⟩ := hc
      obtain ⟨hle, hfr, L₀, hH, hR⟩ := ih u j s _ c hc
      refine ⟨hle, hfr, ⟨Sum.inl n, u⟩ :: L₀, ?_, fun L => ?_⟩
      · rw [hH, QueryLog.logQuery, QueryLog.singleton, List.append_assoc]; rfl
      · rw [qb_inl n k]
        simp only [replayTo, List.cons_append, ↓reduceDIte]
        exact hR L
    · cases hs : s x with
      | some y =>
        rw [upTo_inr_some j x k s h y hs] at hc
        obtain ⟨hle, hfr, L₀, hH, hR⟩ := ih y j s _ c hc
        refine ⟨hle, hfr, ⟨Sum.inr x, y⟩ :: L₀, ?_, fun L => ?_⟩
        · rw [hH, QueryLog.logQuery, QueryLog.singleton, List.append_assoc]; rfl
        · rw [qb_inr x k]
          simp only [replayTo, List.cons_append, hs, ↓reduceIte]
          exact hR L
      | none =>
        rcases j with _ | j
        · rw [upTo_zero_inr_none x k s h hs, support_pure, Set.mem_singleton_iff,
            Sum.inr.injEq] at hc
          subst hc
          refine ⟨le_rfl, hs, [], by simp, fun L => ?_⟩
          rw [qb_inr x k, List.nil_append, replayTo.eq_def]
          dsimp only
          rw [hs]
          dsimp only
          rw [if_pos rfl]
        · rw [upTo_succ_inr_none j x k s h hs, support_bind, Set.mem_iUnion₂] at hc
          obtain ⟨u, -, hc⟩ := hc
          obtain ⟨hle, hfr, L₀, hH, hR⟩ := ih u j _ _ c hc
          have hle' : s ≤ c.cache := le_trans (QueryCache.le_cacheQuery s hs) hle
          have hne : x ≠ c.pt := by
            intro hx
            have h2 := hle (QueryCache.cacheQuery_self s x u)
            rw [hx, hfr] at h2
            simp at h2
          refine ⟨hle', hfr, ⟨Sum.inr x, u⟩ :: L₀, ?_, fun L => ?_⟩
          · rw [hH, QueryLog.logQuery, QueryLog.singleton, List.append_assoc]; rfl
          · rw [qb_inr x k]
            simp only [replayTo, List.cons_append, hs, hne, ↓reduceIte]
            exact hR L

/-- A run's history extends its starting history. -/
theorem runH_hist {α : Type} (oa : OracleComp (spec X Y) α) :
    ∀ (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)),
      ∀ r ∈ support (runH oa s h), ∃ L, r.2.2 = h ++ L := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s h r hr
    rw [runH_pure, support_pure, Set.mem_singleton_iff] at hr
    exact ⟨[], by rw [hr, List.append_nil]⟩
  | query_bind t k ih =>
    intro s h r hr
    rcases t with n | x
    · rw [runH_inl, support_bind, Set.mem_iUnion₂] at hr
      obtain ⟨u, -, hr⟩ := hr
      obtain ⟨L, hL⟩ := ih u s _ r hr
      exact ⟨_, by rw [hL, QueryLog.logQuery, QueryLog.singleton, List.append_assoc]⟩
    · cases hs : s x with
      | some y =>
        rw [runH_inr_some x k s h y hs] at hr
        obtain ⟨L, hL⟩ := ih y s _ r hr
        exact ⟨_, by rw [hL, QueryLog.logQuery, QueryLog.singleton, List.append_assoc]⟩
      | none =>
        rw [runH_inr_none x k s h hs, support_bind, Set.mem_iUnion₂] at hr
        obtain ⟨u, -, hr⟩ := hr
        obtain ⟨L, hL⟩ := ih u _ _ r hr
        exact ⟨_, by rw [hL, QueryLog.logQuery, QueryLog.singleton, List.append_assoc]⟩

/-- **The game's log is the history**: running `withLog oa` against the random oracle gives
`runH`'s output, cache and history. -/
theorem withLog_runH {α : Type} (oa : OracleComp (spec X Y) α) :
    ∀ (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)),
      𝒟[(fun z => (z.1.1, z.2, h ++ z.1.2)) <$> (runRO (withLog oa)).run s] =
        𝒟[runH oa s h] := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s h
    simp [withLog, runRO, runH_pure]
  | query_bind t k ih =>
    intro s h
    rw [withLog, run_simulateQ_loggingOracle_query_bind, runRO_query_bind]
    rcases t with n | x
    · rw [runH_inl, roImpl_inl_run, map_bind, evalDist_bind, evalDist_map, bind_map_left,
        evalDist_bind]
      congr 1; funext u
      rw [← ih u s (QueryLog.logQuery h (Sum.inl n) u), runRO, simulateQ_map, StateT.run_map]
      simp only [Functor.map_map, withLog, runRO, QueryLog.logQuery, QueryLog.singleton,
        List.append_assoc, List.singleton_append]
    · cases hs : s x with
      | some y =>
        rw [runH_inr_some x k s h y hs, roImpl_inr_run_some x s y hs, pure_bind,
          ← ih y s (QueryLog.logQuery h (Sum.inr x) y), runRO, simulateQ_map, StateT.run_map]
        simp only [Functor.map_map, withLog, runRO, QueryLog.logQuery, QueryLog.singleton,
          List.append_assoc, List.singleton_append]
      | none =>
        rw [runH_inr_none x k s h hs, roImpl_inr_run_none x s hs, map_bind, evalDist_bind,
          evalDist_map, bind_map_left, evalDist_bind]
        congr 1; funext u
        rw [← ih u _ (QueryLog.logQuery h (Sum.inr x) u), runRO, simulateQ_map, StateT.run_map]
        simp only [Functor.map_map, withLog, runRO, QueryLog.logQuery, QueryLog.singleton,
          List.append_assoc, List.singleton_append]

/-- A run only adds to its cache. -/
theorem runH_cache_mono {α : Type} (oa : OracleComp (spec X Y) α)
    (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)) :
    ∀ r ∈ support (runH oa s h), s ≤ r.2.1 := by
  intro r hr
  have : ((r.1, r.2.1) : α × _) ∈ support ((runRO oa).run s) := by
    rw [← mem_support_iff_of_evalDist_eq (runH_fst oa s h), support_map]
    exact ⟨r, hr, rfl⟩
  exact runRO_cache_mono oa s _ this

/-- **History and cache agree**: every `H` entry a run appends is in its final cache. -/
theorem runH_hist_cached {α : Type} (oa : OracleComp (spec X Y) α) :
    ∀ (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)) r, r ∈ support (runH oa s h) →
      ∃ L, r.2.2 = h ++ L ∧ ∀ (p : X) (y : Y),
        (⟨Sum.inr p, y⟩ : (t : (spec X Y).Domain) × (spec X Y).Range t) ∈ L →
          r.2.1 p = some y := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s h r hr
    rw [runH_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact ⟨[], by simp, fun _ _ h => by simp at h⟩
  | query_bind t k ih =>
    intro s h r hr
    rcases t with n | x
    · rw [runH_inl, support_bind, Set.mem_iUnion₂] at hr
      obtain ⟨u, -, hr⟩ := hr
      obtain ⟨L, hL, hC⟩ := ih u s _ r hr
      refine ⟨⟨Sum.inl n, u⟩ :: L, ?_, fun p y hm => ?_⟩
      · rw [hL, QueryLog.logQuery, QueryLog.singleton, List.append_assoc]; rfl
      · rcases List.mem_cons.mp hm with he | hm
        · simp at he
        · exact hC p y hm
    · cases hs : s x with
      | some y' =>
        rw [runH_inr_some x k s h y' hs] at hr
        obtain ⟨L, hL, hC⟩ := ih y' s _ r hr
        refine ⟨⟨Sum.inr x, y'⟩ :: L, ?_, fun p y hm => ?_⟩
        · rw [hL, QueryLog.logQuery, QueryLog.singleton, List.append_assoc]; rfl
        · rcases List.mem_cons.mp hm with he | hm
          · simp only [Sigma.mk.inj_iff, Sum.inr.injEq] at he
            obtain ⟨rfl, he⟩ := he
            rw [eq_of_heq he]
            exact runH_cache_mono _ _ _ r hr hs
          · exact hC p y hm
      | none =>
        rw [runH_inr_none x k s h hs, support_bind, Set.mem_iUnion₂] at hr
        obtain ⟨u, -, hr⟩ := hr
        obtain ⟨L, hL, hC⟩ := ih u _ _ r hr
        refine ⟨⟨Sum.inr x, u⟩ :: L, ?_, fun p y hm => ?_⟩
        · rw [hL, QueryLog.logQuery, QueryLog.singleton, List.append_assoc]; rfl
        · rcases List.mem_cons.mp hm with he | hm
          · simp only [Sigma.mk.inj_iff, Sum.inr.injEq] at he
            obtain ⟨rfl, he⟩ := he
            rw [eq_of_heq he]
            exact runH_cache_mono _ _ _ r hr (QueryCache.cacheQuery_self s p u)
          · exact hC p y hm

/-- **Earlier contexts**: the context at the `j`-th fresh query extends, in its history, the
context at every earlier fresh index `j'`, followed by that context's answer. With `upTo_ctx`,
a context's history recomputes every earlier context on the same path. -/
theorem upTo_ctx_earlier {α : Type} (oa : OracleComp (spec X Y) α) :
    ∀ (j : ℕ) (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)) (c : Ctx X Y α),
      Sum.inr c ∈ support (upTo j oa s h) → ∀ j' < j,
        ∃ (c' : Ctx X Y α) (y' : Y) (M : QueryLog (spec X Y)),
        Sum.inr c' ∈ support (upTo j' oa s h) ∧ c.hist = c'.hist ++ ⟨Sum.inr c'.pt, y'⟩ :: M := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro j s h c hc
    rw [upTo_pure, support_pure, Set.mem_singleton_iff] at hc
    exact absurd hc Sum.inr_ne_inl
  | query_bind t k ih =>
    intro j s h c hc j' hj'
    rcases t with n | x
    · rw [upTo_inl, support_bind, Set.mem_iUnion₂] at hc
      obtain ⟨u, hu, hc⟩ := hc
      obtain ⟨c', y', M, hc', hH⟩ := ih u j s _ c hc j' hj'
      refine ⟨c', y', M, ?_, hH⟩
      rw [upTo_inl, support_bind, Set.mem_iUnion₂]; exact ⟨u, hu, hc'⟩
    · cases hs : s x with
      | some y =>
        rw [upTo_inr_some j x k s h y hs] at hc
        obtain ⟨c', y', M, hc', hH⟩ := ih y j s _ c hc j' hj'
        exact ⟨c', y', M, by rw [upTo_inr_some j' x k s h y hs]; exact hc', hH⟩
      | none =>
        obtain ⟨j₀, rfl⟩ : ∃ j₀, j = j₀ + 1 := ⟨j - 1, by omega⟩
        rw [upTo_succ_inr_none j₀ x k s h hs, support_bind, Set.mem_iUnion₂] at hc
        obtain ⟨u, hu, hc⟩ := hc
        rcases j' with _ | j'
        · obtain ⟨-, -, L₀, hH, -⟩ := upTo_ctx _ j₀ _ _ c hc
          refine ⟨⟨s, h, x, k⟩, u, L₀, ?_, ?_⟩
          · rw [upTo_zero_inr_none x k s h hs]; exact Set.mem_singleton _
          · rw [hH, QueryLog.logQuery, QueryLog.singleton, List.append_assoc]; rfl
        · obtain ⟨c', y', M, hc', hH⟩ := ih u j₀ _ _ c hc j' (by omega)
          refine ⟨c', y', M, ?_, hH⟩
          rw [upTo_succ_inr_none j' x k s h hs, support_bind, Set.mem_iUnion₂]
          exact ⟨u, hu, hc'⟩

end CALLA.FS
