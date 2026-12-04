import CALLA.FS.Hit

/-! # Replaying to the first query with a property

Binding (`FS/KS.lean`) forks a run at the first fresh query whose point has a given root.
`replayFirst D` replays a log until the first fresh query whose point satisfies `D`, as `replayTo p`
does for `D := (· = p)`.

- **Replays only read what they consume** (`replayFirst_append`).
- **On a real run's history** (`replayFirst_run`), the result is the run's `j`-th fresh context for
  some `j` (`replayN`). `D` holds at its point, and no point it freshly cached satisfies `D`.
- **From a context** (`upTo_ctx_first`, `replayFirst_isSome`). Replaying a context's history
  returns: the context itself when no point it freshly cached satisfies `D`, and something when
  `D` holds at its point. -/

open OracleComp OracleSpec ENNReal

namespace CALLA.FS

variable {X Y : Type} [DecidableEq X] [SampleableType Y]

/-- **Replay from a log until the first fresh query whose point satisfies `D`**, which gives the
context. Otherwise as `replayTo`. -/
noncomputable def replayFirst {α : Type} (D : X → Prop) [DecidablePred D] :
    QueryLog (spec X Y) → OracleComp (spec X Y) α → (hSpec X Y).QueryCache →
      QueryLog (spec X Y) → Option (Ctx X Y α)
  | _, .pure _, _, _ => none
  | L, .queryBind (Sum.inl n) k, s, h =>
      match L with
      | ⟨Sum.inl n', u⟩ :: L' =>
        if hn : n' = n then
          replayFirst D L' (k (hn ▸ u)) s (QueryLog.logQuery h (Sum.inl n) (hn ▸ u))
        else none
      | _ => none
  | L, .queryBind (Sum.inr x) k, s, h =>
      match s x with
      | some y' =>
        match L with
        | ⟨Sum.inr x', _⟩ :: L' =>
          if x' = x then replayFirst D L' (k y') s (QueryLog.logQuery h (Sum.inr x) y') else none
        | _ => none
      | none =>
        if D x then some ⟨s, h, x, k⟩ else
        match L with
        | ⟨Sum.inr x', y⟩ :: L' =>
          if x' = x then
            replayFirst D L' (k y) (s.cacheQuery x y) (QueryLog.logQuery h (Sum.inr x) y)
          else none
        | _ => none
termination_by structural _ oa => oa

section Steps

omit [SampleableType Y]

variable {α : Type} (D : X → Prop) [DecidablePred D]

theorem replayFirst_pure (a : α) (L : QueryLog (spec X Y)) (s : (hSpec X Y).QueryCache)
    (h : QueryLog (spec X Y)) : replayFirst D L (pure a : OracleComp (spec X Y) α) s h = none := rfl

theorem replayFirst_inl_cons (n : ℕ) (k : (spec X Y).Range (Sum.inl n) → OracleComp (spec X Y) α)
    (u : (spec X Y).Range (Sum.inl n)) (L : QueryLog (spec X Y)) (s : (hSpec X Y).QueryCache)
    (h : QueryLog (spec X Y)) :
    replayFirst D (⟨Sum.inl n, u⟩ :: L)
        (liftM (OracleSpec.query (spec := spec X Y) (Sum.inl n)) >>= k) s h =
      replayFirst D L (k u) s (QueryLog.logQuery h (Sum.inl n) u) := by
  rw [qb_inl]
  simp only [replayFirst, ↓reduceDIte]

theorem replayFirst_inr_some_cons (x : X)
    (k : (spec X Y).Range (Sum.inr x) → OracleComp (spec X Y) α) (v y' : Y)
    (L : QueryLog (spec X Y)) (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y))
    (hs : s x = some y') :
    replayFirst D (⟨Sum.inr x, v⟩ :: L)
        (liftM (OracleSpec.query (spec := spec X Y) (Sum.inr x)) >>= k) s h =
      replayFirst D L (k y') s (QueryLog.logQuery h (Sum.inr x) y') := by
  rw [qb_inr, replayFirst.eq_def]
  dsimp only
  rw [hs]
  dsimp only
  rw [if_pos rfl]

theorem replayFirst_inr_none_D (x : X)
    (k : (spec X Y).Range (Sum.inr x) → OracleComp (spec X Y) α) (L : QueryLog (spec X Y))
    (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)) (hs : s x = none) (hD : D x) :
    replayFirst D L (liftM (OracleSpec.query (spec := spec X Y) (Sum.inr x)) >>= k) s h =
      some ⟨s, h, x, k⟩ := by
  rw [qb_inr, replayFirst.eq_def]
  dsimp only
  rw [hs]
  dsimp only
  rw [if_pos hD]

theorem replayFirst_inr_none_cons (x : X)
    (k : (spec X Y).Range (Sum.inr x) → OracleComp (spec X Y) α) (y : Y)
    (L : QueryLog (spec X Y)) (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y))
    (hs : s x = none) (hD : ¬ D x) :
    replayFirst D (⟨Sum.inr x, y⟩ :: L)
        (liftM (OracleSpec.query (spec := spec X Y) (Sum.inr x)) >>= k) s h =
      replayFirst D L (k y) (s.cacheQuery x y) (QueryLog.logQuery h (Sum.inr x) y) := by
  rw [qb_inr]
  simp only [replayFirst, hs, hD, ↓reduceIte]

/-- Inversion at a coin flip. -/
theorem replayFirst_inl_inv (n : ℕ) (k : (spec X Y).Range (Sum.inl n) → OracleComp (spec X Y) α)
    (L : QueryLog (spec X Y)) (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y))
    (c : Ctx X Y α)
    (hc : replayFirst D L (liftM (OracleSpec.query (spec := spec X Y) (Sum.inl n)) >>= k) s h =
      some c) :
    ∃ u L', L = ⟨Sum.inl n, u⟩ :: L' ∧
      replayFirst D L' (k u) s (QueryLog.logQuery h (Sum.inl n) u) = some c := by
  rw [qb_inl] at hc
  rcases L with _ | ⟨⟨t', u⟩, L'⟩
  · exact absurd hc (by
      rw [show replayFirst D [] (OracleComp.queryBind (Sum.inl n) k) s h = none from rfl]
      simp)
  · rcases t' with n' | x'
    · simp only [replayFirst] at hc
      split_ifs at hc with hn
      subst hn
      exact ⟨u, L', rfl, hc⟩
    · exact absurd hc (by
        rw [show replayFirst D (⟨Sum.inr x', u⟩ :: L') (OracleComp.queryBind (Sum.inl n) k) s h =
          none from rfl]
        simp)

/-- Inversion at a cached point. -/
theorem replayFirst_inr_some_inv (x : X)
    (k : (spec X Y).Range (Sum.inr x) → OracleComp (spec X Y) α) (L : QueryLog (spec X Y))
    (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)) (y' : Y) (hs : s x = some y')
    (c : Ctx X Y α)
    (hc : replayFirst D L (liftM (OracleSpec.query (spec := spec X Y) (Sum.inr x)) >>= k) s h =
      some c) :
    ∃ v L', L = ⟨Sum.inr x, v⟩ :: L' ∧
      replayFirst D L' (k y') s (QueryLog.logQuery h (Sum.inr x) y') = some c := by
  rw [qb_inr, replayFirst.eq_def] at hc
  dsimp only at hc
  rw [hs] at hc
  dsimp only at hc
  rcases L with _ | ⟨⟨t', v⟩, L'⟩
  · simp at hc
  · rcases t' with n' | x'
    · simp at hc
    · dsimp only at hc
      split_ifs at hc with hx
      subst hx
      exact ⟨v, L', rfl, hc⟩

/-- Inversion at a fresh point: the replay stops there, or continues with the next entry. -/
theorem replayFirst_inr_none_inv (x : X)
    (k : (spec X Y).Range (Sum.inr x) → OracleComp (spec X Y) α) (L : QueryLog (spec X Y))
    (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)) (hs : s x = none) (c : Ctx X Y α)
    (hc : replayFirst D L (liftM (OracleSpec.query (spec := spec X Y) (Sum.inr x)) >>= k) s h =
      some c) :
    (D x ∧ c = ⟨s, h, x, k⟩) ∨ (¬ D x ∧ ∃ y L', L = ⟨Sum.inr x, y⟩ :: L' ∧
      replayFirst D L' (k y) (s.cacheQuery x y) (QueryLog.logQuery h (Sum.inr x) y) = some c) := by
  by_cases hD : D x
  · rw [replayFirst_inr_none_D D x k L s h hs hD] at hc
    exact Or.inl ⟨hD, (Option.some_injective _ hc).symm⟩
  · refine Or.inr ⟨hD, ?_⟩
    rw [qb_inr, replayFirst.eq_def] at hc
    dsimp only at hc
    rw [hs] at hc
    dsimp only at hc
    rw [if_neg hD] at hc
    rcases L with _ | ⟨⟨t', v⟩, L'⟩
    · simp at hc
    · rcases t' with n' | x'
      · simp at hc
      · dsimp only at hc
        split_ifs at hc with hx
        subst hx
        exact ⟨v, L', rfl, hc⟩

end Steps

section Main

variable {α : Type} (D : X → Prop) [DecidablePred D]

omit [SampleableType Y] in
/-- **Replays only read what they consume**: a replay that returns on `L₁` returns the same on
`L₁ ++ L₂`. -/
theorem replayFirst_append (oa : OracleComp (spec X Y) α) :
    ∀ (L₁ L₂ : QueryLog (spec X Y)) (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y))
      (c : Ctx X Y α), replayFirst D L₁ oa s h = some c →
        replayFirst D (L₁ ++ L₂) oa s h = some c := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro L₁ L₂ s h c hc; rw [replayFirst_pure] at hc; exact absurd hc (by simp)
  | query_bind t k ih =>
    intro L₁ L₂ s h c hc
    rcases t with n | x
    · obtain ⟨u, L', rfl, hc'⟩ := replayFirst_inl_inv D n k L₁ s h c hc
      rw [List.cons_append, replayFirst_inl_cons]
      exact ih u L' L₂ s _ c hc'
    · cases hs : s x with
      | some y' =>
        obtain ⟨v, L', rfl, hc'⟩ := replayFirst_inr_some_inv D x k L₁ s h y' hs c hc
        rw [List.cons_append, replayFirst_inr_some_cons D x k v y' _ s h hs]
        exact ih y' L' L₂ s _ c hc'
      | none =>
        rcases replayFirst_inr_none_inv D x k L₁ s h hs c hc with ⟨hD, rfl⟩ |
          ⟨hD, y, L', rfl, hc'⟩
        · exact replayFirst_inr_none_D D x k _ s h hs hD
        · rw [List.cons_append, replayFirst_inr_none_cons D x k y _ s h hs hD]
          exact ih y L' L₂ _ _ c hc'

omit [SampleableType Y] in
/-- **What a replay returns**: `D` holds at its point, and no point it freshly cached satisfies
`D`. -/
theorem replayFirst_spec (oa : OracleComp (spec X Y) α) :
    ∀ (L : QueryLog (spec X Y)) (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y))
      (c : Ctx X Y α), replayFirst D L oa s h = some c →
        D c.pt ∧ ∀ p, s p = none → c.cache p ≠ none → ¬ D p := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro L s h c hc; rw [replayFirst_pure] at hc; exact absurd hc (by simp)
  | query_bind t k ih =>
    intro L s h c hc
    rcases t with n | x
    · obtain ⟨u, L', -, hc'⟩ := replayFirst_inl_inv D n k L s h c hc
      exact ih u L' s _ c hc'
    · cases hs : s x with
      | some y' =>
        obtain ⟨v, L', -, hc'⟩ := replayFirst_inr_some_inv D x k L s h y' hs c hc
        exact ih y' L' s _ c hc'
      | none =>
        rcases replayFirst_inr_none_inv D x k L s h hs c hc with ⟨hD, rfl⟩ |
          ⟨hD, y, L', -, hc'⟩
        · exact ⟨hD, fun p hp hcp => absurd hp hcp⟩
        · obtain ⟨hpt, hC⟩ := ih y L' _ _ c hc'
          refine ⟨hpt, fun p hp hcp => ?_⟩
          by_cases hpx : p = x
          · subst hpx; exact hD
          · exact hC p (by rw [QueryCache.cacheQuery_of_ne _ _ hpx]; exact hp) hcp

/-- **On a real run's history**, a replay returns the run's `j`-th fresh context, for some `j`. -/
theorem replayFirst_run (oa : OracleComp (spec X Y) α) :
    ∀ (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y))
      (z : α × (hSpec X Y).QueryCache × QueryLog (spec X Y)), z ∈ support (runH oa s h) →
        ∀ (L : QueryLog (spec X Y)), z.2.2 = h ++ L → ∀ c : Ctx X Y α,
          replayFirst D L oa s h = some c → ∃ j y, replayN j L oa s h = some (c, y) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro s h z hz L hL c hc; rw [replayFirst_pure] at hc; exact absurd hc (by simp)
  | query_bind t k ih =>
    intro s h z hz L hL c hc
    rcases t with n | x
    · obtain ⟨u, L', rfl, hc'⟩ := replayFirst_inl_inv D n k L s h c hc
      rw [runH_inl, support_bind, Set.mem_iUnion₂] at hz
      obtain ⟨u', -, hz⟩ := hz
      obtain ⟨M, hM⟩ := runH_hist _ _ _ z hz
      rw [hM, QueryLog.logQuery, QueryLog.singleton, List.append_assoc] at hL
      have he := List.append_cancel_left hL
      simp only [List.singleton_append, List.cons.injEq, Sigma.mk.inj_iff, true_and] at he
      obtain ⟨he, rfl⟩ := he
      obtain rfl := eq_of_heq he
      obtain ⟨j, y, hR⟩ := ih u' s _ z hz M hM c hc'
      refine ⟨j, y, ?_⟩
      rw [qb_inl]
      simp only [replayN, ↓reduceDIte]
      exact hR
    · cases hs : s x with
      | some y' =>
        obtain ⟨v, L', rfl, hc'⟩ := replayFirst_inr_some_inv D x k L s h y' hs c hc
        rw [runH_inr_some x k s h y' hs] at hz
        obtain ⟨M, hM⟩ := runH_hist _ _ _ z hz
        rw [hM, QueryLog.logQuery, QueryLog.singleton, List.append_assoc] at hL
        have he := List.append_cancel_left hL
        simp only [List.singleton_append, List.cons.injEq] at he
        obtain ⟨-, rfl⟩ := he
        obtain ⟨j, y, hR⟩ := ih y' s _ z hz M hM c hc'
        refine ⟨j, y, ?_⟩
        rw [qb_inr, replayN.eq_def]
        dsimp only
        rw [hs]
        dsimp only
        rw [if_pos rfl]
        exact hR
      | none =>
        rw [runH_inr_none x k s h hs, support_bind, Set.mem_iUnion₂] at hz
        obtain ⟨u, -, hz⟩ := hz
        obtain ⟨M, hM⟩ := runH_hist _ _ _ z hz
        rw [hM, QueryLog.logQuery, QueryLog.singleton, List.append_assoc] at hL
        have hLe := List.append_cancel_left hL
        simp only [List.singleton_append] at hLe
        rcases replayFirst_inr_none_inv D x k L s h hs c hc with ⟨hD, rfl⟩ |
          ⟨hD, y, L', hL', hc'⟩
        · refine ⟨0, u, ?_⟩
          rw [← hLe, qb_inr]
          simp only [replayN, hs, ↓reduceIte]
        · rw [hL'] at hLe
          simp only [List.cons.injEq, Sigma.mk.inj_iff, true_and] at hLe
          obtain ⟨he, rfl⟩ := hLe
          obtain rfl := eq_of_heq he
          obtain ⟨j, y', hR⟩ := ih u _ _ z hz _ hM c hc'
          refine ⟨j + 1, y', ?_⟩
          rw [hL', qb_inr]
          simp only [replayN, hs, ↓reduceIte]
          exact hR

/-- **From a root context**: a context whose point satisfies `D`, and no point it freshly cached
does, is what the replay of its history returns, followed by anything. -/
theorem upTo_ctx_first (oa : OracleComp (spec X Y) α) :
    ∀ (j : ℕ) (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)) (c : Ctx X Y α),
      Sum.inr c ∈ support (upTo j oa s h) → D c.pt →
        (∀ p, s p = none → c.cache p ≠ none → ¬ D p) →
          ∃ L₀, c.hist = h ++ L₀ ∧ ∀ L, replayFirst D (L₀ ++ L) oa s h = some c := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro j s h c hc
    rw [upTo_pure, support_pure, Set.mem_singleton_iff] at hc
    exact absurd hc Sum.inr_ne_inl
  | query_bind t k ih =>
    intro j s h c hc hD hC
    rcases t with n | x
    · rw [upTo_inl, support_bind, Set.mem_iUnion₂] at hc
      obtain ⟨u, -, hc⟩ := hc
      obtain ⟨L₀, hH, hR⟩ := ih u j s _ c hc hD hC
      refine ⟨⟨Sum.inl n, u⟩ :: L₀, ?_, fun L => ?_⟩
      · rw [hH, QueryLog.logQuery, QueryLog.singleton, List.append_assoc]; rfl
      · rw [List.cons_append, replayFirst_inl_cons]; exact hR L
    · cases hs : s x with
      | some y =>
        rw [upTo_inr_some j x k s h y hs] at hc
        obtain ⟨L₀, hH, hR⟩ := ih y j s _ c hc hD hC
        refine ⟨⟨Sum.inr x, y⟩ :: L₀, ?_, fun L => ?_⟩
        · rw [hH, QueryLog.logQuery, QueryLog.singleton, List.append_assoc]; rfl
        · rw [List.cons_append, replayFirst_inr_some_cons D x k y y _ s h hs]; exact hR L
      | none =>
        rcases j with _ | j
        · rw [upTo_zero_inr_none x k s h hs, support_pure, Set.mem_singleton_iff,
            Sum.inr.injEq] at hc
          subst hc
          exact ⟨[], by simp, fun L => replayFirst_inr_none_D D x k _ s h hs hD⟩
        · rw [upTo_succ_inr_none j x k s h hs, support_bind, Set.mem_iUnion₂] at hc
          obtain ⟨u, -, hc⟩ := hc
          obtain ⟨hle, -, -⟩ := upTo_ctx (k u) j _ _ c hc
          have hDx : ¬ D x := hC x hs (by rw [hle (QueryCache.cacheQuery_self s x u)]; simp)
          have hC' : ∀ p, (s.cacheQuery x u) p = none → c.cache p ≠ none → ¬ D p :=
            fun p hp hcp => by
              by_cases hpx : p = x
              · subst hpx; exact hDx
              · exact hC p (by rwa [QueryCache.cacheQuery_of_ne _ _ hpx] at hp) hcp
          obtain ⟨L₀, hH, hR⟩ := ih u j _ _ c hc hD hC'
          refine ⟨⟨Sum.inr x, u⟩ :: L₀, ?_, fun L => ?_⟩
          · rw [hH, QueryLog.logQuery, QueryLog.singleton, List.append_assoc]; rfl
          · rw [List.cons_append, replayFirst_inr_none_cons D x k u _ s h hs hDx]; exact hR L

/-- **From any context whose point satisfies `D`**, the replay of its history returns. -/
theorem replayFirst_isSome (oa : OracleComp (spec X Y) α) :
    ∀ (j : ℕ) (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)) (c : Ctx X Y α),
      Sum.inr c ∈ support (upTo j oa s h) → D c.pt →
        ∃ L₀, c.hist = h ++ L₀ ∧ ∀ L, ∃ c', replayFirst D (L₀ ++ L) oa s h = some c' := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro j s h c hc
    rw [upTo_pure, support_pure, Set.mem_singleton_iff] at hc
    exact absurd hc Sum.inr_ne_inl
  | query_bind t k ih =>
    intro j s h c hc hD
    rcases t with n | x
    · rw [upTo_inl, support_bind, Set.mem_iUnion₂] at hc
      obtain ⟨u, -, hc⟩ := hc
      obtain ⟨L₀, hH, hR⟩ := ih u j s _ c hc hD
      refine ⟨⟨Sum.inl n, u⟩ :: L₀, ?_, fun L => ?_⟩
      · rw [hH, QueryLog.logQuery, QueryLog.singleton, List.append_assoc]; rfl
      · rw [List.cons_append, replayFirst_inl_cons]; exact hR L
    · cases hs : s x with
      | some y =>
        rw [upTo_inr_some j x k s h y hs] at hc
        obtain ⟨L₀, hH, hR⟩ := ih y j s _ c hc hD
        refine ⟨⟨Sum.inr x, y⟩ :: L₀, ?_, fun L => ?_⟩
        · rw [hH, QueryLog.logQuery, QueryLog.singleton, List.append_assoc]; rfl
        · rw [List.cons_append, replayFirst_inr_some_cons D x k y y _ s h hs]; exact hR L
      | none =>
        rcases j with _ | j
        · rw [upTo_zero_inr_none x k s h hs, support_pure, Set.mem_singleton_iff,
            Sum.inr.injEq] at hc
          subst hc
          exact ⟨[], by simp, fun L => ⟨_, replayFirst_inr_none_D D x k _ s h hs hD⟩⟩
        · rw [upTo_succ_inr_none j x k s h hs, support_bind, Set.mem_iUnion₂] at hc
          obtain ⟨u, -, hc⟩ := hc
          obtain ⟨L₀, hH, hR⟩ := ih u j _ _ c hc hD
          refine ⟨⟨Sum.inr x, u⟩ :: L₀, ?_, fun L => ?_⟩
          · rw [hH, QueryLog.logQuery, QueryLog.singleton, List.append_assoc]; rfl
          · by_cases hDx : D x
            · exact ⟨_, replayFirst_inr_none_D D x k _ s h hs hDx⟩
            · rw [List.cons_append, replayFirst_inr_none_cons D x k u _ s h hs hDx]; exact hR L

end Main

end CALLA.FS
