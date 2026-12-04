import CALLA.FS.Replay

/-! # Fresh answers landing in sets fixed by the history

The bad-event bound of knowledge soundness (`FS/KS.lean`): every fresh answer of a run is uniform
given everything before it, so it lands in a set fixed by that past with probability at most `ε`.
A run with at most `Q` queries to `H` therefore hits such a set at some fresh query with
probability at most `Q·ε` (`probEvent_hit_le`).

- **The `j`-th fresh query, read off a history** (`replayN`). Replaying a run's history up to its
  `j`-th fresh query gives that query's context and answer (`replayN_upTo`). A run with fewer fresh
  queries gives `none` (`replayN_done`).
- **Every point a run newly caches has a fresh index** (`exists_replayN_of_new`), and no index
  reaches the query bound (`replayN_eq_none_of_bound`).
- **The sets** `S : Ctx X Y α → Set Y` may depend on the whole context: the cache, the history
  (coins included), the point and the continuation. -/

open OracleComp OracleSpec ENNReal

namespace CALLA.FS

variable {X Y : Type} [DecidableEq X] [SampleableType Y]

/-- **The context and the answer of the `j`-th fresh query to `H`**, replayed from a log.
- A coin flip, or a fresh query, takes its answer from the next log entry.
- A cached point is answered from the replay's own cache; the next entry must be a query to that
  point, and its answer is ignored.
- It fails when an entry's query differs from the run's, or when the log ends first. -/
noncomputable def replayN {α : Type} : ℕ → QueryLog (spec X Y) → OracleComp (spec X Y) α →
    (hSpec X Y).QueryCache → QueryLog (spec X Y) → Option (Ctx X Y α × Y)
  | _, _, .pure _, _, _ => none
  | j, L, .queryBind (Sum.inl n) k, s, h =>
      match L with
      | ⟨Sum.inl n', u⟩ :: L' =>
        if hn : n' = n then
          replayN j L' (k (hn ▸ u)) s (QueryLog.logQuery h (Sum.inl n) (hn ▸ u))
        else none
      | _ => none
  | j, L, .queryBind (Sum.inr x) k, s, h =>
      match s x with
      | some y' =>
        match L with
        | ⟨Sum.inr x', _⟩ :: L' =>
          if x' = x then replayN j L' (k y') s (QueryLog.logQuery h (Sum.inr x) y') else none
        | _ => none
      | none =>
        match L with
        | ⟨Sum.inr x', y⟩ :: L' =>
          if x' = x then
            match j with
            | 0 => some (⟨s, h, x, k⟩, y)
            | j + 1 => replayN j L' (k y) (s.cacheQuery x y) (QueryLog.logQuery h (Sum.inr x) y)
          else none
        | _ => none

/-- **Replaying a history to its `j`-th fresh query** gives that query's context and answer. -/
theorem replayN_upTo {α : Type} (oa : OracleComp (spec X Y) α) :
    ∀ (j : ℕ) (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)) (c : Ctx X Y α),
      Sum.inr c ∈ support (upTo j oa s h) →
        ∃ L₀, c.hist = h ++ L₀ ∧ ∀ (y : Y) (L : QueryLog (spec X Y)),
          replayN j (L₀ ++ ⟨Sum.inr c.pt, y⟩ :: L) oa s h = some (c, y) := by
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
      obtain ⟨L₀, hH, hR⟩ := ih u j s _ c hc
      refine ⟨⟨Sum.inl n, u⟩ :: L₀, ?_, fun y L => ?_⟩
      · rw [hH, QueryLog.logQuery, QueryLog.singleton, List.append_assoc]; rfl
      · rw [qb_inl]
        simp only [replayN, List.cons_append, ↓reduceDIte]
        exact hR y L
    · cases hs : s x with
      | some y' =>
        rw [upTo_inr_some j x k s h y' hs] at hc
        obtain ⟨L₀, hH, hR⟩ := ih y' j s _ c hc
        refine ⟨⟨Sum.inr x, y'⟩ :: L₀, ?_, fun y L => ?_⟩
        · rw [hH, QueryLog.logQuery, QueryLog.singleton, List.append_assoc]; rfl
        · rw [qb_inr, List.cons_append, replayN.eq_def]
          dsimp only
          rw [hs]
          dsimp only
          rw [if_pos rfl]
          exact hR y L
      | none =>
        rcases j with _ | j
        · rw [upTo_zero_inr_none x k s h hs, support_pure, Set.mem_singleton_iff,
            Sum.inr.injEq] at hc
          subst hc
          refine ⟨[], by simp, fun y L => ?_⟩
          rw [qb_inr, List.nil_append, replayN.eq_def]
          dsimp only
          rw [hs]
          dsimp only
          rw [if_pos rfl]
        · rw [upTo_succ_inr_none j x k s h hs, support_bind, Set.mem_iUnion₂] at hc
          obtain ⟨u, -, hc⟩ := hc
          obtain ⟨L₀, hH, hR⟩ := ih u j _ _ c hc
          refine ⟨⟨Sum.inr x, u⟩ :: L₀, ?_, fun y L => ?_⟩
          · rw [hH, QueryLog.logQuery, QueryLog.singleton, List.append_assoc]; rfl
          · rw [qb_inr]
            simp only [replayN, List.cons_append, hs, ↓reduceIte]
            exact hR y L

/-- **A run that ends before its `j`-th fresh query** replays to `none` there. -/
theorem replayN_done {α : Type} (oa : OracleComp (spec X Y) α) :
    ∀ (j : ℕ) (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y))
      (r : α × (hSpec X Y).QueryCache × QueryLog (spec X Y)),
      Sum.inl r ∈ support (upTo j oa s h) →
        ∃ L₀, r.2.2 = h ++ L₀ ∧ replayN j L₀ oa s h = none := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro j s h r hr
    rw [upTo_pure, support_pure, Set.mem_singleton_iff, Sum.inl.injEq] at hr
    subst hr
    exact ⟨[], by simp, rfl⟩
  | query_bind t k ih =>
    intro j s h r hr
    rcases t with n | x
    · rw [upTo_inl, support_bind, Set.mem_iUnion₂] at hr
      obtain ⟨u, -, hr⟩ := hr
      obtain ⟨L₀, hH, hR⟩ := ih u j s _ r hr
      refine ⟨⟨Sum.inl n, u⟩ :: L₀, ?_, ?_⟩
      · rw [hH, QueryLog.logQuery, QueryLog.singleton, List.append_assoc]; rfl
      · rw [qb_inl]
        simp only [replayN, ↓reduceDIte]
        exact hR
    · cases hs : s x with
      | some y' =>
        rw [upTo_inr_some j x k s h y' hs] at hr
        obtain ⟨L₀, hH, hR⟩ := ih y' j s _ r hr
        refine ⟨⟨Sum.inr x, y'⟩ :: L₀, ?_, ?_⟩
        · rw [hH, QueryLog.logQuery, QueryLog.singleton, List.append_assoc]; rfl
        · rw [qb_inr, replayN.eq_def]
          dsimp only
          rw [hs]
          dsimp only
          rw [if_pos rfl]
          exact hR
      | none =>
        rcases j with _ | j
        · rw [upTo_zero_inr_none x k s h hs, support_pure, Set.mem_singleton_iff] at hr
          exact absurd hr Sum.inl_ne_inr
        · rw [upTo_succ_inr_none j x k s h hs, support_bind, Set.mem_iUnion₂] at hr
          obtain ⟨u, -, hr⟩ := hr
          obtain ⟨L₀, hH, hR⟩ := ih u j _ _ r hr
          refine ⟨⟨Sum.inr x, u⟩ :: L₀, ?_, ?_⟩
          · rw [hH, QueryLog.logQuery, QueryLog.singleton, List.append_assoc]; rfl
          · rw [qb_inr]
            simp only [replayN, hs, ↓reduceIte]
            exact hR

/-- **A resumed run labels its context**: after the `j`-th context `c` and the answer `y`, replaying
the history to the `j`-th fresh query gives `(c, y)`. -/
theorem replayN_resume {α : Type} (oa : OracleComp (spec X Y) α) (j : ℕ)
    (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)) (c : Ctx X Y α)
    (hc : Sum.inr c ∈ support (upTo j oa s h)) (y : Y) :
    ∀ r ∈ support (resume c y), ∃ L, r.2.2 = h ++ L ∧ replayN j L oa s h = some (c, y) := by
  intro r hr
  obtain ⟨L₀, hH, hR⟩ := replayN_upTo oa j s h c hc
  obtain ⟨L, hL⟩ := runH_hist _ _ _ r hr
  refine ⟨L₀ ++ ⟨Sum.inr c.pt, y⟩ :: L, ?_, hR y L⟩
  rw [hL, QueryLog.logQuery, QueryLog.singleton, hH]
  simp

/-- **No fresh query at or past the bound**: with at most `Q` queries to `H`, replaying a run's
history to its `j`-th fresh query fails for every `j ≥ Q`. -/
theorem replayN_eq_none_of_bound {α : Type} (oa : OracleComp (spec X Y) α) (Q : ℕ)
    (hQ : IsQueryBoundP oa IsHQuery Q) (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)) :
    ∀ r ∈ support (runH oa s h), ∀ L, r.2.2 = h ++ L → ∀ j, Q ≤ j → replayN j L oa s h = none := by
  intro r hr L hL j hj
  rw [mem_support_iff_of_evalDist_eq (runH_eq_upTo oa j s h), support_bind,
    Set.mem_iUnion₂] at hr
  obtain ⟨o, ho, hr⟩ := hr
  rcases o with r' | c
  · rw [Sum.elim_inl, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    obtain ⟨L₀, hH, hR⟩ := replayN_done oa j s h _ ho
    rw [hL] at hH
    rw [List.append_cancel_left hH, hR]
  · exact absurd (upTo_done_of_bound oa Q hQ j hj s h _ ho) (by simp)

/-- **One fresh query**: its answer lands in a set fixed by its context with probability at most
`ε`. -/
theorem probEvent_replayN_le {α : Type} (oa : OracleComp (spec X Y) α)
    (s : (hSpec X Y).QueryCache) (j : ℕ) (S : Ctx X Y α → Set Y) (ε : ℝ≥0∞)
    (hS : ∀ c, Pr[fun y => y ∈ S c | ($ᵗ Y : ProbComp Y)] ≤ ε) :
    Pr[fun r => ∃ c y, replayN j r.2.2 oa s [] = some (c, y) ∧ y ∈ S c | runH oa s []] ≤ ε := by
  classical
  set E : α × (hSpec X Y).QueryCache × QueryLog (spec X Y) → Prop :=
    fun r => ∃ c y, replayN j r.2.2 oa s [] = some (c, y) ∧ y ∈ S c
  rw [probEvent_def, runH_eq_upTo oa j s [], ← probEvent_def, probEvent_bind_eq_tsum]
  calc ∑' o, Pr[= o | upTo j oa s []] *
        Pr[E | Sum.elim pure (fun c => ($ᵗ Y) >>= resume c) o]
      ≤ ∑' o, Pr[= o | upTo j oa s []] * ε := ENNReal.tsum_le_tsum fun o => by
        by_cases ho : o ∈ support (upTo j oa s [])
        · refine mul_le_mul_right ?_ _
          rcases o with r | c
          · obtain ⟨L₀, hH, hR⟩ := replayN_done oa j s [] r ho
            have hE : ¬ E r := by
              rintro ⟨c, y, hc, -⟩
              rw [hH, List.nil_append, hR] at hc
              simp at hc
            simp only [Sum.elim_inl, probEvent_pure, hE, if_false]
            exact zero_le
          · obtain ⟨L₀, hH, hR⟩ := replayN_upTo oa j s [] c ho
            simp only [Sum.elim_inr]
            rw [probEvent_bind_eq_tsum]
            calc ∑' y, Pr[= y | ($ᵗ Y : ProbComp Y)] * Pr[E | resume c y]
                ≤ ∑' y, Pr[= y | ($ᵗ Y : ProbComp Y)] * (if y ∈ S c then 1 else 0) :=
                  ENNReal.tsum_le_tsum fun y => by
                    refine mul_le_mul_right ?_ _
                    split_ifs with hy
                    · exact probEvent_le_one
                    · refine le_of_eq (probEvent_eq_zero fun r hr hEr => ?_)
                      obtain ⟨L, hL, hR'⟩ := replayN_resume oa j s [] c ho y r hr
                      obtain ⟨c', y', hc', hy'⟩ := hEr
                      rw [hL, List.nil_append, hR'] at hc'
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some_injective _ hc')
                      exact hy hy'
              _ = Pr[fun y => y ∈ S c | ($ᵗ Y : ProbComp Y)] := by
                  rw [probEvent_eq_tsum_indicator]
                  refine tsum_congr fun y => ?_
                  simp [Set.indicator_apply]
              _ ≤ ε := hS c
        · rw [probOutput_eq_zero_of_not_mem_support ho, zero_mul, zero_mul]
    _ ≤ ε := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_of_le_one_left' tsum_probOutput_le_one

/-- **The hit bound**: a run with at most `Q` queries to `H` has some fresh answer in the set
fixed by its context with probability at most `Q·ε`. -/
theorem probEvent_hit_le {α : Type} (oa : OracleComp (spec X Y) α)
    (s : (hSpec X Y).QueryCache) (Q : ℕ) (hQ : IsQueryBoundP oa IsHQuery Q)
    (S : Ctx X Y α → Set Y) (ε : ℝ≥0∞)
    (hS : ∀ c, Pr[fun y => y ∈ S c | ($ᵗ Y : ProbComp Y)] ≤ ε) :
    Pr[fun r => ∃ j c y, replayN j r.2.2 oa s [] = some (c, y) ∧ y ∈ S c | runH oa s []] ≤
      Q * ε := by
  have hlt : ∀ r ∈ support (runH oa s []), ∀ j, Q ≤ j → replayN j r.2.2 oa s [] = none :=
    fun r hr => replayN_eq_none_of_bound oa Q hQ s [] r hr r.2.2 (List.nil_append _).symm
  calc _ ≤ Pr[fun r => ∃ j ∈ Finset.range Q, ∃ c y, replayN j r.2.2 oa s [] = some (c, y) ∧
        y ∈ S c | runH oa s []] := probEvent_mono fun r hr ⟨j, c, y, hc, hy⟩ => by
          refine ⟨j, Finset.mem_range.mpr ?_, c, y, hc, hy⟩
          by_contra hj
          rw [hlt r hr j (not_lt.mp hj)] at hc
          simp at hc
    _ ≤ ∑ j ∈ Finset.range Q, Pr[fun r => ∃ c y, replayN j r.2.2 oa s [] = some (c, y) ∧
          y ∈ S c | runH oa s []] := probEvent_exists_finset_le_sum _ _ _
    _ ≤ ∑ _j ∈ Finset.range Q, ε := Finset.sum_le_sum fun j _ => probEvent_replayN_le oa s j S ε hS
    _ = Q * ε := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Every new point has a fresh index**: a point that a run caches, uncached at its start, was
freshly queried at some index, and the final cache holds that query's answer. -/
theorem exists_replayN_of_new {α : Type} (oa : OracleComp (spec X Y) α) :
    ∀ (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)) r, r ∈ support (runH oa s h) →
      ∀ p, s p = none → r.2.1 p ≠ none →
        ∃ L₀, r.2.2 = h ++ L₀ ∧ ∃ j c y, replayN j L₀ oa s h = some (c, y) ∧ c.pt = p ∧
          r.2.1 p = some y := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s h r hr p hp hr'
    rw [runH_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact absurd hp hr'
  | query_bind t k ih =>
    intro s h r hr p hp hr'
    rcases t with n | x
    · rw [runH_inl, support_bind, Set.mem_iUnion₂] at hr
      obtain ⟨u, -, hr⟩ := hr
      obtain ⟨L₀, hH, j, c, y, hR, hpt, hy⟩ := ih u s _ r hr p hp hr'
      refine ⟨⟨Sum.inl n, u⟩ :: L₀, ?_, j, c, y, ?_, hpt, hy⟩
      · rw [hH, QueryLog.logQuery, QueryLog.singleton, List.append_assoc]; rfl
      · rw [qb_inl]; simp only [replayN, ↓reduceDIte]; exact hR
    · cases hs : s x with
      | some y' =>
        rw [runH_inr_some x k s h y' hs] at hr
        obtain ⟨L₀, hH, j, c, y, hR, hpt, hy⟩ := ih y' s _ r hr p hp hr'
        refine ⟨⟨Sum.inr x, y'⟩ :: L₀, ?_, j, c, y, ?_, hpt, hy⟩
        · rw [hH, QueryLog.logQuery, QueryLog.singleton, List.append_assoc]; rfl
        · rw [qb_inr, replayN.eq_def]; dsimp only; rw [hs]; dsimp only; rw [if_pos rfl]; exact hR
      | none =>
        rw [runH_inr_none x k s h hs, support_bind, Set.mem_iUnion₂] at hr
        obtain ⟨u, -, hr⟩ := hr
        obtain ⟨L, hL⟩ := runH_hist _ _ _ r hr
        by_cases hxp : x = p
        · subst hxp
          refine ⟨⟨Sum.inr x, u⟩ :: L, ?_, 0, ⟨s, h, x, k⟩, u, ?_, rfl, ?_⟩
          · rw [hL, QueryLog.logQuery, QueryLog.singleton, List.append_assoc]; rfl
          · rw [qb_inr]; simp only [replayN, hs, ↓reduceIte]
          · exact runH_cache_mono _ _ _ r hr (QueryCache.cacheQuery_self s x u)
        · have hp' : (s.cacheQuery x u) p = none := by
            rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm hxp)]; exact hp
          obtain ⟨L₀, hH, j, c, y, hR, hpt, hy⟩ := ih u _ _ r hr p hp' hr'
          refine ⟨⟨Sum.inr x, u⟩ :: L₀, ?_, j + 1, c, y, ?_, hpt, hy⟩
          · rw [hH, QueryLog.logQuery, QueryLog.singleton, List.append_assoc]; rfl
          · rw [qb_inr]; simp only [replayN, hs, ↓reduceIte]; exact hR

/-! ## Hits at the queries of one kind

A bound that counts only the queries to the points of a set `P` (for instance, the outer
protocol's challenge queries): the expected number of fresh queries to `P` is at most the query
bound for `P` (`tsum_upTo_pred_le`), and a fresh answer at such a query lands in a set fixed by its
context with probability at most `ε` (`probEvent_replayN_le_ctx`). -/

open Classical in
/-- **The expected number of fresh queries to `P`** is at most the bound on the queries to `P`. -/
theorem tsum_upTo_pred_le {α : Type} (P : X → Prop) :
    ∀ (oa : OracleComp (spec X Y) α) (QP : ℕ),
      IsQueryBoundP oa (fun t => ∃ x, P x ∧ t = Sum.inr x) QP →
      ∀ (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)),
        ∑' j, Pr[fun o => ∃ c : Ctx X Y α, o = Sum.inr c ∧ P c.pt | upTo j oa s h] ≤ QP := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro QP _ s h
    simp [upTo_pure]
  | query_bind t k ih =>
    intro QP hQ s h
    rw [isQueryBoundP_query_bind_iff] at hQ
    -- the continuation's bound, at most `QP`
    have hcont : ∀ u, ∃ QP' : ℕ, (QP' : ℝ≥0∞) ≤ QP ∧
        IsQueryBoundP (k u) (fun t => ∃ x, P x ∧ t = Sum.inr x) QP' := fun u =>
      ⟨_, by split_ifs <;> simp, hQ.2 u⟩
    rcases t with n | x
    · calc ∑' j, Pr[fun o => ∃ c : Ctx X Y α, o = Sum.inr c ∧ P c.pt |
            upTo j ((liftM (OracleSpec.query (spec := spec X Y) (Sum.inl n))) >>= k) s h]
          = ∑' j, ∑' u, Pr[= u | (liftM (OracleSpec.query (spec := unifSpec) n) :
              ProbComp (Fin (n + 1)))] * Pr[fun o => ∃ c : Ctx X Y α, o = Sum.inr c ∧ P c.pt |
              upTo j (k u) s ((QueryLog.logQuery h (Sum.inl n) u))] :=
            tsum_congr fun j => by rw [upTo_inl, probEvent_bind_eq_tsum]
        _ = ∑' u, Pr[= u | (liftM (OracleSpec.query (spec := unifSpec) n) :
              ProbComp (Fin (n + 1)))] * ∑' j, Pr[fun o => ∃ c : Ctx X Y α, o = Sum.inr c ∧
              P c.pt | upTo j (k u) s ((QueryLog.logQuery h (Sum.inl n) u))] := by
            rw [ENNReal.tsum_comm]
            simp_rw [ENNReal.tsum_mul_left]
        _ ≤ ∑' u, Pr[= u | (liftM (OracleSpec.query (spec := unifSpec) n) :
              ProbComp (Fin (n + 1)))] * QP := ENNReal.tsum_le_tsum fun u => by
            obtain ⟨QP', hle, hb⟩ := hcont u
            exact mul_le_mul' le_rfl ((ih u QP' hb s _).trans hle)
        _ ≤ QP := by
            rw [ENNReal.tsum_mul_right]
            exact mul_le_of_le_one_left' tsum_probOutput_le_one
    · cases hs : s x with
      | some y =>
        simp only [upTo_inr_some _ x k s h y hs]
        obtain ⟨QP', hle, hb⟩ := hcont y
        exact (ih y QP' hb s _).trans hle
      | none =>
        have hpx : (∃ x', P x' ∧ (Sum.inr x : (spec X Y).Domain) = Sum.inr x') ↔ P x :=
          ⟨fun ⟨x', hx', he⟩ => by cases he; exact hx', fun hx => ⟨x, hx, rfl⟩⟩
        set QP' : ℕ := if (∃ x', P x' ∧ (Sum.inr x : (spec X Y).Domain) = Sum.inr x') then QP - 1
          else QP with hQP'
        have hrest : ∑' j, Pr[fun o => ∃ c : Ctx X Y α, o = Sum.inr c ∧ P c.pt |
            upTo (j + 1) ((liftM (OracleSpec.query (spec := spec X Y) (Sum.inr x))) >>= k) s h] ≤
            QP' := by
          calc ∑' j, Pr[fun o => ∃ c : Ctx X Y α, o = Sum.inr c ∧ P c.pt |
                upTo (j + 1) ((liftM (OracleSpec.query (spec := spec X Y) (Sum.inr x))) >>= k) s h]
              = ∑' j, ∑' y, Pr[= y | ($ᵗ Y : ProbComp Y)] * Pr[fun o => ∃ c : Ctx X Y α,
                  o = Sum.inr c ∧ P c.pt |
                  upTo j (k y) (s.cacheQuery x y) ((QueryLog.logQuery h (Sum.inr x) y))] :=
                tsum_congr fun j => by rw [upTo_succ_inr_none j x k s h hs, probEvent_bind_eq_tsum]
            _ = ∑' y, Pr[= y | ($ᵗ Y : ProbComp Y)] * ∑' j, Pr[fun o => ∃ c : Ctx X Y α,
                  o = Sum.inr c ∧ P c.pt |
                  upTo j (k y) (s.cacheQuery x y) ((QueryLog.logQuery h (Sum.inr x) y))] := by
                rw [ENNReal.tsum_comm]
                simp_rw [ENNReal.tsum_mul_left]
            _ ≤ ∑' y, Pr[= y | ($ᵗ Y : ProbComp Y)] * QP' :=
                ENNReal.tsum_le_tsum fun y => mul_le_mul' le_rfl (ih y QP' (hQ.2 y) _ _)
            _ ≤ QP' := by
                rw [ENNReal.tsum_mul_right]
                exact mul_le_of_le_one_left' tsum_probOutput_le_one
        rw [tsum_eq_zero_add' ENNReal.summable, upTo_zero_inr_none x k s h hs, probEvent_pure]
        refine (add_le_add le_rfl hrest).trans ?_
        by_cases hx : P x
        · have h0 : 0 < QP := hQ.1.resolve_left (by rw [hpx]; exact not_not.mpr hx)
          have : (∃ c : Ctx X Y α, (Sum.inr (⟨s, h, x, k⟩ : Ctx X Y α) :
              (α × (hSpec X Y).QueryCache × QueryLog (spec X Y)) ⊕ Ctx X Y α) = Sum.inr c ∧
              P c.pt) := ⟨_, rfl, hx⟩
          rw [if_pos this, hQP', if_pos (hpx.mpr hx), ← Nat.cast_one, ← Nat.cast_add, Nat.cast_le]
          omega
        · have : ¬ (∃ c : Ctx X Y α, (Sum.inr (⟨s, h, x, k⟩ : Ctx X Y α) :
              (α × (hSpec X Y).QueryCache × QueryLog (spec X Y)) ⊕ Ctx X Y α) = Sum.inr c ∧
              P c.pt) := fun ⟨c, hc, hcx⟩ => by cases hc; exact hx hcx
          rw [if_neg this, hQP', if_neg (fun h' => hx (hpx.mp h')), zero_add]

/-- **One fresh query, a context-dependent bound**: the `j`-th fresh answer lands in `S c` with
probability at most the expectation of `f` at the `j`-th context, when every `S c` has probability
at most `f c`. -/
theorem probEvent_replayN_le_ctx {α : Type} (oa : OracleComp (spec X Y) α)
    (s : (hSpec X Y).QueryCache) (j : ℕ) (S : Ctx X Y α → Set Y) (f : Ctx X Y α → ℝ≥0∞)
    (hS : ∀ c, Pr[fun y => y ∈ S c | ($ᵗ Y : ProbComp Y)] ≤ f c) :
    Pr[fun r => ∃ c y, replayN j r.2.2 oa s [] = some (c, y) ∧ y ∈ S c | runH oa s []] ≤
      ∑' o, Pr[= o | upTo j oa s []] * Sum.elim (fun _ => 0) f o := by
  classical
  set E : α × (hSpec X Y).QueryCache × QueryLog (spec X Y) → Prop :=
    fun r => ∃ c y, replayN j r.2.2 oa s [] = some (c, y) ∧ y ∈ S c
  rw [probEvent_def, runH_eq_upTo oa j s [], ← probEvent_def, probEvent_bind_eq_tsum]
  refine ENNReal.tsum_le_tsum fun o => ?_
  by_cases ho : o ∈ support (upTo j oa s [])
  · refine mul_le_mul_right ?_ _
    rcases o with r | c
    · obtain ⟨L₀, hH, hR⟩ := replayN_done oa j s [] r ho
      have hE : ¬ E r := by
        rintro ⟨c, y, hc, -⟩
        rw [hH, List.nil_append, hR] at hc
        simp at hc
      simp only [Sum.elim_inl, probEvent_pure, hE, if_false]
      exact zero_le
    · obtain ⟨L₀, hH, hR⟩ := replayN_upTo oa j s [] c ho
      simp only [Sum.elim_inr]
      rw [probEvent_bind_eq_tsum]
      calc ∑' y, Pr[= y | ($ᵗ Y : ProbComp Y)] * Pr[E | resume c y]
          ≤ ∑' y, Pr[= y | ($ᵗ Y : ProbComp Y)] * (if y ∈ S c then 1 else 0) :=
            ENNReal.tsum_le_tsum fun y => by
              refine mul_le_mul_right ?_ _
              split_ifs with hy
              · exact probEvent_le_one
              · refine le_of_eq (probEvent_eq_zero fun r hr hEr => ?_)
                obtain ⟨L, hL, hR'⟩ := replayN_resume oa j s [] c ho y r hr
                obtain ⟨c', y', hc', hy'⟩ := hEr
                rw [hL, List.nil_append, hR'] at hc'
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some_injective _ hc')
                exact hy hy'
        _ = Pr[fun y => y ∈ S c | ($ᵗ Y : ProbComp Y)] := by
            rw [probEvent_eq_tsum_indicator]
            refine tsum_congr fun y => ?_
            simp [Set.indicator_apply]
        _ ≤ f c := hS c
  · rw [probOutput_eq_zero_of_not_mem_support ho, zero_mul, zero_mul]

/-- **A countable union bound** for a computation's events. -/
theorem probEvent_exists_le_tsum {β : Type} (g : ProbComp β) (E : ℕ → β → Prop) :
    Pr[fun b => ∃ j, E j b | g] ≤ ∑' j, Pr[E j | g] := by
  classical
  simp_rw [probEvent_eq_tsum_ite]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun b => ?_
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact le_trans (le_of_eq (if_pos hj).symm)
      (ENNReal.le_tsum (f := fun j => if E j b then Pr[= b | g] else 0) j)
  · exact zero_le

open Classical in
/-- **The hit bound at the queries to `P`**: if the sets, which may depend on the query's index
and context, are empty off `P` and have probability at most `ε` on `P`, a run with at most `QP`
queries to `P` hits one with probability at most `QP·ε`. -/
theorem probEvent_hit_le_pred {α : Type} (oa : OracleComp (spec X Y) α)
    (s : (hSpec X Y).QueryCache) (P : X → Prop)
    (QP : ℕ) (hQP : IsQueryBoundP oa (fun t => ∃ x, P x ∧ t = Sum.inr x) QP)
    (S : ℕ → Ctx X Y α → Set Y) (ε : ℝ≥0∞) (hS0 : ∀ j c, ¬ P c.pt → S j c = ∅)
    (hS : ∀ j c, P c.pt → Pr[fun y => y ∈ S j c | ($ᵗ Y : ProbComp Y)] ≤ ε) :
    Pr[fun r => ∃ j c y, replayN j r.2.2 oa s [] = some (c, y) ∧ y ∈ S j c | runH oa s []] ≤
      QP * ε := by
  set f : Ctx X Y α → ℝ≥0∞ := fun c => if P c.pt then ε else 0 with hf
  have hSf : ∀ j c, Pr[fun y => y ∈ S j c | ($ᵗ Y : ProbComp Y)] ≤ f c := fun j c => by
    by_cases hc : P c.pt
    · show _ ≤ (if P c.pt then ε else 0)
      rw [if_pos hc]; exact hS j c hc
    · show _ ≤ (if P c.pt then ε else 0)
      rw [if_neg hc, hS0 j c hc]; simp
  have hterm : ∀ j, ∑' o, Pr[= o | upTo j oa s []] * Sum.elim (fun _ => 0) f o =
      ε * Pr[fun o => ∃ c : Ctx X Y α, o = Sum.inr c ∧ P c.pt | upTo j oa s []] := fun j => by
    rw [probEvent_eq_tsum_ite, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun o => ?_
    rcases o with r | c
    · simp
    · by_cases hc : P c.pt
      · simp [hf, hc, mul_comm]
      · simp [hf, hc]
  calc _ ≤ ∑' j, Pr[fun r => ∃ c y, replayN j r.2.2 oa s [] = some (c, y) ∧
          y ∈ S j c | runH oa s []] := probEvent_exists_le_tsum _ _
    _ ≤ ∑' j, ∑' o, Pr[= o | upTo j oa s []] * Sum.elim (fun _ => 0) f o :=
        ENNReal.tsum_le_tsum fun j => probEvent_replayN_le_ctx oa s j (S j) f (hSf j)
    _ = ∑' j, ε * Pr[fun o => ∃ c : Ctx X Y α, o = Sum.inr c ∧ P c.pt | upTo j oa s []] :=
        tsum_congr hterm
    _ = ε * ∑' j, Pr[fun o => ∃ c : Ctx X Y α, o = Sum.inr c ∧ P c.pt | upTo j oa s []] :=
        ENNReal.tsum_mul_left
    _ ≤ ε * QP := mul_le_mul' le_rfl (tsum_upTo_pred_le P oa QP hQP s [])
    _ = QP * ε := mul_comm _ _

end CALLA.FS
