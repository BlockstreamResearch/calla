import CALLA.FS.Rounds
import CALLA.Core.GameTools

/-! # The random oracle's cache

Three facts about runs against the lazy random oracle (`runRO`):

- **Caches only grow** (`runRO_cache_mono`).
- **A run with at most `Q` queries to `H` caches at most `Q` new points** (`runRO_new_card_le`).
- **Agreement until a point of `D` is cached** (`runRO_agree_le`). Take two caches that agree
  outside a set `D`, the second empty on `D`. The runs from them differ only if the second caches
  a point of `D`, that is, queries one. The event is read off the second run's final cache, so no
  log of queries is needed. Zero-knowledge's hop B uses it. Its special case `runRO_drop_le`
  removes the points of `D` from one cache (`dropC`). -/

open OracleComp OracleSpec ENNReal

namespace CALLA.FS

variable {X Y : Type} [DecidableEq X] [SampleableType Y]

/-! ## One step -/

theorem runRO_query_bind {α : Type} (t : (spec X Y).Domain)
    (mx : (spec X Y).Range t → OracleComp (spec X Y) α) (s : (hSpec X Y).QueryCache) :
    (runRO ((liftM (OracleSpec.query (spec := spec X Y) t)) >>= mx)).run s =
      (roImpl t).run s >>= fun p => (runRO (mx p.1)).run p.2 := by
  simp [runRO, simulateQ_bind, simulateQ_query, StateT.run_bind]

theorem roImpl_inl_run (n : ℕ) (s : (hSpec X Y).QueryCache) :
    (roImpl (X := X) (Y := Y) (Sum.inl n)).run s =
      (fun u => (u, s)) <$> (liftM (OracleSpec.query (spec := unifSpec) n) :
        ProbComp ((spec X Y).Range (Sum.inl n))) := by
  simp [roImpl, unifFwdImpl]

theorem roImpl_inr_run_some (x : X) (s : (hSpec X Y).QueryCache) (y : Y) (h : s x = some y) :
    (roImpl (X := X) (Y := Y) (Sum.inr x)).run s =
      (pure (y, s) : ProbComp ((spec X Y).Range (Sum.inr x) × (hSpec X Y).QueryCache)) := by
  simp [roImpl, h]

theorem roImpl_inr_run_none (x : X) (s : (hSpec X Y).QueryCache) (h : s x = none) :
    (roImpl (X := X) (Y := Y) (Sum.inr x)).run s =
      ((fun u : Y => (u, s.cacheQuery x u)) <$> ($ᵗ Y) :
        ProbComp ((spec X Y).Range (Sum.inr x) × (hSpec X Y).QueryCache)) := by
  simp [roImpl, h]
  rfl

theorem mem_support_roImpl_inl {n : ℕ} {s : (hSpec X Y).QueryCache}
    {p : (spec X Y).Range (Sum.inl n) × (hSpec X Y).QueryCache}
    (hp : p ∈ support ((roImpl (Sum.inl n)).run s)) : p.2 = s := by
  rw [roImpl_inl_run, support_map] at hp
  obtain ⟨u, -, rfl⟩ := hp
  rfl

theorem mem_support_roImpl_inr_some {x : X} {s : (hSpec X Y).QueryCache} {y : Y}
    (h : s x = some y) {p : (spec X Y).Range (Sum.inr x) × (hSpec X Y).QueryCache}
    (hp : p ∈ support ((roImpl (Sum.inr x)).run s)) : p = (y, s) := by
  simp [roImpl, h] at hp
  exact hp

theorem mem_support_roImpl_inr_none {x : X} {s : (hSpec X Y).QueryCache} (h : s x = none)
    {p : (spec X Y).Range (Sum.inr x) × (hSpec X Y).QueryCache}
    (hp : p ∈ support ((roImpl (Sum.inr x)).run s)) : ∃ u : Y, p = (u, s.cacheQuery x u) := by
  simp [roImpl, h] at hp
  obtain ⟨u, -, rfl⟩ := hp
  exact ⟨u, rfl⟩

/-! ## Caches only grow -/

/-- **Caches only grow.** -/
theorem runRO_cache_mono {α : Type} (oa : OracleComp (spec X Y) α) :
    ∀ (s : (hSpec X Y).QueryCache), ∀ z ∈ support ((runRO oa).run s), s ≤ z.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s z hz
    simp only [runRO, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  | query_bind t mx ih =>
    intro s z hz
    rw [runRO_query_bind, support_bind, Set.mem_iUnion₂] at hz
    obtain ⟨p, hp, hz⟩ := hz
    refine le_trans ?_ (ih p.1 p.2 z hz)
    rcases t with n | x
    · rw [mem_support_roImpl_inl hp]
    · cases hs : s x with
      | some y => rw [mem_support_roImpl_inr_some hs hp]
      | none =>
        obtain ⟨u, rfl⟩ := mem_support_roImpl_inr_none hs hp
        exact QueryCache.le_cacheQuery s hs

/-! ## New points under a query bound -/

/-- Every point cached in `s'` but not in `s` lies in `N`. -/
def NewIn (s s' : (hSpec X Y).QueryCache) (N : Finset X) : Prop :=
  ∀ x, s' x ≠ none → s x = none → x ∈ N

/-- **A run with at most `Q` queries to `H` caches at most `Q` new points.** -/
theorem runRO_new_card_le {α : Type} (oa : OracleComp (spec X Y) α) :
    ∀ (Q : ℕ), IsQueryBoundP oa IsHQuery Q → ∀ (s : (hSpec X Y).QueryCache),
      ∀ z ∈ support ((runRO oa).run s), ∃ N : Finset X, N.card ≤ Q ∧ NewIn s z.2 N := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro Q _ s z hz
    simp only [runRO, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    exact ⟨∅, by simp, fun x hx hs => absurd (by rw [hz]; exact hs) hx⟩
  | query_bind t mx ih =>
    intro Q hQ s z hz
    rw [isQueryBoundP_query_bind_iff] at hQ
    rw [runRO_query_bind, support_bind, Set.mem_iUnion₂] at hz
    obtain ⟨p, hp, hz⟩ := hz
    rcases t with n | x
    · have hpt : ¬ IsHQuery (Sum.inl n : ℕ ⊕ X) := by simp [IsHQuery]
      have hs := mem_support_roImpl_inl hp
      have := hQ.2 p.1
      rw [if_neg hpt] at this
      rw [← hs]
      exact ih p.1 Q this p.2 z hz
    · have hpt : IsHQuery (Sum.inr x : ℕ ⊕ X) := by simp [IsHQuery]
      have hQ0 : 0 < Q := hQ.1.resolve_left (not_not.mpr hpt)
      have hb : ∀ u, IsQueryBoundP (mx u) IsHQuery (Q - 1) := fun u => by
        have := hQ.2 u; rwa [if_pos hpt] at this
      cases hs : s x with
      | some y =>
        rw [mem_support_roImpl_inr_some hs hp] at hz
        obtain ⟨N, hN, hnew⟩ := ih y (Q - 1) (hb y) s z hz
        exact ⟨N, hN.trans (Nat.sub_le _ _), hnew⟩
      | none =>
        obtain ⟨u, rfl⟩ := mem_support_roImpl_inr_none hs hp
        obtain ⟨N, hN, hnew⟩ := ih u (Q - 1) (hb u) _ z hz
        refine ⟨insert x N, (Finset.card_insert_le _ _).trans (by omega), fun x' hx' hs' => ?_⟩
        by_cases hxx : x' = x
        · rw [hxx]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hnew x' hx' (by
            show s.cacheQuery x u x' = none
            rw [QueryCache.cacheQuery_of_ne _ _ hxx]; exact hs'))

/-! ## Dropped points -/

open Classical in
/-- The cache `s` with the points of `D` uncached. -/
noncomputable def dropC (s : (hSpec X Y).QueryCache) (D : Set X) : (hSpec X Y).QueryCache :=
  fun x => if x ∈ D then none else s x

/-- The event that a run's final cache holds a point of `D`. -/
def HitsD {α : Type} (D : Set X) (z : α × (hSpec X Y).QueryCache) : Prop := ∃ x ∈ D, z.2 x ≠ none

theorem run'_eq_bind_step {α : Type} (t : (spec X Y).Domain)
    (mx : (spec X Y).Range t → OracleComp (spec X Y) α) (s : (hSpec X Y).QueryCache) :
    (runRO ((liftM (OracleSpec.query (spec := spec X Y) t)) >>= mx)).run' s =
      (roImpl t).run s >>= fun p => (runRO (mx p.1)).run' p.2 := by
  rw [StateT.run'_eq, runRO_query_bind, map_bind]
  rfl

/-- **The runs from a cache and from the cache with `D` dropped agree until the second caches a
point of `D`**, in both directions. The caches agree outside `D`, and the second is empty on
`D`. -/
theorem runRO_agree_le {α : Type} (oa : OracleComp (spec X Y) α) (D : Set X) :
    ∀ (s₁ s₂ : (hSpec X Y).QueryCache), (∀ x ∉ D, s₁ x = s₂ x) → (∀ x ∈ D, s₂ x = none) →
      ∀ b : α,
        Pr[= b | (runRO oa).run' s₁] ≤
            Pr[= b | (runRO oa).run' s₂] + Pr[HitsD D | (runRO oa).run s₂] ∧
          Pr[= b | (runRO oa).run' s₂] ≤
            Pr[= b | (runRO oa).run' s₁] + Pr[HitsD D | (runRO oa).run s₂] := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s₁ s₂ _ _ b
    simp only [runRO, simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
    exact ⟨le_self_add, le_self_add⟩
  | query_bind t mx ih =>
    intro s₁ s₂ hag hD b
    rcases t with n | x
    · rw [run'_eq_bind_step, run'_eq_bind_step, runRO_query_bind, roImpl_inl_run, roImpl_inl_run,
        bind_map_left, bind_map_left, bind_map_left, probOutput_bind_eq_tsum,
        probOutput_bind_eq_tsum, probEvent_bind_eq_tsum]
      exact ⟨tsum_avg_le _ _ _ _ fun u => (ih u s₁ s₂ hag hD b).1,
        tsum_avg_le _ _ _ _ fun u => (ih u s₁ s₂ hag hD b).2⟩
    · by_cases hx : x ∈ D
      · -- The second run caches `x ∈ D` at once.
        have hone : Pr[HitsD D | (runRO ((liftM (OracleSpec.query (spec := spec X Y)
            (Sum.inr x))) >>= mx)).run s₂] = 1 := by
          rw [probEvent_eq_one_iff]
          refine ⟨(by simp), fun z hz => ?_⟩
          rw [runRO_query_bind, support_bind, Set.mem_iUnion₂] at hz
          obtain ⟨p, hp, hz⟩ := hz
          obtain ⟨u, rfl⟩ := mem_support_roImpl_inr_none (hD x hx) hp
          have hle := runRO_cache_mono (mx u) _ z hz
          refine ⟨x, hx, ?_⟩
          rw [QueryCache.le_def] at hle
          rw [hle (QueryCache.cacheQuery_self _ _ _)]
          simp
        rw [hone]
        exact ⟨probOutput_le_one.trans le_add_self, probOutput_le_one.trans le_add_self⟩
      · have h12 := hag x hx
        cases h2 : s₂ x with
        | some y =>
          have h1 : s₁ x = some y := h12.trans h2
          rw [run'_eq_bind_step, run'_eq_bind_step, runRO_query_bind,
            roImpl_inr_run_some _ _ _ h1, roImpl_inr_run_some _ _ _ h2, pure_bind, pure_bind,
            pure_bind]
          exact ih y s₁ s₂ hag hD b
        | none =>
          have h1 : s₁ x = none := h12.trans h2
          have hag' : ∀ u, ∀ x' ∉ D, (s₁.cacheQuery x u) x' = (s₂.cacheQuery x u) x' :=
            fun u x' hx' => by
              by_cases hxx : x' = x
              · subst hxx; simp
              · rw [QueryCache.cacheQuery_of_ne _ _ hxx, QueryCache.cacheQuery_of_ne _ _ hxx]
                exact hag x' hx'
          have hD' : ∀ u, ∀ x' ∈ D, (s₂.cacheQuery x u) x' = none := fun u x' hx' => by
            have hxx : x' ≠ x := fun e => hx (e ▸ hx')
            rw [QueryCache.cacheQuery_of_ne _ _ hxx]; exact hD x' hx'
          rw [run'_eq_bind_step, run'_eq_bind_step, runRO_query_bind,
            roImpl_inr_run_none _ _ h1, roImpl_inr_run_none _ _ h2, bind_map_left, bind_map_left,
            bind_map_left, probOutput_bind_eq_tsum, probOutput_bind_eq_tsum, probEvent_bind_eq_tsum]
          exact ⟨tsum_avg_le _ _ _ _ fun u => (ih u _ _ (hag' u) (hD' u) b).1,
            tsum_avg_le _ _ _ _ fun u => (ih u _ _ (hag' u) (hD' u) b).2⟩

/-- **Dropping points changes a run only if it caches one** (`Bool` outputs, over the reals). -/
theorem runRO_drop_le (oa : OracleComp (spec X Y) Bool) (s : (hSpec X Y).QueryCache) (D : Set X) :
    |(Pr[= true | (runRO oa).run' s]).toReal - (Pr[= true | (runRO oa).run' (dropC s D)]).toReal| ≤
      (Pr[HitsD D | (runRO oa).run (dropC s D)]).toReal := by
  classical
  have h := runRO_agree_le oa D s (dropC s D) (fun x hx => by simp [dropC, hx])
    (fun x hx => by simp [dropC, hx]) true
  have f1 : Pr[= true | (runRO oa).run' s] ≠ ⊤ := probOutput_ne_top
  have f2 : Pr[= true | (runRO oa).run' (dropC s D)] ≠ ⊤ := probOutput_ne_top
  have f3 : Pr[HitsD D | (runRO oa).run (dropC s D)] ≠ ⊤ := probEvent_ne_top
  have e1 := (ENNReal.toReal_le_toReal f1 (ENNReal.add_ne_top.mpr ⟨f2, f3⟩)).mpr h.1
  have e2 := (ENNReal.toReal_le_toReal f2 (ENNReal.add_ne_top.mpr ⟨f1, f3⟩)).mpr h.2
  rw [ENNReal.toReal_add f2 f3] at e1
  rw [ENNReal.toReal_add f1 f3] at e2
  rw [abs_sub_le_iff]
  constructor <;> linarith

end CALLA.FS
