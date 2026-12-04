import CALLA.FS.Red2

/-! # The extractor's gate

The extractor scans only gated proofs (`gateOK`): their verifier points are all in the prover's
log with the answers they carry. An accepted proof that is not gated made a fresh verifier query
whose uniform answer matched the carried one. Each of the `r` rounds allows that with probability
`1/#Y`, so it costs at most `r/#Y` (`gate_le`).

- **A run caches only what it queried** (`runH_cached_in_hist`): a cached point is in the start
  cache or in the history.
- **The event depends on the output and the cache only**, so it moves to the empty history
  (`runH_fst`), where the hit lemma applies. -/

open OracleComp OracleSpec ENNReal

namespace CALLA.FS

section Runs

variable {X Y : Type} [DecidableEq X] [SampleableType Y]

/-- **A run caches only what it queried**: a point it cached is in the start cache, or its query
with that answer is in the history. -/
theorem runH_cached_in_hist {α : Type} (oa : OracleComp (spec X Y) α) :
    ∀ (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y))
      (z : α × (hSpec X Y).QueryCache × QueryLog (spec X Y)), z ∈ support (runH oa s h) →
        ∀ (p : X) (y : Y), z.2.1 p = some y →
          s p = some y ∨ (⟨Sum.inr p, y⟩ : (t : (spec X Y).Domain) × (spec X Y).Range t) ∈ z.2.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s h z hz p y hp
    rw [runH_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl hp
  | query_bind t k ih =>
    intro s h z hz p y hp
    rcases t with n | x
    · rw [runH_inl, support_bind, Set.mem_iUnion₂] at hz
      obtain ⟨u, -, hz⟩ := hz
      exact ih u s _ z hz p y hp
    · cases hs : s x with
      | some y' =>
        rw [runH_inr_some x k s h y' hs] at hz
        exact ih y' s _ z hz p y hp
      | none =>
        rw [runH_inr_none x k s h hs, support_bind, Set.mem_iUnion₂] at hz
        obtain ⟨u, -, hz⟩ := hz
        rcases ih u _ _ z hz p y hp with h1 | h1
        · by_cases hpx : p = x
          · subst hpx
            rw [QueryCache.cacheQuery_self] at h1
            obtain rfl := Option.some_injective _ h1
            obtain ⟨L, hL⟩ := runH_hist _ _ _ z hz
            right
            rw [hL, QueryLog.logQuery, QueryLog.singleton]
            simp
          · rw [QueryCache.cacheQuery_of_ne _ _ hpx] at h1
            exact Or.inl h1
        · exact Or.inr h1

/-- **An event of the output and the cache** does not see the starting history. -/
theorem probEvent_runH_history {α : Type} (oa : OracleComp (spec X Y) α)
    (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y))
    (E : α × (hSpec X Y).QueryCache → Prop) :
    Pr[fun z => E (z.1, z.2.1) | runH oa s h] = Pr[fun z => E (z.1, z.2.1) | runH oa s []] := by
  have key : ∀ h', Pr[fun z => E (z.1, z.2.1) | runH oa s h'] = Pr[E | (runRO oa).run s] := by
    intro h'
    rw [show (fun z : α × (hSpec X Y).QueryCache × QueryLog (spec X Y) => E (z.1, z.2.1)) =
      E ∘ (fun z => (z.1, z.2.1)) from rfl, ← probEvent_map, probEvent_def, runH_fst,
      ← probEvent_def]
  rw [key, key]

end Runs

section Game

variable {PP Stmt Wit Coin Tr X X₀ Y : Type} {r : ℕ} [DecidableEq X] [DecidableEq Y]
  [SampleableType Y] [Inhabited Y] [Fintype Y] [Nonempty Y]
  (P : FSProt PP Stmt Wit Coin Tr X X₀ Y r)

omit [SampleableType Y] [Fintype Y] [Nonempty Y] in
/-- The verifier queries `H` at most `r` times. -/
theorem fsVerify_queryBound (pp : PP) (x : Stmt) (t : Tr × (Fin r → Y)) :
    IsQueryBoundP (fsVerify P.chain pp x (some t)) IsHQuery r := by
  simp only [fsVerify]
  exact (isQueryBoundP_bind (m := 0) (askRounds_queryBound _ r)
    fun _ _ => isQueryBoundP_pure _ _ _).mono (by omega)

omit [Fintype Y] [Nonempty Y] in
/-- **An accepting verifier** ends with the proof's answers cached at the proof's points. -/
theorem verify_cache_accept (pp : PP) (x : Stmt) (t : Tr × (Fin r → Y))
    (s : (hSpec (Fin r × (X × (Fin r → Option Y))) Y).QueryCache)
    (h : QueryLog (spec (Fin r × (X × (Fin r → Option Y))) Y))
    (z) (hz : z ∈ support (runH (fsVerify P.chain pp x (some t)) s h)) (hacc : z.1 = true)
    (i : Fin r) : z.2.1 (i, P.chain.preOf pp x t i) = some (t.2 i) := by
  have hH := verify_hist_accept P pp x t s h z hz hacc
  obtain ⟨L, hL, hC⟩ := runH_hist_cached _ _ _ _ hz
  rw [hH] at hL
  have hL' := List.append_cancel_left hL
  refine hC _ _ ?_
  rw [← hL']
  exact mem_roundEntries _ _ i r i.2

omit [Nonempty Y] in
/-- **The gate**: from a prover result whose cache holds only what its log queried, an accepted
proof that is not gated has probability at most `r/#Y`. -/
theorem gate_le (pp : PP) (x : Stmt) (t : Tr × (Fin r → Y))
    (s₁ : (hSpec (Fin r × (X × (Fin r → Option Y))) Y).QueryCache)
    (L₁ : QueryLog (spec (Fin r × (X × (Fin r → Option Y))) Y))
    (hcache : ∀ p y, s₁ p = some y →
      (⟨Sum.inr p, y⟩ : (q : (spec (Fin r × (X × (Fin r → Option Y))) Y).Domain) ×
        (spec (Fin r × (X × (Fin r → Option Y))) Y).Range q) ∈ L₁) :
    Pr[fun z => z.1 = true ∧ ¬ gateOK P pp x t L₁ |
      runH (fsVerify P.chain pp x (some t)) s₁ L₁] ≤ r * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  classical
  calc _ ≤ Pr[fun z => z.1 = true ∧ ∃ i : Fin r, s₁ (i, P.chain.preOf pp x t i) = none |
        runH (fsVerify P.chain pp x (some t)) s₁ L₁] := probEvent_mono fun z hz ⟨hacc, hg⟩ => by
          refine ⟨hacc, ?_⟩
          by_contra hall
          simp only [not_exists] at hall
          refine hg ⟨fun i => ?_, ?_⟩
          · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (hall i)
            have hfin := verify_cache_accept P pp x t s₁ L₁ z hz hacc i
            have := runH_cache_mono _ _ _ z hz hy
            rw [hfin] at this
            obtain rfl := Option.some_injective _ this
            exact hcache _ _ hy
          · simp only [fsVerify] at hz
            rw [mem_support_iff_of_evalDist_eq (runH_bind _ _ _ _), support_bind,
              Set.mem_iUnion₂] at hz
            obtain ⟨w, -, hz⟩ := hz
            rw [runH_pure, support_pure, Set.mem_singleton_iff] at hz
            rw [hz] at hacc
            have hck := (FSProt.chain_check_iff P pp x _ t).mp hacc
            rw [← hck.1]
            exact hacc
    _ = Pr[fun z => z.1 = true ∧ ∃ i : Fin r, s₁ (i, P.chain.preOf pp x t i) = none |
        runH (fsVerify P.chain pp x (some t)) s₁ []] :=
        probEvent_runH_history _ s₁ L₁
          (fun w => w.1 = true ∧ ∃ i : Fin r, s₁ (i, P.chain.preOf pp x t i) = none)
    _ ≤ Pr[fun z => ∃ j c y, replayN j z.2.2 (fsVerify P.chain pp x (some t)) s₁ [] = some (c, y) ∧
          y ∈ {y' | y' = t.2 c.pt.1} | runH (fsVerify P.chain pp x (some t)) s₁ []] :=
        probEvent_mono fun z hz ⟨hacc, i, hi⟩ => by
          have hfin := verify_cache_accept P pp x t s₁ [] z hz hacc i
          obtain ⟨L₀, hL₀, j, c, y, hR, hpt, hy⟩ :=
            exists_replayN_of_new _ s₁ [] z hz _ hi (by rw [hfin]; simp)
          rw [List.nil_append] at hL₀
          rw [hfin] at hy
          obtain rfl := Option.some_injective _ hy
          refine ⟨j, c, t.2 i, by rw [hL₀]; exact hR, ?_⟩
          simp only [Set.mem_setOf_eq, hpt]
    _ ≤ r * (Fintype.card Y : ℝ≥0∞)⁻¹ :=
        probEvent_hit_le _ s₁ r (fsVerify_queryBound P pp x t) _ _ fun c => by
          simp only [Set.mem_setOf_eq]
          rw [probEvent_eq_eq_probOutput, probOutput_uniformSample]

end Game

end CALLA.FS
