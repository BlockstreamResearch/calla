import CALLA.CP.Lookup.Complete
import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable
import VCVio.OracleComp.QueryTracking.RandomOracle.DeferredSampling

/-! # Fresh challenges are uniform (`app:lookup-zk`)

When the points a prover queries are fresh, its run against the lazy random oracle is its run with
the answers drawn up front: the challenges are uniform and independent of everything before, and
the cache afterwards holds them.

- **The sum-check rounds** (`scProve_fresh`): for any strategy, from a cache that holds none of the
  rounds' inputs, the rounds and the final cache are functions of uniform answers `ys`: the
  challenges `ζOf`, the round polynomials `scOf`, the cache `cacheOf`. -/

open OracleComp OracleSpec ENNReal

namespace CALLA.CP

open Hyper

variable {X Y : Type} [DecidableEq X] [SampleableType Y]
  {𝔽 : Type} [Field 𝔽] {μ D : ℕ}

section Defs

variable (P : Strategy 𝔽 μ) (inp : (Fin μ → Option ((Fin (D + 1) → 𝔽) × Option 𝔽)) → X)
  (ζd : Y → 𝔽)

/-- The first `j` challenges read off the answers `ys`. -/
def ζOf (ys : Fin μ → Y) (j : ℕ) : Fin μ → 𝔽 := fun i => if (i : ℕ) < j then ζd (ys i) else 0

/-- The first `j` round polynomials along the answers `ys`. -/
noncomputable def scOf (ys : Fin μ → Y) (j : ℕ) : Fin μ → Fin (D + 1) → 𝔽 :=
  fun i => if (i : ℕ) < j then coeffsOf D (roundsAlong P (fun i => ζd (ys i)) i) else 0

/-- The cache after the first `j` rounds with the answers `ys`. -/
noncomputable def cacheOf (ys : Fin μ → Y) (s : (hSpec X Y).QueryCache) :
    ℕ → (hSpec X Y).QueryCache
  | 0 => s
  | j + 1 => if h : j < μ then
      (cacheOf ys s j).cacheQuery (inp (pfx (scOf P ζd ys (j + 1)) (ζOf ζd ys j) ⟨j, h⟩))
        (ys ⟨j, h⟩)
    else cacheOf ys s j

/-- The cache after the rounds of a transcript: `s` with each round's input holding its answer. -/
noncomputable def cacheFrom (inp : (Fin μ → Option ((Fin (D + 1) → 𝔽) × Option 𝔽)) → X)
    (sc : Fin μ → Fin (D + 1) → 𝔽) (ζ : Fin μ → 𝔽) (ys : Fin μ → Y) (s : (hSpec X Y).QueryCache) :
    ℕ → (hSpec X Y).QueryCache
  | 0 => s
  | j + 1 => if h : j < μ then
      (cacheFrom inp sc ζ ys s j).cacheQuery (inp (pfx sc ζ ⟨j, h⟩)) (ys ⟨j, h⟩)
    else cacheFrom inp sc ζ ys s j

end Defs

section Lemmas

variable (P : Strategy 𝔽 μ) (inp : (Fin μ → Option ((Fin (D + 1) → 𝔽) × Option 𝔽)) → X)
  (ζd : Y → 𝔽)

omit [DecidableEq X] [SampleableType Y] in
theorem ζOf_succ (ys : Fin μ → Y) (j : ℕ) (h : j < μ) :
    ζOf ζd ys (j + 1) = Function.update (ζOf ζd ys j) ⟨j, h⟩ (ζd (ys ⟨j, h⟩)) := by
  funext i
  by_cases hi : i = ⟨j, h⟩
  · subst hi; simp [ζOf]
  · have : (i : ℕ) ≠ j := fun he => hi (Fin.ext he)
    rw [Function.update_of_ne hi]
    by_cases hij : (i : ℕ) < j
    · simp [ζOf, hij, show (i : ℕ) < j + 1 by omega]
    · simp [ζOf, hij, show ¬ (i : ℕ) < j + 1 by omega]

omit [DecidableEq X] [SampleableType Y] in
theorem ζOf_succ_of_ge (ys : Fin μ → Y) (j : ℕ) (h : ¬ j < μ) : ζOf ζd ys (j + 1) = ζOf ζd ys j := by
  funext i
  have := i.isLt
  simp [ζOf, show (i : ℕ) < j by omega, show (i : ℕ) < j + 1 by omega]

omit [DecidableEq X] [SampleableType Y] in
theorem roundsAlong_ζOf (ys : Fin μ → Y) (j : ℕ) (i : Fin μ) (hi : (i : ℕ) ≤ j) :
    roundsAlong P (ζOf ζd ys j) i = roundsAlong P (fun i => ζd (ys i)) i :=
  roundsAlong_congr P _ _ i fun i' hi' => by simp [ζOf, show (i' : ℕ) < j by omega]

omit [DecidableEq X] [SampleableType Y] in
theorem scOf_succ (ys : Fin μ → Y) (j : ℕ) (h : j < μ) :
    scOf P ζd ys (j + 1) = Function.update (scOf P ζd ys j) ⟨j, h⟩
      (coeffsOf D (roundsAlong P (ζOf ζd ys j) ⟨j, h⟩)) := by
  funext i
  by_cases hi : i = ⟨j, h⟩
  · subst hi
    simp only [scOf, Nat.lt_succ_self, ↓reduceIte, Function.update_self]
    rw [roundsAlong_ζOf P ζd ys j ⟨j, h⟩ le_rfl]
  · have : (i : ℕ) ≠ j := fun he => hi (Fin.ext he)
    rw [Function.update_of_ne hi]
    by_cases hij : (i : ℕ) < j
    · simp [scOf, hij, show (i : ℕ) < j + 1 by omega]
    · simp [scOf, hij, show ¬ (i : ℕ) < j + 1 by omega]

omit [DecidableEq X] [SampleableType Y] in
theorem scOf_succ_of_ge (ys : Fin μ → Y) (j : ℕ) (h : ¬ j < μ) :
    scOf (D := D) P ζd ys (j + 1) = scOf P ζd ys j := by
  funext i
  have := i.isLt
  simp [scOf, show (i : ℕ) < j by omega, show (i : ℕ) < j + 1 by omega]

omit [DecidableEq X] [SampleableType Y] in
/-- The first `j` challenges and round polynomials read only the first `j` answers. -/
theorem ζOf_congr {ys ys' : Fin μ → Y} {j : ℕ} (h : ∀ i : Fin μ, (i : ℕ) < j → ys i = ys' i) :
    ζOf ζd ys j = ζOf ζd ys' j := by
  funext i
  by_cases hi : (i : ℕ) < j
  · simp [ζOf, hi, h i hi]
  · simp [ζOf, hi]

omit [DecidableEq X] [SampleableType Y] in
theorem scOf_congr {ys ys' : Fin μ → Y} {j : ℕ} (h : ∀ i : Fin μ, (i : ℕ) < j → ys i = ys' i) :
    scOf (D := D) P ζd ys (j + 1) = scOf P ζd ys' (j + 1) := by
  funext i
  by_cases hi : (i : ℕ) < j + 1
  · simp only [scOf, hi, ↓reduceIte]
    rw [roundsAlong_congr P _ (fun i => ζd (ys' i)) i fun i' hi' => by
      rw [h i' (by omega)]]
  · simp [scOf, hi]

omit [SampleableType Y] in
theorem cacheOf_congr {ys ys' : Fin μ → Y} (s : (hSpec X Y).QueryCache) {j : ℕ}
    (h : ∀ i : Fin μ, (i : ℕ) < j → ys i = ys' i) :
    ∀ i, i ≤ j → cacheOf P inp ζd ys s i = cacheOf P inp ζd ys' s i
  | 0, _ => rfl
  | i + 1, hi => by
    simp only [cacheOf]
    split_ifs with hμ
    · rw [cacheOf_congr s h i (by omega), scOf_congr P ζd (j := i) fun i' hi' => h i' (by omega),
        ζOf_congr ζd (j := i) fun i' hi' => h i' (by omega), h ⟨i, hμ⟩ (by simp; omega)]
    · exact cacheOf_congr s h i (by omega)

omit [SampleableType Y] in
/-- **The cache after `j` rounds** holds the start's entries off the rounds' inputs. -/
theorem cacheOf_apply (ys : Fin μ → Y) (s : (hSpec X Y).QueryCache) (p : X) :
    ∀ j, (∀ i (_ : i < j) (hμ : i < μ),
      p ≠ inp (pfx (scOf P ζd ys (i + 1)) (ζOf ζd ys i) ⟨i, hμ⟩)) →
      cacheOf P inp ζd ys s j p = s p
  | 0, _ => rfl
  | j + 1, hp => by
    simp only [cacheOf]
    split_ifs with hμ
    · rw [QueryCache.cacheQuery_of_ne _ _ (hp j (by omega) hμ)]
      exact cacheOf_apply ys s p j fun i hi hμ' => hp i (by omega) hμ'
    · exact cacheOf_apply ys s p j fun i hi hμ' => hp i (by omega) hμ'

omit [SampleableType Y] in
/-- **The cache after the rounds is read off the transcript.** -/
theorem cacheOf_eq_cacheFrom (ys : Fin μ → Y) (s : (hSpec X Y).QueryCache) :
    ∀ j, j ≤ μ → cacheOf P inp ζd ys s j =
      cacheFrom inp (scOf P ζd ys μ) (ζOf ζd ys μ) ys s j
  | 0, _ => rfl
  | j + 1, hj => by
    simp only [cacheOf, cacheFrom]
    split_ifs with h
    · rw [cacheOf_eq_cacheFrom ys s j (by omega)]
      congr 2
      refine pfx_congr ⟨j, h⟩ (fun i hi => ?_) (fun i hi => ?_)
      · have hi' : (i : ℕ) ≤ j := hi
        simp [scOf, show (i : ℕ) < j + 1 by omega, show (i : ℕ) < μ from i.isLt]
      · have hi' : (i : ℕ) < j := hi
        simp [ζOf, hi', show (i : ℕ) < μ from i.isLt]
    · exact cacheOf_eq_cacheFrom ys s j (by omega)

omit [DecidableEq X] [SampleableType Y] in
theorem ζOf_full (ys : Fin μ → Y) : ζOf ζd ys μ = fun i => ζd (ys i) :=
  funext fun i => by simp [ζOf]

omit [DecidableEq X] [SampleableType Y] in
theorem scOf_full (ys : Fin μ → Y) :
    scOf (D := D) P ζd ys μ = fun i => coeffsOf D (roundsAlong P (fun i => ζd (ys i)) i) :=
  funext fun i => by simp [scOf]

/-- **Fresh rounds have uniform answers** (`app:lookup-zk`): from a cache that holds none of the
rounds' inputs, the first `j` rounds of any strategy, with the cache afterwards, are those of
uniform answers drawn up front. -/
theorem scProve_fresh [Fintype Y] [Nonempty Y] (s : (hSpec X Y).QueryCache)
    (hfresh : ∀ pf, s (inp pf) = none) (hinj : Function.Injective inp) :
    ∀ j, 𝒟[(runRO (scProve P inp ζd j)).run s] =
      𝒟[(fun ys => ((scOf P ζd ys j, ζOf ζd ys j), cacheOf P inp ζd ys s j)) <$>
        ($ᵗ (Fin μ → Y))]
  | 0 => by
    have h0 : (fun ys : Fin μ → Y => ((scOf P ζd ys 0, ζOf ζd ys 0), cacheOf P inp ζd ys s 0)) =
        fun _ => (((fun _ _ => 0 : Fin μ → Fin (D + 1) → 𝔽), (fun _ => 0 : Fin μ → 𝔽)), s) := by
      funext ys
      simp only [cacheOf, Prod.mk.injEq, and_true]
      exact ⟨funext fun i => funext fun e => by simp [scOf], funext fun i => by simp [ζOf]⟩
    classical
    rw [h0]
    simp only [scProve, runRO_pure, StateT.run_pure]
    refine SPMF.ext fun z => ?_
    rw [← probOutput_def, ← probOutput_def, probOutput_map_const, probOutput_pure]
    simp
  | j + 1 => by
    simp only [scProve]
    rw [runRO_bind, StateT.run_bind, evalDist_bind, scProve_fresh s hfresh hinj j, ← evalDist_bind,
      bind_map_left]
    by_cases h : j < μ
    · simp only [dif_pos h]
      set pt : (Fin μ → Y) → X := fun ys =>
        inp (pfx (scOf P ζd ys (j + 1)) (ζOf ζd ys j) ⟨j, h⟩) with hpt
      have hnone : ∀ ys, cacheOf P inp ζd ys s j (pt ys) = none := fun ys => by
        rw [cacheOf_apply P inp ζd ys s (pt ys) j fun i hi hμ he => ?_]
        · exact hfresh _
        · obtain ⟨hij, -⟩ := pfx_inj (hinj he)
          exact absurd (congrArg Fin.val hij) (by simp; omega)
      have hstep : ∀ ys, (runRO (do
          let y ← FS.hashQ (inp (pfx (Function.update (scOf P ζd ys j) ⟨j, h⟩
            (coeffsOf D (roundsAlong P (ζOf ζd ys j) ⟨j, h⟩))) (ζOf ζd ys j) ⟨j, h⟩))
          pure (Function.update (scOf P ζd ys j) ⟨j, h⟩
            (coeffsOf D (roundsAlong P (ζOf ζd ys j) ⟨j, h⟩)),
            Function.update (ζOf ζd ys j) ⟨j, h⟩ (ζd y)))).run (cacheOf P inp ζd ys s j) =
          ($ᵗ Y) >>= fun u => pure ((scOf P ζd ys (j + 1),
            Function.update (ζOf ζd ys j) ⟨j, h⟩ (ζd u)),
            (cacheOf P inp ζd ys s j).cacheQuery (pt ys) u) := fun ys => by
        rw [← scOf_succ P ζd ys j h, runRO_bind, StateT.run_bind,
          FS.runRO_hashQ_none _ _ (hnone ys), bind_map_left]
        simp [runRO_pure, StateT.run_pure]
      simp only [hstep]
      set G : (Fin μ → Y) → ((Fin μ → Fin (D + 1) → 𝔽) × (Fin μ → 𝔽)) × (hSpec X Y).QueryCache :=
        fun ys => ((scOf P ζd ys (j + 1), ζOf ζd ys (j + 1)), cacheOf P inp ζd ys s (j + 1)) with hG
      have hupd : ∀ ys u, G (Function.update ys ⟨j, h⟩ u) =
          ((scOf P ζd ys (j + 1), Function.update (ζOf ζd ys j) ⟨j, h⟩ (ζd u)),
            (cacheOf P inp ζd ys s j).cacheQuery (pt ys) u) := fun ys u => by
        have hag : ∀ i : Fin μ, (i : ℕ) < j → Function.update ys ⟨j, h⟩ u i = ys i := fun i hi =>
          Function.update_of_ne (fun he => by subst he; simp at hi) _ _
        have hsc := scOf_congr (D := D) P ζd hag
        have hζ := ζOf_congr ζd hag
        have hc := cacheOf_congr P inp ζd s hag j le_rfl
        simp only [hG, cacheOf, dif_pos h, ζOf_succ ζd _ j h, hsc, hζ, hc, Function.update_self]
        rw [hsc, hζ]
      simp only [← hupd]
      rw [DeferredSampling.evalDist_bind_comm, evalDist_uniformSample_bind_update_map ⟨j, h⟩ G, map_eq_bind_pure_comp]
      rfl
    · simp only [dif_neg h, runRO_pure, StateT.run_pure]
      rw [map_eq_bind_pure_comp]
      congr 2
      funext ys
      simp only [Function.comp_apply, cacheOf, dif_neg h, scOf_succ_of_ge P ζd ys j h,
        ζOf_succ_of_ge ζd ys j h]

/-- **A fresh challenge query, then fresh rounds**: the challenge's answer and the rounds' answers
are uniform, drawn up front, and the cache afterwards holds them. -/
theorem rounds_fresh [Fintype Y] [Nonempty Y] {C : Type} (lk : Y → C) (chpt : X)
    (rpt : C → (Fin μ → Option ((Fin (D + 1) → 𝔽) × Option 𝔽)) → X) (Pf : C → Strategy 𝔽 μ)
    (ζd : Y → 𝔽) (s : (hSpec X Y).QueryCache) (hch : s chpt = none)
    (hr : ∀ c pf, s (rpt c pf) = none) (hne : ∀ c pf, rpt c pf ≠ chpt)
    (hinj : ∀ c, Function.Injective (rpt c)) :
    𝒟[(runRO (do
        let ylk ← FS.hashQ chpt
        let a ← scProve (Pf (lk ylk)) (rpt (lk ylk)) ζd μ
        pure (ylk, a))).run s] =
      𝒟[do
        let ylk ← $ᵗ Y
        let ys ← $ᵗ (Fin μ → Y)
        pure ((ylk, (scOf (Pf (lk ylk)) ζd ys μ, ζOf ζd ys μ)),
          cacheFrom (rpt (lk ylk)) (scOf (Pf (lk ylk)) ζd ys μ) (ζOf ζd ys μ) ys
            (s.cacheQuery chpt ylk) μ)] := by
  rw [runRO_bind, StateT.run_bind, FS.runRO_hashQ_none _ _ hch, bind_map_left, evalDist_bind,
    evalDist_bind]
  congr 1
  funext ylk
  have hfr : ∀ pf, (s.cacheQuery chpt ylk) (rpt (lk ylk) pf) = none := fun pf => by
    rw [QueryCache.cacheQuery_of_ne _ _ (hne _ pf)]
    exact hr _ pf
  rw [runRO_bind, StateT.run_bind, evalDist_bind,
    scProve_fresh (Pf (lk ylk)) (rpt (lk ylk)) ζd _ hfr (hinj _) μ, ← evalDist_bind, bind_map_left]
  congr 2
  funext ys
  simp only [runRO_pure, StateT.run_pure, cacheOf_eq_cacheFrom _ _ _ ys _ μ le_rfl]

/-- **Fresh rounds, then any continuation**: averaged over the answers drawn up front, with the
cache that holds them. -/
theorem probOutput_rounds_fresh [Fintype Y] [Nonempty Y] {C : Type} (lk : Y → C) (chpt : X)
    (rpt : C → (Fin μ → Option ((Fin (D + 1) → 𝔽) × Option 𝔽)) → X) (Pf : C → Strategy 𝔽 μ)
    (ζd : Y → 𝔽) (s : (hSpec X Y).QueryCache) (hch : s chpt = none)
    (hr : ∀ c pf, s (rpt c pf) = none) (hne : ∀ c pf, rpt c pf ≠ chpt)
    (hinj : ∀ c, Function.Injective (rpt c))
    (K : Y × ((Fin μ → Fin (D + 1) → 𝔽) × (Fin μ → 𝔽)) → RO X Y Bool) :
    Pr[= true | (runRO (FS.hashQ chpt) >>= fun ylk =>
        runRO (scProve (Pf (lk ylk)) (rpt (lk ylk)) ζd μ) >>= fun a => K (ylk, a)).run' s] =
      ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] * ∑' ys, Pr[= ys | ($ᵗ (Fin μ → Y) : ProbComp _)] *
        Pr[= true | (K (ylk, (scOf (Pf (lk ylk)) ζd ys μ, ζOf ζd ys μ))).run'
          (cacheFrom (rpt (lk ylk)) (scOf (Pf (lk ylk)) ζd ys μ) (ζOf ζd ys μ) ys
            (s.cacheQuery chpt ylk) μ)] := by
  have hR : (runRO (FS.hashQ chpt) >>= fun ylk =>
      runRO (scProve (Pf (lk ylk)) (rpt (lk ylk)) ζd μ) >>= fun a => K (ylk, a)) =
      runRO (do
        let ylk ← FS.hashQ chpt
        let a ← scProve (Pf (lk ylk)) (rpt (lk ylk)) ζd μ
        pure (ylk, a)) >>= K := by
    simp only [runRO_bind, runRO_pure, bind_assoc, pure_bind]
  rw [hR, StateT.run'_eq, StateT.run_bind, probOutput_def, evalDist_map, evalDist_bind,
    rounds_fresh lk chpt rpt Pf ζd s hch hr hne hinj, ← evalDist_bind, ← evalDist_map,
    ← probOutput_def]
  simp only [bind_assoc, pure_bind, map_bind]
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun ylk => congrArg _ ?_
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun ys => congrArg _ ?_
  rw [StateT.run'_eq]

end Lemmas

section CacheSize

omit [SampleableType Y] in
/-- **A run with at most `Q` queries to `H` caches at most `Q` new points.** -/
theorem runRO_cache_list [SampleableType Y] {α : Type} (oa : OracleComp (spec X Y) α) :
    ∀ (Q : ℕ), IsQueryBoundP oa IsHQuery Q → ∀ (s : (hSpec X Y).QueryCache) z,
      z ∈ support ((runRO oa).run s) →
        ∃ L : List X, L.length ≤ Q ∧ ∀ p, z.2 p ≠ none → s p ≠ none ∨ p ∈ L := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro Q _ s z hz
    rw [runRO_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨[], by simp, fun p hp => Or.inl hp⟩
  | query_bind t k ih =>
    intro Q hQ s z hz
    rw [isQueryBoundP_query_bind_iff] at hQ
    rw [FS.runRO_query_bind, support_bind, Set.mem_iUnion₂] at hz
    obtain ⟨u, hu, hz⟩ := hz
    rcases t with n | x
    · rw [FS.roImpl_inl_run, support_map] at hu
      obtain ⟨u', -, rfl⟩ := hu
      have hQ' := hQ.2 u'
      simp only [IsHQuery, Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte] at hQ'
      exact ih u' Q hQ' s z hz
    · have hp : IsHQuery (Sum.inr x : ℕ ⊕ X) := rfl
      have h0 : 0 < Q := hQ.1.resolve_left (not_not.mpr hp)
      cases hs : s x with
      | some y =>
        rw [FS.roImpl_inr_run_some x s y hs, support_pure, Set.mem_singleton_iff] at hu
        subst hu
        have hQ' := hQ.2 y
        simp only [hp, ↓reduceIte] at hQ'
        obtain ⟨L, hL, hLp⟩ := ih y (Q - 1) hQ' s z hz
        exact ⟨L, by omega, hLp⟩
      | none =>
        rw [FS.roImpl_inr_run_none x s hs, support_map] at hu
        obtain ⟨y, -, rfl⟩ := hu
        have hQ' := hQ.2 y
        simp only [hp, ↓reduceIte] at hQ'
        obtain ⟨L, hL, hLp⟩ := ih y (Q - 1) hQ' _ z hz
        refine ⟨x :: L, by simp; omega, fun p hpz => ?_⟩
        rcases hLp p hpz with h | h
        · by_cases hpx : p = x
          · exact Or.inr (by simp [hpx])
          · have h' : (s.cacheQuery x y) p ≠ none := h
            rw [QueryCache.cacheQuery_of_ne _ _ hpx] at h'
            exact Or.inl h'
        · exact Or.inr (List.mem_cons_of_mem _ h)

end CacheSize

end CALLA.CP
