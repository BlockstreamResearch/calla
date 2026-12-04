import CALLA.FS.ZK
import CALLA.FS.Complete

/-! # Hop A: the real prover on fresh tapes

The real prover's attempts query `H` round by round. On a **fresh** tape (`FSProt.FreshT`) its
answers are fresh: the attempts' first messages avoid the first messages `S` of the points already
cached, and each other. Rounds never share a point, so nothing an attempt queries is cached
before.

- **`fsLoop_fresh_eq`**: on a fresh tape, the prover's run is the ideal run (`FSProt.idealRunC`).
  The ideal run draws fresh answers for every attempt, writes every run attempt's points, and
  returns the first accepted view, the aborted attempts' first messages, and the cache.
- **`idealRunC_cache`**: the ideal run's final cache is the cache programmed with the accepted
  view (`programC`), except at the aborted attempts' first messages, where the programmed cache is
  empty. Hop B (`FS/ZKProof.lean`) uses this with `runRO_agree_le`. -/

open OracleComp OracleSpec ENNReal

namespace CALLA.FS

variable {PP Stmt Wit Coin Tr X X₀ Y : Type} {r : ℕ} [DecidableEq X] [SampleableType Y]
  [Inhabited Y] [DecidableEq X₀] (P : FSProt PP Stmt Wit Coin Tr X X₀ Y r)
  (pp : PP) (x : Stmt) (w : Wit)

omit [DecidableEq X] [SampleableType Y] [Inhabited Y] in
/-- A tape is fresh for `S`: its attempts' first messages avoid `S` and each other. -/
def FSProt.FreshT : (T : ℕ) → Finset X₀ → (Fin T → Coin) → Prop
  | 0, _, _ => True
  | T + 1, S, t =>
    P.first pp x w (t 0) ∉ S ∧ FreshT T (insert (P.first pp x w (t 0)) S) (Fin.tail t)

/-- **The ideal run** over the tape `t` from the cache `s`: fresh answers for every attempt, with
the attempt's points written. It returns the first accepted view, the aborted attempts' first
messages, and the cache. -/
noncomputable def FSProt.idealRunC : (T : ℕ) → (Fin T → Coin) → (hSpec (Fin r × X) Y).QueryCache →
    ProbComp (Option (Tr × (Fin r → Y)) × List X₀ × (hSpec (Fin r × X) Y).QueryCache)
  | 0, _, s => pure (none, [], s)
  | T + 1, t, s => do
    let ys ← sampRounds r
    match P.attempt pp x w (t 0) ys with
    | some tr => pure (some (tr, ys), [], cacheRounds s (P.pre pp x w (t 0)) r ys)
    | none => do
      let q ← idealRunC T (Fin.tail t) (cacheRounds s (P.pre pp x w (t 0)) r ys)
      pure (q.1, P.first pp x w (t 0) :: q.2.1, q.2.2)

/-- **On a fresh tape, the prover's run is the ideal run.** -/
theorem FSProt.fsLoop_fresh_eq : ∀ (T : ℕ) (t : Fin T → Coin)
    (s : (hSpec (Fin r × X) Y).QueryCache) (S : Finset X₀), P.RootsIn s S →
    P.FreshT pp x w T S t →
    (runRO (fsLoop P pp x w T t)).run s =
      (fun q => (q.1.map Prod.fst, q.2.2)) <$> P.idealRunC pp x w T t s
  | 0, t, s, S, _, _ => by simp [fsLoop, FSProt.idealRunC, runRO_pure]
  | T + 1, t, s, S, hs, hf => by
    obtain ⟨h0, hf'⟩ := hf
    have hfr := P.fresh_of_not_mem pp x w hs (t 0) h0
    simp only [fsLoop, FSProt.idealRunC]
    rw [runRO_bind, StateT.run_bind, runRO_askRounds_fresh s _ (P.pre_causal pp x w (t 0)) hfr r,
      bind_map_left, map_bind]
    refine bind_congr fun ys => ?_
    cases h : P.attempt pp x w (t 0) ys with
    | some tr => simp [runRO_pure]
    | none =>
      simp only
      rw [fsLoop_fresh_eq T (Fin.tail t) _ _ (P.rootsIn_cacheRounds pp x w hs (t 0) ys) hf']
      simp

omit [SampleableType Y] [Inhabited Y] in
/-- The cache after all rounds, pointwise. -/
theorem cacheRounds_apply (s : (hSpec (Fin r × X) Y).QueryCache) (g : Fin r → (Fin r → Y) → X)
    (ys : Fin r → Y) (z : Fin r × X) :
    cacheRounds s g r ys z = if z.2 = g z.1 ys then some (ys z.1) else s z := by
  split_ifs with h
  · obtain ⟨i, x'⟩ := z
    simp only at h
    subst h
    exact cacheRounds_self s g ys i
  · exact cacheRounds_of_forall_ne s g ys z (fun i e => h (by subst e; rfl)) r

omit [SampleableType Y] [Inhabited Y] [DecidableEq X₀] in
theorem FSProt.programC_some (s : (hSpec (Fin r × X) Y).QueryCache) (tr : Tr) (ys : Fin r → Y)
    (z : Fin r × X) :
    P.programC s pp x (some (tr, ys)) z =
      if z.2 = P.preOf pp x tr z.1 then some (ys z.1) else s z :=
  rfl

omit [SampleableType Y] [Inhabited Y] [DecidableEq X₀] in
theorem FSProt.programC_none (s : (hSpec (Fin r × X) Y).QueryCache) :
    P.programC s pp x none = s := rfl

/-- **The ideal run's cache.** Outside the aborted attempts' first messages it is the cache
programmed with the accepted view; at them, the programmed cache is empty. The aborted first
messages avoid `S`, and so do the accepted view's points. -/
theorem FSProt.idealRunC_cache : ∀ (T : ℕ) (t : Fin T → Coin)
    (s : (hSpec (Fin r × X) Y).QueryCache) (S : Finset X₀), P.RootsIn s S →
    P.FreshT pp x w T S t → ∀ q ∈ support (P.idealRunC pp x w T t s),
      (∀ z, P.root z.2 ∉ q.2.1 → q.2.2 z = P.programC s pp x q.1 z) ∧
      (∀ z, P.root z.2 ∈ q.2.1 → P.programC s pp x q.1 z = none) ∧
      (∀ r₀ ∈ q.2.1, r₀ ∉ S) ∧
      (∀ tr ys, q.1 = some (tr, ys) → ∀ i, P.root (P.preOf pp x tr i) ∉ S)
  | 0, t, s, S, _, _, q, hq => by
    simp only [FSProt.idealRunC, support_pure, Set.mem_singleton_iff] at hq
    subst hq
    refine ⟨fun z _ => rfl, fun z hz => by simp at hz, fun r₀ hr => by simp at hr,
      fun tr ys h => by simp at h⟩
  | T + 1, t, s, S, hs, hf, q, hq => by
    obtain ⟨h0, hf'⟩ := hf
    simp only [FSProt.idealRunC, support_bind, Set.mem_iUnion₂] at hq
    obtain ⟨ys, -, hq⟩ := hq
    cases h : P.attempt pp x w (t 0) ys with
    | some tr =>
      rw [h] at hq
      simp only [support_pure, Set.mem_singleton_iff] at hq
      subst hq
      have hpre := P.preOf_attempt pp x w (t 0) ys tr h
      refine ⟨fun z _ => ?_, fun z hz => by simp at hz, fun r₀ hr => by simp at hr,
        fun tr' ys' e i => ?_⟩
      · simp only [FSProt.programC_some, cacheRounds_apply, hpre]
      · simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        rw [hpre, P.root_pre]
        exact h0
    | none =>
      rw [h] at hq
      simp only [support_bind, Set.mem_iUnion₂, support_pure, Set.mem_singleton_iff] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      set c₀ := P.first pp x w (t 0)
      set s' := cacheRounds s (P.pre pp x w (t 0)) r ys
      obtain ⟨ha, hb, hc, hd⟩ := idealRunC_cache T (Fin.tail t) s' (insert c₀ S)
        (P.rootsIn_cacheRounds pp x w hs (t 0) ys) hf' q' hq'
      -- `s'` differs from `s` only at points with root `c₀`.
      have hs's : ∀ z, P.root z.2 ≠ c₀ → s' z = s z := fun z hz => by
        simp only [s', cacheRounds_apply]
        rw [if_neg]
        intro e
        apply hz
        rw [e, P.root_pre]
      -- Off the accepted view's points, both programmed caches are the underlying caches.
      have hprog : ∀ z, P.root z.2 ≠ c₀ →
          P.programC s' pp x q'.1 z = P.programC s pp x q'.1 z := by
        intro z hz
        rcases ho : q'.1 with _ | ⟨tr', ys'⟩
        · simp only [FSProt.programC_none]; exact hs's z hz
        · simp only [FSProt.programC_some]
          split_ifs
          · rfl
          · exact hs's z hz
      refine ⟨fun z hz => ?_, fun z hz => ?_, fun r₀ hr => ?_, fun tr' ys' e i => ?_⟩
      · have hz₀ : P.root z.2 ≠ c₀ := fun e => hz (by simp [e])
        have hz' : P.root z.2 ∉ q'.2.1 := fun e => hz (by simp [e])
        rw [ha z hz', hprog z hz₀]
      · -- `z` is not a point of the accepted view, and `s` has nothing there.
        have hnotpt : P.programC s pp x q'.1 z = s z := by
          rcases ho : q'.1 with _ | ⟨tr', ys'⟩
          · rfl
          · rw [FSProt.programC_some]
            rw [if_neg]
            intro e
            have hroot : P.root z.2 ∉ insert c₀ S := by rw [e]; exact hd tr' ys' ho z.1
            rcases List.mem_cons.mp hz with h1 | h1
            · exact hroot (by rw [h1]; exact Finset.mem_insert_self _ _)
            · have := hb z h1
              rw [ho, FSProt.programC_some, if_pos e] at this
              exact Option.some_ne_none _ this
        rw [hnotpt]
        cases hsz : s z with
        | none => rfl
        | some y =>
          have hS := hs z y hsz
          rcases List.mem_cons.mp hz with h1 | h1
          · exact absurd (h1 ▸ hS) h0
          · exact absurd (Finset.mem_insert_of_mem hS) (hc _ h1)
      · rcases List.mem_cons.mp hr with h1 | h1
        · rw [h1]; exact h0
        · exact fun hm => hc r₀ h1 (Finset.mem_insert_of_mem hm)
      · exact fun hm => hd tr' ys' e i (Finset.mem_insert_of_mem hm)

/-! ## The law of the ideal run, and the fresh tapes -/

omit [DecidableEq X₀] in
/-- **Over the tape, the ideal run has the law of the ideal loop** of `attD`, for any function of
the view and the aborted first messages. -/
theorem FSProt.idealRunC_law [Fintype Y] [Nonempty Y] :
    ∀ (T : ℕ) (s : (hSpec (Fin r × X) Y).QueryCache)
      (F : Option (Tr × (Fin r → Y)) × List X₀ → ℝ≥0∞),
      ∑' t, pmfPi (fun _ : Fin T => P.coinD) t *
          ∑' q, Pr[= q | P.idealRunC pp x w T t s] * F (q.1, q.2.1) =
        ∑' p, idealLoop (P.attD pp x w) T p * F p
  | 0, s, F => by
    simp only [FSProt.idealRunC, idealLoop, tsum_probOutput_pure_mul, tsum_pmf_pure_mul]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | T + 1, s, F => by
    rw [show pmfPi (fun _ : Fin (T + 1) => P.coinD) = P.coinD.bind fun c =>
        (pmfPi fun _ : Fin T => P.coinD).map (fun t => (Fin.cons c t : Fin (T + 1) → Coin))
        from rfl, tsum_bind_mul, idealLoop, tsum_bind_mul, FSProt.attD, tsum_bind_mul]
    refine tsum_congr fun c => ?_
    congr 1
    rw [tsum_map_mul, tsum_map_mul]
    simp only [FSProt.idealRunC, Fin.cons_zero, Fin.tail_cons, tsum_probOutput_bind_mul,
      probOutput_sampRounds]
    rw [tsum_mul_tsum_comm]
    refine tsum_congr fun ys => ?_
    congr 1
    cases h : P.attempt pp x w c ys with
    | some tr =>
      simp only [Option.map_some, tsum_probOutput_pure_mul, tsum_pmf_pure_mul]
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    | none =>
      simp only [Option.map_none, tsum_probOutput_bind_mul, tsum_probOutput_pure_mul]
      rw [tsum_map_mul]
      exact idealRunC_law T _ fun p => F (p.1, P.first pp x w c :: p.2)

omit [DecidableEq X] [SampleableType Y] [Inhabited Y] in
open Classical in
/-- **The non-fresh tapes are rare**: they have probability at most `(T·n + C(T,2))·γ` when the
cached first messages are at most `n`. -/
theorem FSProt.tape_not_fresh_le (γ : ℝ≥0∞) (hγ : ∀ z, (P.coinD.map (P.first pp x w)) z ≤ γ) :
    ∀ (T n : ℕ) (S : Finset X₀), S.card ≤ n →
      ∑' t, pmfPi (fun _ : Fin T => P.coinD) t *
          (if P.FreshT pp x w T S t then 0 else 1) ≤ ((T * n + T.choose 2 : ℕ) : ℝ≥0∞) * γ
  | 0, n, S, _ => by simp [FSProt.FreshT]
  | T + 1, n, S, hS => by
    classical
    rw [show pmfPi (fun _ : Fin (T + 1) => P.coinD) = P.coinD.bind fun c =>
        (pmfPi fun _ : Fin T => P.coinD).map (fun t => (Fin.cons c t : Fin (T + 1) → Coin))
        from rfl, tsum_bind_mul]
    have hstep : ∀ c, ∑' t, ((pmfPi fun _ : Fin T => P.coinD).map
        (fun t => (Fin.cons c t : Fin (T + 1) → Coin))) t *
          (if P.FreshT pp x w (T + 1) S t then 0 else 1) ≤
        (if P.first pp x w c ∈ S then 1 else 0) +
          ∑' t, pmfPi (fun _ : Fin T => P.coinD) t *
            (if P.FreshT pp x w T (insert (P.first pp x w c) S) t then 0 else 1) := by
      intro c
      rw [tsum_map_mul]
      by_cases hc : P.first pp x w c ∈ S
      · rw [if_pos hc]
        calc _ ≤ ∑' t, pmfPi (fun _ : Fin T => P.coinD) t * 1 :=
              ENNReal.tsum_le_tsum fun t => mul_le_mul_right (by split_ifs <;> simp) _
          _ = 1 := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          _ ≤ _ := le_self_add
      · rw [if_neg hc, zero_add]
        refine ENNReal.tsum_le_tsum fun t => mul_le_mul_right ?_ _
        simp only [FSProt.FreshT, Fin.cons_zero, Fin.tail_cons, hc, not_false_eq_true, true_and,
          le_refl]
    have hN : n + (T * (n + 1) + T.choose 2) = (T + 1) * n + (T + 1).choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    calc _ ≤ ∑' c, P.coinD c * ((if P.first pp x w c ∈ S then 1 else 0) +
            ((T * (n + 1) + T.choose 2 : ℕ) : ℝ≥0∞) * γ) :=
          ENNReal.tsum_le_tsum fun c => mul_le_mul_right ((hstep c).trans (add_le_add le_rfl
            (tape_not_fresh_le γ hγ T (n + 1) (insert (P.first pp x w c) S)
              ((Finset.card_insert_le _ _).trans (by omega))))) _
      _ = ∑' c, P.coinD c * (if P.first pp x w c ∈ S then 1 else 0) +
            ((T * (n + 1) + T.choose 2 : ℕ) : ℝ≥0∞) * γ := by
          simp_rw [mul_add]
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ n * γ + ((T * (n + 1) + T.choose 2 : ℕ) : ℝ≥0∞) * γ := by
          gcongr
          exact (P.tsum_first_mem_le pp x w γ hγ S).trans (by gcongr)
      _ = _ := by rw [← hN]; push_cast; ring

end CALLA.FS
