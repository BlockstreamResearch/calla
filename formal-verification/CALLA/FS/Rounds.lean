import CALLA.FS.Protocol

/-! # Rounds of hash queries

The Fiat–Shamir prover and verifier query the random oracle `H : Fin r × X → Y` once per round:
round `i` hashes `(i, g i ys)`, where `ys` holds the answers so far (`askRounds`). The round index
is part of the input, so two rounds never hash the same point.

- **Fresh rounds** (`runRO_askRounds_fresh`). If no round's point is cached, the answers are fresh
  uniform values (`sampRounds`, whose law is `ansD`, `probOutput_sampRounds`), and the cache gains
  exactly the rounds' points (`cacheRounds`). This needs `g` causal: the prover evaluates `g i` on
  the answers so far, and the cache entry is at `g i` of the final answers.
- **Cached rounds** (`runRO_askRounds_cached`). If every round's point is cached, the answers are
  the cached values and the cache is unchanged. This is the verifier after an accepted attempt
  (`cacheRounds_self`). -/

open OracleComp OracleSpec ENNReal

namespace CALLA.FS

/-! ## Fresh answers -/

section Fresh

variable {Y : Type} [SampleableType Y] {r : ℕ} [Inhabited Y]

/-- The first `k` rounds with fresh uniform answers. -/
noncomputable def sampRounds : ℕ → ProbComp (Fin r → Y)
  | 0 => pure default
  | k + 1 => do
    let ys ← sampRounds k
    if h : k < r then
      let y ← $ᵗ Y
      pure (Function.update ys ⟨k, h⟩ y)
    else pure ys

/-- Independent uniform answers, one per round. -/
noncomputable def ansD [Fintype Y] [Nonempty Y] : PMF (Fin r → Y) :=
  pmfPi fun _ => PMF.uniformOfFintype Y

omit [SampleableType Y] [Inhabited Y] in
/-- **Dropping the first answer** of uniform answers leaves uniform answers. -/
theorem ansD_map_tail [Fintype Y] [Nonempty Y] :
    (ansD : PMF (Fin (r + 1) → Y)).map Fin.tail = ansD := by
  rw [ansD, pmfPi, PMF.map_bind]
  have h : ∀ y : Y, ((pmfPi (Fin.tail fun _ : Fin (r + 1) => PMF.uniformOfFintype Y)).map
      fun w => (Fin.cons y w : Fin (r + 1) → Y)).map Fin.tail =
      pmfPi (Fin.tail fun _ : Fin (r + 1) => PMF.uniformOfFintype Y) := by
    intro y
    rw [PMF.map_comp]
    exact (congrArg (PMF.map · _) (funext fun w => Fin.tail_cons (α := fun _ => Y) y w)).trans
      (PMF.map_id _)
  simp only [h, PMF.bind_const]
  rfl

private theorem probOutput_sampRounds_aux [Fintype Y] [hY : DecidableEq Y] :
    ∀ k, k ≤ r → ∀ ys : Fin r → Y,
    Pr[= ys | sampRounds k] =
      if ∀ j : Fin r, k ≤ (j : ℕ) → ys j = default then ((Fintype.card Y : ℝ≥0∞)⁻¹) ^ k
      else 0
  | 0, _, ys => by
    simp only [sampRounds, probOutput_pure, pow_zero]
    by_cases h : ys = default
    · rw [if_pos h, if_pos fun j _ => by rw [h]; rfl]
    · rw [if_neg h, if_neg fun hc => h (funext fun j => hc j (Nat.zero_le _))]
  | k + 1, hk, ys => by
    have hk' : k < r := by omega
    set i : Fin r := ⟨k, hk'⟩ with hi
    have ih := probOutput_sampRounds_aux k (by omega)
    simp only [sampRounds, dif_pos hk']
    rw [probOutput_bind_eq_tsum, tsum_eq_single (Function.update ys i default)]
    · rw [probOutput_bind_eq_tsum, tsum_eq_single (ys i)]
      · rw [probOutput_pure, if_pos (by rw [Function.update_idem, Function.update_eq_self]),
          mul_one, probOutput_uniformSample, ih]
        have hc : (∀ j : Fin r, k ≤ (j : ℕ) → Function.update ys i default j = default) ↔
            ∀ j : Fin r, k + 1 ≤ (j : ℕ) → ys j = default := by
          constructor
          · intro h j hj
            have hne : j ≠ i := fun e => by rw [e] at hj; simp [hi] at hj
            simpa [Function.update_of_ne hne] using h j (by omega)
          · intro h j hj
            by_cases hji : j = i
            · rw [hji, Function.update_self]
            · rw [Function.update_of_ne hji]
              exact h j (by
                have : (j : ℕ) ≠ k := fun e => hji (Fin.ext e)
                omega)
        by_cases h : ∀ j : Fin r, k + 1 ≤ (j : ℕ) → ys j = default
        · rw [if_pos (hc.mpr h), if_pos h, pow_succ]
        · rw [if_neg (fun h' => h (hc.mp h')), if_neg h, zero_mul]
      · intro u hu
        rw [probOutput_pure, if_neg fun h => hu (by
          have := congrFun h i
          rw [Function.update_self] at this
          exact this.symm), mul_zero]
    · intro v hv
      by_cases hvs : ∀ j, j ≠ i → v j = ys j
      · have hvi : v i ≠ default := fun h => hv (funext fun j => by
          by_cases hji : j = i
          · rw [hji, h, Function.update_self]
          · rw [Function.update_of_ne hji, hvs j hji])
        rw [ih, if_neg fun h => hvi (h i (by simp [hi])), zero_mul]
      · push Not at hvs
        obtain ⟨j, hji, hj⟩ := hvs
        rw [probOutput_bind_eq_tsum]
        refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.mpr fun u => ?_)
        rw [probOutput_pure, if_neg fun h => hj (by rw [h, Function.update_of_ne hji]), mul_zero]

/-- The fresh answers of all `r` rounds have the law `ansD`. -/
theorem probOutput_sampRounds [Fintype Y] [Nonempty Y] (ys : Fin r → Y) :
    Pr[= ys | sampRounds r] = ansD ys := by
  rw [probOutput_sampRounds_aux (hY := Classical.decEq Y) r le_rfl ys]
  rw [if_pos fun (j : Fin r) (hj : r ≤ (j : ℕ)) => absurd j.2 (by omega), ansD, pmfPi_apply]
  simp [PMF.uniformOfFintype_apply]

end Fresh

variable {X Y : Type} [DecidableEq X] [SampleableType Y]

/-! ## One query -/

/-- A query to `H` at `z`. -/
noncomputable def hashQ (z : X) : OracleComp (spec X Y) Y := (hSpec X Y).query z

theorem runRO_hashQ (z : X) : runRO (hashQ (Y := Y) z) = randomOracle z := by
  unfold runRO roImpl hashQ
  simp

/-- A cached point is answered from the cache. -/
theorem runRO_hashQ_some (z : X) (s : (hSpec X Y).QueryCache) (y : Y) (h : s z = some y) :
    (runRO (hashQ (Y := Y) z)).run s = pure (y, s) := by
  rw [runRO_hashQ]
  exact QueryImpl.withCaching_run_some _ h

/-- An uncached point gets a fresh uniform answer, which is cached. -/
theorem runRO_hashQ_none (z : X) (s : (hSpec X Y).QueryCache) (h : s z = none) :
    (runRO (hashQ (Y := Y) z)).run s = (fun u => (u, s.cacheQuery z u)) <$> ($ᵗ Y) := by
  rw [runRO_hashQ]
  exact QueryImpl.withCaching_run_none _ h

/-! ## Rounds -/

variable {r : ℕ} [Inhabited Y]

/-- The first `k` rounds, from the answers `default`: round `i` queries `H` at `(i, g i ys)`, with
`ys` the answers so far, and stores the answer. -/
noncomputable def askRounds (g : Fin r → (Fin r → Y) → X) :
    ℕ → OracleComp (spec (Fin r × X) Y) (Fin r → Y)
  | 0 => pure default
  | k + 1 => do
    let ys ← askRounds g k
    if h : k < r then
      let y ← hashQ (⟨k, h⟩, g ⟨k, h⟩ ys)
      pure (Function.update ys ⟨k, h⟩ y)
    else pure ys

/-- The cache `s` after the first `k` rounds with the answers `ys`. -/
def cacheRounds (s : (hSpec (Fin r × X) Y).QueryCache) (g : Fin r → (Fin r → Y) → X) :
    ℕ → (Fin r → Y) → (hSpec (Fin r × X) Y).QueryCache
  | 0, _ => s
  | k + 1, ys =>
    if h : k < r then (cacheRounds s g k ys).cacheQuery (⟨k, h⟩, g ⟨k, h⟩ ys) (ys ⟨k, h⟩)
    else cacheRounds s g k ys

variable (s : (hSpec (Fin r × X) Y).QueryCache) (g : Fin r → (Fin r → Y) → X)

omit [SampleableType Y] [Inhabited Y] in
/-- The cache after `k` rounds reads only the answers of those rounds. -/
theorem cacheRounds_congr (hg : Causal g) :
    ∀ (k : ℕ) (ys ys' : Fin r → Y), (∀ j : Fin r, (j : ℕ) < k → ys j = ys' j) →
      cacheRounds s g k ys = cacheRounds s g k ys'
  | 0, _, _, _ => rfl
  | k + 1, ys, ys', h => by
    have ih := cacheRounds_congr hg k ys ys' fun j hj => h j (by omega)
    by_cases hk : k < r
    · simp only [cacheRounds, dif_pos hk, ih]
      rw [hg ⟨k, hk⟩ ys ys' fun j hj => h j (by simp only [Fin.lt_def] at hj; omega),
        h ⟨k, hk⟩ (by simp)]
    · simp only [cacheRounds, dif_neg hk, ih]

omit [SampleableType Y] [Inhabited Y] in
/-- Rounds `< k` leave the points of later rounds alone. -/
theorem cacheRounds_of_le (ys : Fin r → Y) :
    ∀ (k : ℕ) (z : Fin r × X), k ≤ (z.1 : ℕ) → cacheRounds s g k ys z = s z
  | 0, _, _ => rfl
  | k + 1, z, hz => by
    by_cases hk : k < r
    · simp only [cacheRounds, dif_pos hk]
      rw [QueryCache.cacheQuery_of_ne _ _ fun h => by rw [h] at hz; simp at hz,
        cacheRounds_of_le ys k z (by omega)]
    · simp only [cacheRounds, dif_neg hk]
      exact cacheRounds_of_le ys k z (by omega)

omit [SampleableType Y] [Inhabited Y] in
/-- The rounds change no other point. -/
theorem cacheRounds_of_forall_ne (ys : Fin r → Y) (z : Fin r × X)
    (h : ∀ i : Fin r, z ≠ (i, g i ys)) : ∀ k, cacheRounds s g k ys z = s z
  | 0 => rfl
  | k + 1 => by
    by_cases hk : k < r
    · simp only [cacheRounds, dif_pos hk]
      rw [QueryCache.cacheQuery_of_ne _ _ (h ⟨k, hk⟩), cacheRounds_of_forall_ne ys z h k]
    · simp only [cacheRounds, dif_neg hk]
      exact cacheRounds_of_forall_ne ys z h k

omit [SampleableType Y] [Inhabited Y] in
theorem cacheRounds_self_lt (ys : Fin r → Y) (i : Fin r) :
    ∀ k, (i : ℕ) < k → cacheRounds s g k ys (i, g i ys) = some (ys i)
  | 0, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, hi => by
    by_cases hk : k < r
    · simp only [cacheRounds, dif_pos hk]
      by_cases hik : (i : ℕ) = k
      · have : i = ⟨k, hk⟩ := Fin.ext hik
        subst this
        exact QueryCache.cacheQuery_self _ _ _
      · rw [QueryCache.cacheQuery_of_ne _ _ fun h => hik (by
          have := congrArg (fun p : Fin r × X => (p.1 : ℕ)) h
          simpa using this)]
        exact cacheRounds_self_lt ys i k (by omega)
    · simp only [cacheRounds, dif_neg hk]
      exact cacheRounds_self_lt ys i k (by omega)

omit [SampleableType Y] [Inhabited Y] in
/-- After all rounds, round `i`'s point holds its answer. -/
theorem cacheRounds_self (ys : Fin r → Y) (i : Fin r) :
    cacheRounds s g r ys (i, g i ys) = some (ys i) :=
  cacheRounds_self_lt s g ys i r i.2

/-- **Fresh rounds**: if no round's point is cached, the answers are fresh and uniform, and the
cache gains the rounds' points. -/
theorem runRO_askRounds_fresh (hg : Causal g) (hs : ∀ i ys, s (i, g i ys) = none) :
    ∀ k, (runRO (askRounds g k)).run s = (fun ys => (ys, cacheRounds s g k ys)) <$> sampRounds k
  | 0 => by simp [askRounds, sampRounds, cacheRounds, runRO_pure]
  | k + 1 => by
    have ih := runRO_askRounds_fresh hg hs k
    by_cases hk : k < r
    · simp only [askRounds, sampRounds, dif_pos hk, runRO_bind, runRO_pure, StateT.run_bind]
      rw [ih, map_bind, bind_map_left]
      refine bind_congr fun ys => ?_
      dsimp only
      rw [runRO_hashQ_none _ _ (by rw [cacheRounds_of_le s g ys k _ le_rfl]; exact hs _ _)]
      simp only [bind_map_left, map_bind, StateT.run_pure, map_pure]
      refine bind_congr fun u => ?_
      congr 2
      simp only [cacheRounds, dif_pos hk, Function.update_self]
      rw [cacheRounds_congr s g hg k (Function.update ys ⟨k, hk⟩ u) ys fun j hj =>
          Function.update_of_ne (fun h => by rw [h] at hj; simp at hj) _ _,
        hg ⟨k, hk⟩ (Function.update ys ⟨k, hk⟩ u) ys fun j hj =>
          Function.update_of_ne (fun h => by rw [h] at hj; simp at hj) _ _]
    · simp only [askRounds, sampRounds, dif_neg hk, runRO_bind, runRO_pure, StateT.run_bind]
      rw [ih, map_bind, bind_map_left]
      refine bind_congr fun ys => ?_
      simp [cacheRounds, dif_neg hk]

/-- **Cached rounds**: if round `i`'s point `z i` holds `ys₀ i` for every `i`, the answers are `ys₀`
and the cache is unchanged. -/
theorem runRO_askRounds_cached (z : Fin r → X) (ys₀ : Fin r → Y)
    (hs : ∀ i, s (i, z i) = some (ys₀ i)) :
    (runRO (askRounds (fun i _ => z i) r)).run s = pure (ys₀, s) := by
  have key : ∀ k, (runRO (askRounds (fun i _ => z i) k)).run s =
      pure (fun (j : Fin r) => if (j : ℕ) < k then ys₀ j else default, s) := by
    intro k
    induction k with
    | zero => simp [askRounds, runRO_pure]
    | succ k ih =>
      by_cases hk : k < r
      · simp only [askRounds, dif_pos hk, runRO_bind, runRO_pure, StateT.run_bind]
        rw [ih, pure_bind, runRO_hashQ_some _ _ _ (hs _), pure_bind, StateT.run_pure]
        congr 2
        funext j
        by_cases hj : j = ⟨k, hk⟩
        · subst hj; simp
        · rw [Function.update_of_ne hj]
          have : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
          by_cases hjk : (j : ℕ) < k
          · simp [hjk, show (j : ℕ) < k + 1 by omega]
          · simp [hjk, show ¬ (j : ℕ) < k + 1 by omega]
      · simp only [askRounds, dif_neg hk, runRO_bind, runRO_pure, StateT.run_bind]
        rw [ih, pure_bind, StateT.run_pure]
        congr 2
        funext j
        have := j.2
        simp [show (j : ℕ) < k by omega, show (j : ℕ) < k + 1 by omega]
  rw [key]
  congr 2
  funext j
  simp [j.2]

/-! ## Attempts against a cache

The first messages of the cached points (`RootsIn`) decide whether an attempt's rounds are fresh:
an attempt whose first message is new meets no cached point (`fresh_of_not_mem`), and afterwards
its first message is among the cached ones (`rootsIn_cacheRounds`). -/

section Attempts

variable {PP Stmt Wit Coin Tr X₀ : Type} (P : FSProt PP Stmt Wit Coin Tr X X₀ Y r)
  (pp : PP) (x : Stmt) (w : Wit)

omit [DecidableEq X] [SampleableType Y] [Inhabited Y] in
/-- Every cached point's first message lies in `S`. -/
def FSProt.RootsIn (s : (hSpec (Fin r × X) Y).QueryCache) (S : Finset X₀) : Prop :=
  ∀ z y, s z = some y → P.root z.2 ∈ S

omit [DecidableEq X] [SampleableType Y] [Inhabited Y] in
/-- An attempt whose first message is not in `S` meets no cached point. -/
theorem FSProt.fresh_of_not_mem {s : (hSpec (Fin r × X) Y).QueryCache} {S : Finset X₀}
    (hs : P.RootsIn s S) (c : Coin) (hc : P.first pp x w c ∉ S) :
    ∀ i ys, s (i, P.pre pp x w c i ys) = none := by
  intro i ys
  cases h : s (i, P.pre pp x w c i ys) with
  | none => rfl
  | some y =>
    exact absurd (by simpa [P.root_pre] using hs _ y h) hc

omit [SampleableType Y] [Inhabited Y] in
/-- After an attempt, the cached roots gain its first message. -/
theorem FSProt.rootsIn_cacheRounds [DecidableEq X₀] {s : (hSpec (Fin r × X) Y).QueryCache}
    {S : Finset X₀}
    (hs : P.RootsIn s S) (c : Coin) (ys : Fin r → Y) :
    P.RootsIn (cacheRounds s (P.pre pp x w c) r ys) (insert (P.first pp x w c) S) := by
  intro z y hz
  by_cases h : ∃ i : Fin r, z = (i, P.pre pp x w c i ys)
  · obtain ⟨i, rfl⟩ := h
    rw [P.root_pre]
    exact Finset.mem_insert_self _ _
  · push Not at h
    rw [cacheRounds_of_forall_ne s _ ys z h r] at hz
    exact Finset.mem_insert_of_mem (hs z y hz)

end Attempts

end CALLA.FS
