import CALLA.CP.Lookup.Prot

/-! # Completeness of the lookup argument (`thm:lookup`, `app:lookup-zk`)

The honest prover is the completeness game of the commit-then-prove LNP22 with three choosers:
the statement and witness, then the lookup coins (`luChB`), then the lookup rounds (`luChC`),
which query `H` at outer points only (`within_luChC`). Its verifier recomputes the outer
challenges from the cache the prover left (`scProve_cache`, `askAll_cached`), the honest
messages pass the sum-check and the final check (`hyper_complete`), so it accepts exactly when
LNP22's verifier does: the completeness error is that of the commit-then-prove LNP22. -/

namespace CALLA.CP

open Hyper LNP22 MvPolynomial OracleComp OracleSpec ENNReal

variable {X Y : Type} [DecidableEq X] [SampleableType Y]

/-! ## Queries only at outer points -/

section Within

omit [DecidableEq X] [SampleableType Y] in
theorem within_liftComp {α : Type} (oa : ProbComp α) (D : Set X) :
    Within (liftComp oa (spec X Y)) D := by
  classical
  exact IsQueryBoundP.liftComp_subSpec (p := fun _ => False) (fun t => by simp)
    (isQueryBoundP_false oa)

omit [DecidableEq X] [SampleableType Y] in
theorem within_pure {α : Type} (a : α) (D : Set X) :
    Within (pure a : OracleComp (spec X Y) α) D := by
  classical
  exact isQueryBoundP_pure _ _ _

omit [DecidableEq X] [SampleableType Y] in
theorem within_bind {α β : Type} {oa : OracleComp (spec X Y) α} {ob : α → OracleComp (spec X Y) β}
    {D : Set X} (h : Within oa D) (h' : ∀ a, Within (ob a) D) : Within (oa >>= ob) D := by
  classical
  unfold Within at *
  simpa using isQueryBoundP_bind h fun a _ => h' a

omit [DecidableEq X] [SampleableType Y] in
theorem within_hashQ {D : Set X} {x : X} (hx : x ∈ D) :
    Within (FS.hashQ (Y := Y) x) D := by
  classical
  unfold Within
  rw [show FS.hashQ (Y := Y) x = (FS.hashQ x >>= pure) from (bind_pure _).symm]
  refine (isQueryBoundP_query_bind_iff (spec := spec X Y) _ _ _ _).mpr ⟨Or.inl ?_, fun _ =>
    isQueryBoundP_pure _ _ _⟩
  rintro ⟨x', hx', h⟩
  cases h
  exact absurd hx hx'

omit [DecidableEq X] [SampleableType Y] in
theorem within_scProve {𝔽 : Type} [Field 𝔽] {μ D : ℕ} (P : Strategy 𝔽 μ)
    (inp : (Fin μ → Option ((Fin (D + 1) → 𝔽) × Option 𝔽)) → X) (ζd : Y → 𝔽) {S : Set X}
    (hinp : ∀ pf, inp pf ∈ S) : ∀ j, Within (scProve P inp ζd j) S
  | 0 => within_pure _ _
  | j + 1 => by
    refine within_bind (within_scProve P inp ζd hinp j) fun a => ?_
    split_ifs
    · exact within_bind (within_hashQ (hinp _)) fun _ => within_pure _ _
    · exact within_pure _ _

end Within

/-! ## The cache after the prover's rounds -/

section Cache

/-- A query's answer is cached afterwards, and the cache only grows. -/
theorem hashQ_cached {x : X} {s : (hSpec X Y).QueryCache} {z : Y × (hSpec X Y).QueryCache}
    (hz : z ∈ support ((runRO (FS.hashQ (Y := Y) x)).run s)) : z.2 x = some z.1 ∧ s ≤ z.2 := by
  cases hs : s x with
  | some y =>
    rw [FS.runRO_hashQ_some x s y hs, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hs, le_rfl⟩
  | none =>
    rw [FS.runRO_hashQ_none x s hs, support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact ⟨QueryCache.cacheQuery_self _ _ _, QueryCache.le_cacheQuery s hs⟩

theorem mem_support_runRO_bind {α β : Type} {oa : OracleComp (spec X Y) α}
    {f : α → OracleComp (spec X Y) β} {s : (hSpec X Y).QueryCache}
    {z : β × (hSpec X Y).QueryCache} (hz : z ∈ support ((runRO (oa >>= f)).run s)) :
    ∃ a ∈ support ((runRO oa).run s), z ∈ support ((runRO (f a.1)).run a.2) := by
  rw [runRO_bind, StateT.run_bind, support_bind, Set.mem_iUnion₂] at hz
  obtain ⟨a, ha, hz⟩ := hz
  exact ⟨a, ha, hz⟩

variable {𝔽 : Type} [Field 𝔽] {μ D : ℕ}

omit [DecidableEq X] [SampleableType Y] [Field 𝔽] in
/-- A round's input reads the polynomials up to it and the challenges before it. -/
theorem pfx_congr {sc sc' : Fin μ → Fin (D + 1) → 𝔽} {ζ ζ' : Fin μ → 𝔽} (j : Fin μ)
    (hs : ∀ i, i ≤ j → sc i = sc' i) (hζ : ∀ i, i < j → ζ i = ζ' i) : pfx sc ζ j = pfx sc' ζ' j := by
  funext i
  by_cases h1 : i < j
  · simp [pfx, h1, hs i h1.le, hζ i h1]
  · by_cases h2 : i = j
    · subst h2; simp [pfx, hs i le_rfl]
    · simp [pfx, h1, h2]

/-- **The prover's first `j` rounds**: the cache holds each round's answer at the point its
challenge was hashed from (the polynomials up to that round), round `i`'s polynomial is the
strategy's along the final challenges, and the rounds not run yet are zero. -/
theorem scProve_cache (P : Strategy 𝔽 μ)
    (inp : (Fin μ → Option ((Fin (D + 1) → 𝔽) × Option 𝔽)) → X)
    (ζd : Y → 𝔽) : ∀ (j : ℕ) (s : (hSpec X Y).QueryCache),
      ∀ z ∈ support ((runRO (scProve P inp ζd j)).run s),
      s ≤ z.2 ∧
      (∀ i : Fin μ, (i : ℕ) < j → ∃ y, z.2 (inp (pfx z.1.1 z.1.2 i)) = some y ∧ z.1.2 i = ζd y) ∧
      (∀ i : Fin μ, (i : ℕ) < j → z.1.1 i = coeffsOf D (roundsAlong P z.1.2 i)) ∧
      (∀ i : Fin μ, j ≤ (i : ℕ) → z.1.1 i = 0 ∧ z.1.2 i = 0)
  | 0, s, z, hz => by
    simp only [scProve, runRO_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨le_rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi
      (Nat.not_lt_zero _), fun _ _ => ⟨rfl, rfl⟩⟩
  | j + 1, s, z, hz => by
    simp only [scProve] at hz
    obtain ⟨a, ha, hz⟩ := mem_support_runRO_bind hz
    obtain ⟨hle, h1, h2, h3⟩ := scProve_cache P inp ζd j s a ha
    split_ifs at hz with h
    · obtain ⟨b, hb, hz⟩ := mem_support_runRO_bind hz
      simp only [runRO_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      obtain ⟨hb1, hb2⟩ := hashQ_cached hb
      set sc' := Function.update a.1.1 ⟨j, h⟩ (coeffsOf D (roundsAlong P a.1.2 ⟨j, h⟩))
      set ζ' := Function.update a.1.2 ⟨j, h⟩ (ζd b.1)
      have hpfx : ∀ i : Fin μ, (i : ℕ) < j → pfx sc' ζ' i = pfx a.1.1 a.1.2 i := by
        intro i hi
        refine pfx_congr i (fun i' hi' => ?_) (fun i' hi' => ?_)
        · have hne : i' ≠ ⟨j, h⟩ := fun he => by
            subst he; exact absurd (lt_of_le_of_lt hi' hi) (lt_irrefl _)
          simp [sc', Function.update_of_ne hne]
        · have hne : i' ≠ ⟨j, h⟩ := fun he => by
            subst he; exact absurd (lt_trans hi' hi) (lt_irrefl _)
          simp [ζ', Function.update_of_ne hne]
      have hpfxj : pfx sc' ζ' ⟨j, h⟩ = pfx sc' a.1.2 ⟨j, h⟩ :=
        pfx_congr _ (fun _ _ => rfl) fun i' hi' => by
          have hne : i' ≠ ⟨j, h⟩ := ne_of_lt hi'
          simp [ζ', Function.update_of_ne hne]
      have hcongr : ∀ i : Fin μ, (i : ℕ) ≤ j →
          roundsAlong P (Function.update a.1.2 ⟨j, h⟩ (ζd b.1)) i = roundsAlong P a.1.2 i :=
        fun i hi => roundsAlong_congr P _ _ i fun i' hi' => by
          have hne : i' ≠ ⟨j, h⟩ := fun he => by
            subst he; exact absurd (lt_of_lt_of_le hi' hi) (lt_irrefl _)
          rw [Function.update_of_ne hne]
      refine ⟨hle.trans hb2, ?_, ?_, ?_⟩
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
        · obtain ⟨y, hy, hζ⟩ := h1 i hi
          have hne : i ≠ ⟨j, h⟩ := fun he => by subst he; exact absurd hi (lt_irrefl _)
          refine ⟨y, ?_, ?_⟩
          · dsimp only
            rw [hpfx i hi]
            exact QueryCache.le_def.mp hb2 hy
          · dsimp only
            simp only [ζ', Function.update_of_ne hne]
            exact hζ
        · have hi' : i = ⟨j, h⟩ := Fin.ext hi
          subst hi'
          exact ⟨b.1, by dsimp only; rw [hpfxj]; exact hb1, by simp [ζ']⟩
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
        · have hne : i ≠ ⟨j, h⟩ := fun he => by subst he; exact absurd hi (lt_irrefl _)
          simp only [sc', Function.update_of_ne hne]
          rw [h2 i hi, hcongr i hi.le]
        · have hi' : i = ⟨j, h⟩ := Fin.ext hi
          subst hi'
          simp only [sc', Function.update_self]
          rw [hcongr _ le_rfl]
      · intro i hi
        have hne : i ≠ ⟨j, h⟩ := fun he => by subst he; simp at hi
        simp only [sc', ζ', Function.update_of_ne hne]
        exact h3 i (by omega)
    · simp only [runRO_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      refine ⟨hle, fun i hi => h1 i (by omega), fun i hi => h2 i (by omega), fun i hi =>
        h3 i (by omega)⟩

/-- **The verifier's queries from a cache that holds them.** -/
theorem askAll_cached (pts : Fin μ → X) (s : (hSpec X Y).QueryCache) (ys : Fin μ → Y)
    (hc : ∀ i, s (pts i) = some (ys i)) :
    ∀ j, (runRO (askAll pts j)).run s =
      pure (fun i : Fin μ => if (i : ℕ) < j then some (ys i) else none, s)
  | 0 => by
    simp [askAll, runRO_pure, StateT.run_pure]
  | j + 1 => by
    simp only [askAll]
    rw [runRO_bind, StateT.run_bind, askAll_cached pts s ys hc j, pure_bind]
    split_ifs with h
    · rw [runRO_bind, StateT.run_bind, FS.runRO_hashQ_some _ s _ (hc ⟨j, h⟩), pure_bind,
        runRO_pure, StateT.run_pure]
      congr
      funext i
      by_cases hi : i = ⟨j, h⟩
      · subst hi; simp
      · rw [Function.update_of_ne hi]
        have : (i : ℕ) ≠ j := fun he => hi (Fin.ext he)
        by_cases hij : (i : ℕ) < j
        · simp [hij, show (i : ℕ) < j + 1 by omega]
        · simp [hij, show ¬ (i : ℕ) < j + 1 by omega]
    · rw [runRO_pure, StateT.run_pure]
      congr
      funext i
      have hi : (i : ℕ) < j := by have := i.isLt; omega
      simp [hi, show (i : ℕ) < j + 1 by omega]

end Cache

/-! ## The honest run -/

section Honest

variable {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] [Fact q.Prime] {kF : ℕ}
  {μ κ N n' κA m nr n s k N₀ M K J : ℕ}
  {PP Wit' TA TB Pi Tape S₁ S₂ : Type}
  (lp : LuParams Y 𝔽 q d μ κ N n' kF J)
  (cp : LuCP R d κA m nr n n' s k N₀ M K kF PP Wit' TA TB Pi X Y Tape S₁ S₂)
  (enc : LuIn (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) TA TB 𝔽 μ (lp.tab.card + 2) J → X)
  [SampleableType (LCoin 𝔽 q μ κ (lp.tab.card + 2))]

omit [SampleableType (LCoin 𝔽 q μ κ (lp.tab.card + 2))] in
/-- **The cache after the lookup rounds**: the challenge query's answer `yl`, each round's answer,
the honest round polynomials along `ζ`, and the statement `x_0'(ζ, v, g)` with the honest `v`,
`g`. -/
theorem luChC_cache (σ : LuSt R 𝔽 q d κA m nr n n' s k N₀ M K N J μ κ (lp.tab.card + 2))
    (tA : TA) (tB : TB) (c : (hSpec X Y).QueryCache) {z}
    (hz : z ∈ support ((runRO (luChC Rg lp enc σ tA tB)).run c)) :
    c ≤ z.2 ∧ ∃ (yl : Y) (sc : Fin μ → Fin (lp.tab.card + 3) → 𝔽) (ζ : Fin μ → 𝔽),
      z.1 = (x0' Rg lp.bF lp.hp (σ.1.1.luOf lp.tab) σ.1.1.pp' ζ
          (eval ζ (lp.hp.L.ztil (zOf Rg (σ.1.1.luOf lp.tab) σ.1.2.1 σ.1.2.2) σ.2.1 lp.hp.α₀))
          (eval ζ (libra σ.2.2.1 σ.2.2.2)),
        (hsum (libra σ.2.2.1 σ.2.2.2), sc,
          eval ζ (lp.hp.L.ztil (zOf Rg (σ.1.1.luOf lp.tab) σ.1.2.1 σ.1.2.2) σ.2.1 lp.hp.α₀),
          eval ζ (libra σ.2.2.1 σ.2.2.2), ζ, lp.lk yl)) ∧
      z.2 (enc (σ.1.1, tA, tB, hsum (libra σ.2.2.1 σ.2.2.2), none, fun _ => none)) = some yl ∧
      (∀ i, ∃ y, z.2 (enc (σ.1.1, tA, tB, hsum (libra σ.2.2.1 σ.2.2.2), some (lp.lk yl),
        pfx sc ζ i)) = some y ∧ ζ i = lp.ζ y) ∧
      (∀ i, sc i = coeffsOf (lp.tab.card + 2) (roundsAlong (honest (luPoly Rg lp σ.1.1 σ.1.2 σ.2
        (lp.lk yl).1 (lp.lk yl).2.1 (lp.lk yl).2.2)) ζ i)) := by
  simp only [luChC] at hz
  obtain ⟨b, hb, hz⟩ := mem_support_runRO_bind hz
  obtain ⟨a, ha, hz⟩ := mem_support_runRO_bind hz
  simp only [runRO_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  obtain ⟨hb1, hb2⟩ := hashQ_cached hb
  obtain ⟨hle, h1, h2, -⟩ := scProve_cache _ _ _ μ _ a ha
  refine ⟨hb2.trans hle, b.1, a.1.1, a.1.2, rfl, QueryCache.le_def.mp hle hb1,
    fun i => h1 i i.isLt, fun i => h2 i i.isLt⟩

omit [SampleableType Y] [SampleableType (LCoin 𝔽 q μ κ (lp.tab.card + 2))] in
/-- **The honest messages pass** the sum-check and the final check (`hyper_complete`). -/
theorem lu_accepts (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) (w : (Fin m → R) × (Fin n → R))
    (lc : LCoin 𝔽 q μ κ (lp.tab.card + 2)) (hR : RelLU Rg 1 (x.luOf lp.tab) w.1 w.2)
    (hα₀ : lp.hp.α₀ ∈ lp.tab) (ch : (Fin J → 𝔽) × (Fin μ → 𝔽) × 𝔽ˣ) (ζ : Fin μ → 𝔽)
    (sc : Fin μ → Fin (lp.tab.card + 3) → 𝔽)
    (hsc : ∀ i, sc i = coeffsOf (lp.tab.card + 2)
      (roundsAlong (honest (luPoly Rg lp x w lc ch.1 ch.2.1 ch.2.2)) ζ i)) :
    Accepts lp.hp.L lp.tab (x.luOf lp.tab).φ (x.luOf lp.tab).H (hsum (libra lc.2.1 lc.2.2))
      ch.1 ch.2.1 ch.2.2 (scStrat sc) ζ
      (eval ζ (lp.hp.L.ztil (zOf Rg (x.luOf lp.tab) w.1 w.2) lc.1 lp.hp.α₀))
      (eval ζ (libra lc.2.1 lc.2.2)) := by
  obtain ⟨h1, h2, -⟩ := hyper_complete Rg lp.bF (x.luOf lp.tab) lp.hp x.pp' w.1 w.2 hR hα₀ lc.1
    lc.2.1 lc.2.2 ch.1 ch.2.1 ch.2.2 ζ
  have hs : scStrat sc = stratOf (roundsAlong (honest (luPoly Rg lp x w lc ch.1 ch.2.1 ch.2.2)) ζ) := by
    unfold scStrat
    congr 1
    funext j
    rw [hsc j]
    exact polyOf_coeffsOf _ (roundsOK_deg h1 j)
  unfold Accepts u0
  rw [hs, ← roundsOK_along, ← finalClaim_along]
  exact ⟨h1, h2⟩

omit [DecidableEq X] [SampleableType Y] in
/-- Bind congruence in the game monad, on the support of the first run. -/
theorem run'_bind_congr {α : Type} {oa : RO X Y α} {f g : α → RO X Y Bool}
    {c : (hSpec X Y).QueryCache} {b : Bool}
    (h : ∀ p ∈ support (oa.run c), Pr[= b | (f p.1).run' p.2] = Pr[= b | (g p.1).run' p.2]) :
    Pr[= b | (oa >>= f).run' c] = Pr[= b | (oa >>= g).run' c] := by
  simp only [StateT.run'_eq, StateT.run_bind, map_bind]
  exact probOutput_bind_congr fun p hp => by simpa [StateT.run'_eq] using h p hp

omit [SampleableType (LCoin 𝔽 q μ κ (lp.tab.card + 2))] in
/-- **The verifier from the prover's cache** has the law of LNP22's verifier: LNP22's verifier runs
first, then the outer challenges are read from the cache, and the outer checks pass. -/
theorem luVerify_eq (pp : PP) (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
    (π : LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) (c : (hSpec X Y).QueryCache) (yl : Y)
    (h0 : c (enc (x, π.tA, π.tB, π.σG, none, fun _ => none)) = some yl) (hch : lp.lk yl = π.ch)
    (hr : ∀ i, ∃ y, c (enc (x, π.tA, π.tB, π.σG, some π.ch, pfx π.sc π.ζ i)) = some y ∧
      π.ζ i = lp.ζ y)
    (hacc : Accepts lp.hp.L lp.tab (x.luOf lp.tab).φ (x.luOf lp.tab).H π.σG π.ch.1 π.ch.2.1
      π.ch.2.2 (scStrat π.sc) π.ζ π.v π.g) :
    ∀ b, Pr[= b | (runRO (luVerify Rg lp cp enc pp x π)).run' c] =
      Pr[= b | (runRO (cp.verify pp (π.tA, π.tB, x0' Rg lp.bF lp.hp (x.luOf lp.tab) x.pp' π.ζ π.v
        π.g) π.πi)).run' c] := by
  choose ys hys hζ using hr
  have hall : (fun i : Fin μ => if (i : ℕ) < μ then some (ys i) else none) = fun i => some (ys i) :=
    funext fun i => by simp
  have hok : lp.lk yl = π.ch ∧ (∀ j, ((fun i : Fin μ => some (ys i)) j).map lp.ζ = some (π.ζ j)) ∧
      Accepts lp.hp.L lp.tab (x.luOf lp.tab).φ (x.luOf lp.tab).H π.σG π.ch.1 π.ch.2.1 π.ch.2.2
        (scStrat π.sc) π.ζ π.v π.g := ⟨hch, fun j => by simp [hζ j], hacc⟩
  intro b
  have hv : runRO (cp.verify pp (π.tA, π.tB, x0' Rg lp.bF lp.hp (x.luOf lp.tab) x.pp' π.ζ π.v π.g)
      π.πi) = runRO (cp.verify pp (π.tA, π.tB, x0' Rg lp.bF lp.hp (x.luOf lp.tab) x.pp' π.ζ π.v
        π.g) π.πi) >>= pure := (bind_pure _).symm
  simp only [luVerify, luOuter, runRO_bind, bind_assoc]
  conv_rhs => rw [hv]
  refine run'_bind_congr fun p hp => ?_
  have hle := FS.runRO_cache_mono _ c p hp
  simp only [StateT.run'_eq, StateT.run_bind]
  rw [FS.runRO_hashQ_some _ p.2 yl (QueryCache.le_def.mp hle h0), pure_bind,
    askAll_cached _ p.2 ys (fun i => QueryCache.le_def.mp hle (hys i)) μ, pure_bind, hall]
  simp only [hok, runRO_pure, StateT.run_pure]
  simp only [and_true, implies_true, decide_true, pure_bind, Bool.true_and, Prod.mk.eta]

/-- **Completeness of the lookup argument** (`thm:lookup`): on average over `Setup`, its
completeness error is at most that of the commit-then-prove LNP22, for choosers that query `H`
only at the outer points `range enc`. -/
theorem lookup_complete (setup : ProbComp PP) (γ : ℝ) (hγ : 1 ≤ γ)
    (fam : PP → LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J → Prop) (ε : ℝ≥0∞)
    (hcp : cp.CompletenessErrorAvg setup (Set.range enc) ε)
    (hRh : ∀ pp ∈ support setup, ∀ (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (w : (Fin m → R) × (Fin n → R)) (e : Fin n' → R) (ζ : Fin μ → 𝔽) (v g : 𝔽), fam pp x →
      RelLU Rg 1 (x.luOf lp.tab) w.1 w.2 →
      LNP22.Rel Rg 1 (x0' Rg lp.bF lp.hp (x.luOf lp.tab) x.pp' ζ v g) w.1 (Fin.append w.2 e) →
      cp.Rh pp w.1 (Fin.append w.2 e) (x0' Rg lp.bF lp.hp (x.luOf lp.tab) x.pp' ζ v g))
    (hα₀ : lp.hp.α₀ ∈ lp.tab) :
    (luArg Rg lp cp enc γ hγ fam).CompletenessErrorAvg setup ε := by
  intro ch hch
  set lc₀ : LCoin 𝔽 q μ κ (lp.tab.card + 2) := Classical.arbitrary _
  set chA : PP → OracleComp (spec X Y)
      ((Fin m → R) × LuSt R 𝔽 q d κA m nr n n' s k N₀ M K N J μ κ (lp.tab.card + 2)) :=
    fun pp => (fun xw => (xw.2.1, (xw, lc₀))) <$> liftComp (ch pp) (spec X Y) with hchA
  have hWA : ∀ pp, Within (chA pp) (Set.range enc) := fun pp => by
    classical
    unfold Within
    rw [hchA, isQueryBoundP_map_iff]
    exact within_liftComp _ _
  have hWB : ∀ σ : LuSt R 𝔽 q d κA m nr n n' s k N₀ M K N J μ κ (lp.tab.card + 2),
      Within (luChB Rg lp (X := X) (Y := Y) σ) (Set.range enc) := fun σ =>
    within_bind (within_liftComp _ _) fun _ => within_pure _ _
  have hWC : ∀ (σ : LuSt R 𝔽 q d κA m nr n n' s k N₀ M K N J μ κ (lp.tab.card + 2)) (tA : TA)
      (tB : TB), Within (luChC Rg lp enc σ tA tB) (Set.range enc) := fun σ tA tB =>
    within_bind (within_hashQ (Set.mem_range_self _)) fun _ =>
      within_bind (within_scProve _ _ _ (fun _ => Set.mem_range_self _) μ) fun _ =>
        within_pure _ _
  have hhon : ∀ pp ∈ support setup, ∀ t ∈ cp.tapeD.support, ∀ a ∈ support (chA pp),
      ∀ b ∈ support (luChB Rg lp (X := X) (Y := Y) a.2),
      ∀ c ∈ support (luChC Rg lp enc b.2 (cp.commitA pp a.1 t).1
        (cp.commitB pp (cp.commitA pp a.1 t).2 b.1).1), cp.Rh pp a.1 b.1 c.1 := by
    intro pp hpp t _ a ha b hb c hc
    rw [hchA, support_map, support_liftComp] at ha
    obtain ⟨xw, hxw, rfl⟩ := ha
    simp only [luChB, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hb
    obtain ⟨l, -, rfl⟩ := hb
    simp only [luChC, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hc
    obtain ⟨yl, -, a, -, rfl⟩ := hc
    have hR : RelLU Rg 1 (xw.1.luOf lp.tab) xw.2.1 xw.2.2 := (hch pp hpp xw hxw).2
    exact hRh pp hpp xw.1 xw.2 _ a.2 _ _ (hch pp hpp xw hxw).1 hR
      (hyper_complete Rg lp.bF (xw.1.luOf lp.tab) lp.hp xw.1.pp' xw.2.1 xw.2.2 hR hα₀ l.1 l.2.1
        l.2.2 ((lp.lk yl).1) (lp.lk yl).2.1 (lp.lk yl).2.2 a.2).2.2
  refine le_trans ?_ (hcp _ _ chA (fun _ σ _ => luChB Rg lp σ)
    (fun _ σ tA tB => luChC Rg lp enc σ tA tB) hWA (fun _ σ _ => hWB σ) (fun _ σ tA tB => hWC σ tA tB)
    hhon)
  refine ENNReal.tsum_le_tsum fun t => mul_le_mul' le_rfl (le_of_eq ?_)
  simp only [CPArg.completeGame]
  refine probOutput_bind_congr fun pp hpp => ?_
  have hA : (runRO (chA pp)).run ∅ = (fun xw => ((xw.2.1, (xw, lc₀)), ∅)) <$> ch pp := by
    rw [hchA]
    unfold runRO
    rw [simulateQ_map, StateT.run_map]
    rw [← runRO, runRO_liftComp, Functor.map_map]
  simp only [game, StateT.run'_eq, StateT.run_bind, map_bind, hA, bind_map_left]
  refine probOutput_bind_congr fun xw hxw => ?_
  simp only [luArg, luProve, runRO_bind, bind_assoc, pure_bind, StateT.run_bind, map_bind,
    Prod.mk.eta]
  refine probOutput_bind_congr fun b hb => probOutput_bind_congr fun c hc =>
    probOutput_bind_congr fun πs hπ => ?_
  have hR : RelLU Rg 1 (xw.1.luOf lp.tab) xw.2.1 xw.2.2 := (hch pp hpp xw hxw).2
  simp only [luChB] at hb
  obtain ⟨l, -, hb⟩ := mem_support_runRO_bind hb
  simp only [runRO_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hb
  subst hb
  obtain ⟨-, yl, sc, ζ, hc1, h0, hr, hsc⟩ := luChC_cache Rg lp enc _ _ _ _ hc
  have hle := FS.runRO_cache_mono _ _ _ hπ
  rw [hc1]
  have hacc := lu_accepts Rg lp xw.1 xw.2 l.1 hR hα₀ (lp.lk yl) ζ sc hsc
  have h := luVerify_eq Rg lp cp enc pp xw.1
    ⟨(cp.commitA pp xw.2.1 t).1,
      (cp.commitB pp (cp.commitA pp xw.2.1 t).2 (Fin.append xw.2.2
        (writeE Rg lp.bF lp.hp l.1.1 l.1.2.1 l.1.2.2))).1,
      hsum (libra l.1.2.1 l.1.2.2), sc,
      eval ζ (lp.hp.L.ztil (zOf Rg (xw.1.luOf lp.tab) xw.2.1 xw.2.2) l.1.1 lp.hp.α₀),
      eval ζ (libra l.1.2.1 l.1.2.2), lp.lk yl, ζ, πs.1⟩ πs.2 yl
    (QueryCache.le_def.mp hle h0) rfl (fun i => by
      obtain ⟨y, hy, hζ⟩ := hr i
      exact ⟨y, QueryCache.le_def.mp hle hy, hζ⟩) hacc
  simp only [StateT.run'_eq] at h
  dsimp only
  rw [h]

end Honest

end CALLA.CP
