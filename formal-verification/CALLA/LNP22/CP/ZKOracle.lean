import CALLA.LNP22.CP.ZKUpper

/-! # Hops 1–3 of `cp_zk`: the real prover is the staged one (plan Revision 6)

At fixed `ρ`, pads and answers `y₀`, `y₁`, the attempts of steps 5–7 query `H` at their round-2
points `pt2 a`.

- **The ideal run** (`cpIdealRun`) draws a fresh answer for every attempt, writes its point, and
  returns the first accepted outcome, the aborted attempts' points and the cache. On a fresh tape
  (`FreshL`: the points uncached and pairwise distinct) it is `cpLoop`'s run (`loop_fresh_eq`).
- **Its cache** is the cache programmed with the accepted outcome, except at the aborted points,
  where the programmed cache is empty (`idealRun_cache`). -/

open ENNReal Matrix OracleComp OracleSpec

namespace CALLA.LNP22

section Ideal

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M : ℕ} (pa : CPParams Y R q d κ m r n s k N M) (Xo : Type) [SampleableType Y]
  [Inhabited Y] [DecidableEq (CPXc Xo R Y d κ m r n s k N M)]
  (key : CALLA.LNP22.PP R κ m r n s k) (f : Fin N → Quad (Wu m n) R) (F : Fin M → Quad (Wu m n) R)
  (w : (Fin m → R) × (Fin n → R)) {T₀ : ℕ} (t : CPTape R d m r k pa.Bo T₀) (y₀ y₁ : Y)

/-- An attempt's round-2 point. -/
noncomputable def pt2 (a : CPComps R d m r pa.Bo) : CPX Xo R Y d κ m r n s k N M :=
  cpPre Rg pa Xo (stK pa.st₀ key f F) w (t.coin a) 2 ![y₀, y₁, default]

/-- The staged proof of an outcome. -/
def prfOf (o : Option (Transcript R κ m r n s k 0 × Y)) : CPProof R Y κ m r n s k :=
  o.map fun o => (o.1, ![y₀, y₁, o.2])

/-- `t_A` at `ρ`. -/
def tAOf (ρ : Fin r → R) : Fin κ → R := key.A *ᵥ w.1 + key.Aρ *ᵥ ρ

/-- `t_B` at `ρ`. -/
def tBOf (ρ : Fin r → R) : L n s → R := key.B *ᵥ ρ + Sum.elim w.2 0

/-- The cache programmed with an outcome, as the staged game does. -/
def progC (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (o : Option (Transcript R κ m r n s k 0 × Y)) :
    (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache :=
  o.elim c fun o => c.cacheQuery
    (stP2 Xo (stK pa.st₀ key f F) (tAOf key w t.ρ) (tBOf key w t.ρ) o.1 y₀ y₁) o.2

/-- **The ideal run**: a fresh answer for every attempt, its point written; the first accepted
outcome, the aborted attempts' points, and the cache. -/
noncomputable def cpIdealRun : (T : ℕ) → (Fin T → CPComps R d m r pa.Bo) →
    (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache →
    ProbComp (Option (Transcript R κ m r n s k 0 × Y) × List (CPX Xo R Y d κ m r n s k N M) ×
      (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
  | 0, _, c => pure (none, [], c)
  | T + 1, a, c => do
    let y₂ ← $ᵗ Y
    (attCh Rg (stK pa.st₀ key f F) w (t.coin (a 0)) (chal3 pa.dc (stK pa.st₀ key f F).mi ![y₀, y₁, y₂])).elim
      ((fun q => (q.1, pt2 Rg pa Xo key f F w t y₀ y₁ (a 0) :: q.2.1, q.2.2)) <$>
        cpIdealRun T (Fin.tail a) (c.cacheQuery (pt2 Rg pa Xo key f F w t y₀ y₁ (a 0)) y₂))
      fun o => pure (some (o.2, y₂), [],
        c.cacheQuery (pt2 Rg pa Xo key f F w t y₀ y₁ (a 0)) y₂)

/-- **A fresh tape**: its attempts' points are uncached and pairwise distinct. -/
def FreshL (T : ℕ) (a : Fin T → CPComps R d m r pa.Bo)
    (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache) : Prop :=
  (∀ j, c (pt2 Rg pa Xo key f F w t y₀ y₁ (a j)) = none) ∧
    ∀ j j', j ≠ j' → pt2 Rg pa Xo key f F w t y₀ y₁ (a j) ≠ pt2 Rg pa Xo key f F w t y₀ y₁ (a j')

omit [SampleableType Y] in
theorem FreshL.tail {T : ℕ} {a : Fin (T + 1) → CPComps R d m r pa.Bo}
    {c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache}
    (h : FreshL Rg pa Xo key f F w t y₀ y₁ (T + 1) a c) (y : Y) :
    FreshL Rg pa Xo key f F w t y₀ y₁ T (Fin.tail a)
      (c.cacheQuery (pt2 Rg pa Xo key f F w t y₀ y₁ (a 0)) y) := by
  classical
  refine ⟨fun j => ?_, fun j j' hj => h.2 j.succ j'.succ (fun e => hj (Fin.succ_injective _ e))⟩
  exact (QueryCache.cacheQuery_of_ne _ _ (h.2 j.succ 0 (Fin.succ_ne_zero j))).trans (h.1 j.succ)

/-- **On a fresh tape, the attempts' run is the ideal run.** -/
theorem loop_fresh_eq : ∀ (T : ℕ) (a : Fin T → CPComps R d m r pa.Bo)
    (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache),
    FreshL Rg pa Xo key f F w t y₀ y₁ T a c →
    (runRO (cpLoop Rg pa Xo (stK pa.st₀ key f F) w t y₀ y₁ T a)).run c =
      (fun q => (prfOf y₀ y₁ q.1, q.2.2)) <$> cpIdealRun Rg pa Xo key f F w t y₀ y₁ T a c
  | 0, a, c, _ => by simp [cpLoop, cpIdealRun, runRO_pure, prfOf]
  | T + 1, a, c, hf => by
    simp only [cpLoop, cpIdealRun]
    rw [show cpPre Rg pa Xo (stK pa.st₀ key f F) w (t.coin (a 0)) 2 ![y₀, y₁, default] =
      pt2 Rg pa Xo key f F w t y₀ y₁ (a 0) from rfl]
    rw [runRO_bind, StateT.run_bind, FS.runRO_hashQ_none _ _ (hf.1 0), bind_map_left, map_bind]
    refine bind_congr fun y₂ => ?_
    cases h : attCh Rg (stK pa.st₀ key f F) w (t.coin (a 0)) (chal3 pa.dc (stK pa.st₀ key f F).mi ![y₀, y₁, y₂]) with
    | none =>
      simp only [Option.elim_none]
      rw [loop_fresh_eq T (Fin.tail a) _ (FreshL.tail Rg pa Xo key f F w t y₀ y₁ hf y₂)]
      simp [Functor.map_map, pt2]
    | some o =>
      simp only [Option.elim_some, map_pure, prfOf, Option.map_some]
      rw [runRO_pure]
      rfl

omit [SampleableType Y] [DecidableEq (CPXc Xo R Y d κ m r n s k N M)] in
/-- **An accepted attempt's point is the staged game's round-2 point.** -/
theorem pt2_eq_stP2 (a : CPComps R d m r pa.Bo) (y₂ : Y)
    (o : Chal R q d k N M 0 pa.st₀.mi × Transcript R κ m r n s k 0)
    (h : attCh Rg (stK pa.st₀ key f F) w (t.coin a) (chal3 pa.dc (stK pa.st₀ key f F).mi ![y₀, y₁, y₂]) = some o) :
    pt2 Rg pa Xo key f F w t y₀ y₁ a =
      stP2 Xo (stK pa.st₀ key f F) (tAOf key w t.ρ) (tBOf key w t.ρ) o.2 y₀ y₁ := by
  obtain rfl := attCh_eq_some Rg h
  set tr := prove Rg (stK pa.st₀ key f F) (witOf w (t.coin a)) (coinsOf Rg (t.coin a))
    (chal3 pa.dc (stK pa.st₀ key f F).mi ![y₀, y₁, y₂])
  have htA : tr.tA = tAOf key w t.ρ := by
    simp [tr, prove, msg1, com, longMsg, witOf, CPTape.coin, stK, tAOf]
  have htB : tr.tB = tBOf key w t.ρ := by
    simp [tr, prove, msg1, com, longMsg, placeY_eq_zero, witOf, CPTape.coin, stK, tBOf]
  have e2 := cpfx_two_eq Rg (stK pa.st₀ key f F) (witOf w (t.coin a)) (coinsOf Rg (t.coin a))
    (chal3 pa.dc (stK pa.st₀ key f F).mi ![y₀, y₁, default]) (chal3 pa.dc (stK pa.st₀ key f F).mi ![y₀, y₁, y₂]) rfl rfl
  simp only [pt2, cpPre, stP2]
  rw [e2, ← htA, ← htB]

omit [NeZero d] [Algebra (ZMod q) R] [SampleableType Y] in
/-- Programming is unchanged by an earlier write elsewhere. -/
theorem progC_cacheQuery_of_ne (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (z₀ : CPX Xo R Y d κ m r n s k N M) (y : Y) (o : Option (Transcript R κ m r n s k 0 × Y))
    (z : CPX Xo R Y d κ m r n s k N M) (hz : z ≠ z₀) :
    progC pa Xo key f F w t y₀ y₁ (c.cacheQuery z₀ y) o z = progC pa Xo key f F w t y₀ y₁ c o z := by
  classical
  rcases o with _ | o
  · exact QueryCache.cacheQuery_of_ne _ _ hz
  · simp only [progC, Option.elim_some]
    by_cases hP : z = stP2 Xo (stK pa.st₀ key f F) (tAOf key w t.ρ) (tBOf key w t.ρ) o.1 y₀ y₁
    · rw [hP, QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
    · rw [QueryCache.cacheQuery_of_ne _ _ hP, QueryCache.cacheQuery_of_ne _ _ hP,
        QueryCache.cacheQuery_of_ne _ _ hz]

/-- **The ideal run's cache.** Off the aborted points it is the programmed cache, which is empty
at them; the aborted and the accepted points are the attempts' points. -/
theorem idealRun_cache : ∀ (T : ℕ) (a : Fin T → CPComps R d m r pa.Bo)
    (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache),
    FreshL Rg pa Xo key f F w t y₀ y₁ T a c →
    ∀ q ∈ support (cpIdealRun Rg pa Xo key f F w t y₀ y₁ T a c),
      (∀ z, z ∉ q.2.1 → q.2.2 z = progC pa Xo key f F w t y₀ y₁ c q.1 z) ∧
      (∀ z ∈ q.2.1, progC pa Xo key f F w t y₀ y₁ c q.1 z = none) ∧
      (∀ z ∈ q.2.1, ∃ j, z = pt2 Rg pa Xo key f F w t y₀ y₁ (a j)) ∧
      (∀ o, q.1 = some o → ∃ j, stP2 Xo (stK pa.st₀ key f F) (tAOf key w t.ρ) (tBOf key w t.ρ)
        o.1 y₀ y₁ = pt2 Rg pa Xo key f F w t y₀ y₁ (a j))
  | 0, a, c, _, q, hq => by
    simp only [cpIdealRun, support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨fun z _ => rfl, fun z hz => by simp at hz, fun z hz => by simp at hz,
      fun o ho => by simp at ho⟩
  | T + 1, a, c, hf, q, hq => by
    classical
    simp only [cpIdealRun, support_bind, Set.mem_iUnion₂] at hq
    obtain ⟨y₂, -, hq⟩ := hq
    set P₀ := pt2 Rg pa Xo key f F w t y₀ y₁ (a 0)
    cases h : attCh Rg (stK pa.st₀ key f F) w (t.coin (a 0))
        (chal3 pa.dc (stK pa.st₀ key f F).mi ![y₀, y₁, y₂]) with
    | some o =>
      rw [h] at hq
      simp only [Option.elim_some, support_pure, Set.mem_singleton_iff] at hq
      subst hq
      have hP := pt2_eq_stP2 Rg pa Xo key f F w t y₀ y₁ (a 0) y₂ o h
      refine ⟨fun z _ => ?_, fun z hz => by simp at hz, fun z hz => by simp at hz,
        fun o' ho' => ⟨0, ?_⟩⟩
      · simp only [progC, Option.elim_some]
        rw [← hP]
      · simp only [Option.some.injEq] at ho'
        subst ho'
        exact hP.symm
    | none =>
      rw [h] at hq
      simp only [Option.elim_none, support_map, Set.mem_image] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      obtain ⟨h1, h2, h3, h4⟩ := idealRun_cache T (Fin.tail a) _
        (FreshL.tail Rg pa Xo key f F w t y₀ y₁ hf y₂) q' hq'
      have hne : ∀ j : Fin T, pt2 Rg pa Xo key f F w t y₀ y₁ (a j.succ) ≠ P₀ :=
        fun j => hf.2 j.succ 0 (Fin.succ_ne_zero j)
      refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun o ho => ?_⟩
      · have hz₀ : z ≠ P₀ := fun e => hz (by simp [e])
        have hz' : z ∉ q'.2.1 := fun e => hz (by simp [e])
        rw [h1 z hz', progC_cacheQuery_of_ne pa Xo key f F w t y₀ y₁ c P₀ y₂ q'.1 z hz₀]
      · rcases List.mem_cons.mp hz with rfl | hz
        · rcases ho : q'.1 with _ | o
          · exact hf.1 0
          · obtain ⟨j, hj⟩ := h4 o ho
            simp only [progC, Option.elim_some]
            rw [QueryCache.cacheQuery_of_ne _ _ (by rw [hj]; exact (hne j).symm)]
            exact hf.1 0
        · obtain ⟨j, rfl⟩ := h3 z hz
          exact (progC_cacheQuery_of_ne pa Xo key f F w t y₀ y₁ c P₀ y₂ q'.1 _ (hne j)).symm.trans
            (h2 _ hz)
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨0, rfl⟩
        · obtain ⟨j, rfl⟩ := h3 z hz
          exact ⟨j.succ, rfl⟩
      · obtain ⟨j, hj⟩ := h4 o ho
        exact ⟨j.succ, hj⟩

variable [Fintype R] [Fintype Y] [Nonempty Y]

/-- **One attempt's law**: its outcome (with its fresh answer) and its point. -/
noncomputable def atD : PMF (Option (Transcript R κ m r n s k 0 × Y) × CPX Xo R Y d κ m r n s k N M) :=
  (pa.comps Rg).bind fun a => (PMF.uniformOfFintype Y).map fun y₂ =>
    ((attCh Rg (stK pa.st₀ key f F) w (t.coin a)
      (chal3 pa.dc (stK pa.st₀ key f F).mi ![y₀, y₁, y₂])).map (fun o => (o.2, y₂)),
      pt2 Rg pa Xo key f F w t y₀ y₁ a)

/-- **Over the attempts' tape, the ideal run has the law of the ideal loop** of `atD`, for any
function of the outcome and the aborted points. -/
theorem idealRun_law : ∀ (T : ℕ) (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (Fn : Option (Transcript R κ m r n s k 0 × Y) × List (CPX Xo R Y d κ m r n s k N M) → ℝ≥0∞),
    ∑' a, (pmfPi fun _ : Fin T => pa.comps Rg) a *
        ∑' q, Pr[= q | cpIdealRun Rg pa Xo key f F w t y₀ y₁ T a c] * Fn (q.1, q.2.1) =
      ∑' p, FS.idealLoop (atD Rg pa Xo key f F w t y₀ y₁) T p * Fn p
  | 0, c, Fn => by
    simp only [cpIdealRun, FS.idealLoop, tsum_probOutput_pure_mul, tsum_pmf_pure_mul]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | T + 1, c, Fn => by
    rw [show (pmfPi fun _ : Fin (T + 1) => pa.comps Rg) = (pa.comps Rg).bind fun a₀ =>
        (pmfPi fun _ : Fin T => pa.comps Rg).map
          (fun a => (Fin.cons a₀ a : Fin (T + 1) → CPComps R d m r pa.Bo)) from rfl,
      tsum_bind_mul, FS.idealLoop, tsum_bind_mul, atD, tsum_bind_mul]
    refine tsum_congr fun a₀ => congrArg _ ?_
    rw [tsum_map_mul, tsum_map_mul]
    simp only [cpIdealRun, Fin.cons_zero, Fin.tail_cons, tsum_probOutput_bind_mul,
      probOutput_uniformSample_eq]
    rw [tsum_mul_tsum_comm]
    refine tsum_congr fun y₂ => congrArg _ ?_
    cases h : attCh Rg (stK pa.st₀ key f F) w (t.coin a₀)
        (chal3 pa.dc (stK pa.st₀ key f F).mi ![y₀, y₁, y₂]) with
    | some o =>
      simp only [Option.elim_some, Option.map_some, tsum_probOutput_pure_mul, tsum_pmf_pure_mul]
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    | none =>
      simp only [Option.elim_none, Option.map_none, tsum_probOutput_map_mul]
      rw [tsum_map_mul]
      have ih := idealRun_law T (c.cacheQuery (pt2 Rg pa Xo key f F w t y₀ y₁ a₀) y₂)
        fun p => Fn (p.1, pt2 Rg pa Xo key f F w t y₀ y₁ a₀ :: p.2)
      rw [atD] at ih
      exact ih

end Ideal

/-! ## Collisions and point masses -/

section Bounds

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M : ℕ} (pa : CPParams Y R q d κ m r n s k N M) [Fintype R]

/-- The attempts' `t_y` are pairwise distinct. -/
def TyD (Mt : Matrix (Fin κ) (Fin m ⊕ Fin r) R) {T : ℕ} (a : Fin T → CPComps R d m r pa.Bo) : Prop :=
  ∀ j j', j ≠ j' → tyOf Rg pa Mt (a j) ≠ tyOf Rg pa Mt (a j')

/-- `t_y`'s largest point mass at the matrix `[A ‖ A_ρ]`. -/
noncomputable def gmaxAt (Mt : Matrix (Fin κ) (Fin m ⊕ Fin r) R) : ℝ≥0∞ := ⨆ v, gTy Rg pa Mt v

open Classical in
theorem gTy_le_one (Mt : Matrix (Fin κ) (Fin m ⊕ Fin r) R) (v : Fin κ → R) : gTy Rg pa Mt v ≤ 1 :=
  calc gTy Rg pa Mt v ≤ ∑' a, pa.comps Rg a := ENNReal.tsum_le_tsum fun a =>
        mul_le_of_le_one_right' (by split_ifs <;> simp)
    _ = 1 := PMF.tsum_coe _

theorem gmaxAt_le_one (Mt : Matrix (Fin κ) (Fin m ⊕ Fin r) R) : gmaxAt Rg pa Mt ≤ 1 :=
  iSup_le fun v => gTy_le_one Rg pa Mt v

theorem collYAt_le_one (Mt : Matrix (Fin κ) (Fin m ⊕ Fin r) R) : collYAt Rg pa Mt ≤ 1 :=
  calc collYAt Rg pa Mt ≤ ∑' a, pa.comps Rg a := ENNReal.tsum_le_tsum fun _ =>
        mul_le_of_le_one_right' (gTy_le_one Rg pa Mt _)
    _ = 1 := PMF.tsum_coe _

open Classical in
/-- **The attempts' `t_y` collide with probability at most `C(T,2)·collYAt`.** -/
theorem tyD_not_le (Mt : Matrix (Fin κ) (Fin m ⊕ Fin r) R) :
    ∀ T, ∑' a, (pmfPi fun _ : Fin T => pa.comps Rg) a * (if TyD Rg pa Mt a then 0 else 1) ≤
      (T.choose 2 : ℕ) * collYAt Rg pa Mt
  | 0 => by
    simp only [TyD]
    calc _ ≤ ∑' a, (pmfPi fun _ : Fin 0 => pa.comps Rg) a * 0 := ENNReal.tsum_le_tsum fun a =>
          by rw [if_pos (fun j => j.elim0)]
      _ ≤ _ := by simp
  | T + 1 => by
    rw [show (pmfPi fun _ : Fin (T + 1) => pa.comps Rg) = (pa.comps Rg).bind fun a₀ =>
        (pmfPi fun _ : Fin T => pa.comps Rg).map
          (fun a => (Fin.cons a₀ a : Fin (T + 1) → CPComps R d m r pa.Bo)) from rfl,
      tsum_bind_mul]
    -- one coordinate of the rest hits `a₀`'s `t_y` with probability `gTy`
    have hcoord : ∀ (a₀ : CPComps R d m r pa.Bo) (j : Fin T),
        ∑' a, (pmfPi fun _ : Fin T => pa.comps Rg) a *
            (if tyOf Rg pa Mt (a j) = tyOf Rg pa Mt a₀ then 1 else 0) =
          gTy Rg pa Mt (tyOf Rg pa Mt a₀) := fun a₀ j => by
      have h := tsum_map_mul (pmfPi fun _ : Fin T => pa.comps Rg) (fun a => a j)
        (fun b => if tyOf Rg pa Mt b = tyOf Rg pa Mt a₀ then (1 : ℝ≥0∞) else 0)
      rw [pmfPi_map_eval] at h
      exact h.symm
    have hstep : ∀ a₀ : CPComps R d m r pa.Bo, ∑' a, ((pmfPi fun _ : Fin T => pa.comps Rg).map
        (fun a => (Fin.cons a₀ a : Fin (T + 1) → CPComps R d m r pa.Bo))) a *
          (if TyD Rg pa Mt a then 0 else 1) ≤
        T * gTy Rg pa Mt (tyOf Rg pa Mt a₀) + (T.choose 2 : ℕ) * collYAt Rg pa Mt := by
      intro a₀
      rw [tsum_map_mul]
      calc _ ≤ ∑' a, (pmfPi fun _ : Fin T => pa.comps Rg) a *
            (∑ j : Fin T, (if tyOf Rg pa Mt (a j) = tyOf Rg pa Mt a₀ then 1 else 0) +
              (if TyD Rg pa Mt a then 0 else 1)) := by
            refine ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl ?_
            by_cases hc : TyD Rg pa Mt (Fin.cons a₀ a : Fin (T + 1) → CPComps R d m r pa.Bo)
            · rw [if_pos hc]; exact zero_le
            rw [if_neg hc]
            by_cases ha : TyD Rg pa Mt a
            · -- the collision involves `a₀`
              obtain ⟨j, j', hjj, he⟩ : ∃ j j' : Fin (T + 1), j ≠ j' ∧
                  tyOf Rg pa Mt ((Fin.cons a₀ a : Fin (T + 1) → CPComps R d m r pa.Bo) j) =
                    tyOf Rg pa Mt ((Fin.cons a₀ a : Fin (T + 1) → CPComps R d m r pa.Bo) j') := by
                by_contra hn
                push Not at hn
                exact hc hn
              have hex : ∃ i : Fin T, tyOf Rg pa Mt (a i) = tyOf Rg pa Mt a₀ := by
                induction j using Fin.cases with
                | zero =>
                  induction j' using Fin.cases with
                  | zero => exact absurd rfl hjj
                  | succ i => exact ⟨i, by simpa using he.symm⟩
                | succ i =>
                  induction j' using Fin.cases with
                  | zero => exact ⟨i, by simpa using he⟩
                  | succ i' =>
                    exact absurd (by simpa using he) (ha i i' fun e => hjj (by rw [e]))
              obtain ⟨i, hi⟩ := hex
              calc (1 : ℝ≥0∞) = if tyOf Rg pa Mt (a i) = tyOf Rg pa Mt a₀ then 1 else 0 := by
                    rw [if_pos hi]
                _ ≤ ∑ j : Fin T, (if tyOf Rg pa Mt (a j) = tyOf Rg pa Mt a₀ then 1 else 0) :=
                    Finset.single_le_sum (f := fun j : Fin T =>
                      if tyOf Rg pa Mt (a j) = tyOf Rg pa Mt a₀ then (1 : ℝ≥0∞) else 0)
                      (fun _ _ => zero_le) (Finset.mem_univ i)
                _ ≤ _ := le_self_add
            · rw [if_neg ha]; exact le_add_self
        _ = ∑ j : Fin T, ∑' a, (pmfPi fun _ : Fin T => pa.comps Rg) a *
              (if tyOf Rg pa Mt (a j) = tyOf Rg pa Mt a₀ then 1 else 0) +
            ∑' a, (pmfPi fun _ : Fin T => pa.comps Rg) a * (if TyD Rg pa Mt a then 0 else 1) := by
            simp_rw [mul_add, ENNReal.tsum_add, Finset.mul_sum]
            rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        _ ≤ _ := by
            simp_rw [hcoord]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact add_le_add le_rfl (tyD_not_le Mt T)
    calc _ ≤ ∑' a₀, pa.comps Rg a₀ * (T * gTy Rg pa Mt (tyOf Rg pa Mt a₀) +
          (T.choose 2 : ℕ) * collYAt Rg pa Mt) :=
          ENNReal.tsum_le_tsum fun a₀ => mul_le_mul' le_rfl (hstep a₀)
      _ = T * collYAt Rg pa Mt + (T.choose 2 : ℕ) * collYAt Rg pa Mt := by
          simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
            mul_left_comm (pa.comps Rg _) (T : ℝ≥0∞), ENNReal.tsum_mul_left]
          rfl
      _ = _ := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right]
          push_cast
          ring

end Bounds

/-! ## The attempts' loop against the staged outcome -/

section Loop

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M : ℕ} (pa : CPParams Y R q d κ m r n s k N M) (Xo : Type) [SampleableType Y]
  [Inhabited Y] [DecidableEq (CPXc Xo R Y d κ m r n s k N M)]
  (key : CALLA.LNP22.PP R κ m r n s k) (f : Fin N → Quad (Wu m n) R) (F : Fin M → Quad (Wu m n) R)
  (w : (Fin m → R) × (Fin n → R)) {T₀ : ℕ} (t : CPTape R d m r k pa.Bo T₀) (y₀ y₁ : Y)
  [Fintype R] [Fintype Y] [Nonempty Y]

omit [SampleableType Y] [DecidableEq (CPXc Xo R Y d κ m r n s k N M)] [Fintype R] [Fintype Y]
  [Nonempty Y] in
theorem tyPt_pt2 (a : CPComps R d m r pa.Bo) :
    tyPt Xo (pt2 Rg pa Xo key f F w t y₀ y₁ a) =
      some (tyOf Rg pa (fromCols key.A key.Aρ) a) :=
  tyPt_cpPre_two Rg pa Xo key f F w t a _

open Classical in
omit [SampleableType Y] [DecidableEq (CPXc Xo R Y d κ m r n s k N M)] in
/-- **An attempt's point has probability at most `t_y`'s largest point mass.** -/
theorem atD_snd_le (z : CPX Xo R Y d κ m r n s k N M) :
    ((atD Rg pa Xo key f F w t y₀ y₁).map Prod.snd) z ≤ gmaxAt Rg pa (fromCols key.A key.Aρ) := by
  have hm : (atD Rg pa Xo key f F w t y₀ y₁).map Prod.snd =
      (pa.comps Rg).map (pt2 Rg pa Xo key f F w t y₀ y₁) := by
    simp only [atD, PMF.map_bind, PMF.map_comp, Function.comp_def, map_fun_const]
    rfl
  rw [hm, PMF.map_apply]
  rcases hz : tyPt Xo z with _ | v
  · calc _ = (0 : ℝ≥0∞) := ENNReal.tsum_eq_zero.mpr fun a => by
          rw [if_neg]
          intro e
          rw [e, tyPt_pt2] at hz
          exact Option.some_ne_none _ hz
      _ ≤ _ := zero_le
  · calc _ ≤ gTy Rg pa (fromCols key.A key.Aρ) v := ENNReal.tsum_le_tsum fun a => by
          by_cases e : z = pt2 Rg pa Xo key f F w t y₀ y₁ a
          · rw [if_pos e, if_pos, mul_one]
            rw [e, tyPt_pt2] at hz
            exact Option.some.inj hz
          · rw [if_neg e]; exact zero_le
      _ ≤ _ := le_iSup (fun v => gTy Rg pa (fromCols key.A key.Aρ) v) v

open Classical in
/-- **The guess after an outcome caches an aborted point** that the programmed cache lacks (a
non-outer point). -/
noncomputable def hitI (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (g : CPProof R Y κ m r n s k → OracleComp (spec (CPX Xo R Y d κ m r n s k N M) Y) Bool)
    (p : Option (Transcript R κ m r n s k 0 × Y) × List (CPX Xo R Y d κ m r n s k N M)) : ℝ≥0∞ :=
  ∑' z, Pr[= z | (runRO (g (prfOf y₀ y₁ p.1))).run (progC pa Xo key f F w t y₀ y₁ c p.1)] *
    (if ∃ x ∈ p.2, z.2 x ≠ none ∧ progC pa Xo key f F w t y₀ y₁ c p.1 x = none ∧ x ∉ OuterPts Xo
      then 1 else 0)

open Classical in
/-- **The aborted points are hit with probability at most `T·Q₂·gmaxAt`**, for a guess that caches
at most `Q₂` new non-outer points. -/
theorem hits_le (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (g : CPProof R Y κ m r n s k → OracleComp (spec (CPX Xo R Y d κ m r n s k N M) Y) Bool)
    (Q₂ : ℕ) (hguess : ∀ π c', ∀ z ∈ support ((runRO (g π)).run c'),
      ∃ S : Finset (CPX Xo R Y d κ m r n s k N M), S.card ≤ Q₂ ∧
        ∀ x, z.2 x ≠ none → c' x = none → x ∉ OuterPts Xo → x ∈ S)
    (T : ℕ) :
    ∑' p, FS.idealLoop (atD Rg pa Xo key f F w t y₀ y₁) T p *
        hitI pa Xo key f F w t y₀ y₁ c g p ≤
      T * Q₂ * gmaxAt Rg pa (fromCols key.A key.Aρ) := by
  have h := FS.aborted_roots_le (atD Rg pa Xo key f F w t y₀ y₁)
    (fun o => (FS.lawP ((runRO (g (prfOf y₀ y₁ o))).run
      (progC pa Xo key f F w t y₀ y₁ c o))).map fun z => (o, z))
    (fun wz x => wz.2.2 x ≠ none ∧ progC pa Xo key f F w t y₀ y₁ c wz.1 x = none ∧
      x ∉ OuterPts Xo) Q₂ _ (atD_snd_le Rg pa Xo key f F w t y₀ y₁) (fun o wz hwz => by
        rw [PMF.support_map] at hwz
        obtain ⟨z, hz, rfl⟩ := hwz
        have hz' : z ∈ support ((runRO (g (prfOf y₀ y₁ o))).run
            (progC pa Xo key f F w t y₀ y₁ c o)) := by
          by_contra hn
          exact (PMF.mem_support_iff _ _).mp hz
            (by rw [FS.lawP_apply]; exact (probOutput_eq_zero_iff _ _).mpr hn)
        obtain ⟨S, hS, hSx⟩ := hguess _ _ z hz'
        exact ⟨S, hS, fun x hx => hSx x hx.1 hx.2.1 hx.2.2⟩) T
  refine le_of_eq_of_le (tsum_congr fun p => congrArg _ ?_) h
  rw [tsum_map_mul]
  unfold hitI
  refine tsum_congr fun z => ?_
  rw [FS.lawP_apply]
  congr 1
  dsimp only
  split_ifs <;> rfl

/-- The guess's value after an outcome, from the programmed cache. -/
noncomputable def progV (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (g : CPProof R Y κ m r n s k → OracleComp (spec (CPX Xo R Y d κ m r n s k N M) Y) Bool)
    (o : Option (Transcript R κ m r n s k 0 × Y)) : ℝ≥0∞ :=
  Pr[= true | (runRO (g (prfOf y₀ y₁ o))).run' (progC pa Xo key f F w t y₀ y₁ c o)]

omit [NeZero d] [Algebra (ZMod q) R] [Fintype R] [Fintype Y] [Nonempty Y] in
theorem outV_eq_progV (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (g : CPProof R Y κ m r n s k → OracleComp (spec (CPX Xo R Y d κ m r n s k N M) Y) Bool)
    (o : Option (Transcript R κ m r n s k 0 × Y)) :
    outV Xo (stK pa.st₀ key f F) (tAOf key w t.ρ) (tBOf key w t.ρ) (fun π => runRO (g π)) y₀ y₁ c o =
      progV pa Xo key f F w t y₀ y₁ c g o := by
  rcases o with _ | o <;> rfl

open Classical in
/-- **The attempts' loop against the staged outcome**, both ways, from a cache without the
attempts' points: `C(T,2)·collYAt` for collisions, `T·Q₂·gmaxAt` for hits on aborted points. -/
theorem loop_le (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (hc : ∀ a, c (pt2 Rg pa Xo key f F w t y₀ y₁ a) = none)
    (g : CPProof R Y κ m r n s k → OracleComp (spec (CPX Xo R Y d κ m r n s k N M) Y) Bool)
    (Q₂ : ℕ) (hguess : ∀ π c', ∀ z ∈ support ((runRO (g π)).run c'),
      ∃ S : Finset (CPX Xo R Y d κ m r n s k N M), S.card ≤ Q₂ ∧
        ∀ x, z.2 x ≠ none → c' x = none → x ∉ OuterPts Xo → x ∈ S)
    (T : ℕ) :
    ∑' a, (pmfPi fun _ : Fin T => pa.comps Rg) a *
        Pr[= true | (runRO (cpLoop Rg pa Xo (stK pa.st₀ key f F) w t y₀ y₁ T a) >>=
          fun π => runRO (g π)).run' c] ≤
      ∑' o, FS.firstD ((atD Rg pa Xo key f F w t y₀ y₁).map Prod.fst) T o *
          progV pa Xo key f F w t y₀ y₁ c g o +
        ((T.choose 2 : ℕ) * collYAt Rg pa (fromCols key.A key.Aρ) +
          T * Q₂ * gmaxAt Rg pa (fromCols key.A key.Aρ)) ∧
    ∑' o, FS.firstD ((atD Rg pa Xo key f F w t y₀ y₁).map Prod.fst) T o *
          progV pa Xo key f F w t y₀ y₁ c g o ≤
      ∑' a, (pmfPi fun _ : Fin T => pa.comps Rg) a *
          Pr[= true | (runRO (cpLoop Rg pa Xo (stK pa.st₀ key f F) w t y₀ y₁ T a) >>=
            fun π => runRO (g π)).run' c] +
        ((T.choose 2 : ℕ) * collYAt Rg pa (fromCols key.A key.Aρ) +
          T * Q₂ * gmaxAt Rg pa (fromCols key.A key.Aρ)) := by
  set Mat := fromCols key.A key.Aρ
  set PV := progV pa Xo key f F w t y₀ y₁ c g
  set HI := hitI pa Xo key f F w t y₀ y₁ c g
  set Rr : (Fin T → CPComps R d m r pa.Bo) → ℝ≥0∞ := fun a =>
    Pr[= true | (runRO (cpLoop Rg pa Xo (stK pa.st₀ key f F) w t y₀ y₁ T a) >>=
      fun π => runRO (g π)).run' c]
  set run := fun a => cpIdealRun Rg pa Xo key f F w t y₀ y₁ T a c
  have hfresh : ∀ a, TyD Rg pa Mat a → FreshL Rg pa Xo key f F w t y₀ y₁ T a c :=
    fun a ha => ⟨fun j => hc _, fun j j' hjj e => ha j j' hjj (by
      have h := congrArg (tyPt Xo) e
      rw [tyPt_pt2, tyPt_pt2] at h
      exact Option.some.inj h)⟩
  have hreal : ∀ a, FreshL Rg pa Xo key f F w t y₀ y₁ T a c → Rr a =
      ∑' q, Pr[= q | run a] * Pr[= true | (runRO (g (prfOf y₀ y₁ q.1))).run' q.2.2] := by
    intro a hf
    simp only [Rr, run]
    rw [run'_bind_tsum, loop_fresh_eq Rg pa Xo key f F w t y₀ y₁ T a c hf, tsum_probOutput_map_mul]
  have hcmp : ∀ a, FreshL Rg pa Xo key f F w t y₀ y₁ T a c → ∀ q ∈ support (run a),
      Pr[= true | (runRO (g (prfOf y₀ y₁ q.1))).run' q.2.2] ≤ PV q.1 + HI (q.1, q.2.1) ∧
        PV q.1 ≤ Pr[= true | (runRO (g (prfOf y₀ y₁ q.1))).run' q.2.2] + HI (q.1, q.2.1) := by
    intro a hf q hq
    obtain ⟨h1, h2, h3, -⟩ := idealRun_cache Rg pa Xo key f F w t y₀ y₁ T a c hf q hq
    have hag := FS.runRO_agree_le (g (prfOf y₀ y₁ q.1)) {x | x ∈ q.2.1} q.2.2
      (progC pa Xo key f F w t y₀ y₁ c q.1) (fun x hx => h1 x hx) (fun x hx => h2 x hx) true
    have hhit : Pr[FS.HitsD {x | x ∈ q.2.1} | (runRO (g (prfOf y₀ y₁ q.1))).run
        (progC pa Xo key f F w t y₀ y₁ c q.1)] ≤ HI (q.1, q.2.1) := by
      rw [probEvent_eq_tsum_ite]
      refine ENNReal.tsum_le_tsum fun z => ?_
      split_ifs with hz hz'
      · rw [mul_one]
      · exfalso
        obtain ⟨x, hx, hzx⟩ := hz
        obtain ⟨j, rfl⟩ := h3 x hx
        exact hz' ⟨_, hx, hzx, h2 _ hx, notMem_outerPts Xo (z := (stK pa.st₀ key f F, _)) rfl⟩
      · exact zero_le
      · exact zero_le
    exact ⟨hag.1.trans (add_le_add le_rfl hhit), hag.2.trans (add_le_add le_rfl hhit)⟩
  -- the laws over the tape
  have hlawV : ∑' a, (pmfPi fun _ : Fin T => pa.comps Rg) a * ∑' q, Pr[= q | run a] * PV q.1 =
      ∑' o, FS.firstD ((atD Rg pa Xo key f F w t y₀ y₁).map Prod.fst) T o * PV o := by
    rw [idealRun_law Rg pa Xo key f F w t y₀ y₁ T c fun p => PV p.1,
      ← FS.idealLoop_fst, tsum_map_mul]
  have hlawH : ∑' a, (pmfPi fun _ : Fin T => pa.comps Rg) a *
      ∑' q, Pr[= q | run a] * HI (q.1, q.2.1) ≤ T * Q₂ * gmaxAt Rg pa Mat := by
    rw [idealRun_law Rg pa Xo key f F w t y₀ y₁ T c HI]
    exact hits_le Rg pa Xo key f F w t y₀ y₁ c g Q₂ hguess T
  have hcoll := tyD_not_le Rg pa Mat T
  have hsum : ∀ a, ∑' q, Pr[= q | run a] * (1 : ℝ≥0∞) ≤ 1 := fun a => by
    rw [ENNReal.tsum_mul_right, mul_one]; exact tsum_probOutput_le_one
  have hsplit : ∀ X Z : (Fin T → CPComps R d m r pa.Bo) → ℝ≥0∞,
      ∑' a, (pmfPi fun _ : Fin T => pa.comps Rg) a * (X a + Z a) =
        ∑' a, (pmfPi fun _ : Fin T => pa.comps Rg) a * X a +
          ∑' a, (pmfPi fun _ : Fin T => pa.comps Rg) a * Z a := fun X Z => by
    simp only [mul_add, ENNReal.tsum_add]
  constructor
  · calc _ ≤ ∑' a, (pmfPi fun _ : Fin T => pa.comps Rg) a *
          ((∑' q, Pr[= q | run a] * PV q.1 + ∑' q, Pr[= q | run a] * HI (q.1, q.2.1)) +
            (if TyD Rg pa Mat a then 0 else 1)) := by
          refine ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl ?_
          by_cases ha : TyD Rg pa Mat a
          · rw [if_pos ha, add_zero, ← ENNReal.tsum_add]
            refine (le_of_eq (hreal a (hfresh a ha))).trans ?_
            refine ENNReal.tsum_le_tsum fun q => ?_
            rcases eq_or_ne (Pr[= q | run a]) 0 with h0 | h0
            · simp [h0]
            rw [← mul_add]
            refine mul_le_mul' le_rfl (hcmp a (hfresh a ha) q ?_).1
            by_contra hn; exact h0 ((probOutput_eq_zero_iff _ _).mpr hn)
          · rw [if_neg ha]; exact probOutput_le_one.trans le_add_self
      _ = _ := by rw [hsplit, hsplit, hlawV]
      _ ≤ _ := by
          rw [add_assoc]
          refine add_le_add le_rfl ?_
          rw [add_comm]
          exact add_le_add hcoll hlawH
  · calc _ = ∑' a, (pmfPi fun _ : Fin T => pa.comps Rg) a * ∑' q, Pr[= q | run a] * PV q.1 :=
          hlawV.symm
      _ ≤ ∑' a, (pmfPi fun _ : Fin T => pa.comps Rg) a *
          ((Rr a + ∑' q, Pr[= q | run a] * HI (q.1, q.2.1)) +
            (if TyD Rg pa Mat a then 0 else 1)) := by
          refine ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl ?_
          by_cases ha : TyD Rg pa Mat a
          · rw [if_pos ha, add_zero, hreal a (hfresh a ha), ← ENNReal.tsum_add]
            refine ENNReal.tsum_le_tsum fun q => ?_
            rcases eq_or_ne (Pr[= q | run a]) 0 with h0 | h0
            · simp [h0]
            rw [← mul_add]
            refine mul_le_mul' le_rfl (hcmp a (hfresh a ha) q ?_).2
            by_contra hn; exact h0 ((probOutput_eq_zero_iff _ _).mpr hn)
          · rw [if_neg ha]
            refine le_trans ?_ le_add_self
            calc _ ≤ ∑' q, Pr[= q | run a] * (1 : ℝ≥0∞) := ENNReal.tsum_le_tsum fun q =>
                  mul_le_mul' le_rfl probOutput_le_one
              _ ≤ 1 := hsum a
      _ = _ := by rw [hsplit, hsplit]
      _ ≤ _ := by
          rw [add_assoc]
          refine add_le_add le_rfl ?_
          rw [add_comm]
          exact add_le_add hcoll hlawH

end Loop

end CALLA.LNP22
