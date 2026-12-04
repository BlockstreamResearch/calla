import CALLA.FS.KSRec

/-! # Finding the tree

The first error term of knowledge soundness (`FS/KS.lean`): the replay extractor fails to find a
tree for an accepted proof with probability at most `2·Q'/#C`.

- **A computation's law as a `PMF`** (`lawP`). A `ProbComp` never fails, so its law is a `PMF`,
  and binds, maps, uniform draws and the lazy scan compute as `PMF`s.
- **One context** (`scanOthers_fail_le`). Fix the point of the last round and the run up to it.
  Draw its answer `y`, run on, and scan the other challenges. The run is accepted while the scan
  finds fewer than two others with probability at most `2/#C`.
  - The scan visits every challenge, so it finds two exactly when two other challenges are
    accepted, whatever the order (`scanT`).
  - With a table of continuations, one per challenge (`scanL_eq`, `pmfPiF_update_map`), a challenge
    `c₀` loses when it is accepted and fewer than two others are. At most two challenges lose in
    any table (`card_lonely_le`). -/

open OracleComp OracleSpec ENNReal

namespace CALLA.FS

/-! ## A computation's law as a `PMF` -/

section Law

/-- **A computation's law**, a `PMF`: a `ProbComp` never fails. -/
noncomputable def lawP {α : Type} (g : ProbComp α) : PMF α :=
  ⟨fun a => Pr[= a | g], by
    have h := (probT g).tsum_coe
    rw [tsum_option _ ENNReal.summable, probT_none, zero_add] at h
    simp only [probT_some] at h
    rw [← h]
    exact ENNReal.summable.hasSum⟩

theorem lawP_apply {α : Type} (g : ProbComp α) (a : α) : lawP g a = Pr[= a | g] := rfl

theorem probEvent_eq_lawP {α : Type} (g : ProbComp α) (E : α → Prop) :
    Pr[E | g] = (lawP g).toOuterMeasure {a | E a} := by
  rw [probEvent_eq_tsum_indicator, PMF.toOuterMeasure_apply]
  rfl

theorem lawP_bind {α β : Type} (a : ProbComp α) (f : α → ProbComp β) :
    lawP (a >>= f) = (lawP a).bind fun x => lawP (f x) := by
  ext b
  rw [lawP_apply, probOutput_bind_eq_tsum, PMF.bind_apply]
  rfl

theorem lawP_pure {α : Type} (a : α) : lawP (pure a : ProbComp α) = PMF.pure a := by
  ext b
  rw [lawP_apply, ← probT_some, probT_pure, PMF.pure_apply, PMF.pure_apply]
  split_ifs with h₁ h₂ h₂ <;> first | rfl | simp_all

theorem lawP_map {α β : Type} (f : α → β) (g : ProbComp α) : lawP (f <$> g) = (lawP g).map f := by
  rw [← bind_pure_comp, lawP_bind]
  simp only [lawP_pure]
  rfl

theorem lawP_uniform {α : Type} [SampleableType α] [Fintype α] [Nonempty α] :
    lawP ($ᵗ α) = PMF.uniformOfFintype α := by
  ext a
  rw [lawP_apply, probOutput_uniformSample, PMF.uniformOfFintype_apply]

/-- **The scan's law** is the lazy `PMF` scan of the entries' laws. -/
theorem lawP_scanM {C T : Type} (get : C → ProbComp (Option T)) :
    ∀ (l : List C) (k : ℕ), lawP (scanM get l k) = scanL (fun c => lawP (get c)) l k
  | [], _ => by simp [scanM, scanL, lawP_pure]
  | _ :: _, 0 => by simp [scanM, scanL, lawP_pure]
  | c :: l, k + 1 => by
    simp only [scanM, scanL, lawP_bind]
    congr 1; funext o
    rcases o with _ | t
    · exact lawP_scanM get l (k + 1)
    · simp only [lawP_map, lawP_scanM get l k]

/-- **A uniform answer, decoded**: averaging over `Y` is averaging over `C`, then over `Z`. -/
theorem uniform_bind_equiv {Y C Z β : Type} [Fintype Y] [Nonempty Y] [Fintype C] [Nonempty C]
    [Fintype Z] [Nonempty Z] (eY : Y ≃ C × Z) (f : Y → PMF β) :
    (PMF.uniformOfFintype Y).bind f = (PMF.uniformOfFintype C).bind fun c =>
      (PMF.uniformOfFintype Z).bind fun z => f (eY.symm (c, z)) := by
  ext b
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  rw [← Equiv.sum_comp eY.symm, Fintype.sum_prod_type, Fintype.card_congr eY, Fintype.card_prod,
    Nat.cast_mul, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
      (Or.inl (ENNReal.natCast_ne_top _))]
  simp only [Finset.mul_sum, mul_assoc]

end Law

/-! ## Counting the challenges that lose -/

section Count

variable {C β : Type} [Fintype C] [DecidableEq C]

/-- The accepted entries of a table other than `c₀`. -/
def others (c₀ : C) (T : C → Option β) : ℕ :=
  (Finset.univ.filter fun c => c ≠ c₀ ∧ (T c).isSome).card

/-- **At most two challenges lose**: accepted, with fewer than two other accepted challenges. -/
theorem card_lonely_le (T : C → Option β) :
    (Finset.univ.filter fun c₀ => (T c₀).isSome ∧ others c₀ T < 2).card ≤ 2 := by
  by_cases h : ∃ c₀, (T c₀).isSome ∧ others c₀ T < 2
  · obtain ⟨c₀, hc₀, hlt⟩ := h
    have hA : (Finset.univ.filter fun c => (T c).isSome).card ≤ 2 := by
      have he : (Finset.univ.filter fun c => c ≠ c₀ ∧ (T c).isSome) =
          (Finset.univ.filter fun c => (T c).isSome).erase c₀ := by
        ext c; simp
      unfold others at hlt
      rw [he, Finset.card_erase_of_mem (by simp [hc₀])] at hlt
      omega
    refine le_trans (Finset.card_le_card fun c hc => ?_) hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact hc.1
  · simp only [not_exists, not_and, not_lt] at h
    rw [Finset.card_eq_zero.mpr]
    · omega
    · ext c₀
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and, not_lt]
      exact h c₀

/-- **The average over `c₀`** of losing is at most `2/#C`, for any law of the table. -/
theorem avg_lonely_le [Nonempty C] (μ : PMF (C → Option β)) :
    ∑ c₀, (Fintype.card C : ℝ≥0∞)⁻¹ *
      μ.toOuterMeasure {T | (T c₀).isSome ∧ others c₀ T < 2} ≤ 2 / Fintype.card C := by
  classical
  set n : ℝ≥0∞ := (Fintype.card C : ℝ≥0∞)
  calc ∑ c₀, n⁻¹ * μ.toOuterMeasure {T | (T c₀).isSome ∧ others c₀ T < 2}
      = ∑' T, ∑ c₀, n⁻¹ * {T : C → Option β | (T c₀).isSome ∧ others c₀ T < 2}.indicator μ T := by
        simp only [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
        exact (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
    _ ≤ ∑' T, μ T * (2 / n) := ENNReal.tsum_le_tsum fun T => by
        simp only [Set.indicator_apply, Set.mem_setOf_eq, mul_ite, mul_zero]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        calc ((Finset.univ.filter fun c₀ => (T c₀).isSome ∧ others c₀ T < 2).card : ℝ≥0∞) *
              (n⁻¹ * μ T)
            ≤ 2 * (n⁻¹ * μ T) := by
              gcongr
              exact_mod_cast card_lonely_le T
          _ = μ T * (2 / n) := by rw [div_eq_mul_inv]; ring
    _ = 2 / n := by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

end Count

/-! ## One context -/

section Context

variable {Y C Z T : Type} [Fintype Y] [Nonempty Y] [SampleableType Y] [Fintype C] [Nonempty C]
  [DecidableEq C] [Fintype Z] [Nonempty Z] [SampleableType Z]

/-- **The scan of the other challenges**: in a uniformly random order, each challenge `c ≠ c₀`
gets a fresh `z` and the continuation at `eY.symm (c, z)`, until two are accepted. -/
noncomputable def scanOthers (eY : Y ≃ C × Z) (cont : Y → ProbComp (Option T)) (c₀ : C) :
    ProbComp (List (C × T)) := do
  let σ ← (letI := SampleableType.ofFintype (Equiv.Perm C); $ᵗ (Equiv.Perm C))
  scanM (fun c => if c = c₀ then pure none else do
    let z ← $ᵗ Z
    cont (eY.symm (c, z))) (LNP22.permList σ) 2

/-- The law of the continuation at a challenge, with a fresh `z`. -/
noncomputable def contLaw (eY : Y ≃ C × Z) (cont : Y → ProbComp (Option T)) (c : C) :
    PMF (Option T) :=
  lawP (do
    let z ← $ᵗ Z
    cont (eY.symm (c, z)))

omit [Fintype Y] [Nonempty Y] [SampleableType Y] [Nonempty C] [Fintype Z] [Nonempty Z]
  [SampleableType Z] in
/-- **The scan finds two exactly when two are accepted**, whatever the order: a scan that does
not find two leaves fewer than two other accepted challenges. -/
theorem others_lt_of_scanT (tbl : C → Option T) (σ : Equiv.Perm C) (c₀ : C)
    (h : (scanT tbl (LNP22.permList σ) 2).length ≠ 2) : others c₀ tbl < 2 := by
  classical
  unfold scanT at h
  rw [List.length_take, List.length_filterMap_eq_countP, List.countP_eq_length_filter] at h
  simp only [Option.isSome_map] at h
  have hnd := (LNP22.permList_nodup σ).filter (fun c => (tbl c).isSome)
  rw [← List.toFinset_card_of_nodup hnd] at h
  have hset : ((LNP22.permList σ).filter fun c => (tbl c).isSome).toFinset =
      Finset.univ.filter fun c => (tbl c).isSome := by
    ext c; simp [LNP22.mem_permList]
  rw [hset] at h
  have hle : others c₀ tbl ≤ (Finset.univ.filter fun c => (tbl c).isSome).card :=
    Finset.card_le_card fun c hc => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact hc.2
  omega

omit [Fintype Y] [Nonempty Y] [SampleableType Y] [Nonempty C] [Fintype Z] [Nonempty Z] in
/-- **The scan's law**: a table of continuations, `none` at `c₀`, scanned in a uniform order. -/
theorem lawP_scanOthers (eY : Y ≃ C × Z) (cont : Y → ProbComp (Option T)) (c₀ : C) :
    lawP (scanOthers eY cont c₀) = (PMF.uniformOfFintype (Equiv.Perm C)).bind fun σ =>
      (pmfPiF (Function.update (contLaw eY cont) c₀ (PMF.pure none))).map
        (scanT · (LNP22.permList σ) 2) := by
  rw [scanOthers, lawP_bind, @lawP_uniform _ (SampleableType.ofFintype _)]
  congr 1; funext σ
  rw [lawP_scanM, scanL_eq _ _ (LNP22.permList_nodup σ)]
  congr 2; funext c
  by_cases hc : c = c₀
  · subst hc; simp [lawP_pure]
  · simp [hc, contLaw]

omit [Fintype Y] [Nonempty Y] [SampleableType Y] [Nonempty C] [Fintype Z] [Nonempty Z] in
/-- **At one `c₀`**: accepted at `c₀` and the scan fails is at most "`c₀` loses" in a table of
continuations, one per challenge. -/
theorem fail_at_le (eY : Y ≃ C × Z) (cont : Y → ProbComp (Option T)) (c₀ : C) :
    ((contLaw eY cont c₀).bind fun a => (lawP (scanOthers eY cont c₀)).map (a, ·)).toOuterMeasure
        {o | o.1.isSome ∧ o.2.length ≠ 2} ≤
      (pmfPiF (contLaw eY cont)).toOuterMeasure {T | (T c₀).isSome ∧ others c₀ T < 2} := by
  set D := contLaw eY cont
  have hinv : ∀ (a : C → Option T) v, others c₀ (Function.update a c₀ v) = others c₀ a := by
    intro a v
    unfold others
    congr 1
    refine Finset.filter_congr fun c _ => ?_
    constructor
    · rintro ⟨hc, h⟩; exact ⟨hc, by rwa [Function.update_of_ne hc] at h⟩
    · rintro ⟨hc, h⟩; exact ⟨hc, by rwa [Function.update_of_ne hc]⟩
  have hR : (pmfPiF D).toOuterMeasure {T | (T c₀).isSome ∧ others c₀ T < 2} =
      ((D c₀).bind fun v => ((pmfPiF D).map (others c₀)).map (v, ·)).toOuterMeasure
        {p | p.1.isSome ∧ p.2 < 2} := by
    rw [← pmfPiF_indep D c₀ (others c₀) hinv, PMF.toOuterMeasure_map_apply]
    rfl
  have hS : (lawP (scanOthers eY cont c₀)).toOuterMeasure {l | l.length ≠ 2} ≤
      ((pmfPiF D).map (others c₀)).toOuterMeasure {n | n < 2} := by
    rw [lawP_scanOthers, PMF.toOuterMeasure_bind_apply, ← pmfPiF_update_map D c₀ (PMF.pure none)
      (others c₀) hinv, PMF.toOuterMeasure_map_apply]
    calc ∑' σ, PMF.uniformOfFintype (Equiv.Perm C) σ *
          ((pmfPiF (Function.update D c₀ (PMF.pure none))).map
            (scanT · (LNP22.permList σ) 2)).toOuterMeasure {l | l.length ≠ 2}
        ≤ ∑' σ, PMF.uniformOfFintype (Equiv.Perm C) σ *
          (pmfPiF (Function.update D c₀ (PMF.pure none))).toOuterMeasure
            (others c₀ ⁻¹' {n | n < 2}) := ENNReal.tsum_le_tsum fun σ => by
          refine mul_le_mul' le_rfl ?_
          rw [PMF.toOuterMeasure_map_apply]
          exact MeasureTheory.measure_mono fun tbl h => others_lt_of_scanT tbl σ c₀ h
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hR, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  refine ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl ?_
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  rcases a with _ | t
  · simp
  · simpa using hS

/-- **One context**: draw the answer `y` at the last round's point and run on; then scan the
other challenges. The run is accepted while the scan finds fewer than two others with probability
at most `2/#C`. -/
theorem scanOthers_fail_le (eY : Y ≃ C × Z) (cont : Y → ProbComp (Option T)) :
    Pr[fun o => o.1.isSome ∧ o.2.length ≠ 2 | do
      let y ← $ᵗ Y
      let a ← cont y
      let l ← scanOthers eY cont (eY y).1
      pure (a, l)] ≤ 2 / Fintype.card C := by
  rw [probEvent_eq_lawP]
  have hlaw : lawP (do
      let y ← $ᵗ Y
      let a ← cont y
      let l ← scanOthers eY cont (eY y).1
      pure (a, l)) = (PMF.uniformOfFintype C).bind fun c₀ =>
        (contLaw eY cont c₀).bind fun a => (lawP (scanOthers eY cont c₀)).map (a, ·) := by
    rw [lawP_bind, lawP_uniform, uniform_bind_equiv eY]
    congr 1; funext c₀
    simp only [contLaw, lawP_bind, lawP_uniform, lawP_pure, Equiv.apply_symm_apply, PMF.bind_bind]
    rfl
  rw [hlaw, PMF.toOuterMeasure_bind_apply, tsum_fintype]
  calc ∑ c₀, PMF.uniformOfFintype C c₀ *
        ((contLaw eY cont c₀).bind fun a => (lawP (scanOthers eY cont c₀)).map (a, ·)).toOuterMeasure
          {o | o.1.isSome ∧ o.2.length ≠ 2}
      ≤ ∑ c₀, (Fintype.card C : ℝ≥0∞)⁻¹ *
          (pmfPiF (contLaw eY cont)).toOuterMeasure {T | (T c₀).isSome ∧ others c₀ T < 2} :=
        Finset.sum_le_sum fun c₀ _ => by
          rw [PMF.uniformOfFintype_apply]
          exact mul_le_mul' le_rfl (fail_at_le eY cont c₀)
    _ ≤ 2 / Fintype.card C := avg_lonely_le _

end Context

/-! ## Runs from a context -/

section Runs

variable {X Y : Type} [DecidableEq X] [SampleableType Y]

/-- Comparing two binds pointwise on the first computation's support. -/
theorem probEvent_bind_le_bind {α β γ : Type} (m : ProbComp α) (f : α → ProbComp β)
    (g : α → ProbComp γ) (p : β → Prop) (q : γ → Prop)
    (h : ∀ a ∈ support m, Pr[p | f a] ≤ Pr[q | g a]) : Pr[p | m >>= f] ≤ Pr[q | m >>= g] := by
  rw [probEvent_bind_eq_tsum, probEvent_bind_eq_tsum]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ support m
  · exact mul_le_mul' le_rfl (h a ha)
  · simp [probOutput_eq_zero_of_not_mem_support ha]

/-- Comparing two point masses. -/
theorem probEvent_pure_le_pure {β γ : Type} (a : β) (b : γ) (p : β → Prop) (q : γ → Prop)
    (h : p a → q b) : Pr[p | (pure a : ProbComp β)] ≤ Pr[q | (pure b : ProbComp γ)] := by
  classical
  by_cases ha : p a
  · rw [probEvent_pure, probEvent_pure, if_pos ha, if_pos (h ha)]
  · rw [probEvent_pure, if_neg ha]
    exact zero_le

/-- A run resumed from one of its contexts is a run. -/
theorem mem_support_runH_of_resume {α : Type} (oa : OracleComp (spec X Y) α) (j : ℕ)
    (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)) (c : Ctx X Y α)
    (hc : Sum.inr c ∈ support (upTo j oa s h)) (y : Y)
    (z : α × (hSpec X Y).QueryCache × QueryLog (spec X Y)) (hz : z ∈ support (resume c y)) :
    z ∈ support (runH oa s h) := by
  rw [mem_support_iff_of_evalDist_eq (runH_eq_upTo oa j s h), support_bind, Set.mem_iUnion₂]
  refine ⟨Sum.inr c, hc, ?_⟩
  simp only [Sum.elim_inr, support_bind, Set.mem_iUnion₂, support_uniformSample]
  exact ⟨y, Set.mem_univ _, hz⟩

/-- **A resumed run replays to its context**, and its cache holds the context's answer. -/
theorem resume_replay {α : Type} (oa : OracleComp (spec X Y) α) (j : ℕ)
    (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y)) (c : Ctx X Y α)
    (hc : Sum.inr c ∈ support (upTo j oa s h)) (y : Y)
    (z : α × (hSpec X Y).QueryCache × QueryLog (spec X Y)) (hz : z ∈ support (resume c y)) :
    (∃ L, z.2.2 = h ++ L ∧ replayTo c.pt L oa s h = some c) ∧ z.2.1 c.pt = some y := by
  obtain ⟨-, -, L₀, hH, hR⟩ := upTo_ctx oa j s h c hc
  obtain ⟨L, hL⟩ := runH_hist _ _ _ z hz
  refine ⟨⟨L₀ ++ ⟨Sum.inr c.pt, y⟩ :: L, ?_, hR _⟩, ?_⟩
  · rw [hL, QueryLog.logQuery, QueryLog.singleton, hH]
    simp
  · exact runH_cache_mono _ _ _ z hz (QueryCache.cacheQuery_self c.cache c.pt y)

end Runs

/-! ## The verifier's entries -/

/-- The verifier's entry of round `i` is among its entries. -/
theorem mem_roundEntries {X Y : Type} {r : ℕ} (q : Fin r → X) (ys : Fin r → Y) (i : Fin r) :
    ∀ k, (i : ℕ) < k → (⟨Sum.inr (i, q i), ys i⟩ :
      (t : (spec (Fin r × X) Y).Domain) × (spec (Fin r × X) Y).Range t) ∈ roundEntries q ys k
  | 0, h => absurd h (Nat.not_lt_zero _)
  | k + 1, h => by
    simp only [roundEntries]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · exact List.mem_append_left _ (mem_roundEntries q ys i k h)
    · have hk : k < r := h ▸ i.2
      rw [dif_pos hk]
      refine List.mem_append_right _ ?_
      have hi : (⟨k, hk⟩ : Fin r) = i := Fin.ext h.symm
      subst hi
      exact List.mem_singleton_self _

/-! ## The game -/

section Game

variable {PP Stmt Wit Coin Tr X X₀ Y : Type} {r : ℕ} [DecidableEq X] [DecidableEq Y]
  [SampleableType Y] [Inhabited Y] [Fintype Y] [Nonempty Y]
  (P : FSProt PP Stmt Wit Coin Tr X X₀ Y r)

omit [Fintype Y] [Nonempty Y] in
/-- **An accepted combined run** carries a proof, and its final cache holds the proof's answers at
the proof's points. -/
theorem ksMain_accept
    (Pv : Prover PP Stmt (Option (Tr × (Fin r → Y))) (Fin r × (X × (Fin r → Option Y))) Y)
    (pp : PP) :
    ∀ z ∈ support (runH (ksMain P Pv pp) ∅ []), z.1.2 = true →
      ∃ x t, z.1.1 = (x, some t) ∧ ∀ i, z.2.1 (i, P.chain.preOf pp x t i) = some (t.2 i) := by
  intro z hz hok
  have hz₀ := hz
  rw [ksMain, mem_support_iff_of_evalDist_eq (runH_bind _ _ _ _), support_bind,
    Set.mem_iUnion₂] at hz
  obtain ⟨r₁, -, hz⟩ := hz
  rw [mem_support_iff_of_evalDist_eq (runH_bind _ _ _ _), support_bind, Set.mem_iUnion₂] at hz
  obtain ⟨r₂, hr₂, hz⟩ := hz
  rw [runH_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  rcases hπ : r₁.1.2 with _ | t
  · rw [hπ] at hr₂
    simp only [fsVerify] at hr₂
    rw [runH_pure, support_pure, Set.mem_singleton_iff] at hr₂
    rw [hr₂] at hok
    exact absurd hok (by simp)
  · rw [hπ] at hr₂
    have hH := verify_hist_accept P pp r₁.1.1 t r₁.2.1 r₁.2.2 r₂ hr₂ hok
    obtain ⟨L, hL, hC⟩ := runH_hist_cached _ _ _ _ hz₀
    refine ⟨r₁.1.1, t, Prod.ext rfl hπ, fun i => hC _ _ ?_⟩
    rw [List.nil_append] at hL
    rw [← hL]
    show _ ∈ r₂.2.2
    rw [hH]
    exact List.mem_append_right _ (mem_roundEntries _ _ i r i.2)

/-- The last round's point of an accepted combined run. -/
noncomputable def lastPt (ℓ : Fin r) (pp : PP) :
    (Stmt × Option (Tr × (Fin r → Y))) × Bool → Option (Fin r × (X × (Fin r → Option Y)))
  | ((x, some t), true) => some (ℓ, P.chain.preOf pp x t ℓ)
  | _ => none

variable {R : PP → Stmt → Wit → Prop} {C Z Op Sol : Type} [Fintype C] [Nonempty C]
  [DecidableEq C] [Fintype Z] [Nonempty Z] [SampleableType Z] [Inhabited Wit]

/-- **The found tree of a combined run**: from its history, when it is accepted. -/
noncomputable def treeOf (K : KSRec P R C Z Op Sol)
    (Pv : Prover PP Stmt (Option (Tr × (Fin r → Y))) (Fin r × (X × (Fin r → Option Y))) Y)
    (pp : PP)
    (z : ((Stmt × Option (Tr × (Fin r → Y))) × Bool) ×
      (hSpec (Fin r × (X × (Fin r → Option Y))) Y).QueryCache ×
      QueryLog (spec (Fin r × (X × (Fin r → Option Y))) Y)) :
    ProbComp (Option (Fin 3 → Tr × (Fin r → Y))) :=
  match z.1 with
  | ((x, some t), true) => fsTreeFrom P K Pv pp x t z.2.2
  | _ => pure none

/-- The continuation from a context, read as an acceptance at the context's point. -/
noncomputable def ctxCont (ℓ : Fin r) (pp : PP)
    (c : Ctx (Fin r × (X × (Fin r → Option Y))) Y ((Stmt × Option (Tr × (Fin r → Y))) × Bool))
    (y : Y) : ProbComp (Option (Tr × (Fin r → Y))) := do
  let res ← resume c y
  pure (accAt P ℓ c.pt.2 pp res.1)

omit [Inhabited Wit] in
/-- **One fresh index**: from its context, an accepted run whose last point is that context's, and
no tree, has probability at most `2/#C`. -/
theorem per_ctx_le (K : KSRec P R C Z Op Sol)
    (Pv : Prover PP Stmt (Option (Tr × (Fin r → Y))) (Fin r × (X × (Fin r → Option Y))) Y)
    (pp : PP) (j : ℕ)
    (c : Ctx (Fin r × (X × (Fin r → Option Y))) Y ((Stmt × Option (Tr × (Fin r → Y))) × Bool))
    (hc : Sum.inr c ∈ support (upTo j (ksMain P Pv pp) ∅ [])) :
    Pr[fun o => o.1.1.2 = true ∧ o.2 = none ∧ ∃ c' y', replayN j o.1.2.2 (ksMain P Pv pp) ∅ [] =
        some (c', y') ∧ lastPt P K.ℓ pp o.1.1 = some c'.pt |
      (($ᵗ Y) >>= resume c) >>= fun z => treeOf P K Pv pp z >>= fun tr => pure (z, tr)] ≤
      2 / Fintype.card C := by
  refine le_trans ?_ (scanOthers_fail_le K.eY (ctxCont P K.ℓ pp c))
  rw [bind_assoc]
  refine probEvent_bind_le_bind _ _ _ _ _ fun y _ => ?_
  simp only [ctxCont, bind_assoc, pure_bind]
  refine probEvent_bind_le_bind _ _ _ _ _ fun z hz => ?_
  by_cases hJ : z.1.2 = true ∧ ∃ c' y', replayN j z.2.2 (ksMain P Pv pp) ∅ [] = some (c', y') ∧
      lastPt P K.ℓ pp z.1 = some c'.pt
  · obtain ⟨hok, c', y', hR, hpt⟩ := hJ
    obtain ⟨L, hL, hR'⟩ := replayN_resume _ j ∅ [] c hc y z hz
    rw [List.nil_append] at hL
    rw [hL, hR'] at hR
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some_injective _ hR)
    have hzr := mem_support_runH_of_resume _ j ∅ [] c hc y z hz
    obtain ⟨x, t, h1, hC⟩ := ksMain_accept P Pv pp z hzr hok
    have hz1 : z.1 = ((x, some t), true) := Prod.ext h1 hok
    rw [hz1] at hpt
    have hpt' : c.pt = (K.ℓ, P.chain.preOf pp x t K.ℓ) := (Option.some_injective _ hpt).symm
    obtain ⟨⟨L', hL', hRT⟩, hy⟩ := resume_replay _ j ∅ [] c hc y z hz
    rw [List.nil_append] at hL'
    have hty : t.2 K.ℓ = y := by
      have h := hC K.ℓ
      rw [← hpt', hy] at h
      exact (Option.some_injective _ h).symm
    have hentry : scanEntry P K pp x t c = fun ch => if ch = (K.eY y).1 then pure none else
        (($ᵗ Z) >>= fun z => ctxCont P K.ℓ pp c (K.eY.symm (ch, z))) := by
      funext ch
      simp only [scanEntry, ctxCont, hpt', hty]
    have htree : treeOf P K Pv pp z =
        scanOthers K.eY (ctxCont P K.ℓ pp c) (K.eY y).1 >>= fun l => pure (twoOf t l) := by
      rw [treeOf, hz1]
      show fsTreeFrom P K Pv pp x t z.2.2 = _
      rw [fsTreeFrom, ← hpt', hL', hRT]
      simp only [hentry, scanOthers, bind_assoc]
    have hacc : accAt P K.ℓ c.pt.2 pp z.1 = some t := by
      rw [hz1, hpt']
      simp [accAt]
    rw [htree, bind_assoc, hacc]
    simp only [pure_bind]
    refine probEvent_bind_le_bind _ _ _ _ _ fun l _ => ?_
    exact probEvent_pure_le_pure _ _ _ _ fun h => ⟨rfl, (twoOf_eq_none t l).mp h.2.1⟩
  · refine le_of_eq_of_le (probEvent_eq_zero fun o ho hJ' => hJ ?_) zero_le
    simp only [support_bind, Set.mem_iUnion₂, support_pure, Set.mem_singleton_iff] at ho
    obtain ⟨tr, -, rfl⟩ := ho
    exact ⟨hJ'.1, hJ'.2.2⟩

omit [Inhabited Wit] in
/-- **Finding the tree** (ACK21 at the last round, under the random oracle): a prover with at
most `Q` queries to `H` is accepted while the extractor finds no tree with probability at most
`(Q + r)·2/#C`. -/
theorem tree_found_le (K : KSRec P R C Z Op Sol)
    (Pv : Prover PP Stmt (Option (Tr × (Fin r → Y))) (Fin r × (X × (Fin r → Option Y))) Y)
    (pp : PP) (Q : ℕ) (hQ : IsQueryBoundP (Pv pp) IsHQuery Q) :
    Pr[fun o => o.1.1.2 = true ∧ o.2 = none | do
      let z ← runH (ksMain P Pv pp) ∅ []
      let tr ← treeOf P K Pv pp z
      pure (z, tr)] ≤ (Q + r) * (2 / Fintype.card C) := by
  have hN := ksMain_queryBound P Pv pp Q hQ
  calc _ ≤ Pr[fun o => ∃ j ∈ Finset.range (Q + r), o.1.1.2 = true ∧ o.2 = none ∧
          ∃ c y, replayN j o.1.2.2 (ksMain P Pv pp) ∅ [] = some (c, y) ∧
            lastPt P K.ℓ pp o.1.1 = some c.pt |
        runH (ksMain P Pv pp) ∅ [] >>= fun z => treeOf P K Pv pp z >>= fun tr => pure (z, tr)] :=
        probEvent_mono fun o ho hE => by
          rw [support_bind, Set.mem_iUnion₂] at ho
          obtain ⟨z, hz, ho⟩ := ho
          simp only [support_bind, Set.mem_iUnion₂, support_pure, Set.mem_singleton_iff] at ho
          obtain ⟨tr, -, rfl⟩ := ho
          obtain ⟨x, t, h1, hC⟩ := ksMain_accept P Pv pp z hz hE.1
          obtain ⟨L₀, hL₀, j, c, y, hR, hpt, -⟩ :=
            exists_replayN_of_new (ksMain P Pv pp) ∅ [] z hz (K.ℓ, P.chain.preOf pp x t K.ℓ) rfl
              (by rw [hC]; simp)
          rw [List.nil_append] at hL₀
          refine ⟨j, Finset.mem_range.mpr ?_, hE.1, hE.2, c, y, by rw [hL₀]; exact hR, ?_⟩
          · by_contra hj
            rw [replayN_eq_none_of_bound (ksMain P Pv pp) (Q + r) hN ∅ [] z hz L₀
              (by rw [hL₀]; rfl) j (not_lt.mp hj)] at hR
            simp at hR
          · have hz1 : z.1 = ((x, some t), true) := Prod.ext h1 hE.1
            rw [hz1, hpt]
            rfl
    _ ≤ ∑ j ∈ Finset.range (Q + r), Pr[fun o => o.1.1.2 = true ∧ o.2 = none ∧
          ∃ c y, replayN j o.1.2.2 (ksMain P Pv pp) ∅ [] = some (c, y) ∧
            lastPt P K.ℓ pp o.1.1 = some c.pt |
        runH (ksMain P Pv pp) ∅ [] >>= fun z => treeOf P K Pv pp z >>= fun tr => pure (z, tr)] :=
        probEvent_exists_finset_le_sum _ _ _
    _ ≤ ∑ _j ∈ Finset.range (Q + r), 2 / (Fintype.card C : ℝ≥0∞) :=
        Finset.sum_le_sum fun j _ => ?_
    _ = (Q + r) * (2 / Fintype.card C) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        rfl
  rw [probEvent_def, evalDist_bind, runH_eq_upTo (ksMain P Pv pp) j, ← evalDist_bind,
    ← probEvent_def, bind_assoc, probEvent_bind_eq_tsum]
  calc _ ≤ ∑' o, Pr[= o | upTo j (ksMain P Pv pp) ∅ []] * (2 / Fintype.card C) :=
        ENNReal.tsum_le_tsum fun o => by
          by_cases ho : o ∈ support (upTo j (ksMain P Pv pp) ∅ [])
          · refine mul_le_mul' le_rfl ?_
            rcases o with r₀ | c
            · refine le_of_eq_of_le (probEvent_eq_zero fun o' ho' hJ => ?_) zero_le
              simp only [Sum.elim_inl, pure_bind, support_bind, Set.mem_iUnion₂,
                support_pure, Set.mem_singleton_iff] at ho'
              obtain ⟨tr, -, rfl⟩ := ho'
              obtain ⟨L₀, hH, hR⟩ := replayN_done (ksMain P Pv pp) j ∅ [] r₀ ho
              obtain ⟨-, -, c', y', hc', -⟩ := hJ
              rw [hH, List.nil_append, hR] at hc'
              simp at hc'
            · exact per_ctx_le P K Pv pp j c ho
          · rw [probOutput_eq_zero_of_not_mem_support ho, zero_mul, zero_mul]
    _ ≤ 2 / Fintype.card C := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_of_le_one_left' tsum_probOutput_le_one

end Game

end CALLA.FS
