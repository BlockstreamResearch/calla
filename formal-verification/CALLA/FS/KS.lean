import CALLA.FS.Bad

/-! # Knowledge soundness of the chained Fiat–Shamir transform

**`fs_ks`**: for a staged protocol with a knowledge record (`KSRec`), the replay extractor `fsExt`
has knowledge error, against every prover with at most `Q` queries to `H` whose statements are good
(`Good`) on `Setup`'s support,
`ksAdvT ≤ r/#Y + 2·Q'/#C + Q'·ε + Adv(red₁) + √(Q'·Adv(red₂))`, `Q' = Q + r`.

Per public parameters, an accepted proof that the extractor fails on is one of:
- **not gated** (`gate_le`): `r/#Y`;
- **no tree** (`tree_found_le`): `Q'·2/#C`;
- **a solution** (`inl`): `red₁` outputs it;
- **an opening other than `Ostar`** at the root context (`binding_le`, θ-form);
- **`Ostar` with a bad earlier answer** (`bad_le`, by `h_wit`): `Q'·ε`.

The θ-form (`fs_ks`) holds for every `θ ∉ {0, ⊤}`, averaged over `Setup`; `fs_ks_real` takes the
best `θ`. -/

open OracleComp OracleSpec ENNReal

namespace CALLA.FS

/-- A bound for every branch bounds the bind. -/
theorem probEvent_bind_le_const {α β : Type} (m : ProbComp α) (f : α → ProbComp β)
    (q : β → Prop) (c : ℝ≥0∞) (h : ∀ a ∈ support m, Pr[q | f a] ≤ c) : Pr[q | m >>= f] ≤ c := by
  rw [probEvent_bind_eq_tsum]
  calc ∑' a, Pr[= a | m] * Pr[q | f a] ≤ ∑' a, Pr[= a | m] * c := ENNReal.tsum_le_tsum fun a => by
        by_cases ha : a ∈ support m
        · exact mul_le_mul' le_rfl (h a ha)
        · simp [probOutput_eq_zero_of_not_mem_support ha]
    _ ≤ c := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_of_le_one_left' tsum_probOutput_le_one

section Game

variable {PP Stmt Wit Coin Tr X X₀ Y : Type} {r : ℕ} [DecidableEq X] [DecidableEq Y]
  [DecidableEq X₀] [SampleableType Y] [Inhabited Y] [Fintype Y] [Nonempty Y]
  (P : FSProt PP Stmt Wit Coin Tr X X₀ Y r)
  {R : PP → Stmt → Wit → Prop} {C Z Op Sol : Type} [Fintype C] [Nonempty C] [DecidableEq C]
  [Fintype Z] [Nonempty Z] [SampleableType Z] [Fintype Op] [Nonempty Op] [Inhabited Wit]
  (K : KSRec P R C Z Op Sol)
  (Pv : Prover PP Stmt (Option (Tr × (Fin r → Y))) (Fin r × (X × (Fin r → Option Y))) Y)
  (pp : PP)

/-- The combined run with its found tree. -/
noncomputable def richRun :
    ProbComp (KRes Stmt Tr X Y r × Option (Fin 3 → Tr × (Fin r → Y))) := do
  let z ← runH (ksMain P Pv pp) ∅ []
  let tr ← treeOf P K Pv pp z
  pure (z, tr)

/-- The solution of a found tree, when it is one. -/
def sol1 (o : KRes Stmt Tr X Y r × Option (Fin 3 → Tr × (Fin r → Y))) : Option Sol :=
  match o.2 with
  | some ts =>
    match K.extract pp o.1.1.1.1 ts with
    | Sum.inl s => some s
    | Sum.inr _ => none
  | none => none

/-- **The solution reduction**: run the prover and the verifier, find the tree, and output its
solution. -/
noncomputable def red₁ : ProbComp (Option Sol) :=
  richRun P K Pv pp >>= fun o => pure (sol1 P K pp o)

/-- A found tree that is a solution. -/
def InlHit (o : KRes Stmt Tr X Y r × Option (Fin 3 → Tr × (Fin r → Y))) : Prop :=
  ∃ ts s, o.2 = some ts ∧ K.extract pp o.1.1.1.1 ts = Sum.inl s

omit [Nonempty C] [Fintype Z] [Nonempty Z] [DecidableEq X₀] [Fintype Op] [Nonempty Op]
  [Inhabited Wit] in
theorem mem_support_richRun (o : KRes Stmt Tr X Y r × Option (Fin 3 → Tr × (Fin r → Y)))
    (ho : o ∈ support (richRun P K Pv pp)) :
    o.1 ∈ support (runH (ksMain P Pv pp) ∅ []) ∧ o.2 ∈ support (treeOf P K Pv pp o.1) := by
  simp only [richRun, support_bind, Set.mem_iUnion₂, support_pure, Set.mem_singleton_iff] at ho
  obtain ⟨z, hz, tr, htr, rfl⟩ := ho
  exact ⟨hz, htr⟩

omit [Nonempty C] [Fintype Z] [Nonempty Z] [DecidableEq X₀] [Fintype Op] [Nonempty Op]
  [Inhabited Wit] in
/-- **`red₁` succeeds** whenever the found tree is a solution. -/
theorem red₁_ge (hGood : ∀ o ∈ support (Pv pp), K.Good pp o.1) :
    Pr[InlHit P K pp | richRun P K Pv pp] ≤
      Pr[fun s => ∃ s', s = some s' ∧ K.IsSol pp s' | red₁ P K Pv pp] := by
  conv_lhs => rw [← bind_pure (richRun P K Pv pp)]
  refine probEvent_bind_le_bind _ _ _ _ _ fun o ho => ?_
  refine probEvent_pure_le_pure _ _ _ _ fun h => ?_
  obtain ⟨ts, s, hts, hext⟩ := h
  obtain ⟨hz, htr⟩ := mem_support_richRun P K Pv pp o ho
  rw [hts] at htr
  obtain ⟨x, t, hz1, -, hval⟩ := treeOf_valid P K Pv pp o.1 hz ts htr
  have hG : K.Good pp x := by
    have := hGood _ (ksMain_out P Pv pp o.1 hz).1
    rwa [hz1] at this
  rw [hz1] at hext
  refine ⟨s, ?_, K.h_in pp x ts s hG hval hext⟩
  simp only [sol1, hts, hz1, hext]

/-- The prover's run, then the verifier's. -/
noncomputable def jointRun : ProbComp
    (((Stmt × Option (Tr × (Fin r → Y))) × (hSpec (Fin r × (X × (Fin r → Option Y))) Y).QueryCache ×
      QueryLog (spec (Fin r × (X × (Fin r → Option Y))) Y)) ×
    (Bool × (hSpec (Fin r × (X × (Fin r → Option Y))) Y).QueryCache ×
      QueryLog (spec (Fin r × (X × (Fin r → Option Y))) Y))) := do
  let r₁ ← runH (Pv pp) ∅ []
  let r₂ ← runH (fsVerify P.chain pp r₁.1.1 r₁.1.2) r₁.2.1 r₁.2.2
  pure (r₁, r₂)

/-- The combined run's result, from the prover's and the verifier's. -/
def comb (w : ((Stmt × Option (Tr × (Fin r → Y))) ×
      (hSpec (Fin r × (X × (Fin r → Option Y))) Y).QueryCache ×
      QueryLog (spec (Fin r × (X × (Fin r → Option Y))) Y)) ×
    (Bool × (hSpec (Fin r × (X × (Fin r → Option Y))) Y).QueryCache ×
      QueryLog (spec (Fin r × (X × (Fin r → Option Y))) Y))) : KRes Stmt Tr X Y r :=
  ((w.1.1, w.2.1), w.2.2.1, w.2.2.2)

omit [DecidableEq X₀] [Fintype Y] [Nonempty Y] [Inhabited Wit] in
/-- The combined run is the prover's run, then the verifier's. -/
theorem ksMain_split :
    𝒟[runH (ksMain P Pv pp) ∅ []] = 𝒟[comb <$> jointRun P Pv pp] := by
  rw [ksMain, runH_bind]
  simp only [jointRun, map_bind, map_pure]
  rw [evalDist_bind, evalDist_bind]
  congr 1
  funext r₁
  rw [runH_bind, evalDist_bind, evalDist_bind]
  congr 1

open Classical in
/-- **The knowledge-soundness game at fixed public parameters.** -/
noncomputable def gamePP : ProbComp Bool := do
  let r₁ ← runH (Pv pp) ∅ []
  let r₂ ← runH (fsVerify P.chain pp r₁.1.1 r₁.1.2) r₁.2.1 r₁.2.2
  let w ← fsExt P K Pv pp r₁.1.1 r₁.1.2 r₁.2.2
  pure (r₂.1 && !decide (R pp r₁.1.1 w))

open Classical in
/-- **At fixed public parameters**, the extractor fails on an accepted proof with probability at
most `r/#Y + (Q + r)·2/#C + Adv(red₁) + Pr[opening ≠ Ostar] + (Q + r)·ε`. -/
theorem game_pp_le (Q : ℕ) (hQ : IsQueryBoundP (Pv pp) IsHQuery Q)
    (hGood : ∀ o ∈ support (Pv pp), K.Good pp o.1) :
    Pr[= true | gamePP P K Pv pp] ≤ r * (Fintype.card Y : ℝ≥0∞)⁻¹ +
      ((Q + r) * (2 / Fintype.card C) +
        (Pr[fun s => ∃ s', s = some s' ∧ K.IsSol pp s' | red₁ P K Pv pp] +
          (Pr[BindFail P K Pv pp | richRun P K Pv pp] + (Q + r) * K.ε))) := by
  set J := jointRun P Pv pp
  set g := fun w => treeOf P K Pv pp (comb w) >>= fun tr => pure (comb w, tr)
  let Fail : KRes Stmt Tr X Y r × Option (Fin 3 → Tr × (Fin r → Y)) → Prop :=
    fun o => o.1.1.2 = true ∧ ¬ R pp o.1.1.1.1 (witOfTree P K pp o.1.1.1.1 o.2)
  let GateFail : _ → Prop := fun w : ((Stmt × Option (Tr × (Fin r → Y))) ×
      (hSpec (Fin r × (X × (Fin r → Option Y))) Y).QueryCache ×
      QueryLog (spec (Fin r × (X × (Fin r → Option Y))) Y)) ×
      (Bool × (hSpec (Fin r × (X × (Fin r → Option Y))) Y).QueryCache ×
        QueryLog (spec (Fin r × (X × (Fin r → Option Y))) Y)) =>
    w.2.1 = true ∧ ∃ x t, w.1.1 = (x, some t) ∧ ¬ gateOK P pp x t w.1.2.2
  have hA : Pr[= true | gamePP P K Pv pp] ≤ Pr[GateFail | J] + Pr[Fail | J >>= g] := by
    have hgame : gamePP P K Pv pp = J >>= fun w => fsExt P K Pv pp w.1.1.1 w.1.1.2 w.1.2.2 >>=
        fun wit => pure (w.2.1 && !decide (R pp w.1.1.1 wit)) := by
      simp only [gamePP, J, jointRun, bind_assoc, pure_bind]
    rw [hgame, ← probEvent_eq_eq_probOutput, probEvent_bind_eq_tsum]
    have h1 : Pr[GateFail | J] = Pr[GateFail | J >>= pure] := by rw [bind_pure]
    rw [h1, probEvent_bind_eq_tsum, probEvent_bind_eq_tsum, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun w => ?_
    rw [← mul_add]
    by_cases hw : w ∈ support J
    swap
    · simp [probOutput_eq_zero_of_not_mem_support hw]
    refine mul_le_mul' le_rfl ?_
    simp only [J, jointRun, support_bind, Set.mem_iUnion₂, support_pure,
      Set.mem_singleton_iff] at hw
    obtain ⟨r₁, hr₁, r₂, hr₂, rfl⟩ := hw
    obtain ⟨⟨x, π⟩, s₁, L₁⟩ := r₁
    by_cases hok : r₂.1 = true
    swap
    · refine le_of_eq_of_le (probEvent_eq_zero fun b hb hbt => hok ?_) zero_le
      simp only [support_bind, Set.mem_iUnion₂, support_pure, Set.mem_singleton_iff] at hb
      obtain ⟨wit, -, rfl⟩ := hb
      simp at hbt
      exact hbt.1
    rcases π with _ | t
    · simp only [fsVerify] at hr₂
      rw [runH_pure, support_pure, Set.mem_singleton_iff] at hr₂
      rw [hr₂] at hok
      exact absurd hok (by simp)
    by_cases hg : gateOK P pp x t L₁
    swap
    · refine le_trans probEvent_le_one ?_
      rw [probEvent_pure, if_pos ⟨hok, x, t, rfl, hg⟩]
      exact le_self_add
    refine le_trans ?_ le_add_self
    have hH := verify_hist_accept P pp x t s₁ L₁ r₂ hr₂ hok
    have hext : fsExt P K Pv pp x (some t) L₁ =
        witOfTree P K pp x <$> treeOf P K Pv pp (comb (((x, some t), s₁, L₁), r₂)) := by
      simp only [fsExt, fsTree, if_pos hg, treeOf, comb, hok]
      rw [← hH]
    rw [hext, bind_map_left]
    refine probEvent_bind_le_bind _ _ _ _ _ fun tr _ => ?_
    refine probEvent_pure_le_pure _ _ _ _ fun hb => ?_
    simp only [hok, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not] at hb
    exact ⟨hok, hb⟩
  have hB : Pr[GateFail | J] ≤ r * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
    refine probEvent_bind_le_const _ _ _ _ fun r₁ hr₁ => ?_
    obtain ⟨⟨x, π⟩, s₁, L₁⟩ := r₁
    rcases π with _ | t
    · refine le_of_eq_of_le (probEvent_eq_zero fun w hw hG => ?_) zero_le
      simp only [support_bind, Set.mem_iUnion₂, support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨r₂, -, rfl⟩ := hw
      obtain ⟨-, x', t', h, -⟩ := hG
      simp at h
    have hcache : ∀ p y, s₁ p = some y →
        (⟨Sum.inr p, y⟩ : (q : (spec (Fin r × (X × (Fin r → Option Y))) Y).Domain) ×
          (spec (Fin r × (X × (Fin r → Option Y))) Y).Range q) ∈ L₁ :=
      fun p y h => (runH_cached_in_hist (Pv pp) ∅ [] _ hr₁ p y h).resolve_left (by simp)
    refine le_trans ?_ (gate_le P pp x t s₁ L₁ hcache)
    conv_rhs => rw [← bind_pure (runH (fsVerify P.chain pp x (some t)) s₁ L₁)]
    refine probEvent_bind_le_bind _ _ _ _ _ fun r₂ _ => ?_
    refine probEvent_pure_le_pure _ _ _ _ fun hG => ?_
    obtain ⟨hok, x', t', h, hg⟩ := hG
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hok, hg⟩
  have hJ : Pr[Fail | J >>= g] = Pr[Fail | richRun P K Pv pp] := by
    have h : 𝒟[J >>= g] = 𝒟[richRun P K Pv pp] := by
      rw [show J >>= g = (comb <$> J) >>= fun z => treeOf P K Pv pp z >>= fun tr => pure (z, tr)
        from by rw [bind_map_left]]
      rw [evalDist_bind, ← ksMain_split, ← evalDist_bind]
      rfl
    rw [probEvent_def, probEvent_def, h]
  have hC : Pr[Fail | richRun P K Pv pp] ≤
      Pr[fun o => o.1.1.2 = true ∧ o.2 = none | richRun P K Pv pp] +
        (Pr[InlHit P K pp | richRun P K Pv pp] +
          (Pr[BindFail P K Pv pp | richRun P K Pv pp] + Pr[BadHit P K Pv pp | richRun P K Pv pp])) := by
    refine le_trans (probEvent_mono fun o ho hF => ?_) (le_trans (probEvent_or_le _ _ _)
      (add_le_add le_rfl (le_trans (probEvent_or_le _ _ _)
        (add_le_add le_rfl (probEvent_or_le _ _ _)))))
    obtain ⟨hz, htr⟩ := mem_support_richRun P K Pv pp o ho
    obtain ⟨hok, hR⟩ := hF
    cases hts : o.2 with
    | none => exact Or.inl ⟨hok, rfl⟩
    | some ts =>
      right
      rw [hts] at htr hR
      obtain ⟨x, t, hz1, hts0, hval⟩ := treeOf_valid P K Pv pp o.1 hz ts htr
      rw [hz1] at hR
      cases hext : K.extract pp x ts with
      | inl s => exact Or.inl ⟨ts, s, hts, by rw [hz1]; exact hext⟩
      | inr op =>
        right
        obtain ⟨j, c, -, -, -, hsome⟩ := rootCtx_of_round P K Pv pp o.1 hz x t hz1 K.ℓ
        obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp hsome
        have hD : P.root c₀.pt.2.1 = P.root (P.chain.preOf pp x t K.ℓ).1 := by
          have h := hc₀
          unfold rootCtxOf at h
          rw [hz1] at h
          exact (replayFirst_spec _ _ _ _ _ c₀ h).1
        by_cases hne : op = Ostar P K Pv pp c₀
        · right
          have hG : K.Good pp x := by
            have := hGood _ (ksMain_out P Pv pp o.1 hz).1
            rwa [hz1] at this
          have hnot : ¬ ∀ i : Fin r, i < K.ℓ →
              ¬ K.Bad pp op (i, P.chain.preOf pp x (ts 0) i) ((ts 0).2 i) := fun hall =>
            hR (by simp only [witOfTree, hext]; exact K.h_wit pp x ts op hG hval hext hall)
          push Not at hnot
          obtain ⟨i, hi, hbad⟩ := hnot
          rw [hts0, hne] at hbad
          exact ⟨x, t, c₀, i, hz1, hc₀, hi, hbad⟩
        · left
          refine ⟨c₀, op, hc₀, ?_, hne⟩
          unfold openOf
          rw [hz1, hts]
          simp [hD, hext]
  calc Pr[= true | gamePP P K Pv pp] ≤ Pr[GateFail | J] + Pr[Fail | J >>= g] := hA
    _ ≤ r * (Fintype.card Y : ℝ≥0∞)⁻¹ + Pr[Fail | richRun P K Pv pp] := add_le_add hB (le_of_eq hJ)
    _ ≤ r * (Fintype.card Y : ℝ≥0∞)⁻¹ +
        (Pr[fun o => o.1.1.2 = true ∧ o.2 = none | richRun P K Pv pp] +
          (Pr[InlHit P K pp | richRun P K Pv pp] +
            (Pr[BindFail P K Pv pp | richRun P K Pv pp] +
              Pr[BadHit P K Pv pp | richRun P K Pv pp]))) := add_le_add le_rfl hC
    _ ≤ _ := by
        gcongr
        · exact tree_found_le P K Pv pp Q hQ
        · exact red₁_ge P K Pv pp hGood
        · exact bad_le P K Pv pp Q hQ

/-- **The advantage of a reduction** against the record's hard problem, over `Setup`. -/
noncomputable def solAdv (setup : ProbComp PP) (B : PP → ProbComp (Option Sol)) : ℝ≥0∞ :=
  Pr[fun w => ∃ s, w.2 = some s ∧ K.IsSol w.1 s | do
    let pp ← setup
    let os ← B pp
    pure (pp, os)]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq X₀] [SampleableType Y] [Inhabited Y] [Fintype C]
  [Nonempty C] [DecidableEq C] [Fintype Z] [Nonempty Z] [SampleableType Z] [Fintype Op]
  [Nonempty Op] [Inhabited Wit] in
theorem solAdv_eq (setup : ProbComp PP) (B : PP → ProbComp (Option Sol)) :
    solAdv P K setup B =
      ∑' pp, Pr[= pp | setup] * Pr[fun s => ∃ s', s = some s' ∧ K.IsSol pp s' | B pp] := by
  rw [solAdv, probEvent_bind_eq_tsum]
  refine tsum_congr fun pp => ?_
  congr 1
  rw [show (B pp >>= fun os => pure (pp, os)) = (fun os => (pp, os)) <$> B pp by
    rw [map_eq_bind_pure_comp]; rfl, probEvent_map]
  rfl

omit [DecidableEq X₀] [Fintype Op] [Nonempty Op] [Nonempty C] [Fintype Z] [Nonempty Z] in
/-- **The game, averaged over `Setup`.** -/
theorem ksAdvT_eq (setup : ProbComp PP) (Rh : PP → Stmt → Wit → Prop)
    (hsub : ∀ pp x w, Rh pp x w → R pp x w) (T : ℕ) :
    ksAdvT setup (fsArg P.chain R Rh hsub T) (fsExt P K) Pv =
      ∑' pp, Pr[= pp | setup] * Pr[= true | gamePP P K Pv pp] := by
  have h := ksGameT_eq setup (fsArg P.chain R Rh hsub T) (fsExt P K) Pv
  unfold ksAdvT
  rw [probOutput_def, h, ← probOutput_def, probOutput_bind_eq_tsum]
  rfl

/-- **Knowledge soundness of the chained Fiat–Shamir transform** (θ-form): for every
`θ ∉ {0, ⊤}`,
`2·ksAdvT ≤ 2·(r/#Y + (Q + r)·2/#C + (Q + r)·ε + Adv(red₁)) + (Q + r)·θ + Adv(red₂)/θ`. -/
theorem fs_ks (setup : ProbComp PP) (Rh : PP → Stmt → Wit → Prop)
    (hsub : ∀ pp x w, Rh pp x w → R pp x w) (T Q : ℕ)
    (hQ : ∀ pp, IsQueryBoundP (Pv pp) IsHQuery Q)
    (hGood : ∀ pp ∈ support setup, ∀ o ∈ support (Pv pp), K.Good pp o.1)
    (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤) :
    2 * ksAdvT setup (fsArg P.chain R Rh hsub T) (fsExt P K) Pv ≤
      2 * (r * (Fintype.card Y : ℝ≥0∞)⁻¹ + (Q + r) * (2 / Fintype.card C) + (Q + r) * K.ε +
        solAdv P K setup (red₁ P K Pv)) +
      ((Q + r) * θ + solAdv P K setup (red₂ P K Pv) / θ) := by
  set a : ℝ≥0∞ := r * (Fintype.card Y : ℝ≥0∞)⁻¹ + (Q + r) * (2 / Fintype.card C) + (Q + r) * K.ε
  set w := fun pp => Pr[= pp | setup]
  set A₁ := fun pp => Pr[fun s => ∃ s', s = some s' ∧ K.IsSol pp s' | red₁ P K Pv pp]
  set A₂ := fun pp => Pr[fun s => ∃ s', s = some s' ∧ K.IsSol pp s' | red₂ P K Pv pp]
  have hpp : ∀ pp ∈ support setup, 2 * Pr[= true | gamePP P K Pv pp] ≤
      2 * (a + A₁ pp) + ((Q + r) * θ + A₂ pp / θ) := by
    intro pp hs
    calc 2 * Pr[= true | gamePP P K Pv pp]
        ≤ 2 * (r * (Fintype.card Y : ℝ≥0∞)⁻¹ + ((Q + r) * (2 / Fintype.card C) +
          (A₁ pp + (Pr[BindFail P K Pv pp | richRun P K Pv pp] + (Q + r) * K.ε)))) :=
          mul_le_mul' le_rfl (game_pp_le P K Pv pp Q (hQ pp) (hGood pp hs))
      _ = 2 * (a + A₁ pp) + 2 * Pr[BindFail P K Pv pp | richRun P K Pv pp] := by
          simp only [a]; ring
      _ ≤ 2 * (a + A₁ pp) + ((Q + r) * θ + A₂ pp / θ) :=
          add_le_add le_rfl (binding_le P K Pv pp (hGood pp hs) Q (hQ pp) θ hθ0 hθt)
  rw [ksAdvT_eq, solAdv_eq, solAdv_eq]
  have hw : ∑' pp, w pp ≤ 1 := tsum_probOutput_le_one
  calc 2 * ∑' pp, w pp * Pr[= true | gamePP P K Pv pp]
      = ∑' pp, w pp * (2 * Pr[= true | gamePP P K Pv pp]) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun pp => by ring
    _ ≤ ∑' pp, w pp * (2 * (a + A₁ pp) + ((Q + r) * θ + A₂ pp / θ)) :=
        ENNReal.tsum_le_tsum fun pp => by
          by_cases hs : pp ∈ support setup
          · exact mul_le_mul' le_rfl (hpp pp hs)
          · simp [w, probOutput_eq_zero_of_not_mem_support hs]
    _ = 2 * a * ∑' pp, w pp + 2 * ∑' pp, w pp * A₁ pp + (Q + r) * θ * ∑' pp, w pp +
          (∑' pp, w pp * A₂ pp) * θ⁻¹ := by
        have hexp : ∀ pp, w pp * (2 * (a + A₁ pp) + ((Q + r) * θ + A₂ pp / θ)) =
            2 * a * w pp + 2 * (w pp * A₁ pp) + (Q + r) * θ * w pp + w pp * A₂ pp * θ⁻¹ := by
          intro pp
          rw [div_eq_mul_inv]
          ring
        simp_rw [hexp]
        rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left,
          ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ ≤ 2 * a * 1 + 2 * ∑' pp, w pp * A₁ pp + (Q + r) * θ * 1 + (∑' pp, w pp * A₂ pp) * θ⁻¹ := by
        gcongr
    _ = _ := by
        rw [div_eq_mul_inv]
        ring

/-- `N·√(b/N) = √(N·b)` and `b/√(b/N) = √(N·b)`. -/
private theorem sqrt_terms {N b : ℝ} (hN : 0 < N) (hb : 0 < b) :
    N * Real.sqrt (b / N) = Real.sqrt (N * b) ∧ b / Real.sqrt (b / N) = Real.sqrt (N * b) := by
  have hs : 0 < Real.sqrt (b / N) := Real.sqrt_pos.mpr (div_pos hb hN)
  have h1 : N * Real.sqrt (b / N) = Real.sqrt (N * b) := by
    rw [show N * b = N ^ 2 * (b / N) by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hN.le]
  refine ⟨h1, ?_⟩
  rw [div_eq_iff hs.ne', ← h1, mul_assoc, Real.mul_self_sqrt (div_pos hb hN).le]
  field_simp

/-- **Knowledge soundness of the chained Fiat–Shamir transform**: with `Q' = Q + r`,
`ksAdvT ≤ r/#Y + Q'·2/#C + Q'·ε + Adv(red₁) + √(Q'·Adv(red₂))`. -/
theorem fs_ks_real (setup : ProbComp PP) (Rh : PP → Stmt → Wit → Prop)
    (hsub : ∀ pp x w, Rh pp x w → R pp x w) (T Q : ℕ)
    (hQ : ∀ pp, IsQueryBoundP (Pv pp) IsHQuery Q)
    (hGood : ∀ pp ∈ support setup, ∀ o ∈ support (Pv pp), K.Good pp o.1) :
    ksAdvT setup (fsArg P.chain R Rh hsub T) (fsExt P K) Pv ≤
      r * (Fintype.card Y : ℝ≥0∞)⁻¹ + (Q + r) * (2 / Fintype.card C) + (Q + r) * K.ε +
        solAdv P K setup (red₁ P K Pv) +
        ENNReal.ofReal (Real.sqrt ((Q + r : ℝ) * (solAdv P K setup (red₂ P K Pv)).toReal)) := by
  have key := fs_ks P K Pv setup Rh hsub T Q hQ hGood
  set a := r * (Fintype.card Y : ℝ≥0∞)⁻¹ + (Q + r) * (2 / Fintype.card C) + (Q + r) * K.ε +
    solAdv P K setup (red₁ P K Pv)
  set A₂ := solAdv P K setup (red₂ P K Pv)
  have hr : 0 < r := K.ℓ.pos
  have hN : (0 : ℝ) < Q + r := by positivity
  have hNe : ((Q : ℝ≥0∞) + r) = ENNReal.ofReal (Q + r) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
  have hA₂ : A₂ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top probEvent_le_one
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ A₂.toReal) with hb | hb
  · have hA0 : A₂ = 0 := ((ENNReal.toReal_eq_zero_iff _).mp hb.symm).resolve_right hA₂
    rw [← hb, mul_zero, Real.sqrt_zero, ENNReal.ofReal_zero, add_zero]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hQr0 : ((Q : ℝ≥0∞) + r) ≠ 0 := by
      rw [hNe]; exact (ENNReal.ofReal_pos.mpr hN).ne'
    have hQrt : ((Q : ℝ≥0∞) + r) ≠ ⊤ := by rw [hNe]; exact ENNReal.ofReal_ne_top
    have hε0 : (2 * (ε : ℝ≥0∞)) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hε.ne')
    have hθ0 : 2 * (ε : ℝ≥0∞) / (Q + r) ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hε0, hQrt⟩
    have hθt : 2 * (ε : ℝ≥0∞) / (Q + r) ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.mul_ne_top (Ne.symm top_ne_ofNat) ENNReal.coe_ne_top) hQr0
    have h := key _ hθ0 hθt
    rw [hA0, ENNReal.zero_div, add_zero, ENNReal.mul_div_cancel hQr0 hQrt, ← mul_add] at h
    exact (ENNReal.mul_le_mul_iff_right two_ne_zero (Ne.symm top_ne_ofNat)).mp h
  · obtain ⟨h1, h2⟩ := sqrt_terms hN hb
    have hθpos : 0 < Real.sqrt (A₂.toReal / (Q + r)) := Real.sqrt_pos.mpr (div_pos hb hN)
    have h := key (ENNReal.ofReal (Real.sqrt (A₂.toReal / (Q + r))))
      (by simpa using hθpos) ENNReal.ofReal_ne_top
    have hsum : ((Q : ℝ≥0∞) + r) * ENNReal.ofReal (Real.sqrt (A₂.toReal / (Q + r))) +
        A₂ / ENNReal.ofReal (Real.sqrt (A₂.toReal / (Q + r))) =
        2 * ENNReal.ofReal (Real.sqrt ((Q + r : ℝ) * A₂.toReal)) := by
      have e1 : ((Q : ℝ≥0∞) + r) * ENNReal.ofReal (Real.sqrt (A₂.toReal / (Q + r))) =
          ENNReal.ofReal ((Q + r) * Real.sqrt (A₂.toReal / (Q + r))) := by
        rw [hNe, ← ENNReal.ofReal_mul hN.le]
      have e2 : A₂ / ENNReal.ofReal (Real.sqrt (A₂.toReal / (Q + r))) =
          ENNReal.ofReal (A₂.toReal / Real.sqrt (A₂.toReal / (Q + r))) := by
        rw [ENNReal.ofReal_div_of_pos hθpos, ENNReal.ofReal_toReal hA₂]
      rw [e1, e2, h1, h2, two_mul]
    rw [hsum, ← mul_add] at h
    exact (ENNReal.mul_le_mul_iff_right two_ne_zero (Ne.symm top_ne_ofNat)).mp h

end Game

end CALLA.FS
