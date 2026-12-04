import CALLA.FS.Valid

/-! # Binding at the root context

A found tree's opening is bound to its first message, the **root** of its last input. Fix the
**root context**: the run's first fresh query to a point with that root.
- The opening law `q_o(c)` of the run continued from a root context `c` fixes the most likely
  opening `Ostar c`. The tree's opening differs from it with probability `δ(c)`.
- Summed over the root context's fresh index, the tree's opening differs from `Ostar` with
  probability at most `Σ_j E_{c ∼ upTo j}[1{root} δ(c)]` (`bind_decomp`).
- `red₂` (`FS/Red2.lean`) forks at the root context and gains `Σ_j E[1{root} δ(c)²]`, so
  `binding_le` follows by `2δ ≤ θ + δ²/θ`. -/

open OracleComp OracleSpec ENNReal

namespace CALLA.FS

section Runs

variable {X Y : Type} [DecidableEq X] [SampleableType Y]

/-- **A real run's `j`-th fresh context** is in `upTo j`'s support, and the run resumed from it. -/
theorem replayN_genuine {α : Type} (oa : OracleComp (spec X Y) α)
    (z : α × (hSpec X Y).QueryCache × QueryLog (spec X Y)) (hz : z ∈ support (runH oa ∅ []))
    (j : ℕ) (c : Ctx X Y α) (y : Y) (hR : replayN j z.2.2 oa ∅ [] = some (c, y)) :
    Sum.inr c ∈ support (upTo j oa ∅ []) ∧ z ∈ support (resume c y) := by
  have hz' := hz
  rw [mem_support_iff_of_evalDist_eq (runH_eq_upTo oa j ∅ []), support_bind,
    Set.mem_iUnion₂] at hz'
  obtain ⟨o, ho, hzo⟩ := hz'
  rcases o with r₀ | c'
  · obtain ⟨L₁, hH, hR'⟩ := replayN_done oa j ∅ [] r₀ ho
    rw [Sum.elim_inl, support_pure, Set.mem_singleton_iff] at hzo
    subst hzo
    rw [hH, List.nil_append, hR'] at hR
    simp at hR
  · simp only [Sum.elim_inr, support_bind, Set.mem_iUnion₂] at hzo
    obtain ⟨y'', -, hzr⟩ := hzo
    obtain ⟨L, hL, hR''⟩ := replayN_resume oa j ∅ [] c' ho y'' z hzr
    rw [List.nil_append] at hL
    rw [← hL, hR] at hR''
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some_injective _ hR'')
    exact ⟨ho, hzr⟩

/-- **A context has one fresh index** in a real run. -/
theorem replayN_index_unique {α : Type} (oa : OracleComp (spec X Y) α)
    (z : α × (hSpec X Y).QueryCache × QueryLog (spec X Y)) (hz : z ∈ support (runH oa ∅ []))
    (c : Ctx X Y α) (j j' : ℕ) (y y' : Y) (hR : replayN j z.2.2 oa ∅ [] = some (c, y))
    (hR' : replayN j' z.2.2 oa ∅ [] = some (c, y')) : j = j' := by
  have key : ∀ (j j' : ℕ) (y y' : Y), j < j' → replayN j z.2.2 oa ∅ [] = some (c, y) →
      replayN j' z.2.2 oa ∅ [] = some (c, y') → False := by
    intro j j' y y' hlt hR hR'
    obtain ⟨hc', hzr⟩ := replayN_genuine oa z hz j' c y' hR'
    obtain ⟨c'', y'', M, hc'', hH⟩ := upTo_ctx_earlier oa j' ∅ [] c hc' j hlt
    obtain ⟨L₀, hL₀, hRN⟩ := replayN_upTo oa j ∅ [] c'' hc''
    obtain ⟨L, hL⟩ := runH_hist _ _ _ z hzr
    rw [List.nil_append] at hL₀
    have hz2 : z.2.2 = L₀ ++ ⟨Sum.inr c''.pt, y''⟩ :: (M ++ ⟨Sum.inr c.pt, y'⟩ :: L) := by
      rw [hL, QueryLog.logQuery, QueryLog.singleton, hH, ← hL₀]
      simp
    rw [hz2, hRN] at hR
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some_injective _ hR)
    have := congrArg List.length hH
    simp at this
  rcases lt_trichotomy j j' with h | h | h
  · exact (key j j' y y' h hR hR').elim
  · exact h
  · exact (key j' j y' y h hR' hR).elim

end Runs

section Game

variable {PP Stmt Wit Coin Tr X X₀ Y : Type} {r : ℕ} [DecidableEq X] [DecidableEq Y]
  [DecidableEq X₀] [SampleableType Y] [Inhabited Y] [Fintype Y] [Nonempty Y]
  (P : FSProt PP Stmt Wit Coin Tr X X₀ Y r)
  {R : PP → Stmt → Wit → Prop} {C Z Op Sol : Type} [Fintype C] [Nonempty C]
  [DecidableEq C] [Fintype Z] [Nonempty Z] [SampleableType Z] [Fintype Op] [Nonempty Op]
  (K : KSRec P R C Z Op Sol)
  (Pv : Prover PP Stmt (Option (Tr × (Fin r → Y))) (Fin r × (X × (Fin r → Option Y))) Y)
  (pp : PP)

/-- The result of a combined run. -/
abbrev KRes (Stmt Tr X Y : Type) (r : ℕ) :=
  ((Stmt × Option (Tr × (Fin r → Y))) × Bool) ×
    (hSpec (Fin r × (X × (Fin r → Option Y))) Y).QueryCache ×
    QueryLog (spec (Fin r × (X × (Fin r → Option Y))) Y)

/-- A context of the combined run. -/
abbrev KCtx (Stmt Tr X Y : Type) (r : ℕ) :=
  Ctx (Fin r × (X × (Fin r → Option Y))) Y ((Stmt × Option (Tr × (Fin r → Y))) × Bool)

/-- **A root context**: no point it freshly cached has its point's root. -/
def IsRoot (c : KCtx Stmt Tr X Y r) : Prop :=
  ∀ p, c.cache p ≠ none → P.root p.2.1 ≠ P.root c.pt.2.1

/-- **The root context of an accepted run**: its first fresh query with the proof's root. -/
noncomputable def rootCtxOf (z : KRes Stmt Tr X Y r) : Option (KCtx Stmt Tr X Y r) :=
  match z.1 with
  | ((x, some t), true) =>
    replayFirst (fun p => P.root p.2.1 = P.root (P.chain.preOf pp x t K.ℓ).1) z.2.2
      (ksMain P Pv pp) ∅ []
  | _ => none

/-- **The opening of a run's tree**, when the run is accepted with the root of `c`'s point. -/
noncomputable def openOf (c : KCtx Stmt Tr X Y r) (z : KRes Stmt Tr X Y r)
    (tr : Option (Fin 3 → Tr × (Fin r → Y))) : Option Op :=
  match z.1, tr with
  | ((x, some t), true), some ts =>
    if P.root (P.chain.preOf pp x t K.ℓ).1 = P.root c.pt.2.1 then
      match K.extract pp x ts with
      | Sum.inr o => some o
      | Sum.inl _ => none
    else none
  | _, _ => none

/-- **The opening law at a context**: draw its answer, run on, and read the tree's opening. -/
noncomputable def openAt (c : KCtx Stmt Tr X Y r) : ProbComp (Option Op) := do
  let y ← $ᵗ Y
  let z ← resume c y
  let tr ← treeOf P K Pv pp z
  pure (openOf P K pp c z tr)

/-- **The most likely opening** at a context. It exists only in the proof. -/
noncomputable def Ostar (c : KCtx Stmt Tr X Y r) : Op :=
  (Finset.exists_max_image Finset.univ (fun o => Pr[= some o | openAt P K Pv pp c])
    Finset.univ_nonempty).choose

omit [Nonempty C] [Fintype Z] [Nonempty Z] in
theorem Ostar_max (c : KCtx Stmt Tr X Y r) (o : Op) :
    Pr[= some o | openAt P K Pv pp c] ≤ Pr[= some (Ostar P K Pv pp c) | openAt P K Pv pp c] :=
  (Finset.exists_max_image Finset.univ (fun o => Pr[= some o | openAt P K Pv pp c])
    Finset.univ_nonempty).choose_spec.2 o (Finset.mem_univ o)

/-- **The opening differs from `Ostar`**, at a context. -/
noncomputable def δAt (c : KCtx Stmt Tr X Y r) : ℝ≥0∞ :=
  Pr[fun o' => ∃ o, o' = some o ∧ o ≠ Ostar P K Pv pp c | openAt P K Pv pp c]

/-- **The binding failure**: the tree's opening differs from `Ostar` at the run's root context. -/
def BindFail (o : KRes Stmt Tr X Y r × Option (Fin 3 → Tr × (Fin r → Y))) : Prop :=
  ∃ c op, rootCtxOf P K Pv pp o.1 = some c ∧ openOf P K pp c o.1 o.2 = some op ∧
    op ≠ Ostar P K Pv pp c

omit [SampleableType Y] [DecidableEq C] [SampleableType Z] [Fintype C] [Nonempty C] [Fintype Z]
  [Nonempty Z] [Fintype Op] [Nonempty Op] in
/-- The root context of a real run is a root context. -/
theorem isRoot_of_rootCtxOf (z : KRes Stmt Tr X Y r) (c : KCtx Stmt Tr X Y r)
    (h : rootCtxOf P K Pv pp z = some c) : IsRoot P c := by
  obtain ⟨⟨⟨x, π⟩, ok⟩, cz, hzl⟩ := z
  rcases π with _ | t
  · simp [rootCtxOf] at h
  rcases ok with _ | _
  · simp [rootCtxOf] at h
  obtain ⟨hD, hC⟩ := replayFirst_spec _ _ _ _ _ c h
  intro p hp
  rw [hD]
  exact hC p rfl hp

omit [Nonempty C] [Fintype Z] [Nonempty Z] in
open Classical in
/-- **Binding failures, by the root context's fresh index**: the tree's opening differs from
`Ostar` at the root context with probability at most `Σ_j E_{c ∼ upTo j}[1{root} δ(c)]`. -/
theorem bind_decomp (Q : ℕ) (hQ : IsQueryBoundP (Pv pp) IsHQuery Q) :
    Pr[BindFail P K Pv pp | do
      let z ← runH (ksMain P Pv pp) ∅ []
      let tr ← treeOf P K Pv pp z
      pure (z, tr)] ≤
    ∑ j ∈ Finset.range (Q + r), ∑' o, Pr[= o | upTo j (ksMain P Pv pp) ∅ []] *
      Sum.elim (fun _ => 0) (fun c => if IsRoot P c then δAt P K Pv pp c else 0) o := by
  classical
  have hN := ksMain_queryBound P Pv pp Q hQ
  calc _ ≤ Pr[fun o => ∃ j ∈ Finset.range (Q + r), BindFail P K Pv pp o ∧
          ∃ c y, replayN j o.1.2.2 (ksMain P Pv pp) ∅ [] = some (c, y) ∧
            rootCtxOf P K Pv pp o.1 = some c |
        runH (ksMain P Pv pp) ∅ [] >>= fun z => treeOf P K Pv pp z >>= fun tr => pure (z, tr)] :=
        probEvent_mono fun o ho hF => by
          rw [support_bind, Set.mem_iUnion₂] at ho
          obtain ⟨z, hz, ho⟩ := ho
          simp only [support_bind, Set.mem_iUnion₂, support_pure, Set.mem_singleton_iff] at ho
          obtain ⟨tr, -, rfl⟩ := ho
          obtain ⟨c, op, hrc, hop, hne⟩ := hF
          obtain ⟨⟨⟨x, π⟩, ok⟩, cz, hzl⟩ := z
          rcases π with _ | t
          · simp [rootCtxOf] at hrc
          rcases ok with _ | _
          · simp [rootCtxOf] at hrc
          obtain ⟨j, y, hR⟩ := replayFirst_run _ _ ∅ [] _ hz hzl (List.nil_append _).symm c hrc
          refine ⟨j, Finset.mem_range.mpr ?_, ⟨c, op, hrc, hop, hne⟩, c, y, hR, hrc⟩
          by_contra hj
          rw [replayN_eq_none_of_bound (ksMain P Pv pp) (Q + r) hN ∅ [] _ hz hzl
            (List.nil_append _).symm j (not_lt.mp hj)] at hR
          simp at hR
    _ ≤ ∑ j ∈ Finset.range (Q + r), Pr[fun o => BindFail P K Pv pp o ∧
          ∃ c y, replayN j o.1.2.2 (ksMain P Pv pp) ∅ [] = some (c, y) ∧
            rootCtxOf P K Pv pp o.1 = some c |
        runH (ksMain P Pv pp) ∅ [] >>= fun z => treeOf P K Pv pp z >>= fun tr => pure (z, tr)] :=
        probEvent_exists_finset_le_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum fun j _ => ?_
  rw [probEvent_def, evalDist_bind, runH_eq_upTo (ksMain P Pv pp) j, ← evalDist_bind,
    ← probEvent_def, bind_assoc, probEvent_bind_eq_tsum]
  refine ENNReal.tsum_le_tsum fun o => ?_
  by_cases ho : o ∈ support (upTo j (ksMain P Pv pp) ∅ [])
  · refine mul_le_mul' le_rfl ?_
    rcases o with r₀ | c
    · simp only [Sum.elim_inl]
      refine le_of_eq (probEvent_eq_zero fun o' ho' hE => ?_)
      simp only [pure_bind, support_bind, Set.mem_iUnion₂, support_pure,
        Set.mem_singleton_iff] at ho'
      obtain ⟨tr, -, rfl⟩ := ho'
      obtain ⟨L₀, hH, hR⟩ := replayN_done (ksMain P Pv pp) j ∅ [] r₀ ho
      obtain ⟨-, c', y', hc', -⟩ := hE
      rw [hH, List.nil_append, hR] at hc'
      simp at hc'
    · simp only [Sum.elim_inr]
      have key : ∀ y, ∀ z ∈ support (resume c y), ∀ tr, BindFail P K Pv pp (z, tr) ∧
          (∃ c' y', replayN j z.2.2 (ksMain P Pv pp) ∅ [] = some (c', y') ∧
            rootCtxOf P K Pv pp z = some c') →
          rootCtxOf P K Pv pp z = some c ∧ ∃ op, openOf P K pp c z tr = some op ∧
            op ≠ Ostar P K Pv pp c := by
        intro y z hz tr hE
        obtain ⟨⟨c'', op, hrc'', hop, hne⟩, c', y', hR, hrc'⟩ := hE
        obtain ⟨L, hL, hR'⟩ := replayN_resume _ j ∅ [] c ho y z hz
        rw [List.nil_append] at hL
        rw [hL, hR'] at hR
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some_injective _ hR)
        rw [hrc'] at hrc''
        obtain rfl := Option.some_injective _ hrc''
        exact ⟨hrc', op, hop, hne⟩
      rw [bind_assoc]
      split_ifs with hroot
      · unfold δAt openAt
        refine probEvent_bind_le_bind _ _ _ _ _ fun y _ => ?_
        refine probEvent_bind_le_bind _ _ _ _ _ fun z hz => ?_
        refine probEvent_bind_le_bind _ _ _ _ _ fun tr _ => ?_
        refine probEvent_pure_le_pure _ _ _ _ fun hE => ?_
        obtain ⟨-, op, hop, hne⟩ := key y z hz tr hE
        exact ⟨op, hop, hne⟩
      · refine le_of_eq (probEvent_eq_zero fun o' ho' hE => ?_)
        simp only [support_bind, Set.mem_iUnion₂, support_pure, Set.mem_singleton_iff] at ho'
        obtain ⟨y, -, z, hz, tr, -, rfl⟩ := ho'
        obtain ⟨hrc, -⟩ := key y z hz tr hE
        exact hroot (isRoot_of_rootCtxOf P K Pv pp z c hrc)
  · rw [probOutput_eq_zero_of_not_mem_support ho, zero_mul, zero_mul]

end Game

end CALLA.FS
