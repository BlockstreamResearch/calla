import CALLA.FS.Hit

/-! # The first fresh query of a kind

Knowledge soundness of the lookup argument (`app:lookup-ks`) fixes an opening at the first query
whose point contains the commitments of the proof. The run's history gives that query
(`firstIdx`); every later fresh query's context gives it too (`ctxFirst`), so a bad set fixed by
a later query's context can read it (`ctxFirst_eq`). -/

open OracleComp OracleSpec ENNReal

namespace CALLA.FS

variable {X Y : Type} [DecidableEq X] [SampleableType Y] {α : Type}

open Classical in
/-- **The first fresh query whose point satisfies `A`**, read off the history `L`. -/
noncomputable def firstIdx (oa : OracleComp (spec X Y) α) (A : X → Prop)
    (L : QueryLog (spec X Y)) : Option ℕ :=
  if h : ∃ i c y, replayN i L oa ∅ [] = some (c, y) ∧ A c.pt then some (Nat.find h) else none

/-- The context at the `i`-th fresh query of the history `L` (`c₀` if there is none). -/
noncomputable def ctxAt (oa : OracleComp (spec X Y) α) (i : ℕ) (L : QueryLog (spec X Y))
    (c₀ : Ctx X Y α) : Ctx X Y α :=
  ((replayN i L oa ∅ []).map Prod.fst).getD c₀

open Classical in
/-- **The first fresh query up to the `j`-th whose point satisfies `A`**, read off the `j`-th
context `c`: its index and context (`(j, c)` if no earlier one does). -/
noncomputable def ctxFirst (oa : OracleComp (spec X Y) α) (A : X → Prop) (j : ℕ)
    (c : Ctx X Y α) : ℕ × Ctx X Y α :=
  if h : ∃ i, i < j ∧ ∃ c' y', replayN i c.hist oa ∅ [] = some (c', y') ∧ A c'.pt then
    (Nat.find h, ctxAt oa (Nat.find h) c.hist c)
  else (j, c)

omit [SampleableType Y] in
/-- The first query of a kind is a fresh query of that kind. -/
theorem firstIdx_spec (oa : OracleComp (spec X Y) α) (A : X → Prop) (L : QueryLog (spec X Y))
    (j : ℕ) (h : firstIdx oa A L = some j) :
    ∃ c y, replayN j L oa ∅ [] = some (c, y) ∧ A c.pt := by
  classical
  unfold firstIdx at h
  split_ifs at h with hex
  · obtain rfl := Option.some_injective _ h
    exact Nat.find_spec hex

/-- **A context's history agrees with the run's** at every earlier fresh index. -/
theorem replayN_hist_agree (oa : OracleComp (spec X Y) α) (j : ℕ) (c : Ctx X Y α)
    (hc : Sum.inr c ∈ support (upTo j oa ∅ [])) (y : Y)
    (r : α × (hSpec X Y).QueryCache × QueryLog (spec X Y)) (hr : r ∈ support (resume c y)) :
    replayN j r.2.2 oa ∅ [] = some (c, y) ∧ ∀ i < j, ∃ c' y',
      replayN i c.hist oa ∅ [] = some (c', y') ∧ replayN i r.2.2 oa ∅ [] = some (c', y') := by
  obtain ⟨L, hL, hR⟩ := replayN_resume oa j ∅ [] c hc y r hr
  rw [List.nil_append] at hL
  refine ⟨hL ▸ hR, fun i hi => ?_⟩
  obtain ⟨c', y', M, hc', hH⟩ := upTo_ctx_earlier oa j ∅ [] c hc i hi
  obtain ⟨L₀, hL₀, hR₀⟩ := replayN_upTo oa i ∅ [] c' hc'
  rw [List.nil_append] at hL₀
  obtain ⟨L', hL'⟩ := runH_hist _ _ _ r hr
  refine ⟨c', y', ?_, ?_⟩
  · rw [hH, hL₀]; exact hR₀ y' M
  · rw [hL', QueryLog.logQuery, QueryLog.singleton, hH, hL₀]
    simpa using hR₀ y' (M ++ ⟨Sum.inr c.pt, y⟩ :: L')

open Classical in
/-- **The first query, from a later context**: if the `j`-th fresh query's point satisfies `A`,
the run's first such query and the one read off the `j`-th context agree. -/
theorem ctxFirst_eq (oa : OracleComp (spec X Y) α) (A : X → Prop) (j : ℕ) (c : Ctx X Y α)
    (hc : Sum.inr c ∈ support (upTo j oa ∅ [])) (y : Y)
    (r : α × (hSpec X Y).QueryCache × QueryLog (spec X Y)) (hr : r ∈ support (resume c y))
    (hA : A c.pt) :
    ∃ j₀ c₀ y₀, firstIdx oa A r.2.2 = some j₀ ∧ replayN j₀ r.2.2 oa ∅ [] = some (c₀, y₀) ∧
      ctxFirst oa A j c = (j₀, c₀) := by
  obtain ⟨hj, hagree⟩ := replayN_hist_agree oa j c hc y r hr
  have hex : ∃ i c y, replayN i r.2.2 oa ∅ [] = some (c, y) ∧ A c.pt := ⟨j, c, y, hj, hA⟩
  have hle : Nat.find hex ≤ j := Nat.find_min' hex ⟨c, y, hj, hA⟩
  obtain ⟨c₀, y₀, h₀, hA₀⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, c₀, y₀, by unfold firstIdx; rw [dif_pos hex], h₀, ?_⟩
  -- an earlier index satisfies the context's predicate iff it satisfies the run's
  have hiff : ∀ i, (i < j ∧ ∃ c' y', replayN i c.hist oa ∅ [] = some (c', y') ∧ A c'.pt) ↔
      (i < j ∧ ∃ c' y', replayN i r.2.2 oa ∅ [] = some (c', y') ∧ A c'.pt) := fun i => by
    refine ⟨fun ⟨hi, c', y', h, hA'⟩ => ⟨hi, ?_⟩, fun ⟨hi, c', y', h, hA'⟩ => ⟨hi, ?_⟩⟩
    · obtain ⟨c'', y'', h1, h2⟩ := hagree i hi
      rw [h1] at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some_injective _ h)
      exact ⟨c'', y'', h2, hA'⟩
    · obtain ⟨c'', y'', h1, h2⟩ := hagree i hi
      rw [h2] at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some_injective _ h)
      exact ⟨c'', y'', h1, hA'⟩
  rcases hle.lt_or_eq with hlt | heq
  · have hc' : ∃ i, i < j ∧ ∃ c' y', replayN i c.hist oa ∅ [] = some (c', y') ∧ A c'.pt :=
      ⟨Nat.find hex, (hiff _).mpr ⟨hlt, c₀, y₀, h₀, hA₀⟩⟩
    have hfind : Nat.find hc' = Nat.find hex := by
      refine le_antisymm (Nat.find_min' hc' ((hiff _).mpr ⟨hlt, c₀, y₀, h₀, hA₀⟩)) ?_
      obtain ⟨-, c', y', h', hA'⟩ := (hiff _).mp (Nat.find_spec hc')
      exact Nat.find_min' hex ⟨c', y', h', hA'⟩
    obtain ⟨c'', y'', h1, h2⟩ := hagree _ hlt
    rw [h₀] at h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some_injective _ h2)
    unfold ctxFirst
    rw [dif_pos hc']
    refine Prod.ext hfind ?_
    have h3 : ctxAt oa (Nat.find hex) c.hist c = c₀ := by unfold ctxAt; rw [h1]; rfl
    exact (congrArg (fun k => ctxAt oa k c.hist c) hfind).trans h3
  · have hc' : ¬ ∃ i, i < j ∧ ∃ c' y', replayN i c.hist oa ∅ [] = some (c', y') ∧ A c'.pt := by
      rintro ⟨i, hi⟩
      obtain ⟨hi', c', y', h', hA'⟩ := (hiff i).mp hi
      exact absurd (heq ▸ Nat.find_min' hex ⟨c', y', h', hA'⟩) (not_le.mpr hi')
    rw [heq] at h₀
    rw [hj] at h₀; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some_injective _ h₀)
    unfold ctxFirst
    rw [dif_neg hc', heq]

/-- **A run's `j`-th fresh query, replayed**, is a context of `upTo j`, from which the run
resumed. -/
theorem replayN_ctx (oa : OracleComp (spec X Y) α)
    (r : α × (hSpec X Y).QueryCache × QueryLog (spec X Y)) (hr : r ∈ support (runH oa ∅ []))
    (j : ℕ) (c : Ctx X Y α) (y : Y) (h : replayN j r.2.2 oa ∅ [] = some (c, y)) :
    Sum.inr c ∈ support (upTo j oa ∅ []) ∧ r ∈ support (resume c y) := by
  rw [mem_support_iff_of_evalDist_eq (runH_eq_upTo oa j ∅ []), support_bind,
    Set.mem_iUnion₂] at hr
  obtain ⟨o, ho, hro⟩ := hr
  rcases o with r₀ | c'
  · obtain ⟨L₁, hH, hR'⟩ := replayN_done oa j ∅ [] r₀ ho
    rw [Sum.elim_inl, support_pure, Set.mem_singleton_iff] at hro
    subst hro
    rw [hH, List.nil_append, hR'] at h
    simp at h
  · simp only [Sum.elim_inr, support_bind, Set.mem_iUnion₂] at hro
    obtain ⟨y'', -, hzr⟩ := hro
    obtain ⟨L, hL, hR''⟩ := replayN_resume oa j ∅ [] c' ho y'' r hzr
    rw [List.nil_append] at hL
    rw [← hL, h] at hR''
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some_injective _ hR'')
    exact ⟨ho, hzr⟩

end CALLA.FS
