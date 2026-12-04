import CALLA.FS.ZK

/-! # Core's chooser when `Setup` draws its rows first

When `Setup` draws a uniform `M` from a finite type of rows and then the rest (`G M`), Core's
chooser (`Setup`, then the adversary's `choose`) is `M`, then `chooserM G M`
(`chooserOf_eq_bind`). An attempted outcome of `chooserM G M` has its public parameters from `G M`
and an honest pair (`mem_support_chooserM`). `mixOf` pulls the witness out of the chooser's
outcomes, for the adaptive games. Both instances (LNP22 and HyperLNP22) use these. -/

open ENNReal OracleComp OracleSpec

namespace CALLA.FS

section Rows

variable {PP Stmt Wit Tr X Y : Type} {r : ℕ} [DecidableEq X] [SampleableType Y] {Rw : Type}

open Classical in
/-- Core's chooser at the rows `M`: the rest of `Setup` (`G M`), then the adversary's `choose` from
the empty cache, classified as in `chooserOf`. -/
noncomputable def chooserM (G : Rw → PMF (Option PP)) (Rh : PP → Stmt → Wit → Prop)
    (B : ZKAdv PP Stmt Wit (Option Tr) (Fin r × X) Y) (Mt : Rw) :
    PMF (Unit ⊕ ((PP × Stmt × Wit) × ChData (Wit := Wit) (r := r) B)) :=
  ((G Mt).bind fun o => o.elim (PMF.pure none) fun pp =>
      probT ((runRO (B.choose pp)).run ∅ >>= fun z => pure (pp, z))).map fun o => match o with
    | none => Sum.inl ()
    | some (pp, (x, w, st), s₁) =>
      if Rh pp x w then Sum.inr ((pp, x, w), (st, s₁)) else Sum.inl ()

/-- **Core's chooser factors through the rows**, when `Setup` draws them uniformly first. -/
theorem chooserOf_eq_bind [Fintype Rw] [Nonempty Rw] (setup : ProbComp PP)
    (G : Rw → PMF (Option PP)) (hG : probT setup = (PMF.uniformOfFintype Rw).bind G)
    (Rh : PP → Stmt → Wit → Prop) (B : ZKAdv PP Stmt Wit (Option Tr) (Fin r × X) Y) :
    chooserOf setup Rh B = (PMF.uniformOfFintype Rw).bind (chooserM G Rh B) := by
  rw [chooserOf, chooseRun, probT_bind, hG, PMF.bind_bind, PMF.map_bind]
  rfl

/-- An attempted outcome of `chooserM M` has its public parameters from `G M` and an honest pair. -/
theorem mem_support_chooserM {G : Rw → PMF (Option PP)} {Rh : PP → Stmt → Wit → Prop}
    {B : ZKAdv PP Stmt Wit (Option Tr) (Fin r × X) Y} {Mt : Rw} {a}
    (h : Sum.inr a ∈ (chooserM G Rh B Mt).support) :
    some a.1.1 ∈ (G Mt).support ∧ Rh a.1.1 a.1.2.1 a.1.2.2 := by
  classical
  rw [chooserM, PMF.support_map] at h
  obtain ⟨o, ho, he⟩ := h
  rw [PMF.mem_support_bind_iff] at ho
  obtain ⟨o', ho', ho⟩ := ho
  rcases o' with _ | pp
  · rw [Option.elim_none, PMF.support_pure, Set.mem_singleton_iff] at ho
    subst ho
    simp at he
  · rw [Option.elim_some] at ho
    rcases o with _ | ⟨pp', ⟨x, w, st⟩, s₁⟩
    · simp at he
    · have hpp : pp' = pp := by
        rw [PMF.mem_support_iff, probT_some] at ho
        have hs : (pp', (x, w, st), s₁) ∈ support
            ((runRO (B.choose pp)).run ∅ >>= fun z => (pure (pp, z) : ProbComp _)) := by
          by_contra hn
          exact ho ((probOutput_eq_zero_iff _ _).mpr hn)
        simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
          Prod.mk.injEq] at hs
        obtain ⟨_, _, h1, -⟩ := hs
        exact h1
      subst hpp
      change (if Rh pp' x w then Sum.inr ((pp', x, w), (st, s₁)) else Sum.inl ()) = Sum.inr a at he
      by_cases hR : Rh pp' x w
      · rw [if_pos hR, Sum.inr.injEq] at he
        subst he
        exact ⟨ho', hR⟩
      · rw [if_neg hR] at he
        exact absurd he Sum.inl_ne_inr

/-- **A point of `Setup`'s support is in the support of some `G M`.** -/
theorem exists_rows_of_mem_support [Fintype Rw] [Nonempty Rw] {setup : ProbComp PP}
    {G : Rw → PMF (Option PP)} (hG : probT setup = (PMF.uniformOfFintype Rw).bind G) {pp : PP}
    (hpp : pp ∈ support setup) : ∃ Mt, some pp ∈ (G Mt).support := by
  have h1 : probT setup (some pp) ≠ 0 := by
    rw [probT_some]; exact probOutput_ne_zero _ _ hpp
  rw [hG, PMF.bind_apply] at h1
  obtain ⟨Mt, hMt⟩ := not_forall.mp (mt ENNReal.tsum_eq_zero.mpr h1)
  exact ⟨Mt, (PMF.mem_support_iff _ _).mpr (mul_ne_zero_iff.mp hMt).2⟩

end Rows

section Mix

variable {PP Stmt Wit E A' Rw : Type}

/-- A chooser's outcomes with the witness pulled out, as the adaptive games' mixture. -/
noncomputable def mixOf (χM : Rw → PMF (E ⊕ ((PP × Stmt × Wit) × A'))) (Mt : Rw) :
    PMF (E ⊕ (Wit × ((PP × Stmt × Wit) × A'))) :=
  (χM Mt).map (Sum.map id fun a => (a.1.2.2, a))

/-- An attempted outcome of `mixOf`: the chooser's, with its witness. -/
theorem mem_support_mixOf {χM : Rw → PMF (E ⊕ ((PP × Stmt × Wit) × A'))} {Mt : Rw} {wa}
    (h : Sum.inr wa ∈ (mixOf χM Mt).support) :
    Sum.inr wa.2 ∈ (χM Mt).support ∧ wa.1 = wa.2.1.2.2 := by
  rw [mixOf, PMF.support_map] at h
  obtain ⟨o, ho, he⟩ := h
  rcases o with e0 | a
  · simp at he
  · simp only [Sum.map_inr, Sum.inr.injEq] at he
    subst he
    exact ⟨ho, rfl⟩

end Mix

end CALLA.FS
