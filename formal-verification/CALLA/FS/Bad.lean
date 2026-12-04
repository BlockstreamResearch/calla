import CALLA.FS.Gate

/-! # Bad earlier answers

A found tree whose opening is `Ostar` at the root context gives a witness unless an earlier
round's answer is bad for it (`h_wit`). That answer was fresh at its own context `c_i`, and `Ostar`
is fixed by the root context, which `c_i`'s history already determines (`rootCtx`, by
`replayFirst`): every round has the same root (`root_preOf`), and the root context comes first.
So the hit lemma bounds it by `(Q + r)·ε` (`bad_le`). -/

open OracleComp OracleSpec ENNReal

namespace CALLA.FS

section Game

variable {PP Stmt Wit Coin Tr X X₀ Y : Type} {r : ℕ} [DecidableEq X] [DecidableEq Y]
  [DecidableEq X₀] [SampleableType Y] [Inhabited Y] [Fintype Y] [Nonempty Y]
  (P : FSProt PP Stmt Wit Coin Tr X X₀ Y r)
  {R : PP → Stmt → Wit → Prop} {C Z Op Sol : Type} [Fintype C] [DecidableEq C]
  [SampleableType Z] [Fintype Op] [Nonempty Op]
  (K : KSRec P R C Z Op Sol)
  (Pv : Prover PP Stmt (Option (Tr × (Fin r → Y))) (Fin r × (X × (Fin r → Option Y))) Y)
  (pp : PP)

/-- **The root context of a context**: the first fresh query, in its history, with its root. -/
noncomputable def rootCtx (c : KCtx Stmt Tr X Y r) : Option (KCtx Stmt Tr X Y r) :=
  replayFirst (fun p => P.root p.2.1 = P.root c.pt.2.1) c.hist (ksMain P Pv pp) ∅ []

/-- **The bad answers at a context**: bad for `Ostar` at its root context. -/
def badSet (c : KCtx Stmt Tr X Y r) : Set Y :=
  {y | ∃ c₀, rootCtx P Pv pp c = some c₀ ∧ K.Bad pp (Ostar P K Pv pp c₀) c.pt y}

/-- **A bad earlier answer**: an accepted run's tree opens to `Ostar` at the root context, and an
earlier round's answer is bad for it. -/
def BadHit (o : KRes Stmt Tr X Y r × Option (Fin 3 → Tr × (Fin r → Y))) : Prop :=
  ∃ x t c₀, ∃ i : Fin r, o.1.1 = ((x, some t), true) ∧ rootCtxOf P K Pv pp o.1 = some c₀ ∧
    i < K.ℓ ∧ K.Bad pp (Ostar P K Pv pp c₀) (i, P.chain.preOf pp x t i) (t.2 i)

omit [Fintype C] [DecidableEq C] [SampleableType Z] [Fintype Op] [Nonempty Op] in
/-- **The run's root context from a round's context**: the fresh context of any round of the
proof replays to the run's root context. -/
theorem rootCtx_of_round (z : KRes Stmt Tr X Y r)
    (hz : z ∈ support (runH (ksMain P Pv pp) ∅ [])) (x : Stmt) (t : Tr × (Fin r → Y))
    (hz1 : z.1 = ((x, some t), true)) (i : Fin r) :
    ∃ j c, replayN j z.2.2 (ksMain P Pv pp) ∅ [] = some (c, t.2 i) ∧
      c.pt = (i, P.chain.preOf pp x t i) ∧ rootCtx P Pv pp c = rootCtxOf P K Pv pp z ∧
      (rootCtxOf P K Pv pp z).isSome := by
  obtain ⟨x', t', h1, hC⟩ := ksMain_accept P Pv pp z hz (by rw [hz1])
  rw [hz1] at h1
  simp only [Prod.mk.injEq, Option.some.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨j, c, hc, hzr, hpt, hR⟩ := fresh_ctx (ksMain P Pv pp) z hz _ _ (hC i)
  refine ⟨j, c, hR, hpt, ?_⟩
  obtain ⟨L₀, hH, hS⟩ := replayFirst_isSome (fun p => P.root p.2.1 = P.root c.pt.2.1)
    (ksMain P Pv pp) j ∅ [] c hc rfl
  rw [List.nil_append] at hH
  obtain ⟨c', hc'⟩ := hS []
  rw [List.append_nil] at hc'
  obtain ⟨L, hL⟩ := runH_hist _ _ _ z hzr
  have hfull := replayFirst_append _ (ksMain P Pv pp) L₀ (⟨Sum.inr c.pt, t.2 i⟩ :: L) ∅ [] c' hc'
  have hρ : P.root c.pt.2.1 = P.root (P.chain.preOf pp x t K.ℓ).1 := by
    rw [hpt]; exact K.root_preOf pp x t i
  have hroot : rootCtxOf P K Pv pp z = some c' := by
    unfold rootCtxOf
    rw [hz1]
    show replayFirst _ z.2.2 _ ∅ [] = some c'
    rw [hL, QueryLog.logQuery, QueryLog.singleton, hH, List.append_assoc, List.singleton_append,
      ← hρ]
    exact hfull
  refine ⟨?_, by rw [hroot]; rfl⟩
  rw [hroot]
  unfold rootCtx
  rw [hH]
  exact hc'

/-- **Bad earlier answers** (the hit lemma): at most `(Q + r)·ε`. -/
theorem bad_le (Q : ℕ) (hQ : IsQueryBoundP (Pv pp) IsHQuery Q) :
    Pr[BadHit P K Pv pp | do
      let z ← runH (ksMain P Pv pp) ∅ []
      let tr ← treeOf P K Pv pp z
      pure (z, tr)] ≤ (Q + r) * K.ε := by
  classical
  have hN := ksMain_queryBound P Pv pp Q hQ
  calc _ ≤ Pr[fun o => ∃ j c y, replayN j o.1.2.2 (ksMain P Pv pp) ∅ [] = some (c, y) ∧
          y ∈ badSet P K Pv pp c |
        runH (ksMain P Pv pp) ∅ [] >>= fun z => treeOf P K Pv pp z >>= fun tr => pure (z, tr)] :=
        probEvent_mono fun o ho hB => by
          rw [support_bind, Set.mem_iUnion₂] at ho
          obtain ⟨z, hz, ho⟩ := ho
          simp only [support_bind, Set.mem_iUnion₂, support_pure, Set.mem_singleton_iff] at ho
          obtain ⟨tr, -, rfl⟩ := ho
          obtain ⟨x, t, c₀, i, hz1, hrc, -, hbad⟩ := hB
          obtain ⟨j, c, hR, hpt, hroot, -⟩ := rootCtx_of_round P K Pv pp z hz x t hz1 i
          refine ⟨j, c, t.2 i, hR, c₀, by rw [hroot, hrc], ?_⟩
          rw [hpt]
          exact hbad
    _ ≤ Pr[fun z => ∃ j c y, replayN j z.2.2 (ksMain P Pv pp) ∅ [] = some (c, y) ∧
          y ∈ badSet P K Pv pp c | runH (ksMain P Pv pp) ∅ []] := by
        conv_rhs => rw [← bind_pure (runH (ksMain P Pv pp) ∅ [])]
        refine probEvent_bind_le_bind _ _ _ _ _ fun z _ => ?_
        by_cases hE : ∃ j c y, replayN j z.2.2 (ksMain P Pv pp) ∅ [] = some (c, y) ∧
            y ∈ badSet P K Pv pp c
        · rw [probEvent_pure, if_pos hE]
          exact probEvent_le_one
        · refine le_of_eq_of_le (probEvent_eq_zero fun o ho hE' => hE ?_) zero_le
          simp only [support_bind, Set.mem_iUnion₂, support_pure, Set.mem_singleton_iff] at ho
          obtain ⟨tr, -, rfl⟩ := ho
          exact hE'
    _ ≤ (Q + r) * K.ε := by
        have h := probEvent_hit_le (ksMain P Pv pp) ∅ (Q + r) hN (badSet P K Pv pp) K.ε
          (fun c => by
            rw [probEvent_eq_lawP, lawP_uniform]
            cases hrc : rootCtx P Pv pp c with
            | none => simp [badSet, hrc]
            | some c₀ =>
              refine le_trans (MeasureTheory.measure_mono fun y hy => ?_)
                (K.hBad pp (Ostar P K Pv pp c₀) c.pt)
              obtain ⟨c₁, h1, h2⟩ := hy
              rw [hrc] at h1
              obtain rfl := Option.some_injective _ h1
              exact h2)
        push_cast at h
        exact h

end Game

end CALLA.FS
