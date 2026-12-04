import CALLA.LNP22.CP.ZKLaw
import CALLA.LNP22.CP.Hide
import CALLA.CP.ZKHide

/-! # The games of `cp_zk` before the proof (plan Revision 5)

Every game of `cp_zk`'s chain runs the adversary's three choices, then, on an honest triple, a proof
and the guess. `Wf` is that value at `pp`, for the commitments `fA x`, `fB m` and a value `V` of the
proof stage; `WfU` is the same with uniform commitments.

- The zero-knowledge game has this form (`zkGame_eq_Wf`), and so have the hiding games of a
  `zkHideP` adversary (`hideCore_zkHideP_eq`, `idealCore_zkHideP_eq`).
- A tape read only in the proof stage moves inside (`Wf_mix`, `WfU_mix`).
- `Wf_le` compares two proof stages outcome by outcome. -/

open ENNReal Matrix OracleComp OracleSpec

namespace CALLA.LNP22

section Games

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M : ℕ} (pa : CPParams Y R q d κ m r n s k N M) {PP : Type}
  (keyOf : PP → CALLA.LNP22.PP R κ m r n s k) (Xo : Type) [SampleableType Y]
  [DecidableEq (CPXc Xo R Y d κ m r n s k N M)]
  (B : CP.ZKAdv PP (Fin m → R) (Fin n → R) (Stmt R d κ m r n s k N M 0) (Fin κ → R) (L n s → R)
    (CPProof R Y κ m r n s k) (CPX Xo R Y d κ m r n s k N M) Y)

open Classical in
/-- **The value of the stages before the proof** at `pp`, with the commitments `fA x`, `fB m`,
and the value `V` of the proof stage at an honest outcome (from `x`, `m`, `t_A`, `t_B`, the
constraints, the adversary's state and the cache). -/
noncomputable def Wf (pp : PP) (fA : (Fin m → R) → Fin κ → R) (fB : (Fin n → R) → L n s → R)
    (V : (Fin m → R) → (Fin n → R) → (Fin κ → R) → (L n s → R) → Stmt R d κ m r n s k N M 0 →
      B.S₃ → (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a, Pr[= a | (runRO (B.chooseA pp)).run ∅] *
    ∑' b, Pr[= b | (runRO (B.chooseB a.1.2 (fA a.1.1))).run a.2] *
      ∑' c, Pr[= c | (runRO (B.chooseC b.1.2 (fB b.1.1))).run b.2] *
        if CPRh Rg pa (keyOf pp) a.1.1 b.1.1 c.1.1 then
          V a.1.1 b.1.1 (fA a.1.1) (fB b.1.1) c.1.1 c.1.2 c.2 else 0

open Classical in
/-- `Wf` with uniform commitments, drawn when used. -/
noncomputable def WfU [Fintype R] (pp : PP)
    (V : (Fin m → R) → (Fin n → R) → (Fin κ → R) → (L n s → R) → Stmt R d κ m r n s k N M 0 →
      B.S₃ → (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a, Pr[= a | (runRO (B.chooseA pp)).run ∅] *
    ∑' tA, PMF.uniformOfFintype (Fin κ → R) tA *
      ∑' b, Pr[= b | (runRO (B.chooseB a.1.2 tA)).run a.2] *
        ∑' tB, PMF.uniformOfFintype (L n s → R) tB *
          ∑' c, Pr[= c | (runRO (B.chooseC b.1.2 tB)).run b.2] *
            if CPRh Rg pa (keyOf pp) a.1.1 b.1.1 c.1.1 then
              V a.1.1 b.1.1 tA tB c.1.1 c.1.2 c.2 else 0

/-- **A tape read only in the proof stage moves inside.** -/
theorem Wf_mix (pp : PP) (fA : (Fin m → R) → Fin κ → R) (fB : (Fin n → R) → L n s → R) {H : Type}
    (HD : PMF H)
    (V : H → (Fin m → R) → (Fin n → R) → (Fin κ → R) → (L n s → R) →
      Stmt R d κ m r n s k N M 0 → B.S₃ → (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache →
        ℝ≥0∞) :
    ∑' h, HD h * Wf Rg pa keyOf Xo B pp fA fB (V h) =
      Wf Rg pa keyOf Xo B pp fA fB fun x mu tA tB cns st c => ∑' h, HD h * V h x mu tA tB cns st c := by
  classical
  unfold Wf
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun b => ?_
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun c => ?_
  split_ifs
  · simp only [← ENNReal.tsum_mul_left]
    exact tsum_congr fun h => by ring
  · simp

/-- **`WfU`'s tape moves inside.** -/
theorem WfU_mix [Fintype R] (pp : PP) {H : Type} (HD : PMF H)
    (V : H → (Fin m → R) → (Fin n → R) → (Fin κ → R) → (L n s → R) →
      Stmt R d κ m r n s k N M 0 → B.S₃ → (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache →
        ℝ≥0∞) :
    ∑' h, HD h * WfU Rg pa keyOf Xo B pp (V h) =
      WfU Rg pa keyOf Xo B pp fun x mu tA tB cns st c => ∑' h, HD h * V h x mu tA tB cns st c := by
  classical
  unfold WfU
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun tA => ?_
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun b => ?_
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun tB => ?_
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun c => ?_
  split_ifs
  · simp only [← ENNReal.tsum_mul_left]
    exact tsum_congr fun h => by ring
  · simp

open Classical in
/-- **Two proof stages, outcome by outcome**: on the outcomes in the support with an honest triple,
`V₁ ≤ V₂ + ε`. -/
theorem Wf_le (pp : PP) (fA : (Fin m → R) → Fin κ → R) (fB : (Fin n → R) → L n s → R)
    (V₁ V₂ : (Fin m → R) → (Fin n → R) → (Fin κ → R) → (L n s → R) → Stmt R d κ m r n s k N M 0 →
      B.S₃ → (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache → ℝ≥0∞) (ε : ℝ≥0∞)
    (h : ∀ a ∈ support ((runRO (B.chooseA pp)).run ∅),
      ∀ b ∈ support ((runRO (B.chooseB a.1.2 (fA a.1.1))).run a.2),
      ∀ c ∈ support ((runRO (B.chooseC b.1.2 (fB b.1.1))).run b.2),
      CPRh Rg pa (keyOf pp) a.1.1 b.1.1 c.1.1 →
      V₁ a.1.1 b.1.1 (fA a.1.1) (fB b.1.1) c.1.1 c.1.2 c.2 ≤
        V₂ a.1.1 b.1.1 (fA a.1.1) (fB b.1.1) c.1.1 c.1.2 c.2 + ε) :
    Wf Rg pa keyOf Xo B pp fA fB V₁ ≤ Wf Rg pa keyOf Xo B pp fA fB V₂ + ε := by
  unfold Wf
  have hsum : ∀ {α : Type} (μ : ProbComp α), ∑' a, Pr[= a | μ] ≤ 1 := fun μ => tsum_probOutput_le_one
  have hm : ∀ {α : Type} {μ : ProbComp α} {x : α}, Pr[= x | μ] ≠ 0 → x ∈ support μ :=
    fun h => by by_contra h'; exact h ((probOutput_eq_zero_iff _ _).mpr h')
  calc _ ≤ ∑' a, Pr[= a | (runRO (B.chooseA pp)).run ∅] *
        ∑' b, Pr[= b | (runRO (B.chooseB a.1.2 (fA a.1.1))).run a.2] *
          ∑' c, Pr[= c | (runRO (B.chooseC b.1.2 (fB b.1.1))).run b.2] *
            ((if CPRh Rg pa (keyOf pp) a.1.1 b.1.1 c.1.1 then
              V₂ a.1.1 b.1.1 (fA a.1.1) (fB b.1.1) c.1.1 c.1.2 c.2 else 0) + ε) := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        rcases eq_or_ne (Pr[= a | (runRO (B.chooseA pp)).run ∅]) 0 with ha | ha
        · simp [ha]
        refine mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun b => ?_)
        rcases eq_or_ne (Pr[= b | (runRO (B.chooseB a.1.2 (fA a.1.1))).run a.2]) 0 with hb | hb
        · simp [hb]
        refine mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun c => ?_)
        rcases eq_or_ne (Pr[= c | (runRO (B.chooseC b.1.2 (fB b.1.1))).run b.2]) 0 with hc | hc
        · simp [hc]
        refine mul_le_mul' le_rfl ?_
        split_ifs with hR
        · exact h a (hm ha) b (hm hb) c (hm hc) hR
        · exact zero_le
    _ ≤ _ := by
        simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right]
        refine add_le_add le_rfl ?_
        calc _ ≤ ∑' a, Pr[= a | (runRO (B.chooseA pp)).run ∅] *
              ∑' b, Pr[= b | (runRO (B.chooseB a.1.2 (fA a.1.1))).run a.2] * (1 * ε) :=
              ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun b =>
                mul_le_mul' le_rfl (mul_le_mul' (hsum _) le_rfl))
          _ ≤ ∑' a, Pr[= a | (runRO (B.chooseA pp)).run ∅] * (1 * (1 * ε)) := by
              refine ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl ?_
              rw [ENNReal.tsum_mul_right]
              exact mul_le_mul' (hsum _) le_rfl
          _ ≤ 1 * (1 * (1 * ε)) := by
              rw [ENNReal.tsum_mul_right]
              exact mul_le_mul' (hsum _) le_rfl
          _ = ε := by simp

/-- **The zero-knowledge game in the skeleton**: `Setup`, then `Wf` with the commitments of the
tape's `ρ`, and the real or simulated proof. -/
theorem zkGame_eq_Wf [Inhabited Y] [Fintype R] (T : ℕ) (setup : ProbComp PP) {STape : Type}
    (sim : CP.Sim PP (Fin κ → R) (L n s → R) (Stmt R d κ m r n s k N M 0) (CPProof R Y κ m r n s k)
      (CPX Xo R Y d κ m r n s k N M) Y STape) (b : Bool) (t : CPTape R d m r k pa.Bo T)
    (rt : STape) :
    Pr[= true | (cpArg Rg pa keyOf Xo T).zkGame setup sim B b (t, rt)] =
      ∑' pp, Pr[= pp | setup] * Wf Rg pa keyOf Xo B pp
        (fun x => (keyOf pp).A *ᵥ x + (keyOf pp).Aρ *ᵥ t.ρ)
        (fun mu => (keyOf pp).B *ᵥ t.ρ + Sum.elim mu 0)
        (fun x mu tA tB cns st c => Pr[= true | ((if b then sim.simP pp (tA, tB, cns) rt else
          runRO (cpProve Rg pa Xo cns (x, mu) t)) >>= fun π => runRO (B.guess st π)).run' c]) := by
  classical
  simp only [CP.CPArg.zkGame, game, cpArg]
  rw [StateT.run'_eq, StateT.run_bind,
    show StateT.run (liftM setup : RO (CPX Xo R Y d κ m r n s k N M) Y PP) ∅ =
      setup >>= fun pp => pure (pp, ∅) from rfl]
  simp only [bind_assoc, pure_bind, map_bind]
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun pp => congrArg _ ?_
  unfold Wf
  simp only [StateT.run_bind, map_bind]
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun a => congrArg _ ?_
  obtain ⟨⟨x, st₁⟩, c₁⟩ := a
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun b' => congrArg _ ?_
  obtain ⟨⟨mu, st₂⟩, c₂⟩ := b'
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun c => congrArg _ ?_
  obtain ⟨⟨cns, st₃⟩, c₃⟩ := c
  simp only
  by_cases hR : CPRh Rg pa (keyOf pp) x mu cns
  · rw [if_pos hR, if_pos hR]
    cases b <;> rfl
  · rw [if_neg hR, if_neg hR,
      show StateT.run (pure false : RO (CPX Xo R Y d κ m r n s k N M) Y Bool) c₃ =
        pure (false, c₃) from rfl]
    simp

/-- **The hiding game of a `zkHideP` adversary in the skeleton**, at the commitments `fA`, `fB`. -/
theorem hideCore_zkHideP_eq [Inhabited Y] [Fintype R] (T : ℕ) {RT : Type} (RTD : PMF RT)
    (prv : PP → (Fin m → R) → (Fin n → R) → (Fin κ → R) → (L n s → R) →
      Stmt R d κ m r n s k N M 0 → RT → RO (CPX Xo R Y d κ m r n s k N M) Y (CPProof R Y κ m r n s k))
    (pp : PP) (rt : RT) (fA : (Fin m → R) → Fin κ → R) (fB : (Fin n → R) → L n s → R) :
    Pr[= true | hideCore Xo ((cpArg Rg pa keyOf Xo T).zkHideP RTD prv B) pp rt fA fB] =
      Wf Rg pa keyOf Xo B pp fA fB (fun x mu tA tB cns st c =>
        Pr[= true | (prv pp x mu tA tB cns rt >>= fun π => runRO (B.guess st π)).run' c]) := by
  classical
  simp only [hideCore, game, CP.CPArg.zkHideP, cpArg, bind_assoc, pure_bind]
  unfold Wf
  rw [StateT.run'_eq, StateT.run_bind, map_bind, probOutput_bind_eq_tsum]
  refine tsum_congr fun a => congrArg _ ?_
  obtain ⟨⟨x, st₁⟩, c₁⟩ := a
  rw [StateT.run_bind, map_bind, probOutput_bind_eq_tsum]
  refine tsum_congr fun b' => congrArg _ ?_
  obtain ⟨⟨mu, st₂⟩, c₂⟩ := b'
  rw [StateT.run_bind, map_bind, probOutput_bind_eq_tsum]
  refine tsum_congr fun c => congrArg _ ?_
  obtain ⟨⟨cns, st₃⟩, c₃⟩ := c
  simp only
  by_cases hR : CPRh Rg pa (keyOf pp) x mu cns
  · rw [if_pos hR, if_pos hR]
    rfl
  · rw [if_neg hR, if_neg hR,
      show StateT.run (pure false : RO (CPX Xo R Y d κ m r n s k N M) Y Bool) c₃ =
        pure (false, c₃) from rfl]
    simp

/-- **The idealized hiding game of a `zkHideP` adversary in the skeleton.** -/
theorem idealCore_zkHideP_eq [Inhabited Y] [Fintype R] [SampleableType (Fin κ → R)]
    [SampleableType (L n s → R)] (T : ℕ) {RT : Type} (RTD : PMF RT)
    (prv : PP → (Fin m → R) → (Fin n → R) → (Fin κ → R) → (L n s → R) →
      Stmt R d κ m r n s k N M 0 → RT → RO (CPX Xo R Y d κ m r n s k N M) Y (CPProof R Y κ m r n s k))
    (pp : PP) (rt : RT) :
    Pr[= true | idealCore Xo ((cpArg Rg pa keyOf Xo T).zkHideP RTD prv B) pp rt] =
      WfU Rg pa keyOf Xo B pp (fun x mu tA tB cns st c =>
        Pr[= true | (prv pp x mu tA tB cns rt >>= fun π => runRO (B.guess st π)).run' c]) := by
  classical
  simp only [idealCore, game, CP.CPArg.zkHideP, cpArg, bind_assoc, pure_bind]
  unfold WfU
  rw [StateT.run'_eq, StateT.run_bind, map_bind, probOutput_bind_eq_tsum]
  refine tsum_congr fun a => congrArg _ ?_
  obtain ⟨⟨x, st₁⟩, c₁⟩ := a
  rw [StateT.run_bind, show StateT.run (liftM ($ᵗ (Fin κ → R)) :
      RO (CPX Xo R Y d κ m r n s k N M) Y _) c₁ = ($ᵗ (Fin κ → R)) >>= fun tA => pure (tA, c₁)
      from rfl, bind_assoc, map_bind, probOutput_bind_eq_tsum]
  refine tsum_congr fun tA => ?_
  rw [probOutput_uniformSample_eq, pure_bind]
  refine congrArg _ ?_
  rw [StateT.run_bind, map_bind, probOutput_bind_eq_tsum]
  refine tsum_congr fun b' => congrArg _ ?_
  obtain ⟨⟨mu, st₂⟩, c₂⟩ := b'
  rw [StateT.run_bind, show StateT.run (liftM ($ᵗ (L n s → R)) :
      RO (CPX Xo R Y d κ m r n s k N M) Y _) c₂ = ($ᵗ (L n s → R)) >>= fun tB => pure (tB, c₂)
      from rfl, bind_assoc, map_bind, probOutput_bind_eq_tsum]
  refine tsum_congr fun tB => ?_
  rw [probOutput_uniformSample_eq, pure_bind]
  refine congrArg _ ?_
  rw [StateT.run_bind, map_bind, probOutput_bind_eq_tsum]
  refine tsum_congr fun c => congrArg _ ?_
  obtain ⟨⟨cns, st₃⟩, c₃⟩ := c
  simp only
  by_cases hR : CPRh Rg pa (keyOf pp) x mu cns
  · rw [if_pos hR, if_pos hR]
    rfl
  · rw [if_neg hR, if_neg hR,
      show StateT.run (pure false : RO (CPX Xo R Y d κ m r n s k N M) Y Bool) c₃ =
        pure (false, c₃) from rfl]
    simp

end Games

end CALLA.LNP22
