import CALLA.Core.GameTools
import CALLA.Core.Scheme

/-! # Correctness of `thm:generic` (`thm:generic`; `app:security`, Correctness)

For every `pp` in the support of `Setup`, honest inputs and valid, balanced values, `Spend`
samples honest output openings and proves an honest pair of `R_CA^χ`; so `Verify` rejects with
probability at most the completeness error of the argument. -/

open OracleComp OracleSpec ENNReal

namespace CALLA

variable {PP Id Rand Cm Proof X Y : Type} [DecidableEq Id] [DecidableEq X] [SampleableType Y]

/-- `Correct` fails at most as often as the honest proof of the pair that `Spend` samples, summed
over the output openings. -/
theorem correctGame_le_tsum (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
    (A : Argument PP (Stmt Cm) (Wit Id Rand) Proof X Y) (hM : ∀ v, Valid L v → C.M v) (pp : PP)
    (ins : List (Cm × (Val Id × Rand))) (outs : List (Val Id))
    (hval : ∀ v ∈ ins.map (·.2.1) ++ outs, Valid L v) :
    Pr[= false | correctGame C A pp ins outs] ≤
      ∑' ops', Pr[= ops' | sampleOps C outs] *
        Pr[= false | game (runRO (A.prove pp (stmtOf (ins.map (·.1)) (commitAll C pp ops'))
          (ins.map (·.2) ++ ops') >>= A.verify pp (stmtOf (ins.map (·.1)) (commitAll C pp ops'))))] := by
  have hl : ∀ {α : Type} (p : ProbComp α),
      simulateQ (roImpl (X := X) (Y := Y)) (liftComp p (spec X Y)) = (liftM p : RO X Y α) :=
    fun p => runRO_liftComp_eq p
  conv_lhs => simp only [correctGame, spend, verifyTx, game, runRO, simulateQ_bind,
    simulateQ_pure, hl, StateT.run'_eq, StateT.run_bind, run_liftM, bind_map_left, bind_assoc,
    pure_bind, StateT.run_pure, map_bind, map_pure, ← probEvent_eq_eq_probOutput]
  rw [probEvent_bind_eq_tsum]
  refine ENNReal.tsum_le_tsum fun ops' => ?_
  by_cases hops : ops' ∈ support (sampleOps C outs)
  · refine mul_le_mul' le_rfl ?_
    obtain ⟨hfst, hρ⟩ := mem_support_sampleOps C outs ops' hops
    have hD : List.Forall₂ (fun cm o => C.HonestOpening pp cm o) (commitAll C pp ops') ops' ∧
        ops'.map Prod.fst = outs := by
      refine ⟨?_, hfst⟩
      simp only [commitAll, List.forall₂_map_left_iff, List.forall₂_same]
      refine fun o ho => ⟨hM _ (hval _ (List.mem_append_right _ ?_)), rfl, hρ o ho⟩
      rw [← hfst]; exact List.mem_map_of_mem ho
    simp only [game, runRO, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind,
      ← probEvent_eq_eq_probOutput]
    simp [hD]
  · rw [probOutput_eq_zero_of_not_mem_support hops, zero_mul, zero_mul]

/-- **Correctness** (`thm:generic`, `sec:definitions`): `Π` has correctness error at most the
completeness error `ε` of an argument whose honest pairs include `R_CA^χ`, for a commitment
whose message space contains the valid values. -/
theorem correctness (setup : ProbComp PP) (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
    (A : Argument PP (Stmt Cm) (Wit Id Rand) Proof X Y)
    (hRh : ∀ pp x w, RCAh C L pp x w → A.Rh pp x w) (hM : ∀ v, Valid L v → C.M v) (ε : ℝ≥0∞)
    (hc : A.CompletenessError setup ε) :
    ∀ pp ∈ support setup, ∀ (ins : List (Cm × (Val Id × Rand))) (outs : List (Val Id)),
      (∀ p ∈ ins, C.HonestOpening pp p.1 p.2) →
      (∀ v ∈ ins.map (·.2.1) ++ outs, Valid L v) →
      Balanced (ins.map (fun p => (false, p.2.1)) ++ outs.map (true, ·)) →
      Pr[= false | correctGame C A pp ins outs] ≤ ε := by
  intro pp hpp ins outs hins hval hbal
  refine (correctGame_le_tsum C L A hM pp ins outs hval).trans ?_
  refine (ENNReal.tsum_le_tsum (g := fun ops' => Pr[= ops' | sampleOps C outs] * ε)
    fun ops' => ?_).trans ?_
  · by_cases hops : ops' ∈ support (sampleOps C outs)
    · exact mul_le_mul' le_rfl (hc pp hpp _ _
        (hRh _ _ _ (spend_witness_honest C L pp ins outs hins hval hbal hM ops' hops)))
    · rw [probOutput_eq_zero_of_not_mem_support hops, zero_mul, zero_mul]
  · rw [ENNReal.tsum_mul_right]
    exact mul_le_of_le_one_left' (le_self_add.trans_eq (tsum_probOutput_add_probFailure _))

end CALLA
