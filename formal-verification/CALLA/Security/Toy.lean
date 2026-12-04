import CALLA.Security.Soundness
import CALLA.Security.Correctness

/-! # A toy instance: the hypotheses can be met

The theorems take an argument whose honest pairs include `R_CA^χ` and whose relation is inside
`R_CA`, and bound advantages by knowledge errors, binding and completeness. This file exhibits
an instance where all of these hold, so the statements are not vacuous. The commitment is the
message itself (perfectly binding, not hiding) and the proof is the witness (complete with error
`0`, knowledge error `0`, not zero-knowledge). -/

open OracleComp OracleSpec ENNReal

namespace CALLA.Toy

variable {Id X Y : Type} [DecidableEq Id] [DecidableEq X] [SampleableType Y]

/-- `Com(m; ρ) = m`. -/
def toyCom : Commitment Unit (Val Id) Unit (Val Id) where
  M _ := True
  com _ m _ := m
  χ := pure ()
  χbar _ := True
  supp_sub _ _ := trivial

open scoped Classical in
/-- The proof is the witness; the verifier checks `R_CA`. -/
noncomputable def toyArg (L : ℕ) : Argument Unit (Stmt (Val Id)) (Wit Id Unit) (Wit Id Unit) X Y :=
  argCA toyCom L (fun _ _ w => pure w) (fun _ x π => pure (decide (RCA toyCom L () x π)))

/-- The extractor reads the witness off the proof. -/
def toyExt : Extractor Unit (Stmt (Val Id)) (Wit Id Unit) (Wit Id Unit) X Y :=
  fun _ _ _ π _ => pure π

theorem toy_complete (L : ℕ) :
    (toyArg (Id := Id) (X := X) (Y := Y) L).CompletenessError (pure ()) 0 := by
  intro pp _ x w hw
  have hR : RCA toyCom L pp x w := hw.rca
  simp [game, runRO, toyArg, argCA, hR]

theorem toy_ks (L : ℕ) (P : Prover Unit (Stmt (Val Id)) (Wit Id Unit) X Y) :
    ksAdv (pure ()) (toyArg L) toyExt P = 0 := by
  apply probOutput_eq_zero_of_not_mem_support
  simp [ksGame, game, toyArg, argCA, toyExt, runRO, StateT.run'_eq]

omit [DecidableEq Id] in
theorem toy_bind (B : BindAdv Unit (Val Id) Unit (Val Id)) :
    bindAdv (pure ()) toyCom B = 0 := by
  apply probOutput_eq_zero_of_not_mem_support
  simp only [bindGame, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    not_exists]
  rintro _ _ (_ | ⟨cm, o₀, o₁⟩) _ h
  · simp [bindWin] at h
  · classical
    obtain ⟨h₀, h₁, hne⟩ := of_decide_eq_true h.symm
    exact hne (h₀.2.1.symm.trans h₁.2.1)

/-- Soundness holds outright for the toy instance, by `soundness_bound`. -/
theorem toy_soundness (L : ℕ) (𝒜 : SoundAdv Unit Id Unit (Val Id) (Wit Id Unit) X Y) :
    soundAdv (pure ()) toyCom L (toyArg L) 𝒜 (soundExt toyExt) = 0 := by
  refine le_antisymm ?_ zero_le
  calc soundAdv (pure ()) toyCom L (toyArg L) 𝒜 (soundExt toyExt)
      ≤ ksAdv (pure ()) (toyArg L) toyExt (proverOf 𝒜) +
          bindAdv (pure ()) toyCom (bindRed (toyArg L) toyExt 𝒜) :=
        soundness_bound _ _ _ _ (fun _ _ _ h => h) _ _
    _ = 0 := by rw [toy_ks, toy_bind, add_zero]

end CALLA.Toy
