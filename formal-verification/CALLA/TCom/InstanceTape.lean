import CALLA.TCom.Instance
import CALLA.Security.GenericTape

/-! # `thm:generic` over `TCom`, with honest coin tapes

The instance of `Instance.lean` for an argument whose honest prover and simulator read tapes
(`Core/Tape.lean`). The binding term is `3^{L+ℓ+n} q^{-h}`, as there.

The hiding term is `E_s[2·Adv^LWE + 4q^{-h}]`: an average, over the simulator's tape `s`, of the
LWE advantages of explicit reductions, one per tape. A `ProbComp` hiding adversary cannot sample
the simulator's Gaussian coins, so it receives the tape. -/

open OracleComp OracleSpec ENNReal


namespace CALLA.TCom

variable {Id : Type} {ℓ : ℕ} {q h n : ℕ} [NeZero q] {P' : Type}
  [DecidableEq Id] {Proof X Y Tape STape : Type} [DecidableEq X] [SampleableType Y]
  (setup' : ProbComp P') (L : ℕ) (idEnc : Id → Fin ℓ → Bool) (tapeD : PMF Tape)
  (prove : PP q h (L + ℓ) n P' → Stmt (Fin h → ZMod q) → Wit Id (Fin n → Bool) → Tape →
    OracleComp (spec X Y) Proof)
  (verify : PP q h (L + ℓ) n P' → Stmt (Fin h → ZMod q) → Proof → OracleComp (spec X Y) Bool)

/-- `thm:generic`, correctness, for `Π` over `TCom`, with tapes. -/
theorem tcom_correctnessT (ε : ℝ≥0∞)
    (hc : (argCAT (valCommitment L idEnc) L tapeD prove verify).CompletenessError
      (setup h (L + ℓ) n setup') ε) :
    ∀ pp ∈ support (setup h (L + ℓ) n setup'),
      ∀ (ins : List ((Fin h → ZMod q) × (Val Id × (Fin n → Bool)))) (outs : List (Val Id)),
      (∀ p ∈ ins, (valCommitment L idEnc).HonestOpening pp p.1 p.2) →
      (∀ v ∈ ins.map (·.2.1) ++ outs, Valid L v) →
      Balanced (ins.map (fun p => (false, p.2.1)) ++ outs.map (true, ·)) →
      mixPr tapeD (fun t => correctGame (valCommitment L idEnc)
        ((argCAT (valCommitment L idEnc) L tapeD prove verify).toArg t) pp ins outs) false ≤ ε :=
  generic_correctnessT (setup h (L + ℓ) n setup') (valCommitment L idEnc) L tapeD prove verify
    (valCommitment_hM L idEnc) ε hc

/-- `thm:generic`, soundness, for `Π` over `TCom`, with tapes: the binding term is
`3^{L+ℓ+n} q^{-h}`, for every adversary. -/
theorem tcom_soundnessT (hq : 1 < q) (hid : Function.Injective idEnc)
    (𝒜 : SoundAdv (PP q h (L + ℓ) n P') Id (Fin n → Bool) (Fin h → ZMod q) Proof X Y)
    (E : Extractor (PP q h (L + ℓ) n P') (Stmt (Fin h → ZMod q)) (Wit Id (Fin n → Bool)) Proof X Y)
    (t : Tape) :
    soundAdv (setup h (L + ℓ) n setup') (valCommitment L idEnc) L
        ((argCAT (valCommitment L idEnc) L tapeD prove verify).toArg t) 𝒜 (soundExt E) ≤
      ksAdvT (setup h (L + ℓ) n setup') (argCAT (valCommitment L idEnc) L tapeD prove verify) E
          (proverOf 𝒜) +
        3 ^ (L + ℓ + n) / (q : ℝ≥0∞) ^ h := by
  refine (generic_soundnessT (setup h (L + ℓ) n setup') (valCommitment L idEnc) L tapeD prove verify
    𝒜 E t).trans ?_
  gcongr
  exact bindAdv_le (h := h) (n := n) hq setup' (valEnc L idEnc) (Valid L)
    (fun v v' hv hv' he => valEnc_injOn L idEnc hid v v' hv hv' he) _

/-- `thm:generic`, confidentiality, for `Π` over `TCom`, with tapes: the hiding
term is `E_s[2·Adv^LWE + 4q^{-h}]` over the simulator's tape, for a prime `q ≥ 3` and `n ≥ 2h`. -/
theorem tcom_confidentialityT [Fact q.Prime] (hq : 3 ≤ q) (h2 : 2 * h ≤ n)
    (𝒜 : ConfAdv (PP q h (L + ℓ) n P') Id (Fin h → ZMod q) Proof X Y (Fin n → Bool))
    (simD : PMF STape)
    (sim : TSimulator (PP q h (L + ℓ) n P') (Stmt (Fin h → ZMod q)) Proof X Y STape) (ν : ℕ)
    (hν : ∀ pp, ∀ r ∈ support (𝒜.choose pp), r.1.length + r.2.1.length ≤ ν) (vS : Val Id)
    (hvS : Valid L vS) :
    confAdvT (setup h (L + ℓ) n setup') (valCommitment L idEnc) L
        (argCAT (valCommitment L idEnc) L tapeD prove verify) 𝒜 ≤
      2 * (zkAdvT (setup h (L + ℓ) n setup') (argCAT (valCommitment L idEnc) L tapeD prove verify)
          simD sim (zkRed (valCommitment L idEnc) L 𝒜) +
        ν * ∑' s, (simD s).toReal *
          (2 * lweAdv (dualRed (by omega) (knapRed setup' (valEnc L idEnc) (Valid L)
            (hideRed (valCommitment L idEnc) L 𝒜 (fun pp x => sim pp x s) ν vS))) +
            4 / (q : ℝ) ^ h)) := by
  refine (generic_confidentialityT (setup h (L + ℓ) n setup') (valCommitment L idEnc) L tapeD
    prove verify (valCommitment_hM L idEnc) 𝒜 simD sim ν hν vS hvS).trans ?_
  have hqh : (0 : ℝ) ≤ 4 / (q : ℝ) ^ h := by positivity
  have hs₁ := summable_pmf_mul_of_le simD
    (fun s => hideAdv (setup h (L + ℓ) n setup') (valCommitment L idEnc)
      (hideRed (valCommitment L idEnc) L 𝒜 (fun pp x => sim pp x s) ν vS)) 1
    fun s => ⟨abs_nonneg _, boolDistAdvantage_le_one _ _⟩
  have hs₂ := summable_pmf_mul_of_le simD
    (fun s => 2 * lweAdv (dualRed (by omega) (knapRed setup' (valEnc L idEnc) (Valid L)
      (hideRed (valCommitment L idEnc) L 𝒜 (fun pp x => sim pp x s) ν vS))) + 4 / (q : ℝ) ^ h)
    (2 + 4 / (q : ℝ) ^ h)
    fun s => ⟨add_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) hqh,
      by
        have hle : lweAdv (dualRed (by omega) (knapRed setup' (valEnc L idEnc) (Valid L)
            (hideRed (valCommitment L idEnc) L 𝒜 (fun pp x => sim pp x s) ν vS))) ≤ 1 :=
          boolDistAdvantage_le_one _ _
        linarith⟩
  -- `hs₁` and `hs₂` discharge the summability side goals of `gcongr`.
  gcongr with s
  exact hideAdv_le_lweAdv hq h2 setup' (valEnc L idEnc) (Valid L) _

end CALLA.TCom
