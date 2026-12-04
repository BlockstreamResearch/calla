import CALLA.Security.Generic
import CALLA.TCom.Binding
import CALLA.TCom.Duality

/-! # `thm:generic` with `TCom` as the commitment (`thm:ca-arithmetization`)

A value `(u, id)` is committed through the `L` bits of `u` followed by a binary encoding of
`id` (the paper's `256` bits of the identifier); the message space is the set of valid values,
`u < 2^L`, on which this encoding is injective. Then `TCom` has the message space that
`thm:generic` needs (`hM`), and its binding and hiding terms become `3^{L+ℓ+n} q^{-h}` and
`2 · Adv^LWE + 4 q^{-h}`. The argument's own parameters `p` are part of the shared setup,
independent of `V`. -/

open OracleComp OracleSpec ENNReal

namespace CALLA.TCom

variable {Id : Type} {ℓ : ℕ}

/-- The binary encoding of a value `(u, id)`: the `L` low bits of `u`, then `idEnc id`. -/
def valEnc (L : ℕ) (idEnc : Id → Fin ℓ → Bool) (v : Val Id) : Fin (L + ℓ) → Bool :=
  Fin.append (fun i : Fin L => v.1.testBit i) (idEnc v.2)

theorem valEnc_injOn (L : ℕ) (idEnc : Id → Fin ℓ → Bool) (hid : Function.Injective idEnc)
    (v v' : Val Id) (hv : Valid L v) (hv' : Valid L v') (he : valEnc L idEnc v = valEnc L idEnc v') :
    v = v' := by
  have hl : ∀ i : Fin L, v.1.testBit i = v'.1.testBit i := fun i => by
    simpa [valEnc] using congrFun he (Fin.castAdd ℓ i)
  have hr : idEnc v.2 = idEnc v'.2 := funext fun i => by
    simpa [valEnc] using congrFun he (Fin.natAdd L i)
  refine Prod.ext (Nat.eq_of_testBit_eq fun i => ?_) (hid hr)
  by_cases hi : i < L
  · exact hl ⟨i, hi⟩
  · have hpow : 2 ^ L ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hv hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hv' hpow)]

variable {q h n : ℕ} [NeZero q] {P' : Type}

/-- `TCom` as the commitment of `thm:generic`: values, with message space `u < 2^L`. -/
def valCommitment (L : ℕ) (idEnc : Id → Fin ℓ → Bool) :
    Commitment (PP q h (L + ℓ) n P') (Val Id) (Fin n → Bool) (Fin h → ZMod q) :=
  commitment (valEnc L idEnc) (Valid L)

omit [NeZero q] in
theorem valCommitment_hM (L : ℕ) (idEnc : Id → Fin ℓ → Bool) :
    ∀ v, Valid L v → (valCommitment (q := q) (h := h) (n := n) (P' := P') L idEnc).M v :=
  fun _ hv => hv

variable [DecidableEq Id] {Proof X Y : Type} [DecidableEq X] [SampleableType Y]
  (setup' : ProbComp P') (L : ℕ) (idEnc : Id → Fin ℓ → Bool)
  (prove : PP q h (L + ℓ) n P' → Stmt (Fin h → ZMod q) → Wit Id (Fin n → Bool) →
    OracleComp (spec X Y) Proof)
  (verify : PP q h (L + ℓ) n P' → Stmt (Fin h → ZMod q) → Proof → OracleComp (spec X Y) Bool)

/-- `thm:generic`, correctness, for `Π` over `TCom`. -/
theorem tcom_correctness (ε : ℝ≥0∞)
    (hc : (argCA (valCommitment L idEnc) L prove verify).CompletenessError
      (setup h (L + ℓ) n setup') ε) :
    ∀ pp ∈ support (setup h (L + ℓ) n setup'),
      ∀ (ins : List ((Fin h → ZMod q) × (Val Id × (Fin n → Bool)))) (outs : List (Val Id)),
      (∀ p ∈ ins, (valCommitment L idEnc).HonestOpening pp p.1 p.2) →
      (∀ v ∈ ins.map (·.2.1) ++ outs, Valid L v) →
      Balanced (ins.map (fun p => (false, p.2.1)) ++ outs.map (true, ·)) →
      Pr[= false | correctGame (valCommitment L idEnc)
        (argCA (valCommitment L idEnc) L prove verify) pp ins outs] ≤ ε :=
  generic_correctness (setup h (L + ℓ) n setup') (valCommitment L idEnc) L prove verify
    (valCommitment_hM L idEnc) ε hc

/-- `thm:generic`, soundness, for `Π` over `TCom`: the binding term is
`3^{L+ℓ+n} q^{-h}`, for every adversary. -/
theorem tcom_soundness (hq : 1 < q) (hid : Function.Injective idEnc)
    (𝒜 : SoundAdv (PP q h (L + ℓ) n P') Id (Fin n → Bool) (Fin h → ZMod q) Proof X Y)
    (E : Extractor (PP q h (L + ℓ) n P') (Stmt (Fin h → ZMod q)) (Wit Id (Fin n → Bool)) Proof X Y) :
    soundAdv (setup h (L + ℓ) n setup') (valCommitment L idEnc) L
        (argCA (valCommitment L idEnc) L prove verify) 𝒜 (soundExt E) ≤
      ksAdv (setup h (L + ℓ) n setup') (argCA (valCommitment L idEnc) L prove verify) E
          (proverOf 𝒜) +
        3 ^ (L + ℓ + n) / (q : ℝ≥0∞) ^ h := by
  refine (generic_soundness (setup h (L + ℓ) n setup') (valCommitment L idEnc) L prove verify 𝒜
    E).trans ?_
  gcongr
  exact bindAdv_le (h := h) (n := n) hq setup' (valEnc L idEnc) (Valid L)
    (fun v v' hv hv' he => valEnc_injOn L idEnc hid v v' hv hv' he) _

/-- `thm:generic`, confidentiality, for `Π` over `TCom`, with the hiding term of
`prop:tcom` (ii): for a prime `q ≥ 3` and `n ≥ 2h`. -/
theorem tcom_confidentiality [Fact q.Prime] (hq : 3 ≤ q) (h2 : 2 * h ≤ n)
    (𝒜 : ConfAdv (PP q h (L + ℓ) n P') Id (Fin h → ZMod q) Proof X Y (Fin n → Bool))
    (sim : Simulator (PP q h (L + ℓ) n P') (Stmt (Fin h → ZMod q)) Proof X Y) (ν : ℕ)
    (hν : ∀ pp, ∀ r ∈ support (𝒜.choose pp), r.1.length + r.2.1.length ≤ ν) (vS : Val Id)
    (hvS : Valid L vS) :
    confAdv (setup h (L + ℓ) n setup') (valCommitment L idEnc) L
        (argCA (valCommitment L idEnc) L prove verify) 𝒜 ≤
      2 * (zkAdv (setup h (L + ℓ) n setup') (argCA (valCommitment L idEnc) L prove verify) sim
          (zkRed (valCommitment L idEnc) L 𝒜) +
        ν * (2 * lweAdv (dualRed (by omega) (knapRed setup' (valEnc L idEnc) (Valid L)
            (hideRed (valCommitment L idEnc) L 𝒜 sim ν vS))) + 4 / (q : ℝ) ^ h)) := by
  refine (generic_confidentiality (setup h (L + ℓ) n setup') (valCommitment L idEnc) L prove
    verify (valCommitment_hM L idEnc) 𝒜 sim ν hν vS hvS).trans ?_
  gcongr
  exact hideAdv_le_lweAdv hq h2 setup' (valEnc L idEnc) (Valid L) _

end CALLA.TCom
