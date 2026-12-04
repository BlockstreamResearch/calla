import CALLA.Security.Generic
import CALLA.Core.TapeComposition

/-! # `thm:generic` with honest coin tapes

The generic theorem for an argument whose honest prover and simulator read tapes drawn from
`PMF`s (`Core/Tape.lean`). The bounds are those of `Generic.lean`.

- **Confidentiality** (`conf_boundT_on`, and `conf_boundT` for every length).
  `confAdvT ≤ 2·(zkAdvT + ν·E_s[Adv^Hide(hideRed s)])`.
  - With `a_b`, `c_b` the probabilities that `Game₀` (real proofs) and `Game₁` (simulated proofs)
    output `true`, mixed over the prover's and the simulator's tapes:
    - `zkAdvT = |(a₀ − c₀) − (a₁ − c₁)| / 2`, by `zkGame_zkRed` tape by tape; the identity is
      affine, so it survives mixing;
    - for a fixed simulator tape `s`, `Adv^Hide(hideRed s) = |c₀(s) − c₁(s)| / (2ν)`
      (`hideAdv_hideRed_eq`), and `|c₀ − c₁| ≤ E_s|c₀(s) − c₁(s)|`.
  - The hiding term is an **average over the simulator's tape** of the advantages of explicit
    reductions, one per tape. A `ProbComp` hiding adversary cannot sample the simulator's
    Gaussian coins, so it receives the tape. -/

open OracleComp OracleSpec ENNReal

namespace CALLA

variable {PP Id Rand Cm Proof X Y Tape STape : Type} [DecidableEq Id] [DecidableEq X]
  [SampleableType Y]

/-! ## Confidentiality -/

/-- `Adv^Conf` (`def:confidentiality`) of `Π` over an argument with tapes: the challenge proof's
tape drawn from the prover's tape law. -/
noncomputable def confAdvT (setup : ProbComp PP) (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
    (A : TArgument PP (Stmt Cm) (Wit Id Rand) Proof X Y Tape)
    (𝒜 : ConfAdv PP Id Cm Proof X Y Rand) : ℝ :=
  |(mixPr A.tapeD (fun t => confGame setup C L (A.toArg t) 𝒜 false) true).toReal -
    (mixPr A.tapeD (fun t => confGame setup C L (A.toArg t) 𝒜 true) true).toReal|

/-- **Confidentiality with tapes** (`thm:generic`, confidentiality), for an argument whose honest
pairs cover the lengths in `P`. For every adversary whose two transactions have such a length, and
at most `ν` inputs and outputs in total, and every simulator with a tape:
`Adv^Conf ≤ 2·(Adv^ZK_{𝓑₁} + ν·E_s[Adv^Hide_{𝓑₂(s)}])`.
- `𝓑₁ = zkRed`.
- `𝓑₂(s) = hideRed` running the simulator with the tape `s`, averaged over the simulator's
  tape. -/
theorem conf_boundT_on (setup : ProbComp PP) (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
    (A : TArgument PP (Stmt Cm) (Wit Id Rand) Proof X Y Tape)
    (𝒜 : ConfAdv PP Id Cm Proof X Y Rand) (ν : ℕ) (P : ℕ → Prop)
    (hRh : ∀ pp x w, P x.length → RCAh C L pp x w → A.Rh pp x w)
    (hM : ∀ v, Valid L v → C.M v) (simD : PMF STape)
    (sim : TSimulator PP (Stmt Cm) Proof X Y STape)
    (hP : ∀ pp, ∀ r ∈ support (𝒜.choose pp), P (r.1.length + r.2.1.length))
    (hν : ∀ pp, ∀ r ∈ support (𝒜.choose pp), r.1.length + r.2.1.length ≤ ν) (vS : Val Id)
    (hvS : Valid L vS) :
    confAdvT setup C L A 𝒜 ≤
      2 * (zkAdvT setup A simD sim (zkRed C L 𝒜) +
        ν * ∑' s, (simD s).toReal *
          hideAdv setup C (hideRed C L 𝒜 (fun pp x => sim pp x s) ν vS)) := by
  obtain ⟨t₀, -⟩ := A.tapeD.support_nonempty
  obtain ⟨s₀, -⟩ := simD.support_nonempty
  set aT : Bool → ℝ := fun b =>
    (mixPr A.tapeD (fun t => confGame setup C L (A.toArg t) 𝒜 b) true).toReal with haT
  set cT : Bool → ℝ := fun b =>
    (mixPr simD (fun s => confGame1 setup C L 𝒜 (fun pp x => sim pp x s) b) true).toReal with hcT
  have hzk0 : 0 ≤ zkAdvT setup A simD sim (zkRed C L 𝒜) := abs_nonneg _
  have hhide0 : 0 ≤ ∑' s, (simD s).toReal *
      hideAdv setup C (hideRed C L 𝒜 (fun pp x => sim pp x s) ν vS) :=
    tsum_nonneg fun s => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
  rcases Nat.eq_zero_or_pos ν with rfl | hν0
  · -- no slot: each tape's games agree
    have heq : ∀ t, Pr[= true | confGame setup C L (A.toArg t) 𝒜 false] =
        Pr[= true | confGame setup C L (A.toArg t) 𝒜 true] := fun t => by
      have h0 := confAdv_zero_of_empty setup C L (A.toArg t) 𝒜 fun pp r hr => by
        have := hν pp r hr
        exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
      simp only [confAdv, ProbComp.boolDistAdvantage, abs_eq_zero, sub_eq_zero] at h0
      exact (ENNReal.toReal_eq_toReal_iff' probOutput_ne_top probOutput_ne_top).mp h0
    have : confAdvT setup C L A 𝒜 = 0 := by
      simp only [confAdvT, mixPr, heq, sub_self, abs_zero]
    rw [this]; positivity
  -- the zero-knowledge term
  set v : ℝ := (Pr[= true | zkVoid setup L (A.toArg t₀) 𝒜]).toReal with hv
  have hreal : ∀ t, (Pr[= true | zkGameRealT setup A (zkRed C L 𝒜) t]).toReal =
      ((Pr[= true | confGame setup C L (A.toArg t) 𝒜 false]).toReal +
        (1 - (Pr[= true | confGame setup C L (A.toArg t) 𝒜 true]).toReal)) / 2 - v := fun t => by
    have h := congrArg ENNReal.toReal (zkGame_zkRed_void setup C L (A.toArg t) 𝒜
      (fun pp x => sim pp x s₀) P hP hRh hM false)
    rw [ENNReal.toReal_add probOutput_ne_top probOutput_ne_top] at h
    simp only [Bool.false_eq_true, if_false] at h
    rw [zkGameRealT_eq setup A (zkRed C L 𝒜) t (fun pp x => sim pp x s₀),
      ← probOutput_coin_xor_toReal]
    have hz : (Pr[= true | zkVoid setup L (A.toArg t) 𝒜]).toReal = v := rfl
    rw [hz] at h
    linarith
  have hsimg : ∀ s, (Pr[= true | zkGameSimT setup A sim (zkRed C L 𝒜) s]).toReal =
      ((Pr[= true | confGame1 setup C L 𝒜 (fun pp x => sim pp x s) false]).toReal +
        (1 - (Pr[= true | confGame1 setup C L 𝒜 (fun pp x => sim pp x s) true]).toReal)) / 2 - v :=
    fun s => by
      have h := congrArg ENNReal.toReal (zkGame_zkRed_void setup C L (A.toArg t₀) 𝒜
        (fun pp x => sim pp x s) P hP hRh hM true)
      rw [ENNReal.toReal_add probOutput_ne_top probOutput_ne_top] at h
      simp only [if_true] at h
      rw [zkGameSimT_eq setup A sim (zkRed C L 𝒜) s t₀, ← probOutput_coin_xor_toReal]
      linarith
  have hzk : zkAdvT setup A simD sim (zkRed C L 𝒜) =
      |(aT false - cT false) - (aT true - cT true)| / 2 := by
    rw [zkAdvT, mix_affine_sub A.tapeD _ _ _ _ hreal, mix_affine_sub simD _ _ _ _ hsimg]
    rw [show ∀ x y z w : ℝ, (x + (1 - y)) / 2 - v - ((z + (1 - w)) / 2 - v) =
        ((x - z) - (y - w)) / 2 by intros; ring, abs_div, abs_two]
  -- the hiding term
  have hc : ∀ s b, 0 ≤ (Pr[= true | confGame1 setup C L 𝒜 (fun pp x => sim pp x s) b]).toReal ∧
      (Pr[= true | confGame1 setup C L 𝒜 (fun pp x => sim pp x s) b]).toReal ≤ 1 :=
    fun s b => prob_toReal_bounds _ true
  have sc : ∀ b, Summable fun s => (simD s).toReal *
      (Pr[= true | confGame1 setup C L 𝒜 (fun pp x => sim pp x s) b]).toReal :=
    fun b => summable_pmf_mul simD _ fun s => hc s b
  have hhide : |cT false - cT true| ≤
      2 * ν * ∑' s, (simD s).toReal *
        hideAdv setup C (hideRed C L 𝒜 (fun pp x => sim pp x s) ν vS) := by
    have hν' : (0 : ℝ) < ν := by exact_mod_cast hν0
    have hper : ∀ s, (simD s).toReal *
        hideAdv setup C (hideRed C L 𝒜 (fun pp x => sim pp x s) ν vS) =
        |(simD s).toReal * ((Pr[= true | confGame1 setup C L 𝒜 (fun pp x => sim pp x s)
          false]).toReal - (Pr[= true | confGame1 setup C L 𝒜 (fun pp x => sim pp x s)
          true]).toReal)| / (2 * ν) := fun s => by
      rw [hideAdv_hideRed_eq setup C L 𝒜 hM _ ν hν0 hν vS hvS, abs_mul,
        abs_of_nonneg ENNReal.toReal_nonneg, mul_div_assoc]
    simp_rw [hper]
    rw [tsum_div_const, mul_div_cancel₀ _ (by positivity : (2 : ℝ) * ν ≠ 0)]
    have hsub : cT false - cT true = ∑' s, (simD s).toReal *
        ((Pr[= true | confGame1 setup C L 𝒜 (fun pp x => sim pp x s) false]).toReal -
          (Pr[= true | confGame1 setup C L 𝒜 (fun pp x => sim pp x s) true]).toReal) := by
      simp only [hcT, mixPr_toReal]
      rw [← (sc false).tsum_sub (sc true)]
      exact tsum_congr fun s => by ring
    rw [hsub]
    have sD := summable_pmf_toReal simD
    have hs : Summable fun s => ‖(simD s).toReal *
        ((Pr[= true | confGame1 setup C L 𝒜 (fun pp x => sim pp x s) false]).toReal -
          (Pr[= true | confGame1 setup C L 𝒜 (fun pp x => sim pp x s) true]).toReal)‖ := by
      refine Summable.of_nonneg_of_le (fun s => norm_nonneg _) (fun s => ?_) sD
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      refine mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
      obtain ⟨h0, h1⟩ := hc s false
      obtain ⟨h0', h1'⟩ := hc s true
      rw [abs_sub_le_iff]; constructor <;> linarith
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs
  have htri : confAdvT setup C L A 𝒜 ≤
      |(aT false - cT false) - (aT true - cT true)| + |cT false - cT true| := by
    show |aT false - aT true| ≤ _
    calc |aT false - aT true|
        = |((aT false - cT false) - (aT true - cT true)) + (cT false - cT true)| := by
          congr 1; ring
      _ ≤ _ := abs_add_le _ _
  rw [hzk]
  nlinarith [hhide, htri]

/-- **Confidentiality with tapes** (`thm:generic`, confidentiality), `conf_boundT_on` for an argument
whose honest pairs cover every length. -/
theorem conf_boundT (setup : ProbComp PP) (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
    (A : TArgument PP (Stmt Cm) (Wit Id Rand) Proof X Y Tape)
    (𝒜 : ConfAdv PP Id Cm Proof X Y Rand) (hRh : ∀ pp x w, RCAh C L pp x w → A.Rh pp x w)
    (hM : ∀ v, Valid L v → C.M v) (simD : PMF STape)
    (sim : TSimulator PP (Stmt Cm) Proof X Y STape) (ν : ℕ)
    (hν : ∀ pp, ∀ r ∈ support (𝒜.choose pp), r.1.length + r.2.1.length ≤ ν) (vS : Val Id)
    (hvS : Valid L vS) :
    confAdvT setup C L A 𝒜 ≤
      2 * (zkAdvT setup A simD sim (zkRed C L 𝒜) +
        ν * ∑' s, (simD s).toReal *
          hideAdv setup C (hideRed C L 𝒜 (fun pp x => sim pp x s) ν vS)) :=
  conf_boundT_on setup C L A 𝒜 ν (fun _ => True) (fun _ _ _ _ h => hRh _ _ _ h) hM simD sim
    (fun _ _ _ => trivial) hν vS hvS

/-! ## Correctness -/

/-- **`Π` has correctness error at most `ε`** (`sec:definitions`), for transactions of exactly `n`
entries. For every `pp` in the support of `Setup`, honest inputs, and output values that are valid
and balanced with them, the transaction that `Spend` returns is rejected, or one of its output
openings is wrong, with probability at most `ε`. -/
def CorrectnessErrorAt (setup : ProbComp PP) (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
    (A : TArgument PP (Stmt Cm) (Wit Id Rand) Proof X Y Tape) (n : ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ pp ∈ support setup, ∀ (ins : List (Cm × (Val Id × Rand))) (outs : List (Val Id)),
    (∀ p ∈ ins, C.HonestOpening pp p.1 p.2) →
    (∀ v ∈ ins.map (·.2.1) ++ outs, Valid L v) →
    Balanced (ins.map (fun p => (false, p.2.1)) ++ outs.map (true, ·)) →
    ins.length + outs.length = n →
    mixPr A.tapeD (fun t => correctGame C (A.toArg t) pp ins outs) false ≤ ε

/-- **Correctness with tapes** (`thm:generic`, `sec:definitions`): `Π` has correctness
error at most the completeness error `ε` of the argument, its proof's tape drawn from the prover's
tape law. The transactions have a length in `P`, which the honest pairs cover. -/
theorem correctnessT_on (setup : ProbComp PP) (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
    (A : TArgument PP (Stmt Cm) (Wit Id Rand) Proof X Y Tape) (P : ℕ → Prop)
    (hRh : ∀ pp x w, P x.length → RCAh C L pp x w → A.Rh pp x w)
    (hM : ∀ v, Valid L v → C.M v) (ε : ℝ≥0∞) (hc : A.CompletenessError setup ε) :
    ∀ pp ∈ support setup, ∀ (ins : List (Cm × (Val Id × Rand))) (outs : List (Val Id)),
      (∀ p ∈ ins, C.HonestOpening pp p.1 p.2) →
      (∀ v ∈ ins.map (·.2.1) ++ outs, Valid L v) →
      Balanced (ins.map (fun p => (false, p.2.1)) ++ outs.map (true, ·)) →
      P (ins.length + outs.length) →
      mixPr A.tapeD (fun t => correctGame C (A.toArg t) pp ins outs) false ≤ ε := by
  intro pp hpp ins outs hins hval hbal hlen
  set F : Tape → Wit Id Rand → ℝ≥0∞ := fun t ops' =>
    Pr[= false | game (runRO (A.prove pp (stmtOf (ins.map (·.1)) (commitAll C pp ops'))
      (ins.map (·.2) ++ ops') t >>= A.verify pp (stmtOf (ins.map (·.1)) (commitAll C pp ops'))))]
  have hP : ∑' ops', Pr[= ops' | sampleOps C outs] ≤ 1 :=
    le_self_add.trans_eq (tsum_probOutput_add_probFailure _)
  calc mixPr A.tapeD (fun t => correctGame C (A.toArg t) pp ins outs) false
      ≤ ∑' t, A.tapeD t * ∑' ops', Pr[= ops' | sampleOps C outs] * F t ops' :=
        ENNReal.tsum_le_tsum fun t =>
          mul_le_mul' le_rfl (correctGame_le_tsum C L (A.toArg t) hM pp ins outs hval)
    _ = ∑' ops', Pr[= ops' | sampleOps C outs] * ∑' t, A.tapeD t * F t ops' := by
        simp_rw [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun ops' => tsum_congr fun t => ?_
        ring
    _ ≤ ∑' ops', Pr[= ops' | sampleOps C outs] * ε := ENNReal.tsum_le_tsum fun ops' => by
        by_cases hops : ops' ∈ support (sampleOps C outs)
        · have hol := congrArg List.length (mem_support_sampleOps C _ ops' hops).1
          simp only [List.length_map] at hol
          have hx : P (stmtOf (ins.map (·.1)) (commitAll C pp ops')).length := by
            simp only [stmtOf, commitAll, List.length_append, List.length_map, hol]
            exact hlen
          exact mul_le_mul' le_rfl (hc pp hpp _ _
            (hRh _ _ _ hx (spend_witness_honest C L pp ins outs hins hval hbal hM ops' hops)))
        · rw [probOutput_eq_zero_of_not_mem_support hops, zero_mul, zero_mul]
    _ ≤ ε := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_of_le_one_left' hP

/-- **Correctness with tapes, on average over `Setup`** (`thm:generic`, `sec:definitions`): for a
chooser of honest inputs and valid, balanced values from the public parameters (no queries to
`H`), `Π` has correctness error at most the argument's completeness error on average over
`Setup` (`CompletenessErrorAvg`). The transactions have a length in `P`. -/
theorem correctnessT_avg (setup : ProbComp PP) (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
    (A : TArgument PP (Stmt Cm) (Wit Id Rand) Proof X Y Tape) (P : ℕ → Prop)
    (hRh : ∀ pp x w, P x.length → RCAh C L pp x w → A.Rh pp x w)
    (hM : ∀ v, Valid L v → C.M v) (ε : ℝ≥0∞) (hc : A.CompletenessErrorAvg setup ε)
    (ch : PP → ProbComp (List (Cm × (Val Id × Rand)) × List (Val Id)))
    (hch : ∀ pp ∈ support setup, ∀ io ∈ support (ch pp),
      (∀ p ∈ io.1, C.HonestOpening pp p.1 p.2) ∧
      (∀ v ∈ io.1.map (·.2.1) ++ io.2, Valid L v) ∧
      Balanced (io.1.map (fun p => (false, p.2.1)) ++ io.2.map (true, ·)) ∧
      P (io.1.length + io.2.length)) :
    mixPr A.tapeD (fun t => setup >>= fun pp => ch pp >>= fun io =>
      correctGame C (A.toArg t) pp io.1 io.2) false ≤ ε := by
  have hmono : ∀ {α : Type} (p : ProbComp α) (k k' : α → ProbComp Bool),
      (∀ a ∈ support p, Pr[= false | k a] ≤ Pr[= false | k' a]) →
      Pr[= false | p >>= k] ≤ Pr[= false | p >>= k'] := fun p k k' hk => by
    rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
    refine ENNReal.tsum_le_tsum fun a => ?_
    by_cases ha : a ∈ support p
    · exact mul_le_mul' le_rfl (hk a ha)
    · rw [probOutput_eq_zero_of_not_mem_support ha, zero_mul, zero_mul]
  set ch' : PP → ProbComp (Stmt Cm × Wit Id Rand) := fun pp => ch pp >>= fun io =>
    sampleOps C io.2 >>= fun ops' =>
      pure (stmtOf (io.1.map (·.1)) (commitAll C pp ops'), io.1.map (·.2) ++ ops') with hch'
  have hhon : ∀ pp ∈ support setup, ∀ xw ∈ support (ch' pp), A.Rh pp xw.1 xw.2 := by
    intro pp hpp xw hxw
    simp only [hch', support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hxw
    obtain ⟨io, hio, ops', hops, rfl⟩ := hxw
    obtain ⟨hins, hval, hbal, hlen⟩ := hch pp hpp io hio
    have hol := congrArg List.length (mem_support_sampleOps C _ ops' hops).1
    simp only [List.length_map] at hol
    have hx : P (stmtOf (io.1.map (·.1)) (commitAll C pp ops')).length := by
      simp only [stmtOf, commitAll, List.length_append, List.length_map, hol]
      exact hlen
    exact hRh _ _ _ hx (spend_witness_honest C L pp io.1 io.2 hins hval hbal hM ops' hops)
  refine le_trans ?_ (hc ch' hhon)
  refine ENNReal.tsum_le_tsum fun t => mul_le_mul' le_rfl ?_
  simp only [hch', bind_assoc, pure_bind]
  refine hmono _ _ _ fun pp hpp => hmono _ _ _ fun io hio => ?_
  rw [probOutput_bind_eq_tsum]
  exact correctGame_le_tsum C L (A.toArg t) hM pp io.1 io.2 (hch pp hpp io hio).2.1

/-- **`Π` has correctness error at most `ε` on average over `Setup`** (`sec:definitions`, with
`def:completeness`'s chooser), for transactions of exactly `n` entries: for every chooser that,
seeing the public parameters and without queries to `H`, picks honest inputs and output values
that are valid and balanced with them, the transaction that `Spend` returns is rejected, or one of
its output openings is wrong, with probability at most `ε`, over `Setup`, the chooser and the
prover's tape. -/
def CorrectnessErrorAvgAt (setup : ProbComp PP) (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
    (A : TArgument PP (Stmt Cm) (Wit Id Rand) Proof X Y Tape) (n : ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ ch : PP → ProbComp (List (Cm × (Val Id × Rand)) × List (Val Id)),
    (∀ pp ∈ support setup, ∀ io ∈ support (ch pp),
      (∀ p ∈ io.1, C.HonestOpening pp p.1 p.2) ∧
      (∀ v ∈ io.1.map (·.2.1) ++ io.2, Valid L v) ∧
      Balanced (io.1.map (fun p => (false, p.2.1)) ++ io.2.map (true, ·)) ∧
      io.1.length + io.2.length = n) →
    mixPr A.tapeD (fun t => setup >>= fun pp => ch pp >>= fun io =>
      correctGame C (A.toArg t) pp io.1 io.2) false ≤ ε

/-- **Correctness on average over `Setup`** (`thm:generic`, correctness), for transactions of
exactly `n` entries: `Π` has correctness error at most the argument's completeness error on
average over `Setup` (`correctnessT_avg`). -/
theorem correctnessT_avgAt (setup : ProbComp PP) (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
    (A : TArgument PP (Stmt Cm) (Wit Id Rand) Proof X Y Tape) (n : ℕ)
    (hRh : ∀ pp x w, x.length = n → RCAh C L pp x w → A.Rh pp x w)
    (hM : ∀ v, Valid L v → C.M v) (ε : ℝ≥0∞) (hc : A.CompletenessErrorAvg setup ε) :
    CorrectnessErrorAvgAt setup C L A n ε :=
  fun ch hch => correctnessT_avg setup C L A (· = n) hRh hM ε hc ch hch

/-- **Correctness with tapes** (`thm:generic`, `sec:definitions`), `correctnessT_on` for an
argument whose honest pairs cover every length. -/
theorem correctnessT (setup : ProbComp PP) (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
    (A : TArgument PP (Stmt Cm) (Wit Id Rand) Proof X Y Tape)
    (hRh : ∀ pp x w, RCAh C L pp x w → A.Rh pp x w) (hM : ∀ v, Valid L v → C.M v) (ε : ℝ≥0∞)
    (hc : A.CompletenessError setup ε) :
    ∀ pp ∈ support setup, ∀ (ins : List (Cm × (Val Id × Rand))) (outs : List (Val Id)),
      (∀ p ∈ ins, C.HonestOpening pp p.1 p.2) →
      (∀ v ∈ ins.map (·.2.1) ++ outs, Valid L v) →
      Balanced (ins.map (fun p => (false, p.2.1)) ++ outs.map (true, ·)) →
      mixPr A.tapeD (fun t => correctGame C (A.toArg t) pp ins outs) false ≤ ε :=
  fun pp hpp ins outs hins hval hbal =>
    correctnessT_on setup C L A (fun _ => True) (fun _ _ _ _ h => hRh _ _ _ h) hM ε hc pp
      hpp ins outs hins hval hbal trivial

/-! ## `thm:generic` for `argCAT` -/

section Generic

variable (setup : ProbComp PP) (C : Commitment PP (Val Id) Rand Cm) (L : ℕ) (tapeD : PMF Tape)
  (prove : PP → Stmt Cm → Wit Id Rand → Tape → OracleComp (spec X Y) Proof)
  (verify : PP → Stmt Cm → Proof → OracleComp (spec X Y) Bool)

/-- `thm:generic`, correctness, with tapes. -/
theorem generic_correctnessT (hM : ∀ v, Valid L v → C.M v) (ε : ℝ≥0∞)
    (hc : (argCAT C L tapeD prove verify).CompletenessError setup ε) :
    ∀ pp ∈ support setup, ∀ (ins : List (Cm × (Val Id × Rand))) (outs : List (Val Id)),
      (∀ p ∈ ins, C.HonestOpening pp p.1 p.2) →
      (∀ v ∈ ins.map (·.2.1) ++ outs, Valid L v) →
      Balanced (ins.map (fun p => (false, p.2.1)) ++ outs.map (true, ·)) →
      mixPr tapeD (fun t => correctGame C ((argCAT C L tapeD prove verify).toArg t) pp ins outs)
        false ≤ ε :=
  correctnessT setup C L _ (fun _ _ _ h => h) hM ε hc

omit [DecidableEq X] [SampleableType Y] in
/-- The soundness game never runs the honest prover: it is the same at every tape. -/
theorem soundAdv_toArg_eq (A : TArgument PP (Stmt Cm) (Wit Id Rand) Proof X Y Tape)
    [DecidableEq X] [SampleableType Y] (𝒜 : SoundAdv PP Id Rand Cm Proof X Y)
    (E : SoundExt PP Id Rand Cm Proof X Y) (t t' : Tape) :
    soundAdv setup C L (A.toArg t) 𝒜 E = soundAdv setup C L (A.toArg t') 𝒜 E := rfl

omit [DecidableEq X] [SampleableType Y] in
/-- `bindRed` never runs the honest prover: it is the same at every tape. -/
theorem bindRed_toArg_eq (A : TArgument PP (Stmt Cm) (Wit Id Rand) Proof X Y Tape)
    [DecidableEq X] [SampleableType Y] (E : Extractor PP (Stmt Cm) (Wit Id Rand) Proof X Y)
    (𝒜 : SoundAdv PP Id Rand Cm Proof X Y) (t t' : Tape) :
    bindRed (A.toArg t) E 𝒜 = bindRed (A.toArg t') E 𝒜 := rfl

/-- `thm:generic`, soundness, with tapes. The soundness game and `bindRed` never run
the honest prover, so they are those of `toArg t` for any tape `t` (`soundAdv_toArg_eq`,
`bindRed_toArg_eq`). -/
theorem generic_soundnessT (𝒜 : SoundAdv PP Id Rand Cm Proof X Y)
    (E : Extractor PP (Stmt Cm) (Wit Id Rand) Proof X Y) (t : Tape) :
    soundAdv setup C L ((argCAT C L tapeD prove verify).toArg t) 𝒜 (soundExt E) ≤
      ksAdvT setup (argCAT C L tapeD prove verify) E (proverOf 𝒜) +
        bindAdv setup C (bindRed ((argCAT C L tapeD prove verify).toArg t) E 𝒜) := by
  rw [ksAdvT_eq_ksAdv _ _ _ _ t]
  exact soundness_bound setup C L _ (fun _ _ _ h => h) 𝒜 E

/-- `thm:generic`, confidentiality, with tapes. -/
theorem generic_confidentialityT (hM : ∀ v, Valid L v → C.M v)
    (𝒜 : ConfAdv PP Id Cm Proof X Y Rand) (simD : PMF STape)
    (sim : TSimulator PP (Stmt Cm) Proof X Y STape) (ν : ℕ)
    (hν : ∀ pp, ∀ r ∈ support (𝒜.choose pp), r.1.length + r.2.1.length ≤ ν) (vS : Val Id)
    (hvS : Valid L vS) :
    confAdvT setup C L (argCAT C L tapeD prove verify) 𝒜 ≤
      2 * (zkAdvT setup (argCAT C L tapeD prove verify) simD sim (zkRed C L 𝒜) +
        ν * ∑' s, (simD s).toReal *
          hideAdv setup C (hideRed C L 𝒜 (fun pp x => sim pp x s) ν vS)) :=
  conf_boundT setup C L _ 𝒜 (fun _ _ _ h => h) hM simD sim ν hν vS hvS

end Generic

end CALLA
