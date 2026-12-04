import CALLA.Core.Argument

/-! # Arguments with honest coin tapes

`ProbComp` computations have finite support and rational probabilities. So an honest prover or a
simulator that samples discrete Gaussians, or flips rejection coins with real biases, is not a
`ProbComp`. Here such an algorithm reads a **coin tape** drawn from a `PMF` before the game starts.

- **Who reads a tape.** Only the honest prover (`TArgument.prove`) and the simulator
  (`TSimulator`). Adversaries stay `ProbComp`, the model of efficient machines.
- **The tape law.** `tapeD` reads neither the public parameters nor the statement nor the witness.
  It is drawn before `Setup`, and an adversary picks the statement during the game. So an honest
  prover's coin widths (e.g. LNP22's Gaussian widths) are fixed constants of the argument.
- **One tape per game.** Each game calls the honest prover or the simulator at most once, so it
  draws one tape at the top.
- **Probabilities are mixtures over the tape** (`mixPr`). Each mixed game is the existing
  `ProbComp` game with the tape fixed.
- **Zero-knowledge** (`zkAdvT`) is the distance between the two mixtures: the real proofs over the
  prover's tape against the simulated proofs over the simulator's tape. It is not an average of
  per-tape advantages; with a fixed tape the two sides are far apart.
- **Knowledge soundness** (`ksAdvT`) does not run the honest prover, so it needs no tape.

`Argument` is the case of the trivial tape (`TArgument.ofArg`), and the definitions here then
reduce to the existing ones (`completenessError_ofArg`, `ksAdvT_ofArg`, `zkAdvT_ofArg`). -/

open OracleComp OracleSpec ENNReal

namespace CALLA

/-- A non-interactive argument whose honest prover reads a coin tape drawn from `tapeD`
(`def:nizk`). -/
structure TArgument (PP Stmt Wit Proof X Y Tape : Type) where
  R : PP → Stmt → Wit → Prop
  Rh : PP → Stmt → Wit → Prop
  Rh_sub : ∀ pp x w, Rh pp x w → R pp x w
  /-- The law of the honest prover's tape. It reads neither the public parameters, nor the
  statement, nor the witness. -/
  tapeD : PMF Tape
  prove : PP → Stmt → Wit → Tape → OracleComp (spec X Y) Proof
  verify : PP → Stmt → Proof → OracleComp (spec X Y) Bool

variable {PP Stmt Wit Proof X Y Tape STape : Type}

namespace TArgument

/-- The argument with the tape fixed. -/
def toArg (A : TArgument PP Stmt Wit Proof X Y Tape) (t : Tape) :
    Argument PP Stmt Wit Proof X Y where
  R := A.R
  Rh := A.Rh
  Rh_sub := A.Rh_sub
  prove pp x w := A.prove pp x w t
  verify := A.verify

/-- An argument whose prover is already a `ProbComp`, with the trivial tape. -/
noncomputable def ofArg (A : Argument PP Stmt Wit Proof X Y) : TArgument PP Stmt Wit Proof X Y Unit where
  R := A.R
  Rh := A.Rh
  Rh_sub := A.Rh_sub
  tapeD := PMF.pure ()
  prove pp x w _ := A.prove pp x w
  verify := A.verify

theorem toArg_ofArg (A : Argument PP Stmt Wit Proof X Y) (t : Unit) : (ofArg A).toArg t = A := rfl

end TArgument

/-! ## Mixtures over a tape -/

/-- The probability that a game with a tape outputs `b`, the tape drawn from `D`. -/
noncomputable def mixPr (D : PMF Tape) (g : Tape → ProbComp Bool) (b : Bool) : ℝ≥0∞ :=
  ∑' t, D t * Pr[= b | g t]

theorem mixPr_le_of_le (D : PMF Tape) (g : Tape → ProbComp Bool) (b : Bool) (ε : ℝ≥0∞)
    (h : ∀ t ∈ D.support, Pr[= b | g t] ≤ ε) : mixPr D g b ≤ ε := by
  unfold mixPr
  calc ∑' t, D t * Pr[= b | g t] ≤ ∑' t, D t * ε := ENNReal.tsum_le_tsum fun t => by
        rcases eq_or_ne (D t) 0 with ht | ht
        · rw [ht, zero_mul, zero_mul]
        · exact mul_le_mul' le_rfl (h t ((PMF.mem_support_iff D t).mpr ht))
    _ = ε := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem mixPr_le_one (D : PMF Tape) (g : Tape → ProbComp Bool) (b : Bool) : mixPr D g b ≤ 1 :=
  mixPr_le_of_le D g b 1 fun _ _ => probOutput_le_one

theorem mixPr_ne_top (D : PMF Tape) (g : Tape → ProbComp Bool) (b : Bool) : mixPr D g b ≠ ⊤ :=
  ne_top_of_le_ne_top one_ne_top (mixPr_le_one D g b)

theorem mixPr_pure (g : Unit → ProbComp Bool) (b : Bool) :
    mixPr (PMF.pure ()) g b = Pr[= b | g ()] := by
  rw [mixPr, tsum_fintype, Fintype.univ_unit, Finset.sum_singleton, PMF.pure_apply, if_pos rfl,
    one_mul]

/-! ## Mixtures as real sums -/

theorem tsum_pmf_toReal (D : PMF Tape) : ∑' t, (D t).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq fun t => PMF.apply_ne_top D t, PMF.tsum_coe, ENNReal.toReal_one]

theorem summable_pmf_toReal (D : PMF Tape) : Summable fun t => (D t).toReal :=
  ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)

theorem summable_pmf_mul_of_le (D : PMF Tape) (f : Tape → ℝ) (K : ℝ)
    (hf : ∀ t, 0 ≤ f t ∧ f t ≤ K) : Summable fun t => (D t).toReal * f t :=
  Summable.of_nonneg_of_le (fun t => mul_nonneg ENNReal.toReal_nonneg (hf t).1)
    (fun t => mul_le_mul_of_nonneg_left (hf t).2 ENNReal.toReal_nonneg)
    ((summable_pmf_toReal D).mul_right K)

theorem summable_pmf_mul (D : PMF Tape) (f : Tape → ℝ) (hf : ∀ t, 0 ≤ f t ∧ f t ≤ 1) :
    Summable fun t => (D t).toReal * f t :=
  summable_pmf_mul_of_le D f 1 hf

theorem mixPr_toReal (D : PMF Tape) (g : Tape → ProbComp Bool) (b : Bool) :
    (mixPr D g b).toReal = ∑' t, (D t).toReal * (Pr[= b | g t]).toReal := by
  rw [mixPr, ENNReal.tsum_toReal_eq fun t => ENNReal.mul_ne_top (PMF.apply_ne_top D t)
    probOutput_ne_top]
  simp_rw [ENNReal.toReal_mul]

theorem prob_toReal_bounds (p : ProbComp Bool) (b : Bool) :
    0 ≤ (Pr[= b | p]).toReal ∧ (Pr[= b | p]).toReal ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact probOutput_le_one)⟩

theorem boolDistAdvantage_le_one (p q : ProbComp Bool) : p.boolDistAdvantage q ≤ 1 := by
  unfold ProbComp.boolDistAdvantage
  obtain ⟨h0, h1⟩ := prob_toReal_bounds p true
  obtain ⟨h0', h1'⟩ := prob_toReal_bounds q true
  rw [abs_sub_le_iff]; constructor <;> linarith

/-- **An affine identity survives mixing**: if each game's probability is `(x + (1 − y))/2`, the
mixture's is the same of the mixtures. -/
theorem mix_affine (D : PMF Tape) (g h₁ h₂ : Tape → ProbComp Bool)
    (h : ∀ t, (Pr[= true | g t]).toReal =
      ((Pr[= true | h₁ t]).toReal + (1 - (Pr[= true | h₂ t]).toReal)) / 2) :
    (mixPr D g true).toReal =
      ((mixPr D h₁ true).toReal + (1 - (mixPr D h₂ true).toReal)) / 2 := by
  have s₁ := summable_pmf_mul D _ fun t => prob_toReal_bounds (h₁ t) true
  have s₂ := summable_pmf_mul D _ fun t => prob_toReal_bounds (h₂ t) true
  rw [mixPr_toReal, mixPr_toReal, mixPr_toReal]
  simp_rw [h]
  have : ∀ t, (D t).toReal * (((Pr[= true | h₁ t]).toReal + (1 - (Pr[= true | h₂ t]).toReal)) / 2) =
      ((D t).toReal * (Pr[= true | h₁ t]).toReal + (D t).toReal -
        (D t).toReal * (Pr[= true | h₂ t]).toReal) / 2 := fun t => by ring
  simp_rw [this]
  rw [tsum_div_const, (s₁.add (summable_pmf_toReal D)).tsum_sub s₂,
    s₁.tsum_add (summable_pmf_toReal D), tsum_pmf_toReal]
  ring

/-- **An affine identity with a constant survives mixing**: as `mix_affine`, up to a constant `v`
that does not depend on the tape. -/
theorem mix_affine_sub (D : PMF Tape) (g h₁ h₂ : Tape → ProbComp Bool) (v : ℝ)
    (h : ∀ t, (Pr[= true | g t]).toReal =
      ((Pr[= true | h₁ t]).toReal + (1 - (Pr[= true | h₂ t]).toReal)) / 2 - v) :
    (mixPr D g true).toReal =
      ((mixPr D h₁ true).toReal + (1 - (mixPr D h₂ true).toReal)) / 2 - v := by
  have s₁ := summable_pmf_mul D _ fun t => prob_toReal_bounds (h₁ t) true
  have s₂ := summable_pmf_mul D _ fun t => prob_toReal_bounds (h₂ t) true
  rw [mixPr_toReal, mixPr_toReal, mixPr_toReal]
  simp_rw [h]
  have : ∀ t, (D t).toReal *
        (((Pr[= true | h₁ t]).toReal + (1 - (Pr[= true | h₂ t]).toReal)) / 2 - v) =
      ((D t).toReal * (Pr[= true | h₁ t]).toReal + (D t).toReal * (1 - 2 * v) -
        (D t).toReal * (Pr[= true | h₂ t]).toReal) / 2 := fun t => by ring
  simp_rw [this]
  rw [tsum_div_const, (s₁.add ((summable_pmf_toReal D).mul_right _)).tsum_sub s₂,
    s₁.tsum_add ((summable_pmf_toReal D).mul_right _), tsum_mul_right, tsum_pmf_toReal]
  ring

variable [DecidableEq X] [SampleableType Y]

/-! ## Completeness, knowledge soundness and zero-knowledge with tapes -/

/-- **Completeness error at most `ε`** (`def:completeness`): for every `pp` in the support of
`Setup` and every honest pair, an honest proof, with its tape drawn from `tapeD`, is rejected with
probability at most `ε`. -/
def TArgument.CompletenessError (setup : ProbComp PP) (A : TArgument PP Stmt Wit Proof X Y Tape)
    (ε : ℝ≥0∞) : Prop :=
  ∀ pp ∈ support setup, ∀ x w, A.Rh pp x w →
    mixPr A.tapeD (fun t => game (runRO (A.prove pp x w t >>= A.verify pp x))) false ≤ ε

theorem TArgument.completenessError_ofArg (setup : ProbComp PP)
    (A : Argument PP Stmt Wit Proof X Y) (ε : ℝ≥0∞) :
    (TArgument.ofArg A).CompletenessError setup ε ↔ A.CompletenessError setup ε := by
  simp only [TArgument.CompletenessError, Argument.CompletenessError, TArgument.ofArg, mixPr_pure]

/-- **Mixing over a first draw.** If every outcome `a` of `p` keeps the mixed probability of `b`
at most `ε`, so does drawing `a` from `p` first. -/
theorem mixPr_bind_le {α : Type} (D : PMF Tape) (p : ProbComp α) (k : Tape → α → ProbComp Bool)
    (b : Bool) (ε : ℝ≥0∞) (h : ∀ a ∈ support p, mixPr D (fun t => k t a) b ≤ ε) :
    mixPr D (fun t => p >>= k t) b ≤ ε := by
  unfold mixPr
  simp_rw [probOutput_bind_eq_tsum, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  calc ∑' a, ∑' t, D t * (Pr[= a | p] * Pr[= b | k t a])
      = ∑' a, Pr[= a | p] * mixPr D (fun t => k t a) b := by
        refine tsum_congr fun a => ?_
        unfold mixPr
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun t => by ring
    _ ≤ ∑' a, Pr[= a | p] * ε := ENNReal.tsum_le_tsum fun a => by
        by_cases ha : a ∈ support p
        · exact mul_le_mul' le_rfl (h a ha)
        · rw [probOutput_eq_zero_of_not_mem_support ha, zero_mul, zero_mul]
    _ ≤ ε := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_of_le_one_left' (le_self_add.trans_eq (tsum_probOutput_add_probFailure _))

/-- **Completeness error at most `ε`, on average over `Setup`** (`def:completeness`, as the paper
states it): a chooser picks an honest pair from the public parameters, without queries to `H`,
and an honest proof is rejected with probability at most `ε`, over `Setup`, the chooser and the
tape. `CompletenessError` (for every `pp`) implies it (`CompletenessError.avg`). -/
def TArgument.CompletenessErrorAvg (setup : ProbComp PP) (A : TArgument PP Stmt Wit Proof X Y Tape)
    (ε : ℝ≥0∞) : Prop :=
  ∀ ch : PP → ProbComp (Stmt × Wit),
    (∀ pp ∈ support setup, ∀ xw ∈ support (ch pp), A.Rh pp xw.1 xw.2) →
    mixPr A.tapeD (fun t => setup >>= fun pp => ch pp >>= fun xw =>
      game (runRO (A.prove pp xw.1 xw.2 t >>= A.verify pp xw.1))) false ≤ ε

/-- The completeness error for every `pp` bounds the one on average over `Setup`. -/
theorem TArgument.CompletenessError.avg {setup : ProbComp PP}
    {A : TArgument PP Stmt Wit Proof X Y Tape} {ε : ℝ≥0∞} (h : A.CompletenessError setup ε) :
    A.CompletenessErrorAvg setup ε := by
  intro ch hch
  refine mixPr_bind_le _ _ _ _ _ fun pp hpp => ?_
  refine mixPr_bind_le _ _ _ _ _ fun xw hxw => ?_
  exact h pp hpp xw.1 xw.2 (hch pp hpp xw hxw)

open scoped Classical in
/-- The knowledge-soundness game (`def:knowledge-soundness`). It runs `verify` and reads `R`,
never the honest prover. -/
noncomputable def ksGameT (setup : ProbComp PP) (A : TArgument PP Stmt Wit Proof X Y Tape)
    (E : Extractor PP Stmt Wit Proof X Y) (P : Prover PP Stmt Proof X Y) : ProbComp Bool :=
  game (do
    let pp ← (liftM setup : RO X Y PP)
    let ((x, π), log) ← runRO (withLog (P pp))
    let ok ← runRO (A.verify pp x π)
    let w ← (liftM (E P pp x π log) : RO X Y Wit)
    return (ok && !decide (A.R pp x w)))

/-- The knowledge error of `E` against `𝒫*` (`def:knowledge-soundness`). -/
noncomputable def ksAdvT (setup : ProbComp PP) (A : TArgument PP Stmt Wit Proof X Y Tape)
    (E : Extractor PP Stmt Wit Proof X Y) (P : Prover PP Stmt Proof X Y) : ℝ≥0∞ :=
  Pr[= true | ksGameT setup A E P]

theorem ksAdvT_eq_ksAdv (setup : ProbComp PP) (A : TArgument PP Stmt Wit Proof X Y Tape)
    (E : Extractor PP Stmt Wit Proof X Y) (P : Prover PP Stmt Proof X Y) (t : Tape) :
    ksAdvT setup A E P = ksAdv setup (A.toArg t) E P := rfl

theorem ksAdvT_ofArg (setup : ProbComp PP) (A : Argument PP Stmt Wit Proof X Y)
    (E : Extractor PP Stmt Wit Proof X Y) (P : Prover PP Stmt Proof X Y) :
    ksAdvT setup (TArgument.ofArg A) E P = ksAdv setup A E P := rfl

/-- A simulator with coins: it reads a tape, and the oracle's cache, which it may program. -/
abbrev TSimulator (PP Stmt Proof X Y STape : Type) := PP → Stmt → STape → RO X Y Proof

open scoped Classical in
/-- `ZK⁰` with the prover's tape `t`: a real proof; `false` if the submitted pair is not honest. -/
noncomputable def zkGameRealT (setup : ProbComp PP) (A : TArgument PP Stmt Wit Proof X Y Tape)
    (B : ZKAdv PP Stmt Wit Proof X Y) (t : Tape) : ProbComp Bool :=
  game (do
    let pp ← (liftM setup : RO X Y PP)
    let (x, w, st) ← runRO (B.choose pp)
    if A.Rh pp x w then
      let π ← runRO (A.prove pp x w t)
      runRO (B.guess st π)
    else pure false)

open scoped Classical in
/-- `ZK¹` with the simulator's tape `s`: a simulated proof; `false` if the pair is not honest. -/
noncomputable def zkGameSimT (setup : ProbComp PP) (A : TArgument PP Stmt Wit Proof X Y Tape)
    (sim : TSimulator PP Stmt Proof X Y STape) (B : ZKAdv PP Stmt Wit Proof X Y) (s : STape) :
    ProbComp Bool :=
  game (do
    let pp ← (liftM setup : RO X Y PP)
    let (x, w, st) ← runRO (B.choose pp)
    if A.Rh pp x w then
      let π ← sim pp x s
      runRO (B.guess st π)
    else pure false)

/-- **`Adv^ZK_𝓑`** (`def:zero-knowledge`) with tapes: the distance between the real proofs,
over the prover's tape, and the simulated proofs, over the simulator's tape `simD`. -/
noncomputable def zkAdvT (setup : ProbComp PP) (A : TArgument PP Stmt Wit Proof X Y Tape)
    (simD : PMF STape) (sim : TSimulator PP Stmt Proof X Y STape) (B : ZKAdv PP Stmt Wit Proof X Y) :
    ℝ :=
  |(mixPr A.tapeD (zkGameRealT setup A B) true).toReal -
    (mixPr simD (zkGameSimT setup A sim B) true).toReal|

/-- With the prover's tape fixed, the real game is `ZK⁰` of `toArg t`. -/
theorem zkGameRealT_eq (setup : ProbComp PP) (A : TArgument PP Stmt Wit Proof X Y Tape)
    (B : ZKAdv PP Stmt Wit Proof X Y) (t : Tape) (sim : Simulator PP Stmt Proof X Y) :
    zkGameRealT setup A B t = zkGame setup (A.toArg t) sim B false := by
  simp only [zkGameRealT, zkGame, Bool.false_eq_true, if_false]
  rfl

/-- With the simulator's tape fixed, the simulated game is `ZK¹` of any `toArg t`. -/
theorem zkGameSimT_eq (setup : ProbComp PP) (A : TArgument PP Stmt Wit Proof X Y Tape)
    (sim : TSimulator PP Stmt Proof X Y STape) (B : ZKAdv PP Stmt Wit Proof X Y) (s : STape)
    (t : Tape) :
    zkGameSimT setup A sim B s = zkGame setup (A.toArg t) (fun pp x => sim pp x s) B true := by
  simp only [zkGameSimT, zkGame, if_true]
  rfl

theorem zkAdvT_ofArg (setup : ProbComp PP) (A : Argument PP Stmt Wit Proof X Y)
    (sim : Simulator PP Stmt Proof X Y) (B : ZKAdv PP Stmt Wit Proof X Y) :
    zkAdvT setup (TArgument.ofArg A) (PMF.pure ()) (fun pp x _ => sim pp x) B =
      zkAdv setup A sim B := by
  simp only [zkAdvT, TArgument.ofArg, mixPr_pure, zkAdv, ProbComp.boolDistAdvantage]
  rfl

end CALLA
