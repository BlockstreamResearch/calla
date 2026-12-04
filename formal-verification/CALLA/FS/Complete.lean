import CALLA.FS.Transform

/-! # Completeness of the Fiat–Shamir transform with restarts

`fs_complete`: `CompletenessError ≤ a^T + T·δ + C(T,2)·γ`, where, for every honest pair:
- `a` bounds the probability that one attempt with fresh uniform answers aborts;
- `δ` bounds the probability that it accepts a transcript that fails `check`;
- `γ` bounds the probability of guessing the first message of an attempt.

**The collision term.** An attempt's answers are fresh unless one of its hash inputs is already
cached by an earlier attempt. On such a cache hit the answer depends on the coins, and no bound on
the attempt for fixed answers controls it. Within an attempt, the rounds never share a point: the
round index is hashed. Across attempts, every hash input of an attempt carries its first message
(`root_pre`), so a hit needs an earlier attempt with the same first message. The proof pays `γ` for
each earlier attempt.

**The proof** (`fsLoop_fail_le`) is an induction on the remaining attempts. It starts from any cache
whose cached points have roots in a set `S` of at most `n` first messages (`RootsIn`), and the bound
is `a^T + T·δ + (T·n + C(T,2))·γ`. For the next attempt, with coins `c`:
- if its first message is in `S` (probability at most `n·γ`), count a failure;
- otherwise its answers are fresh (`runRO_askRounds_fresh`):
  - an accepted transcript is checked against those same answers (`runRO_askRounds_cached`), and
    fails with probability at most `δ`;
  - an abort recurses with `S` grown by `c`'s first message. -/

open OracleComp OracleSpec ENNReal

namespace CALLA.FS

variable {PP Stmt Wit Coin Tr X X₀ Y : Type} {r : ℕ} [DecidableEq X] [SampleableType Y]
  [Inhabited Y] [Fintype Y] [Nonempty Y] [DecidableEq X₀] (P : FSProt PP Stmt Wit Coin Tr X X₀ Y r)

/-! ## The probabilities of one attempt -/

omit [DecidableEq X] [SampleableType Y] [Inhabited Y] [DecidableEq X₀] in
/-- An event of the ideal attempt, as a sum over the coins and the answers. -/
theorem FSProt.toOuterMeasure_idealAtt (pp : PP) (x : Stmt) (w : Wit)
    (E : Set (Option Tr × (Fin r → Y))) :
    (P.idealAtt pp x w).toOuterMeasure E =
      ∑' c, P.coinD c * ∑' ys, ansD ys * E.indicator 1 (P.attempt pp x w c ys, ys) := by
  rw [FSProt.idealAtt, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun c => ?_
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
  congr 1
  refine tsum_congr fun ys => ?_
  by_cases h : (P.attempt pp x w c ys, ys) ∈ E
  · rw [Set.indicator_of_mem (by exact h), Set.indicator_of_mem h, Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem (by exact h), Set.indicator_of_notMem h, mul_zero]

omit [DecidableEq X] [SampleableType Y] [Inhabited Y] [Fintype Y] [Nonempty Y] in
/-- The probability that the first message lies in `S` is at most `#S·γ`. -/
theorem FSProt.tsum_first_mem_le (pp : PP) (x : Stmt) (w : Wit) (γ : ℝ≥0∞)
    (hγ : ∀ z, (P.coinD.map (P.first pp x w)) z ≤ γ) (S : Finset X₀) :
    ∑' c, P.coinD c * (if P.first pp x w c ∈ S then 1 else 0) ≤ S.card * γ := by
  rw [← tsum_map_mul P.coinD (P.first pp x w) fun z => if z ∈ S then 1 else 0]
  rw [tsum_eq_sum (s := S) fun z hz => by rw [if_neg hz, mul_zero]]
  calc ∑ z ∈ S, (P.coinD.map (P.first pp x w)) z * (if z ∈ S then 1 else 0)
      ≤ ∑ z ∈ S, γ := Finset.sum_le_sum fun z hz => by rw [if_pos hz, mul_one]; exact hγ z
    _ = S.card * γ := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ## One attempt in the game -/

section Step

variable (pp : PP) (x : Stmt) (w : Wit)

omit [Fintype Y] [Nonempty Y] [DecidableEq X₀] in
/-- The verifier on an accepted attempt rereads its answers. -/
theorem FSProt.verify_cached (s : (hSpec (Fin r × X) Y).QueryCache) (c : Coin) (ys : Fin r → Y)
    (tr : Tr) (h : P.attempt pp x w c ys = some tr) :
    (runRO (fsVerify P pp x (some tr))).run' (cacheRounds s (P.pre pp x w c) r ys) =
      pure (P.check pp x ys tr) := by
  simp only [fsVerify]
  rw [run'_runRO_bind, runRO_askRounds_cached _ _ ys fun i => by
    rw [P.preOf_attempt pp x w c ys tr h i]; exact cacheRounds_self s _ ys i]
  simp [runRO_pure]

end Step

/-! ## The restart loop -/

/-- **The induction over the attempts**, from a cache whose roots lie in `S`, `#S ≤ n`. -/
theorem FSProt.fsLoop_fail_le (pp : PP) (x : Stmt) (w : Wit) (a δ γ : ℝ≥0∞) (ha1 : a ≤ 1)
    (ha : (P.idealAtt pp x w).toOuterMeasure {o | o.1 = none} ≤ a)
    (hδ : (P.idealAtt pp x w).toOuterMeasure
      {o | ∃ tr, o.1 = some tr ∧ P.check pp x o.2 tr = false} ≤ δ)
    (hγ : ∀ z, (P.coinD.map (P.first pp x w)) z ≤ γ) :
    ∀ (T n : ℕ) (s : (hSpec (Fin r × X) Y).QueryCache) (S : Finset X₀), S.card ≤ n →
      P.RootsIn s S →
      ∑' t, pmfPi (fun _ : Fin T => P.coinD) t *
          Pr[= false | (runRO (fsLoop P pp x w T t >>= fsVerify P pp x)).run' s] ≤
        a ^ T + T * δ + ((T * n + T.choose 2 : ℕ) : ℝ≥0∞) * γ := by
  set Eab : Set (Option Tr × (Fin r → Y)) := {o | o.1 = none}
  set Ebad : Set (Option Tr × (Fin r → Y)) :=
    {o | ∃ tr, o.1 = some tr ∧ P.check pp x o.2 tr = false}
  intro T
  induction T with
  | zero =>
    intro n s S _ _
    calc _ ≤ ∑' t, pmfPi (fun _ : Fin 0 => P.coinD) t * 1 :=
          ENNReal.tsum_le_tsum fun t => mul_le_mul_right probOutput_le_one _
      _ = 1 := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ _ := by simp
  | succ T ih =>
    intro n s S hS hs
    set B : ℝ≥0∞ := a ^ T + T * δ + ((T * (n + 1) + T.choose 2 : ℕ) : ℝ≥0∞) * γ with hB
    have key : ∀ c, ∑' t, pmfPi (fun _ : Fin T => P.coinD) t *
        Pr[= false | (runRO (fsLoop P pp x w (T + 1) (Fin.cons c t : Fin (T + 1) → Coin) >>=
          fsVerify P pp x)).run' s] ≤
        (if P.first pp x w c ∈ S then 1 else 0) +
          ∑' ys, ansD ys * (Ebad.indicator 1 (P.attempt pp x w c ys, ys) +
            Eab.indicator 1 (P.attempt pp x w c ys, ys) * B) := by
      intro c
      by_cases hcS : P.first pp x w c ∈ S
      · rw [if_pos hcS]
        calc _ ≤ ∑' t, pmfPi (fun _ : Fin T => P.coinD) t * 1 :=
              ENNReal.tsum_le_tsum fun t => mul_le_mul_right probOutput_le_one _
          _ = 1 := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          _ ≤ _ := le_self_add
      · rw [if_neg hcS, zero_add]
        have hfr := P.fresh_of_not_mem pp x w hs c hcS
        have hstep : ∀ t : Fin T → Coin,
            Pr[= false | (runRO (fsLoop P pp x w (T + 1) (Fin.cons c t : Fin (T + 1) → Coin) >>=
              fsVerify P pp x)).run' s] =
            ∑' ys, ansD ys * Pr[= false | (runRO ((match P.attempt pp x w c ys with
                | some tr => pure (some tr)
                | none => fsLoop P pp x w T t) >>= fsVerify P pp x)).run'
              (cacheRounds s (P.pre pp x w c) r ys)] := fun t => by
          simp only [fsLoop, Fin.cons_zero, Fin.tail_cons, bind_assoc]
          rw [run'_runRO_bind, runRO_askRounds_fresh s _ (P.pre_causal pp x w c) hfr r,
            bind_map_left, probOutput_bind_eq_tsum]
          simp_rw [probOutput_sampRounds]
          rfl
        simp_rw [hstep, ← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine ENNReal.tsum_le_tsum fun ys => ?_
        simp_rw [← mul_assoc, mul_comm _ (ansD ys), mul_assoc]
        rw [ENNReal.tsum_mul_left]
        refine mul_le_mul_right ?_ _
        cases h : P.attempt pp x w c ys with
        | none =>
          have hmem : (none, ys) ∈ Eab := rfl
          have hnm : (none, ys) ∉ Ebad := by rintro ⟨tr, htr, -⟩; cases htr
          rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnm, Pi.one_apply, zero_add,
            one_mul]
          exact ih (n + 1) _ _ ((Finset.card_insert_le _ _).trans (by omega))
            (P.rootsIn_cacheRounds pp x w hs c ys)
        | some tr =>
          have hnm : ((some tr : Option Tr), ys) ∉ Eab := by simp [Eab]
          rw [Set.indicator_of_notMem hnm, zero_mul, add_zero]
          simp only [pure_bind]
          rw [P.verify_cached pp x w s c ys tr h]
          calc _ = ∑' t, pmfPi (fun _ : Fin T => P.coinD) t *
                Pr[= false | (pure (P.check pp x ys tr) : ProbComp Bool)] := by rfl
            _ = Pr[= false | (pure (P.check pp x ys tr) : ProbComp Bool)] := by
              rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
            _ ≤ _ := by
              by_cases hc : P.check pp x ys tr = false
              · rw [Set.indicator_of_mem (show _ ∈ Ebad from ⟨tr, rfl, hc⟩), Pi.one_apply]
                exact probOutput_le_one
              · rw [probOutput_pure, if_neg fun e => hc e.symm]; exact zero_le
    set I : Coin → ℝ≥0∞ := fun c => if P.first pp x w c ∈ S then 1 else 0
    set Fb : Coin → ℝ≥0∞ := fun c =>
      ∑' ys, ansD ys * Ebad.indicator 1 (P.attempt pp x w c ys, ys)
    set Fa : Coin → ℝ≥0∞ := fun c =>
      ∑' ys, ansD ys * Eab.indicator 1 (P.attempt pp x w c ys, ys)
    have hsplit : ∀ c, ∑' ys, ansD ys * (Ebad.indicator 1 (P.attempt pp x w c ys, ys) +
        Eab.indicator 1 (P.attempt pp x w c ys, ys) * B) = Fb c + Fa c * B := fun c => by
      simp only [Fb, Fa]
      rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
      exact tsum_congr fun ys => by ring
    have h1 : ∑' c, P.coinD c * I c ≤ n * γ :=
      (P.tsum_first_mem_le pp x w γ hγ S).trans (by gcongr)
    have h2 : ∑' c, P.coinD c * Fb c ≤ δ :=
      le_trans (le_of_eq (by rw [P.toOuterMeasure_idealAtt])) hδ
    have h3 : ∑' c, P.coinD c * Fa c ≤ a :=
      le_trans (le_of_eq (by rw [P.toOuterMeasure_idealAtt])) ha
    have hN : n + (T * (n + 1) + T.choose 2) = (T + 1) * n + (T + 1).choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    rw [show pmfPi (fun _ : Fin (T + 1) => P.coinD) = P.coinD.bind fun c =>
        (pmfPi fun _ : Fin T => P.coinD).map (fun t => (Fin.cons c t : Fin (T + 1) → Coin))
        from rfl, tsum_bind_mul]
    simp_rw [tsum_map_mul]
    calc _ ≤ ∑' c, P.coinD c * (I c + (Fb c + Fa c * B)) :=
          ENNReal.tsum_le_tsum fun c => mul_le_mul_right (by rw [← hsplit c]; exact key c) _
      _ = ∑' c, P.coinD c * I c + ∑' c, P.coinD c * Fb c + (∑' c, P.coinD c * Fa c) * B := by
          rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
          exact tsum_congr fun c => by ring
      _ ≤ n * γ + δ + a * B := by gcongr
      _ ≤ n * γ + δ + (a ^ (T + 1) + (T * δ + ((T * (n + 1) + T.choose 2 : ℕ) : ℝ≥0∞) * γ)) := by
          gcongr
          rw [hB, mul_add, mul_add, ← pow_succ', add_assoc]
          exact add_le_add_right
            (add_le_add (mul_le_of_le_one_left' ha1) (mul_le_of_le_one_left' ha1)) _
      _ = _ := by rw [← hN]; push_cast; ring

/-! ## Completeness -/

omit [DecidableEq X₀] in
/-- **Completeness of the Fiat–Shamir transform with `T` restarts** (`def:completeness` for
`fsArg`). For every honest pair, suppose one attempt with fresh uniform answers aborts with
probability at most `a`, and accepts a transcript that fails `check` with probability at most `δ`.
Suppose also the attempt's first message takes each value with probability at most `γ`. Then the
completeness error is at most `a^T + T·δ + C(T,2)·γ`.

The term `C(T,2)·γ` bounds a cache hit between two attempts; the hypotheses `a` and `δ` hold for
fresh answers only. -/
theorem fs_complete (R Rh : PP → Stmt → Wit → Prop) (hsub : ∀ pp x w, Rh pp x w → R pp x w)
    (T : ℕ) (setup : ProbComp PP) (a δ γ : ℝ≥0∞)
    (ha : ∀ pp ∈ support setup, ∀ x w, Rh pp x w →
      (P.idealAtt pp x w).toOuterMeasure {o | o.1 = none} ≤ a)
    (hδ : ∀ pp ∈ support setup, ∀ x w, Rh pp x w →
      (P.idealAtt pp x w).toOuterMeasure
        {o | ∃ tr, o.1 = some tr ∧ P.check pp x o.2 tr = false} ≤ δ)
    (hγ : ∀ pp ∈ support setup, ∀ x w, Rh pp x w →
      ∀ z, (P.coinD.map (P.first pp x w)) z ≤ γ) :
    (fsArg P R Rh hsub T).CompletenessError setup (a ^ T + T * δ + T.choose 2 * γ) := by
  classical
  intro pp hpp x w hw
  have h1 : (P.idealAtt pp x w).toOuterMeasure {o | o.1 = none} ≤ 1 :=
    (PMF.toOuterMeasure_mono _ fun _ _ => Set.mem_univ _).trans
      ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)).le
  have h := P.fsLoop_fail_le pp x w _ δ γ h1 le_rfl
    (hδ pp hpp x w hw) (hγ pp hpp x w hw) T 0 ∅ ∅ le_rfl fun z y hz => by simp at hz
  refine h.trans ?_
  rw [Nat.mul_zero, Nat.zero_add]
  gcongr
  exact ha pp hpp x w hw

end CALLA.FS
