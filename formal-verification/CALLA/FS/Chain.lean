import CALLA.FS.ZKProof

/-! # Hashing the transcript so far

`app:lnp22`: "one simply replaces every challenge by `H` applied to the statement and the
transcript so far"; `fig:sc-protocol` and `fig:ca-protocol` do the same. `FSProt.chain` does this
for any staged protocol.

- **The inputs carry the earlier answers.** Round `i` hashes `P`'s input together with the answers
  of the rounds before it (`before i ys`).
- **The proof carries all answers,** and the verifier checks them against `H`. So the verifier can
  recompute every round's input from the proof alone, as `FSProt.preOf` requires.

**Why it matters for knowledge soundness.** Three runs of a tree share the last round's input. With
chaining, that input contains the earlier answers, and acceptance forces them to be `H`'s, whatever
the order of the prover's queries.

**Completeness and zero-knowledge carry over** (`fs_complete_chain`, `fs_zk_chain`):
- the attempts and their views are `P`'s, with the answers copied into the proof (`chain_idealAtt`,
  `chain_realView`);
- the coins and the first message are unchanged. -/

open OracleComp OracleSpec ENNReal

namespace CALLA.FS

/-- The answers of the rounds before `i`. -/
def before {r : ℕ} {Y : Type} (i : Fin r) (ys : Fin r → Y) : Fin r → Option Y :=
  fun j => if j < i then some (ys j) else none

theorem before_causal {r : ℕ} {Y : Type} (i : Fin r) (ys ys' : Fin r → Y)
    (h : ∀ j, j < i → ys j = ys' j) : before i ys = before i ys' := by
  funext j
  unfold before
  split_ifs with hj
  · rw [h j hj]
  · rfl

section Chain

variable {PP Stmt Wit Coin Tr X X₀ Y : Type} {r : ℕ} (P : FSProt PP Stmt Wit Coin Tr X X₀ Y r)

open Classical in
/-- **Hashing the transcript so far**: each round's input also carries the earlier answers, and
the proof carries all answers, which the verifier checks against `H`. -/
noncomputable def FSProt.chain :
    FSProt PP Stmt Wit Coin (Tr × (Fin r → Y)) (X × (Fin r → Option Y)) X₀ Y r where
  coinD := P.coinD
  pre pp x w c i ys := (P.pre pp x w c i ys, before i ys)
  pre_causal pp x w c i ys ys' h := by
    simp only [Prod.mk.injEq]
    exact ⟨P.pre_causal pp x w c i ys ys' h, before_causal i ys ys' h⟩
  attempt pp x w c ys := (P.attempt pp x w c ys).map (·, ys)
  preOf pp x t i := (P.preOf pp x t.1 i, before i t.2)
  preOf_attempt pp x w c ys t h i := by
    obtain ⟨tr, htr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq, and_true]
    exact P.preOf_attempt pp x w c ys tr htr i
  check pp x ys t := decide (ys = t.2) && P.check pp x ys t.1
  root z := P.root z.1
  first := P.first
  root_pre pp x w c i ys := P.root_pre pp x w c i ys

/-- **The chained check pins the answers**: it accepts exactly when the answers are the ones the
proof carries and `P` accepts with them. -/
theorem FSProt.chain_check_iff (pp : PP) (x : Stmt) (ys : Fin r → Y) (t : Tr × (Fin r → Y)) :
    P.chain.check pp x ys t = true ↔ ys = t.2 ∧ P.check pp x t.2 t.1 = true := by
  simp only [FSProt.chain, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩

/-- **Equal chained inputs carry equal earlier answers.** -/
theorem FSProt.chain_preOf_eq {pp : PP} {x : Stmt} {t t' : Tr × (Fin r → Y)} {i : Fin r}
    (h : P.chain.preOf pp x t i = P.chain.preOf pp x t' i) : ∀ j, j < i → t.2 j = t'.2 j := by
  intro j hj
  have := congrFun (congrArg Prod.snd h) j
  simp only [FSProt.chain, before, if_pos hj, Option.some.injEq] at this
  exact this

/-- A view of `P` as one of `P.chain`: the answers copied into the proof. -/
def chainView (v : Option (Tr × (Fin r → Y))) : Option ((Tr × (Fin r → Y)) × (Fin r → Y)) :=
  v.map fun v => ((v.1, v.2), v.2)

/-- A simulated attempt of `P`, as one of `P.chain`. -/
def chainSim {SCoin : Type} (simAtt : PP → Stmt → SCoin → Option (Tr × (Fin r → Y))) (pp : PP)
    (x : Stmt) (sc : SCoin) : Option ((Tr × (Fin r → Y)) × (Fin r → Y)) :=
  chainView (simAtt pp x sc)

variable [Fintype Y] [Nonempty Y]

/-- The chained attempts with fresh answers are `P`'s, with the answers copied into the proof. -/
theorem FSProt.chain_idealAtt (pp : PP) (x : Stmt) (w : Wit) :
    P.chain.idealAtt pp x w =
      (P.idealAtt pp x w).map fun o => (o.1.map (·, o.2), o.2) := by
  simp only [FSProt.idealAtt, PMF.map_bind, PMF.map_comp]
  rfl

/-- The chained real view is `P`'s, with the answers copied into the proof. -/
theorem FSProt.chain_realView (pp : PP) (x : Stmt) (w : Wit) :
    P.chain.realView pp x w = (P.realView pp x w).map chainView := by
  rw [FSProt.realView_eq, FSProt.realView_eq, PMF.map_bind]
  congr 1; funext c
  rw [PMF.map_comp]
  congr 1; funext ys
  show (Option.map (·, ys) (Option.map (·, ys) (P.attempt pp x w c ys))) =
    chainView (Option.map (·, ys) (P.attempt pp x w c ys))
  cases P.attempt pp x w c ys <;> rfl

/-- **The HVZK advantage of the chained protocol** is `P`'s, against the distinguisher composed
with `chainView`. -/
theorem FSProt.hvzkAdv_chain {SCoin E A : Type} (simCD : PMF SCoin)
    (simAtt : PP → Stmt → SCoin → Option (Tr × (Fin r → Y)))
    (chooser : PMF (E ⊕ ((PP × Stmt × Wit) × A))) (D₀ : E → PMF Bool)
    (D : (PP × Stmt × Wit) × A → Option ((Tr × (Fin r → Y)) × (Fin r → Y)) → PMF Bool) :
    hvzkAdv P.chain simCD (chainSim simAtt) chooser D₀ D =
      hvzkAdv P simCD simAtt chooser D₀ fun a v => D a (chainView v) := by
  have hr : (fun o : (PP × Stmt × Wit) × A => (P.chain.realView o.1.1 o.1.2.1 o.1.2.2).bind (D o)) =
      fun o => (P.realView o.1.1 o.1.2.1 o.1.2.2).bind fun v => D o (chainView v) := by
    funext o
    rw [FSProt.chain_realView, PMF.bind_map]
    rfl
  have hs : (fun o : (PP × Stmt × Wit) × A =>
      (simCD.map (chainSim simAtt o.1.1 o.1.2.1)).bind (D o)) =
      fun o => (simCD.map (simAtt o.1.1 o.1.2.1)).bind fun v => D o (chainView v) := by
    funext o
    rw [show (chainSim simAtt o.1.1 o.1.2.1 : SCoin → _) = chainView ∘ simAtt o.1.1 o.1.2.1
      from rfl, ← PMF.map_comp, PMF.bind_map]
    rfl
  unfold hvzkAdv
  rw [hr, hs]

end Chain

section Theorems

variable {PP Stmt Wit Coin Tr X X₀ Y : Type} {r : ℕ} [DecidableEq X] [DecidableEq Y]
  [SampleableType Y] [Inhabited Y] (P : FSProt PP Stmt Wit Coin Tr X X₀ Y r)

/-- **Completeness of the chained transform** (`fs_complete` for `P.chain`), from the hypotheses
on `P`: the chained attempts abort and fail the check exactly when `P`'s do. -/
theorem fs_complete_chain [Fintype Y] [Nonempty Y] (R Rh : PP → Stmt → Wit → Prop)
    (hsub : ∀ pp x w, Rh pp x w → R pp x w) (T : ℕ) (setup : ProbComp PP) (a δ γ : ℝ≥0∞)
    (ha : ∀ pp ∈ support setup, ∀ x w, Rh pp x w →
      (P.idealAtt pp x w).toOuterMeasure {o | o.1 = none} ≤ a)
    (hδ : ∀ pp ∈ support setup, ∀ x w, Rh pp x w →
      (P.idealAtt pp x w).toOuterMeasure
        {o | ∃ tr, o.1 = some tr ∧ P.check pp x o.2 tr = false} ≤ δ)
    (hγ : ∀ pp ∈ support setup, ∀ x w, Rh pp x w →
      ∀ z, (P.coinD.map (P.first pp x w)) z ≤ γ) :
    (fsArg P.chain R Rh hsub T).CompletenessError setup (a ^ T + T * δ + T.choose 2 * γ) := by
  refine fs_complete P.chain R Rh hsub T setup a δ γ (fun pp hpp x w hw => ?_)
    (fun pp hpp x w hw => ?_) hγ
  · rw [FSProt.chain_idealAtt, PMF.toOuterMeasure_map_apply]
    refine le_of_eq_of_le (congrArg _ ?_) (ha pp hpp x w hw)
    ext o; rcases o with ⟨_ | tr, ys⟩ <;> simp
  · rw [FSProt.chain_idealAtt, PMF.toOuterMeasure_map_apply]
    refine le_of_eq_of_le (congrArg _ ?_) (hδ pp hpp x w hw)
    ext o
    rcases o with ⟨_ | tr, ys⟩
    · simp
    · simp [FSProt.chain]

/-- **Zero-knowledge of the chained transform** (`fs_zk` for `P.chain` with the simulator
`chainSim simAtt`): the same bound, with the HVZK advantages of `P` against the distinguishers
`hybD` of `P.chain` composed with `chainView`. -/
theorem fs_zk_chain [Fintype Y] [Nonempty Y] (setup : ProbComp PP)
    (R Rh : PP → Stmt → Wit → Prop) (hsub : ∀ pp x w, Rh pp x w → R pp x w) (T : ℕ)
    (B : ZKAdv PP Stmt Wit (Option (Tr × (Fin r → Y))) (Fin r × (X × (Fin r → Option Y))) Y)
    {SCoin : Type} (simCD : PMF SCoin)
    (simAtt : PP → Stmt → SCoin → Option (Tr × (Fin r → Y))) (Q₁ Q₂ : ℕ) (γ : ℝ≥0∞)
    (hγt : γ ≠ ⊤) (hQ₁ : ∀ pp, IsQueryBoundP (B.choose pp) IsHQuery Q₁)
    (hQ₂ : ∀ st π, IsQueryBoundP (B.guess st π) IsHQuery Q₂)
    (hγ : ∀ pp ∈ support setup, ∀ z ∈ support ((runRO (B.choose pp)).run ∅),
      Rh pp z.1.1 z.1.2.1 → ∀ c, (P.coinD.map (P.first pp z.1.1 z.1.2.1)) c ≤ γ) :
    zkAdvT setup (fsArg P.chain R Rh hsub T) (pmfPi fun _ => simCD)
        (fsSim P.chain (chainSim simAtt) T) B ≤
      (((T * Q₁ + T.choose 2 + T * Q₂ : ℕ) : ℝ≥0∞) * γ).toReal +
        ∑ k ∈ Finset.range T, hvzkAdv P simCD simAtt (chooserOf setup Rh B)
          (fun _ => PMF.pure false)
          (fun a v => P.chain.hybD simCD (chainSim simAtt) B T k a (chainView v)) := by
  refine (fs_zk P.chain setup R Rh hsub T B simCD (chainSim simAtt) Q₁ Q₂ γ hγt hQ₁ hQ₂ hγ).trans
    (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  exact FSProt.hvzkAdv_chain P simCD simAtt _ _ _

end Theorems

end CALLA.FS
