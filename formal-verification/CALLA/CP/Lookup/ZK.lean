import CALLA.CP.Lookup.KS
import CALLA.CP.Fresh
import CALLA.Hyper.ZK
import CALLA.Hyper.MaskedEval

/-! # Zero-knowledge of the lookup argument (`thm:lookup`, `app:lookup-zk`)

The simulator (`luSim`) is the paper's: it samples `(t_A, t_B)` uniformly, computes every challenge
with `H` as the verifier does, samples `σ_G` and the round polynomials as the sum-check simulator
does (`simStrat`), samples `y` uniformly, computes `g` from the final check, and runs LNP22's
simulator on `x_0'`. It programs `H` only inside LNP22's simulator.

The proof goes through the games of `fig:zk-hybrids`:
1. **`Game_0 → Game_1`**: LNP22's proof is simulated. This is LNP22's zero-knowledge game for the
   adversary that runs the lookup prover around the commitments (`luZKRed`): `cp.zkAdv`.
2. **`Game_1 → Game_2`**: `(t_A, t_B)` uniform. `Game_1` uses the prover's tape only through the
   commitments, so this is the hiding game of `luHideRed`: `cp.hideAdv` (the paper's `Adv_MLWE`).
3. **`Game_2 → Game_4`**: the sum-check and `y` simulated. Unless the adversary's first stage
   cached a point with the uniform `t_A` (`Q₁/#𝔽`), the lookup rounds' challenges are fresh, so
   they are uniform and independent of the masks; at a good `ζ` the honest lookup messages have the
   simulator's law (`Hyper.honestLU_law_eq`), and a bad `ζ` costs `ε_mask`. -/

open OracleComp OracleSpec ENNReal

namespace CALLA.CP

open Hyper LNP22 MvPolynomial

/-- **`ε_mask`** (`lemma:masked-eval`): `μ/#𝔽 + 2q^{kF−2}/q^κ`, the paper's `μ/#𝔽 + 2q^{s−2−κ}` with
`kF = s = dim_{ℤ_q} 𝔽`; `Hyper.Layout.prob_not_good_le`'s `(μ − κ)/#𝔽 + …` is at most it. For `kF < 2`
the natural subtraction `kF − 2` truncates and the term is `2/q^κ`, larger than the paper's. -/
noncomputable def εMask (μ κ kF q : ℕ) (𝔽 : Type) [Fintype 𝔽] : ℝ≥0∞ :=
  (μ : ℝ≥0∞) / Fintype.card 𝔽 + ((2 * q ^ (kF - 2) : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ κ

section PMFTools

/-- A uniform vector is the product of uniform coordinates. -/
theorem uniform_pi_eq {α : Type} [Fintype α] [Nonempty α] {K : ℕ} :
    PMF.uniformOfFintype (Fin K → α) = pmfPi fun _ => PMF.uniformOfFintype α := by
  ext ys
  rw [pmfPi_apply, PMF.uniformOfFintype_apply]
  simp [PMF.uniformOfFintype_apply, Finset.prod_const, ENNReal.inv_pow]

/-- **A uniform decoder, coordinatewise, maps a uniform vector to a uniform vector.** -/
theorem uniform_map_coord {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {K : ℕ}
    (f : α → β) (hf : (PMF.uniformOfFintype α).map f = PMF.uniformOfFintype β) :
    (PMF.uniformOfFintype (Fin K → α)).map (fun ys i => f (ys i)) =
      PMF.uniformOfFintype (Fin K → β) := by
  rw [uniform_pi_eq, pmfPi_map (fun _ => PMF.uniformOfFintype α) fun _ => f, uniform_pi_eq (α := β)]
  congr 1
  funext i
  exact hf

/-- An average of `Φ ∘ g` is the average of `Φ` against the law of `g`. -/
theorem tsum_mul_comp {α β : Type} (p : PMF α) (g : α → β) (Φ : β → ℝ≥0∞) :
    ∑' a, p a * Φ (g a) = ∑' b, (p.map g) b * Φ b := by
  classical
  simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (g a) fun b hb => by rw [if_neg hb, zero_mul], if_pos rfl]

/-- A uniform sample's probabilities are the uniform law's. -/
theorem probOutput_uniform_eq {α : Type} [Fintype α] [Nonempty α] [SampleableType α] (a : α) :
    Pr[= a | ($ᵗ α : ProbComp α)] = PMF.uniformOfFintype α a := by
  rw [probOutput_uniformSample, PMF.uniformOfFintype_apply]

/-- Three nested averages may be taken in another order. -/
theorem tsum3_comm {α β γ : Type} (P : α → ℝ≥0∞) (Q : β → ℝ≥0∞) (Rr : γ → ℝ≥0∞)
    (F : α → β → γ → ℝ≥0∞) :
    ∑' a, P a * ∑' b, Q b * ∑' c, Rr c * F a b c =
      ∑' b, Q b * ∑' c, Rr c * ∑' a, P a * F a b c := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun b => ?_
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun c => tsum_congr fun a => ?_
  ring

/-- An average of averages of `Φ` is the average of `Φ` against the bound law. -/
theorem tsum_mul_bind {α β γ : Type} (p : PMF α) (q : PMF β) (h : α → β → γ) (Φ : γ → ℝ≥0∞) :
    ∑' a, p a * ∑' b, q b * Φ (h a b) = ∑' c, (p.bind fun a => q.map (h a)) c * Φ c := by
  have hin : ∀ a, ∑' b, q b * Φ (h a b) = ∑' c, (q.map (h a)) c * Φ c := fun a =>
    tsum_mul_comp q (h a) Φ
  simp_rw [hin, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun c => tsum_congr fun a => by ring

/-- A probability-weighted average of values at most `1` is at most `1`. -/
theorem tsum_prob_mul_le_one {α : Type} (m : ProbComp α) (f : α → ℝ≥0∞) (hf : ∀ a, f a ≤ 1) :
    ∑' a, Pr[= a | m] * f a ≤ 1 :=
  (ENNReal.tsum_le_tsum fun a => mul_le_of_le_one_right' (hf a)).trans tsum_probOutput_le_one

theorem mixPr_congr {T : Type} (D : PMF T) {g g' : T → ProbComp Bool} (b : Bool)
    (h : ∀ t, Pr[= b | g t] = Pr[= b | g' t]) : mixPr D g b = mixPr D g' b :=
  tsum_congr fun t => by rw [h t]

/-- A mixture over a pair of independent tapes of a game that reads the first one. -/
theorem mixPr_prod_fst {T U : Type} (p : PMF T) (q : PMF U) (f : T → ProbComp Bool) (b : Bool) :
    mixPr (p.bind fun t => q.map fun u => (t, u)) (fun tu => f tu.1) b = mixPr p f b := by
  unfold mixPr
  rw [tsum_mul_comp _ Prod.fst fun t => Pr[= b | f t]]
  congr 1
  funext t
  congr 1
  rw [PMF.map_bind]
  have hc : ∀ t, PMF.map (Prod.fst : T × U → T) (q.map fun u => (t, u)) = PMF.pure t := fun t => by
    rw [PMF.map_comp]
    exact PMF.map_const q t
  simp_rw [hc]
  exact congrArg (fun ν : PMF T => ν t) (PMF.bind_pure p)

/-- A mixture over a pair of independent tapes of a game that reads the second one. -/
theorem mixPr_prod_snd {T U : Type} (p : PMF T) (q : PMF U) (f : U → ProbComp Bool) (b : Bool) :
    mixPr (p.bind fun t => q.map fun u => (t, u)) (fun tu => f tu.2) b = mixPr q f b := by
  unfold mixPr
  rw [tsum_mul_comp _ Prod.snd fun u => Pr[= b | f u]]
  congr 1
  funext u
  congr 1
  rw [PMF.map_bind]
  simp [PMF.map_comp, Function.comp_def, PMF.bind_const]

/-- A mixture of games each within `δ` of others. -/
theorem mixPr_le_add {T : Type} (D : PMF T) (g g' : T → ProbComp Bool) (b : Bool) (δ : ℝ≥0∞)
    (h : ∀ t, Pr[= b | g t] ≤ Pr[= b | g' t] + δ) : mixPr D g b ≤ mixPr D g' b + δ := by
  unfold mixPr
  calc ∑' t, D t * Pr[= b | g t] ≤ ∑' t, D t * (Pr[= b | g' t] + δ) :=
        ENNReal.tsum_le_tsum fun t => mul_le_mul' le_rfl (h t)
    _ = _ := by simp_rw [mul_add]; rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end PMFTools

section SimStrat

variable {𝔽 : Type} [Field 𝔽] {D : ℕ}

/-- **The simulated sum-check as a strategy** (`scRounds`): from the claim `u` and the
coefficients `1 … D` of every round, each round's constant term comes from `s(0) + s(1) = u`,
and the next claim is `s(ζ_i)`. -/
noncomputable def simStrat : {μ : ℕ} → 𝔽 → (Fin μ → Fin D → 𝔽) → Strategy 𝔽 μ
  | 0, _, _ => ()
  | _ + 1, u, a =>
    let c : Fin (D + 1) → 𝔽 := Fin.cons ((u - ∑ j, a 0 j) / 2) (a 0)
    (polyOf c, fun z => simStrat (∑ k, c k * z ^ (k : ℕ)) (Fin.tail a))

/-- A polynomial of `D + 1` coefficients gives them back. -/
theorem coeffsOf_polyOf (c : Fin (D + 1) → 𝔽) : coeffsOf D (polyOf c) = c := by
  funext e
  simp only [coeffsOf, polyOf, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single e (fun b _ hb => if_neg fun h => hb (Fin.ext h).symm) (by simp)]
  simp

/-- A polynomial of `D + 1` coefficients, evaluated. -/
theorem eval_polyOf (c : Fin (D + 1) → 𝔽) (z : 𝔽) :
    (polyOf c).eval z = ∑ k, c k * z ^ (k : ℕ) := by
  simp [polyOf, Polynomial.eval_finsetSum]

/-- **The simulated strategy sends `scRounds`' coefficients**. -/
theorem coeffsOf_simStrat : ∀ {μ : ℕ} (u : 𝔽) (a : Fin μ → Fin D → 𝔽) (ζ : Fin μ → 𝔽) (i : Fin μ),
    coeffsOf D (roundsAlong (simStrat u a) ζ i) = (scRounds u a ζ).1 i
  | 0, _, _, _, i => i.elim0
  | _ + 1, u, a, ζ, i => by
    cases i using Fin.cases with
    | zero => simp [simStrat, roundsAlong, scRounds, coeffsOf_polyOf]
    | succ i =>
      simp only [simStrat, roundsAlong, scRounds, Fin.cons_succ]
      exact coeffsOf_simStrat _ _ _ i

/-- **The simulated strategy ends at `scRounds`' last claim**. -/
theorem finalClaim_simStrat : ∀ {μ : ℕ} (u : 𝔽) (a : Fin μ → Fin D → 𝔽) (ζ : Fin μ → 𝔽),
    finalClaim u (simStrat u a) ζ = (scRounds u a ζ).2
  | 0, _, _, _ => rfl
  | _ + 1, u, a, ζ => by
    simp only [simStrat, finalClaim, scRounds, eval_polyOf]
    exact finalClaim_simStrat _ _ _

end SimStrat

section Defs

variable {X Y : Type} [DecidableEq X] [SampleableType Y]
  {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] [Fact q.Prime] {kF : ℕ}
  {μ κ N n' κA m nr n s k N₀ M K J : ℕ}
  {PP Wit' TA TB Pi Tape S₁ S₂ STape : Type}
  (lp : LuParams Y 𝔽 q d μ κ N n' kF J)
  (cp : LuCP R d κA m nr n n' s k N₀ M K kF PP Wit' TA TB Pi X Y Tape S₁ S₂)
  (enc : LuIn (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) TA TB 𝔽 μ (lp.tab.card + 2) J → X)

/-- A lookup proof from `cm`, the lookup rounds' data and LNP22's proof. -/
def luMk (tA : TA) (tB : TB) (dat : LuData 𝔽 μ (lp.tab.card + 2) J) (πi : Pi) :
    LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J :=
  ⟨tA, tB, dat.1, dat.2.1, dat.2.2.1, dat.2.2.2.1, dat.2.2.2.2.2, dat.2.2.2.2.1, πi⟩

/-- **The honest lookup data** for the coins `lc`, the challenge `ch` and the challenges `ζ`. -/
noncomputable def datR (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
    (w : (Fin m → R) × (Fin n → R)) (lc : LCoin 𝔽 q μ κ (lp.tab.card + 2))
    (ch : (Fin J → 𝔽) × (Fin μ → 𝔽) × 𝔽ˣ) (ζ : Fin μ → 𝔽) : LuData 𝔽 μ (lp.tab.card + 2) J :=
  (hsum (libra lc.2.1 lc.2.2),
    fun i => coeffsOf (lp.tab.card + 2)
      (roundsAlong (honest (luPoly Rg lp x w lc ch.1 ch.2.1 ch.2.2)) ζ i),
    eval ζ (lp.hp.L.ztil (zOf Rg (x.luOf lp.tab) w.1 w.2) lc.1 lp.hp.α₀),
    eval ζ (libra lc.2.1 lc.2.2), ζ, ch)

/-- **The simulator's lookup data** for `(σ_G, higher coefficients)`, `y`, the challenge `ch` and
the challenges `ζ`. -/
noncomputable def datS (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
    (σa : 𝔽 × (Fin μ → Fin (lp.tab.card + 2) → 𝔽)) (v : 𝔽)
    (ch : (Fin J → 𝔽) × (Fin μ → 𝔽) × 𝔽ˣ) (ζ : Fin μ → 𝔽) : LuData 𝔽 μ (lp.tab.card + 2) J :=
  (σa.1,
    fun i => coeffsOf (lp.tab.card + 2)
      (roundsAlong (simStrat (batchH ch.1 (x.luOf lp.tab).H + ch.2.2 * σa.1) σa.2) ζ i),
    v,
    (finalClaim (batchH ch.1 (x.luOf lp.tab).H + ch.2.2 * σa.1)
        (simStrat (batchH ch.1 (x.luOf lp.tab).H + ch.2.2 * σa.1) σa.2) ζ -
      qVal lp.hp.L lp.tab (batchφ ch.1 (x.luOf lp.tab).φ) ch.2.1 ζ v) / ch.2.2,
    ζ, ch)

omit [SampleableType Y] in
/-- **At a good `ζ`, the honest lookup data has the simulator's law** (`fig:zk-hybrids`,
`Game_2 → Game_4`): `Hyper.honestLU_law_eq`, read as lookup data. -/
theorem datR_law_eq [Fintype 𝔽] [DecidableEq 𝔽] (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
    (w : (Fin m → R) × (Fin n → R)) (hR : RelLU Rg 1 (x.luOf lp.tab) w.1 w.2)
    (hα₀ : lp.hp.α₀ ∈ lp.tab) (h2 : (2 : 𝔽) ≠ 0) (ch : (Fin J → 𝔽) × (Fin μ → 𝔽) × 𝔽ˣ)
    (ζ : Fin μ → 𝔽) (hg : lp.hp.L.Good q ζ) :
    (PMF.uniformOfFintype (LCoin 𝔽 q μ κ (lp.tab.card + 2))).map (fun lc => datR Rg lp x w lc ch ζ) =
      (PMF.uniformOfFintype (𝔽 × (Fin μ → Fin (lp.tab.card + 2) → 𝔽))).bind fun σa =>
        (PMF.uniformOfFintype 𝔽).map fun v => datS lp x σa v ch ζ := by
  set toDat : HView 𝔽 J μ (lp.tab.card + 2) → LuData 𝔽 μ (lp.tab.card + 2) J :=
    fun hv => (hv.sc.1, hv.sc.2.1, hv.v, hv.sc.2.2, hv.ζ, (hv.lam, hv.ξ, hv.ε)) with htoDat
  have hR' : (fun lc : LCoin 𝔽 q μ κ (lp.tab.card + 2) => datR Rg lp x w lc ch ζ) =
      fun lc => toDat (honestLU Rg (x.luOf lp.tab) lp.hp w.1 w.2 lc.1 lc.2 ch.1 ch.2.1 ch.2.2 ζ) := by
    funext lc
    rfl
  have hlaw := honestLU_law_eq Rg (x.luOf lp.tab) lp.hp w.1 w.2 hR hα₀ h2 ch.1 ch.2.1 ch.2.2 hg
  have hL : (PMF.uniformOfFintype (LCoin 𝔽 q μ κ (lp.tab.card + 2))).map (fun lc =>
      toDat (honestLU Rg (x.luOf lp.tab) lp.hp w.1 w.2 lc.1 lc.2 ch.1 ch.2.1 ch.2.2 ζ)) =
      ((PMF.uniformOfFintype ((Fin κ → Bool) → ZMod q)).bind fun rm =>
        (PMF.uniformOfFintype (𝔽 × (Fin μ → Fin (lp.tab.card + 2) → 𝔽))).bind fun gg =>
          PMF.pure (honestLU Rg (x.luOf lp.tab) lp.hp w.1 w.2 rm gg ch.1 ch.2.1 ch.2.2 ζ)).map
        toDat := by
    rw [← LNP22.uniform_prod]
    simp only [PMF.map_bind, PMF.pure_map, PMF.map_comp]
    congr 1
  rw [hR', hL, hlaw]
  simp only [scSim, PMF.map_bind, PMF.map_comp]
  have hpt : ∀ v (σa : 𝔽 × (Fin μ → Fin (lp.tab.card + 2) → 𝔽)),
      (toDat ∘ (fun sc => (⟨ch.1, ch.2.1, ch.2.2, ζ, v, sc⟩ : HView 𝔽 J μ (lp.tab.card + 2))) ∘
        scPost (lp.tab.card + 2) (batchH ch.1 (x.luOf lp.tab).H) (ch.2.2 : 𝔽) ζ
          (qVal lp.hp.L lp.tab (batchφ ch.1 (x.luOf lp.tab).φ) ch.2.1 ζ v)) σa =
        datS lp x σa v ch ζ := by
    intro v σa
    simp only [Function.comp_apply, htoDat, scPost, datS, Prod.mk.injEq, true_and, and_true]
    refine ⟨funext fun i => (coeffsOf_simStrat _ _ _ i).symm, ?_⟩
    rw [finalClaim_simStrat]
  calc _ = (PMF.uniformOfFintype 𝔽).bind fun v =>
        (PMF.uniformOfFintype (𝔽 × (Fin μ → Fin (lp.tab.card + 2) → 𝔽))).map fun σa =>
          datS lp x σa v ch ζ := by
        congr 1
        funext v
        congr 1
        funext σa
        exact hpt v σa
    _ = _ := by
        simp only [← PMF.bind_pure_comp, Function.comp_def]
        exact PMF.bind_comm _ _ _

variable [SampleableType TA] [SampleableType TB] [Fintype 𝔽] [SampleableType 𝔽]

/-- **The simulator after `(t_A, t_B)`**: uniform `σ_G` and higher coefficients; the challenges from
`H`; uniform `y`; `g` from the final check; LNP22's simulator on `x_0'(ζ, y, g)`. -/
noncomputable def luSimRest
    (sim : Sim PP TA TB (LNP22.Stmt R d κA m nr (n + n') s k N₀ (M + (kF + kF)) K) Pi X Y STape)
    (pp : PP) (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) (st : STape) (tA : TA) (tB : TB) :
    RO X Y (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) := do
  let σa ← (liftM ($ᵗ (𝔽 × (Fin μ → Fin (lp.tab.card + 2) → 𝔽)) :
    ProbComp (𝔽 × (Fin μ → Fin (lp.tab.card + 2) → 𝔽))) : RO X Y _)
  let ylk ← runRO (FS.hashQ (enc (x, tA, tB, σa.1, none, fun _ => none)))
  let ch := lp.lk ylk
  let u₀ := batchH ch.1 (x.luOf lp.tab).H + ch.2.2 * σa.1
  let a ← runRO (scProve (simStrat u₀ σa.2) (fun pf => enc (x, tA, tB, σa.1, some ch, pf)) lp.ζ μ)
  let v ← (liftM ($ᵗ 𝔽 : ProbComp 𝔽) : RO X Y 𝔽)
  let g := (finalClaim u₀ (simStrat u₀ σa.2) a.2 -
    qVal lp.hp.L lp.tab (batchφ ch.1 (x.luOf lp.tab).φ) ch.2.1 a.2 v) / ch.2.2
  let πi ← sim.simP pp (tA, tB, x0' Rg lp.bF lp.hp (x.luOf lp.tab) x.pp' a.2 v g) st
  pure (luMk lp tA tB (σa.1, a.1, v, g, a.2, ch) πi)

/-- **The simulator** (`app:lookup-zk`): uniform `(t_A, t_B)`, then `luSimRest`. It programs `H`
only inside LNP22's simulator. -/
noncomputable def luSim (sim : Sim PP TA TB (LNP22.Stmt R d κA m nr (n + n') s k N₀ (M + (kF + kF)) K)
      Pi X Y STape) :
    TSimulator PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y STape :=
  fun pp x st => do
    let tA ← (liftM ($ᵗ TA : ProbComp TA) : RO X Y TA)
    let tB ← (liftM ($ᵗ TB : ProbComp TB) : RO X Y TB)
    luSimRest Rg lp enc sim pp x st tA tB

/-- The honest pairs of the lookup argument: `fam` and `R_LU(1)`. -/
def LuHonest (fam : PP → LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J → Prop) (pp : PP)
    (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) (w : (Fin m → R) × (Fin n → R)) : Prop :=
  fam pp x ∧ RelLU Rg 1 (x.luOf lp.tab) w.1 w.2

variable [SampleableType (LCoin 𝔽 q μ κ (lp.tab.card + 2))]

open Classical in
/-- **LNP22's zero-knowledge adversary** (`app:lookup-zk`, `Game_0 → Game_1`): it runs `𝒜`'s first
stage, commits to `x`, samples the lookup coins and commits to `m_u ++ e`, runs the lookup rounds
(the constraints are `x_0'`), and gives `𝒜` the lookup proof around LNP22's proof. -/
noncomputable def luZKRed (fam : PP → LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J → Prop)
    (B : CALLA.ZKAdv PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) ((Fin m → R) × (Fin n → R))
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y) :
    CP.ZKAdv PP (Fin m → R) (Fin (n + n') → R)
      (LNP22.Stmt R d κA m nr (n + n') s k N₀ (M + (kF + kF)) K) TA TB Pi X Y where
  S₁ := PP × LuSt R 𝔽 q d κA m nr n n' s k N₀ M K N J μ κ (lp.tab.card + 2) × B.St
  S₂ := PP × LuSt R 𝔽 q d κA m nr n n' s k N₀ M K N J μ κ (lp.tab.card + 2) × B.St × TA
  S₃ := (PP × LuSt R 𝔽 q d κA m nr n n' s k N₀ M K N J μ κ (lp.tab.card + 2) × B.St × TA × TB) ×
    LuData 𝔽 μ (lp.tab.card + 2) J
  chooseA pp := do
    let o ← B.choose pp
    pure (o.2.1.1, (pp, ((o.1, o.2.1), Classical.arbitrary _), o.2.2))
  chooseB s₁ tA := do
    let b ← luChB Rg lp s₁.2.1
    pure (b.1, (s₁.1, b.2, s₁.2.2, tA))
  chooseC s₂ tB := do
    let c ← luChC Rg lp enc s₂.2.1 s₂.2.2.2 tB
    pure (c.1, ((s₂.1, s₂.2.1, s₂.2.2.1, s₂.2.2.2, tB), c.2))
  guess s₃ πi :=
    if LuHonest Rg lp fam s₃.1.1 s₃.1.2.1.1.1 s₃.1.2.1.1.2 then
      B.guess s₃.1.2.2.1 (luMk lp s₃.1.2.2.2.1 s₃.1.2.2.2.2 s₃.2 πi)
    else pure false

open Classical in
/-- **The adversary against hiding** (`app:lookup-zk`, `Game_1 → Game_2`): as `luZKRed`, with
LNP22's simulator (on its own tape) in place of LNP22's prover. -/
noncomputable def luHideRed (fam : PP → LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J → Prop)
    (sim : Sim PP TA TB (LNP22.Stmt R d κA m nr (n + n') s k N₀ (M + (kF + kF)) K) Pi X Y STape)
    (B : CALLA.ZKAdv PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) ((Fin m → R) × (Fin n → R))
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y) :
    HideAdv PP (Fin m → R) (Fin (n + n') → R) TA TB X Y where
  RT := STape
  tapeD := sim.tapeD
  S₁ := PP × STape × LuSt R 𝔽 q d κA m nr n n' s k N₀ M K N J μ κ (lp.tab.card + 2) × B.St
  S₂ := PP × STape × LuSt R 𝔽 q d κA m nr n n' s k N₀ M K N J μ κ (lp.tab.card + 2) × B.St × TA
  chooseA pp r := do
    let o ← runRO (B.choose pp)
    pure (o.2.1.1, (pp, r, ((o.1, o.2.1), Classical.arbitrary _), o.2.2))
  chooseB s₁ tA := do
    let b ← runRO (luChB Rg lp (X := X) (Y := Y) s₁.2.2.1)
    pure (b.1, (s₁.1, s₁.2.1, b.2, s₁.2.2.2, tA))
  guess s₂ tB :=
    if LuHonest Rg lp fam s₂.1 s₂.2.2.1.1.1 s₂.2.2.1.1.2 then do
      let c ← runRO (luChC Rg lp enc s₂.2.2.1 s₂.2.2.2.2 tB)
      let πi ← sim.simP s₂.1 (s₂.2.2.2.2, tB, c.1) s₂.2.1
      runRO (B.guess s₂.2.2.2.1 (luMk lp s₂.2.2.2.2 tB c.2 πi))
    else pure false

section Tails

variable [Fintype Y] [Nonempty Y]

/-- The points that contain `t_A`. -/
def PtA (tA : TA) (p : X) : Prop := ∃ a, enc a = p ∧ a.2.1 = tA

/-- **The continuation after the lookup rounds**: LNP22's simulator on `x_0'`, then `𝒜`'s guess,
from the cache `c`. -/
noncomputable def tailΨ
    (sim : Sim PP TA TB (LNP22.Stmt R d κA m nr (n + n') s k N₀ (M + (kF + kF)) K) Pi X Y STape)
    (B : CALLA.ZKAdv PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) ((Fin m → R) × (Fin n → R))
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y)
    (pp : PP) (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) (st : B.St) (r : STape) (tA : TA)
    (tB : TB) (dat : LuData 𝔽 μ (lp.tab.card + 2) J) (c : (hSpec X Y).QueryCache) : ℝ≥0∞ :=
  Pr[= true | (do
    let πi ← sim.simP pp (tA, tB, x0' Rg lp.bF lp.hp (x.luOf lp.tab) x.pp' dat.2.2.2.2.1 dat.2.2.1
      dat.2.2.2.1) r
    runRO (B.guess st (luMk lp tA tB dat πi))).run' c]

/-- **The cache after the lookup rounds of `dat`**, from `c₀`, with the answers `ylk` and `ys`. -/
noncomputable def datCache (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) (tA : TA) (tB : TB)
    (c₀ : (hSpec X Y).QueryCache) (dat : LuData 𝔽 μ (lp.tab.card + 2) J) (ylk : Y)
    (ys : Fin μ → Y) : (hSpec X Y).QueryCache :=
  cacheFrom (fun pf => enc (x, tA, tB, dat.1, some dat.2.2.2.2.2, pf)) dat.2.1 dat.2.2.2.2.1 ys
    (c₀.cacheQuery (enc (x, tA, tB, dat.1, none, fun _ => none)) ylk) μ

omit [Fintype Y] [Nonempty Y] [DecidableEq X] [SampleableType Y] [NeZero d] [Algebra (ZMod q) R]
  [Fact q.Prime] [SampleableType TA] [SampleableType TB] [Fintype 𝔽] [SampleableType 𝔽]
  [SampleableType (LCoin 𝔽 q μ κ (lp.tab.card + 2))] in
/-- From a cache with no point that contains `t_A`, the lookup rounds' queries are fresh. -/
theorem fresh_of_good (tA : TA) (c₀ : (hSpec X Y).QueryCache)
    (hgood : ∀ p, c₀ p ≠ none → ¬ PtA lp enc tA p)
    (a : LuIn (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) TA TB 𝔽 μ (lp.tab.card + 2) J)
    (ha : a.2.1 = tA) : c₀ (enc a) = none := by
  by_contra h
  exact hgood _ h ⟨a, rfl, ha⟩

omit [SampleableType TA] [SampleableType TB] [Fintype 𝔽] [SampleableType 𝔽]
  [SampleableType (LCoin 𝔽 q μ κ (lp.tab.card + 2))] in
/-- **The real tail, with fresh rounds** (`Game_2`): from a cache with no point that contains
`t_A`, the honest lookup rounds for the coins `lc`, LNP22's simulator and `𝒜`'s guess are the
continuation `tailΨ` on the honest data `datR`, averaged over the answers drawn up front. -/
theorem realTail_eq (henc : Function.Injective enc)
    (sim : Sim PP TA TB (LNP22.Stmt R d κA m nr (n + n') s k N₀ (M + (kF + kF)) K) Pi X Y STape)
    (B : CALLA.ZKAdv PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) ((Fin m → R) × (Fin n → R))
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y)
    (pp : PP) (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) (w : (Fin m → R) × (Fin n → R))
    (st : B.St) (r : STape) (tA : TA) (tB : TB) (c₀ : (hSpec X Y).QueryCache)
    (hgood : ∀ p, c₀ p ≠ none → ¬ PtA lp enc tA p) (lc : LCoin 𝔽 q μ κ (lp.tab.card + 2)) :
    Pr[= true | (do
      let c ← runRO (luChC Rg lp enc ((x, w), lc) tA tB)
      let πi ← sim.simP pp (tA, tB, c.1) r
      runRO (B.guess st (luMk lp tA tB c.2 πi))).run' c₀] =
    ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] * ∑' ys, Pr[= ys | ($ᵗ (Fin μ → Y) : ProbComp _)] *
      tailΨ Rg lp sim B pp x st r tA tB (datR Rg lp x w lc (lp.lk ylk) fun i => lp.ζ (ys i))
        (datCache lp enc x tA tB c₀ (datR Rg lp x w lc (lp.lk ylk) fun i => lp.ζ (ys i)) ylk ys) := by
  set σG := hsum (libra lc.2.1 lc.2.2)
  set Pf : (Fin J → 𝔽) × (Fin μ → 𝔽) × 𝔽ˣ → Strategy 𝔽 μ :=
    fun ch => honest (luPoly Rg lp x w lc ch.1 ch.2.1 ch.2.2)
  set chpt := enc (x, tA, tB, σG, none, fun _ => none)
  set rpt : (Fin J → 𝔽) × (Fin μ → 𝔽) × 𝔽ˣ →
      (Fin μ → Option ((Fin (lp.tab.card + 2 + 1) → 𝔽) × Option 𝔽)) → X :=
    fun ch pf => enc (x, tA, tB, σG, some ch, pf)
  have hfr := rounds_fresh lp.lk chpt rpt Pf lp.ζ c₀ (fresh_of_good lp enc tA c₀ hgood _ rfl)
    (fun ch pf => fresh_of_good lp enc tA c₀ hgood _ rfl)
    (fun ch pf h => by simpa [rpt, chpt] using henc h)
    (fun ch pf pf' h => by simpa [rpt] using henc h)
  set vF : (Fin μ → 𝔽) → 𝔽 := fun ζ => eval ζ (lp.hp.L.ztil (zOf Rg (x.luOf lp.tab) w.1 w.2) lc.1 lp.hp.α₀)
  set gF : (Fin μ → 𝔽) → 𝔽 := fun ζ => eval ζ (libra lc.2.1 lc.2.2)
  set post : Y × ((Fin μ → Fin (lp.tab.card + 2 + 1) → 𝔽) × (Fin μ → 𝔽)) →
      LNP22.Stmt R d κA m nr (n + n') s k N₀ (M + (kF + kF)) K × LuData 𝔽 μ (lp.tab.card + 2) J :=
    fun z => (x0' Rg lp.bF lp.hp (x.luOf lp.tab) x.pp' z.2.2 (vF z.2.2) (gF z.2.2),
      (σG, z.2.1, vF z.2.2, gF z.2.2, z.2.2, lp.lk z.1))
  set Rd : OracleComp (spec X Y) (Y × ((Fin μ → Fin (lp.tab.card + 2 + 1) → 𝔽) × (Fin μ → 𝔽))) :=
    do
      let ylk ← FS.hashQ chpt
      let a ← scProve (Pf (lp.lk ylk)) (rpt (lp.lk ylk)) lp.ζ μ
      pure (ylk, a)
  have hC : luChC Rg lp enc ((x, w), lc) tA tB = Rd >>= fun z => pure (post z) := by
    simp only [luChC, Rd, bind_assoc, pure_bind]
    rfl
  set kf : LNP22.Stmt R d κA m nr (n + n') s k N₀ (M + (kF + kF)) K × LuData 𝔽 μ (lp.tab.card + 2) J →
      RO X Y Bool := fun c => do
    let πi ← sim.simP pp (tA, tB, c.1) r
    runRO (B.guess st (luMk lp tA tB c.2 πi))
  have hrun : ∀ c₁ : (hSpec X Y).QueryCache, (runRO (Rd >>= fun z => pure (post z)) >>= kf).run' c₁ =
      Prod.fst <$> ((runRO Rd).run c₁ >>= fun z => (kf (post z.1)).run z.2) := by
    intro c₁
    rw [StateT.run'_eq, StateT.run_bind, runRO_bind, StateT.run_bind, bind_assoc]
    simp [runRO_pure, StateT.run_pure]
  change Pr[= true | (runRO (luChC Rg lp enc ((x, w), lc) tA tB) >>= kf).run' c₀] = _
  rw [hC, hrun, probOutput_def, evalDist_map, evalDist_bind, hfr, ← evalDist_bind, ← evalDist_map,
    ← probOutput_def]
  simp only [bind_assoc, pure_bind, map_bind]
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun ylk => congrArg _ ?_
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun ys => congrArg _ ?_
  simp only [tailΨ, StateT.run'_eq, scOf_full, ζOf_full, post, kf, datR, datCache, Pf, rpt, chpt, σG]
  rfl

omit [SampleableType TA] [SampleableType TB] [Fintype 𝔽]
  [SampleableType (LCoin 𝔽 q μ κ (lp.tab.card + 2))] in
/-- **The simulator's tail, with fresh rounds** (`Game_4`): from a cache with no point that
contains `t_A`, `luSimRest` and `𝒜`'s guess are the continuation `tailΨ` on the simulated data
`datS`, averaged over `σ_G`, the higher coefficients, the answers and `y`. -/
theorem simTail_eq (henc : Function.Injective enc)
    (sim : Sim PP TA TB (LNP22.Stmt R d κA m nr (n + n') s k N₀ (M + (kF + kF)) K) Pi X Y STape)
    (B : CALLA.ZKAdv PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) ((Fin m → R) × (Fin n → R))
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y)
    (pp : PP) (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) (st : B.St) (r : STape) (tA : TA)
    (tB : TB) (c₀ : (hSpec X Y).QueryCache) (hgood : ∀ p, c₀ p ≠ none → ¬ PtA lp enc tA p) :
    Pr[= true | (luSimRest Rg lp enc sim pp x r tA tB >>= fun π => runRO (B.guess st π)).run' c₀] =
    ∑' σa, Pr[= σa | ($ᵗ (𝔽 × (Fin μ → Fin (lp.tab.card + 2) → 𝔽)) : ProbComp _)] *
      ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] * ∑' ys, Pr[= ys | ($ᵗ (Fin μ → Y) : ProbComp _)] *
        ∑' v, Pr[= v | ($ᵗ 𝔽 : ProbComp 𝔽)] *
          tailΨ Rg lp sim B pp x st r tA tB (datS lp x σa v (lp.lk ylk) fun i => lp.ζ (ys i))
            (datCache lp enc x tA tB c₀ (datS lp x σa v (lp.lk ylk) fun i => lp.ζ (ys i)) ylk ys) := by
  simp only [luSimRest, bind_assoc]
  rw [StateT.run'_eq, StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc]
  simp only [pure_bind, map_bind]
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun σa => congrArg _ ?_
  rw [← StateT.run'_eq]
  set Pf : (Fin J → 𝔽) × (Fin μ → 𝔽) × 𝔽ˣ → Strategy 𝔽 μ :=
    fun ch => simStrat (batchH ch.1 (x.luOf lp.tab).H + ch.2.2 * σa.1) σa.2 with hPf
  set chpt := enc (x, tA, tB, σa.1, none, fun _ => none)
  set rpt : (Fin J → 𝔽) × (Fin μ → 𝔽) × 𝔽ˣ →
      (Fin μ → Option ((Fin (lp.tab.card + 2 + 1) → 𝔽) × Option 𝔽)) → X :=
    fun ch pf => enc (x, tA, tB, σa.1, some ch, pf)
  refine (probOutput_rounds_fresh lp.lk chpt rpt Pf lp.ζ c₀
    (fresh_of_good lp enc tA c₀ hgood _ rfl)
    (fun ch pf => fresh_of_good lp enc tA c₀ hgood _ rfl)
    (fun ch pf h => by simpa [rpt, chpt] using henc h)
    (fun ch pf pf' h => by simpa [rpt] using henc h)
    (fun z => do
      let v ← (liftM ($ᵗ 𝔽 : ProbComp 𝔽) : RO X Y 𝔽)
      let πi ← sim.simP pp (tA, tB, x0' Rg lp.bF lp.hp (x.luOf lp.tab) x.pp' z.2.2 v
        ((finalClaim (batchH (lp.lk z.1).1 (x.luOf lp.tab).H + (lp.lk z.1).2.2 * σa.1)
            (Pf (lp.lk z.1)) z.2.2 -
          qVal lp.hp.L lp.tab (batchφ (lp.lk z.1).1 (x.luOf lp.tab).φ) (lp.lk z.1).2.1 z.2.2 v) /
          (lp.lk z.1).2.2)) r
      runRO (B.guess st (luMk lp tA tB (σa.1, z.2.1, v,
        (finalClaim (batchH (lp.lk z.1).1 (x.luOf lp.tab).H + (lp.lk z.1).2.2 * σa.1)
            (Pf (lp.lk z.1)) z.2.2 -
          qVal lp.hp.L lp.tab (batchφ (lp.lk z.1).1 (x.luOf lp.tab).φ) (lp.lk z.1).2.1 z.2.2 v) /
          (lp.lk z.1).2.2, z.2.2, lp.lk z.1) πi)))).trans ?_
  refine tsum_congr fun ylk => congrArg _ ?_
  refine tsum_congr fun ys => congrArg _ ?_
  rw [StateT.run'_eq, StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc]
  simp only [pure_bind, map_bind]
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun v => congrArg _ ?_
  simp only [tailΨ, StateT.run'_eq, scOf_full, ζOf_full, datS, datCache, Pf, rpt, chpt]

omit [DecidableEq X] [SampleableType TA] [SampleableType TB] in
/-- **The real and simulated tails are `ε_mask`-close** (`fig:zk-hybrids`, `Game_2 → Game_4`), for
any continuation `Φ ≤ 1` of the lookup data and the answers: at a good `ζ` the data have one law
(`datR_law_eq`); `ζ` is uniform (`hζU`) and bad with probability at most `ε_mask`
(`Hyper.Layout.prob_not_good_le`). -/
theorem tails_close [DecidableEq 𝔽] (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
    (w : (Fin m → R) × (Fin n → R)) (hR : RelLU Rg 1 (x.luOf lp.tab) w.1 w.2)
    (hα₀ : lp.hp.α₀ ∈ lp.tab) (h2 : (2 : 𝔽) ≠ 0)
    (hζU : (PMF.uniformOfFintype Y).map lp.ζ = PMF.uniformOfFintype 𝔽)
    (Φ : Y → (Fin μ → Y) → LuData 𝔽 μ (lp.tab.card + 2) J → ℝ≥0∞) (hΦ : ∀ ylk ys dat, Φ ylk ys dat ≤ 1) :
    (∑' lc, Pr[= lc | ($ᵗ (LCoin 𝔽 q μ κ (lp.tab.card + 2)) : ProbComp _)] *
        ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] * ∑' ys, Pr[= ys | ($ᵗ (Fin μ → Y) : ProbComp _)] *
          Φ ylk ys (datR Rg lp x w lc (lp.lk ylk) fun i => lp.ζ (ys i))) ≤
      (∑' σa, Pr[= σa | ($ᵗ (𝔽 × (Fin μ → Fin (lp.tab.card + 2) → 𝔽)) : ProbComp _)] *
        ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] * ∑' ys, Pr[= ys | ($ᵗ (Fin μ → Y) : ProbComp _)] *
          ∑' v, Pr[= v | ($ᵗ 𝔽 : ProbComp 𝔽)] *
            Φ ylk ys (datS lp x σa v (lp.lk ylk) fun i => lp.ζ (ys i))) + εMask μ κ kF q 𝔽 ∧
    (∑' σa, Pr[= σa | ($ᵗ (𝔽 × (Fin μ → Fin (lp.tab.card + 2) → 𝔽)) : ProbComp _)] *
        ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] * ∑' ys, Pr[= ys | ($ᵗ (Fin μ → Y) : ProbComp _)] *
          ∑' v, Pr[= v | ($ᵗ 𝔽 : ProbComp 𝔽)] *
            Φ ylk ys (datS lp x σa v (lp.lk ylk) fun i => lp.ζ (ys i))) ≤
      (∑' lc, Pr[= lc | ($ᵗ (LCoin 𝔽 q μ κ (lp.tab.card + 2)) : ProbComp _)] *
        ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] * ∑' ys, Pr[= ys | ($ᵗ (Fin μ → Y) : ProbComp _)] *
          Φ ylk ys (datR Rg lp x w lc (lp.lk ylk) fun i => lp.ζ (ys i))) + εMask μ κ kF q 𝔽 := by
  classical
  set A : Y → (Fin μ → Y) → ℝ≥0∞ := fun ylk ys =>
    ∑' lc, Pr[= lc | ($ᵗ (LCoin 𝔽 q μ κ (lp.tab.card + 2)) : ProbComp _)] *
      Φ ylk ys (datR Rg lp x w lc (lp.lk ylk) fun i => lp.ζ (ys i)) with hAdef
  set Bv : Y → (Fin μ → Y) → ℝ≥0∞ := fun ylk ys =>
    ∑' σa, Pr[= σa | ($ᵗ (𝔽 × (Fin μ → Fin (lp.tab.card + 2) → 𝔽)) : ProbComp _)] *
      ∑' v, Pr[= v | ($ᵗ 𝔽 : ProbComp 𝔽)] * Φ ylk ys (datS lp x σa v (lp.lk ylk) fun i => lp.ζ (ys i))
    with hBdef
  set I : (Fin μ → Y) → ℝ≥0∞ := fun ys => if lp.hp.L.Good q (fun i => lp.ζ (ys i)) then 0 else 1
    with hIdef
  have hAB : ∀ ylk ys, A ylk ys ≤ Bv ylk ys + I ys ∧ Bv ylk ys ≤ A ylk ys + I ys := by
    intro ylk ys
    by_cases hg : lp.hp.L.Good q (fun i => lp.ζ (ys i))
    · have hEq : A ylk ys = Bv ylk ys := by
        simp only [hAdef, hBdef, probOutput_uniform_eq]
        rw [tsum_mul_comp, tsum_mul_bind, datR_law_eq Rg lp x w hR hα₀ h2 _ _ hg]
      simp [hIdef, hg, hEq]
    · have hA1 : A ylk ys ≤ 1 := tsum_prob_mul_le_one _ _ fun _ => hΦ _ _ _
      have hB1 : Bv ylk ys ≤ 1 := tsum_prob_mul_le_one _ _ fun _ =>
        tsum_prob_mul_le_one _ _ fun _ => hΦ _ _ _
      simp only [hIdef, hg, if_false]
      exact ⟨hA1.trans le_add_self, hB1.trans le_add_self⟩
  have hbad : ∑' ys, Pr[= ys | ($ᵗ (Fin μ → Y) : ProbComp _)] * I ys ≤ εMask μ κ kF q 𝔽 := by
    have hk : Module.finrank (ZMod q) 𝔽 = kF := by
      rw [Module.finrank_eq_card_basis lp.bF, Fintype.card_fin]
    calc ∑' ys, Pr[= ys | ($ᵗ (Fin μ → Y) : ProbComp _)] * I ys
        = Pr[fun ys : Fin μ → Y => ¬ lp.hp.L.Good q (fun i => lp.ζ (ys i)) |
            ($ᵗ (Fin μ → Y) : ProbComp _)] := by
          rw [probEvent_eq_tsum_ite]
          refine tsum_congr fun ys => ?_
          by_cases hg : lp.hp.L.Good q (fun i => lp.ζ (ys i)) <;> simp [hIdef, hg]
      _ = (PMF.uniformOfFintype (Fin μ → 𝔽)).toOuterMeasure {ζ | ¬ lp.hp.L.Good q ζ} := by
          rw [LNP22.probEvent_uniform, ← uniform_map_coord lp.ζ hζU, PMF.toOuterMeasure_map_apply]
          rfl
      _ ≤ ((μ - κ : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 + ((2 * q ^ (kF - 2) : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ κ :=
          lp.hp.L.prob_not_good_le hk
      _ ≤ εMask μ κ kF q 𝔽 := by
          unfold εMask
          gcongr
          exact_mod_cast Nat.sub_le μ κ
  have hreal : (∑' lc, Pr[= lc | ($ᵗ (LCoin 𝔽 q μ κ (lp.tab.card + 2)) : ProbComp _)] *
      ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] * ∑' ys, Pr[= ys | ($ᵗ (Fin μ → Y) : ProbComp _)] *
        Φ ylk ys (datR Rg lp x w lc (lp.lk ylk) fun i => lp.ζ (ys i))) =
      ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] * ∑' ys, Pr[= ys | ($ᵗ (Fin μ → Y) : ProbComp _)] *
        A ylk ys := tsum3_comm _ _ _ _
  have hsim : (∑' σa, Pr[= σa | ($ᵗ (𝔽 × (Fin μ → Fin (lp.tab.card + 2) → 𝔽)) : ProbComp _)] *
      ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] * ∑' ys, Pr[= ys | ($ᵗ (Fin μ → Y) : ProbComp _)] *
        ∑' v, Pr[= v | ($ᵗ 𝔽 : ProbComp 𝔽)] *
          Φ ylk ys (datS lp x σa v (lp.lk ylk) fun i => lp.ζ (ys i))) =
      ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] * ∑' ys, Pr[= ys | ($ᵗ (Fin μ → Y) : ProbComp _)] *
        Bv ylk ys := tsum3_comm _ _ _ _
  -- adding the bad `ζ` to one side
  have hstep : ∀ F G : Y → (Fin μ → Y) → ℝ≥0∞, (∀ ylk ys, F ylk ys ≤ G ylk ys + I ys) →
      ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] * ∑' ys, Pr[= ys | ($ᵗ (Fin μ → Y) : ProbComp _)] *
        F ylk ys ≤
      ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] * ∑' ys, Pr[= ys | ($ᵗ (Fin μ → Y) : ProbComp _)] *
        G ylk ys + εMask μ κ kF q 𝔽 := by
    intro F G hFG
    calc _ ≤ ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] *
          (∑' ys, Pr[= ys | ($ᵗ (Fin μ → Y) : ProbComp _)] * G ylk ys +
            ∑' ys, Pr[= ys | ($ᵗ (Fin μ → Y) : ProbComp _)] * I ys) :=
          ENNReal.tsum_le_tsum fun ylk => mul_le_mul' le_rfl (by
            rw [← ENNReal.tsum_add]
            exact ENNReal.tsum_le_tsum fun ys => by rw [← mul_add]; exact mul_le_mul' le_rfl (hFG _ _))
      _ = _ + ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] *
            ∑' ys, Pr[= ys | ($ᵗ (Fin μ → Y) : ProbComp _)] * I ys := by
          simp_rw [mul_add]; rw [ENNReal.tsum_add]
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          rw [ENNReal.tsum_mul_right]
          exact (mul_le_of_le_one_left' tsum_probOutput_le_one).trans hbad
  rw [hreal, hsim]
  exact ⟨hstep A Bv fun ylk ys => (hAB ylk ys).1, hstep Bv A fun ylk ys => (hAB ylk ys).2⟩

omit [Fintype Y] [Nonempty Y] [SampleableType Y] [NeZero d] [Algebra (ZMod q) R] [Fact q.Prime]
  [SampleableType TB] [SampleableType 𝔽] [SampleableType (LCoin 𝔽 q μ κ (lp.tab.card + 2))] in
/-- **The bad event** (`app:lookup-zk`, `Game_3 → Game_4`): a uniform `t_A` is in some point of a
cache with at most `Q₁` points with probability at most `Q₁/#𝔽`. -/
theorem prob_bad_le (henc : Function.Injective enc)
    (hTA : ∀ t : TA, Pr[= t | ($ᵗ TA : ProbComp TA)] ≤ (Fintype.card 𝔽 : ℝ≥0∞)⁻¹) (Q₁ : ℕ)
    (c₀ : (hSpec X Y).QueryCache) (L : List X) (hL : L.length ≤ Q₁)
    (hc : ∀ p, c₀ p ≠ none → p ∈ L) :
    Pr[fun tA => ∃ p, c₀ p ≠ none ∧ PtA lp enc tA p | ($ᵗ TA : ProbComp TA)] ≤
      Q₁ * (Fintype.card 𝔽 : ℝ≥0∞)⁻¹ := by
  classical
  calc _ ≤ Pr[fun tA => ∃ p ∈ L.toFinset, PtA lp enc tA p | ($ᵗ TA : ProbComp TA)] :=
        probEvent_mono fun tA _ ⟨p, hp, hpt⟩ => ⟨p, List.mem_toFinset.mpr (hc p hp), hpt⟩
    _ ≤ ∑ p ∈ L.toFinset, Pr[fun tA => PtA lp enc tA p | ($ᵗ TA : ProbComp TA)] :=
        probEvent_exists_finset_le_sum _ _ _
    _ ≤ ∑ _p ∈ L.toFinset, (Fintype.card 𝔽 : ℝ≥0∞)⁻¹ := Finset.sum_le_sum fun p _ => by
        by_cases h : ∃ a, enc a = p
        · obtain ⟨a₀, ha₀⟩ := h
          calc _ ≤ Pr[fun tA => tA = a₀.2.1 | ($ᵗ TA : ProbComp TA)] :=
                probEvent_mono fun tA _ ⟨a, ha, hat⟩ => by
                  obtain rfl := henc (ha.trans ha₀.symm)
                  exact hat.symm
            _ = Pr[= a₀.2.1 | ($ᵗ TA : ProbComp TA)] := probEvent_eq_eq_probOutput _ _
            _ ≤ _ := hTA _
        · refine le_trans (le_of_eq (probEvent_eq_zero fun tA _ ⟨a, ha, _⟩ => h ⟨a, ha⟩)) zero_le
    _ ≤ Q₁ * (Fintype.card 𝔽 : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast (List.toFinset_card_le L).trans hL

/-- Averages of `f + c + g` split. -/
theorem tsum_pr_add_le {α : Type} (m : ProbComp α) (f g : α → ℝ≥0∞) (c : ℝ≥0∞) :
    ∑' a, Pr[= a | m] * (f a + c + g a) ≤
      ∑' a, Pr[= a | m] * f a + c + ∑' a, Pr[= a | m] * g a := by
  simp_rw [mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_right]
  exact add_le_add (add_le_add le_rfl (mul_le_of_le_one_left' tsum_probOutput_le_one)) le_rfl

omit [SampleableType TB] in
/-- **One prefix** (`Game_2 → Game_4`): after `𝒜`'s first stage, from its cache with at most `Q₁`
points, the real continuation (uniform `(t_A, t_B)`, the honest lookup rounds, LNP22's simulator,
`𝒜`'s guess) and the simulated one are `ε_mask + Q₁/#𝔽`-close. -/
theorem prefix_close [DecidableEq 𝔽] [SampleableType TB] (henc : Function.Injective enc)
    (hTA : ∀ t : TA, Pr[= t | ($ᵗ TA : ProbComp TA)] ≤ (Fintype.card 𝔽 : ℝ≥0∞)⁻¹)
    (hα₀ : lp.hp.α₀ ∈ lp.tab) (h2 : (2 : 𝔽) ≠ 0)
    (hζU : (PMF.uniformOfFintype Y).map lp.ζ = PMF.uniformOfFintype 𝔽)
    (sim : Sim PP TA TB (LNP22.Stmt R d κA m nr (n + n') s k N₀ (M + (kF + kF)) K) Pi X Y STape)
    (B : CALLA.ZKAdv PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) ((Fin m → R) × (Fin n → R))
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y)
    (pp : PP) (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) (w : (Fin m → R) × (Fin n → R))
    (hR : RelLU Rg 1 (x.luOf lp.tab) w.1 w.2) (st : B.St) (r : STape)
    (c₀ : (hSpec X Y).QueryCache) (Q₁ : ℕ) (L : List X) (hL : L.length ≤ Q₁)
    (hc : ∀ p, c₀ p ≠ none → p ∈ L) :
    (∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] *
        ∑' lc, Pr[= lc | ($ᵗ (LCoin 𝔽 q μ κ (lp.tab.card + 2)) : ProbComp _)] *
          ∑' tB, Pr[= tB | ($ᵗ TB : ProbComp TB)] * Pr[= true | (do
            let c ← runRO (luChC Rg lp enc ((x, w), lc) tA tB)
            let πi ← sim.simP pp (tA, tB, c.1) r
            runRO (B.guess st (luMk lp tA tB c.2 πi))).run' c₀]) ≤
      (∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] * ∑' tB, Pr[= tB | ($ᵗ TB : ProbComp TB)] *
        Pr[= true | (luSimRest Rg lp enc sim pp x r tA tB >>= fun π =>
          runRO (B.guess st π)).run' c₀]) + (εMask μ κ kF q 𝔽 + Q₁ * (Fintype.card 𝔽 : ℝ≥0∞)⁻¹) ∧
    (∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] * ∑' tB, Pr[= tB | ($ᵗ TB : ProbComp TB)] *
        Pr[= true | (luSimRest Rg lp enc sim pp x r tA tB >>= fun π =>
          runRO (B.guess st π)).run' c₀]) ≤
      (∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] *
        ∑' lc, Pr[= lc | ($ᵗ (LCoin 𝔽 q μ κ (lp.tab.card + 2)) : ProbComp _)] *
          ∑' tB, Pr[= tB | ($ᵗ TB : ProbComp TB)] * Pr[= true | (do
            let c ← runRO (luChC Rg lp enc ((x, w), lc) tA tB)
            let πi ← sim.simP pp (tA, tB, c.1) r
            runRO (B.guess st (luMk lp tA tB c.2 πi))).run' c₀]) +
        (εMask μ κ kF q 𝔽 + Q₁ * (Fintype.card 𝔽 : ℝ≥0∞)⁻¹) := by
  classical
  set ε := εMask μ κ kF q 𝔽
  set bad : TA → ℝ≥0∞ := fun tA => if ∃ p, c₀ p ≠ none ∧ PtA lp enc tA p then 1 else 0 with hbad
  set Rt : TA → TB → LCoin 𝔽 q μ κ (lp.tab.card + 2) → ℝ≥0∞ := fun tA tB lc =>
    Pr[= true | (do
      let c ← runRO (luChC Rg lp enc ((x, w), lc) tA tB)
      let πi ← sim.simP pp (tA, tB, c.1) r
      runRO (B.guess st (luMk lp tA tB c.2 πi))).run' c₀] with hRt
  set St : TA → TB → ℝ≥0∞ := fun tA tB =>
    Pr[= true | (luSimRest Rg lp enc sim pp x r tA tB >>= fun π => runRO (B.guess st π)).run' c₀]
    with hSt
  set Rv : TA → ℝ≥0∞ := fun tA =>
    ∑' lc, Pr[= lc | ($ᵗ (LCoin 𝔽 q μ κ (lp.tab.card + 2)) : ProbComp _)] *
      ∑' tB, Pr[= tB | ($ᵗ TB : ProbComp TB)] * Rt tA tB lc with hRv
  set Sv : TA → ℝ≥0∞ := fun tA => ∑' tB, Pr[= tB | ($ᵗ TB : ProbComp TB)] * St tA tB with hSv
  have hR1 : ∀ tA, Rv tA ≤ 1 := fun tA => tsum_prob_mul_le_one _ _ fun _ =>
    tsum_prob_mul_le_one _ _ fun _ => probOutput_le_one
  have hS1 : ∀ tA, Sv tA ≤ 1 := fun tA => tsum_prob_mul_le_one _ _ fun _ => probOutput_le_one
  have hper : ∀ tA, Rv tA ≤ Sv tA + ε + bad tA ∧ Sv tA ≤ Rv tA + ε + bad tA := by
    intro tA
    by_cases hb : ∃ p, c₀ p ≠ none ∧ PtA lp enc tA p
    · simp only [hbad, hb, if_true]
      exact ⟨(hR1 tA).trans le_add_self, (hS1 tA).trans le_add_self⟩
    have hgood : ∀ p, c₀ p ≠ none → ¬ PtA lp enc tA p := fun p hp hpt => hb ⟨p, hp, hpt⟩
    simp only [hbad, hb, if_false, add_zero]
    have hswap : Rv tA = ∑' tB, Pr[= tB | ($ᵗ TB : ProbComp TB)] *
        ∑' lc, Pr[= lc | ($ᵗ (LCoin 𝔽 q μ κ (lp.tab.card + 2)) : ProbComp _)] * Rt tA tB lc := by
      simp only [hRv]
      simp_rw [← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun tB => tsum_congr fun lc => by ring
    have hcl := fun tB => tails_close Rg lp x w hR hα₀ h2 hζU
      (fun ylk ys dat => tailΨ Rg lp sim B pp x st r tA tB dat (datCache lp enc x tA tB c₀ dat ylk ys))
      (fun _ _ _ => probOutput_le_one)
    have hRt' : ∀ tB, ∑' lc, Pr[= lc | ($ᵗ (LCoin 𝔽 q μ κ (lp.tab.card + 2)) : ProbComp _)] *
        Rt tA tB lc = ∑' lc, Pr[= lc | ($ᵗ (LCoin 𝔽 q μ κ (lp.tab.card + 2)) : ProbComp _)] *
          ∑' ylk, Pr[= ylk | ($ᵗ Y : ProbComp Y)] * ∑' ys, Pr[= ys | ($ᵗ (Fin μ → Y) : ProbComp _)] *
            tailΨ Rg lp sim B pp x st r tA tB (datR Rg lp x w lc (lp.lk ylk) fun i => lp.ζ (ys i))
              (datCache lp enc x tA tB c₀ (datR Rg lp x w lc (lp.lk ylk) fun i => lp.ζ (ys i))
                ylk ys) := fun tB =>
      tsum_congr fun lc => congrArg _ (realTail_eq Rg lp enc henc sim B pp x w st r tA tB c₀ hgood lc)
    have hSt' : ∀ tB, St tA tB = _ := fun tB => simTail_eq Rg lp enc henc sim B pp x st r tA tB c₀ hgood
    rw [hswap, hSv]
    constructor
    · calc _ ≤ ∑' tB, Pr[= tB | ($ᵗ TB : ProbComp TB)] * (St tA tB + ε) :=
            ENNReal.tsum_le_tsum fun tB => mul_le_mul' le_rfl (by rw [hRt', hSt']; exact (hcl tB).1)
        _ ≤ _ := by
            simp_rw [mul_add]
            rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
            exact add_le_add le_rfl (mul_le_of_le_one_left' tsum_probOutput_le_one)
    · calc _ ≤ ∑' tB, Pr[= tB | ($ᵗ TB : ProbComp TB)] *
            (∑' lc, Pr[= lc | ($ᵗ (LCoin 𝔽 q μ κ (lp.tab.card + 2)) : ProbComp _)] * Rt tA tB lc + ε) :=
            ENNReal.tsum_le_tsum fun tB => mul_le_mul' le_rfl (by rw [hRt', hSt']; exact (hcl tB).2)
        _ ≤ _ := by
            simp_rw [mul_add]
            rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
            exact add_le_add le_rfl (mul_le_of_le_one_left' tsum_probOutput_le_one)
  have hbadsum : ∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] * bad tA ≤ Q₁ * (Fintype.card 𝔽 : ℝ≥0∞)⁻¹ := by
    refine le_trans (le_of_eq ?_) (prob_bad_le lp enc henc hTA Q₁ c₀ L hL hc)
    rw [probEvent_eq_tsum_ite]
    refine tsum_congr fun tA => ?_
    by_cases hb : ∃ p, c₀ p ≠ none ∧ PtA lp enc tA p <;> simp [hbad, hb]
  constructor
  · calc _ ≤ ∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] * (Sv tA + ε + bad tA) :=
          ENNReal.tsum_le_tsum fun tA => mul_le_mul' le_rfl (hper tA).1
      _ ≤ _ := (tsum_pr_add_le _ _ _ _).trans (by rw [add_assoc]; exact add_le_add le_rfl (add_le_add le_rfl hbadsum))
  · calc _ ≤ ∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] * (Rv tA + ε + bad tA) :=
          ENNReal.tsum_le_tsum fun tA => mul_le_mul' le_rfl (hper tA).2
      _ ≤ _ := (tsum_pr_add_le _ _ _ _).trans (by rw [add_assoc]; exact add_le_add le_rfl (add_le_add le_rfl hbadsum))

omit [Fintype 𝔽] [Fintype Y] [Nonempty Y] in
open Classical in
/-- **The hiding game with uniform commitments** (`Game_2`), unfolded: `Setup`, `𝒜`'s first stage,
then, for an honest pair, uniform `t_A`, the lookup coins, uniform `t_B`, and the real continuation. -/
theorem hide_true_eq (setup : ProbComp PP)
    (fam : PP → LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J → Prop)
    (sim : Sim PP TA TB (LNP22.Stmt R d κA m nr (n + n') s k N₀ (M + (kF + kF)) K) Pi X Y STape)
    (B : CALLA.ZKAdv PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) ((Fin m → R) × (Fin n → R))
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y) (t : Tape) (r : STape) :
    Pr[= true | cp.hideGame setup (luHideRed Rg lp enc fam sim B) true (t, r)] =
      ∑' pp, Pr[= pp | setup] * ∑' oc, Pr[= oc | (runRO (B.choose pp)).run ∅] *
        ∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] *
          ∑' lc, Pr[= lc | ($ᵗ (LCoin 𝔽 q μ κ (lp.tab.card + 2)) : ProbComp _)] *
            ∑' tB, Pr[= tB | ($ᵗ TB : ProbComp TB)] *
              (if LuHonest Rg lp fam pp oc.1.1 oc.1.2.1 then Pr[= true | (do
                let c ← runRO (luChC Rg lp enc ((oc.1.1, oc.1.2.1), lc) tA tB)
                let πi ← sim.simP pp (tA, tB, c.1) r
                runRO (B.guess oc.1.2.2 (luMk lp tA tB c.2 πi))).run' oc.2] else 0) := by
  simp only [CPArg.hideGame, game, luHideRed, if_true]
  rw [StateT.run'_eq, StateT.run_bind]
  rw [show StateT.run (liftM setup : RO X Y PP) ∅ = setup >>= fun pp => pure (pp, ∅) from rfl]
  simp only [bind_assoc, pure_bind, map_bind, StateT.run_bind]
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun pp => congrArg _ ?_
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun oc => congrArg _ ?_
  simp only [StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun tA => congrArg _ ?_
  simp only [luChB, runRO_bind, StateT.run_bind, bind_assoc]
  rw [show (liftM ($ᵗ (LCoin 𝔽 q μ κ (lp.tab.card + 2))) : OracleComp (spec X Y) _) =
    liftComp ($ᵗ (LCoin 𝔽 q μ κ (lp.tab.card + 2))) (spec X Y) from rfl, runRO_liftComp]
  simp only [bind_map_left, runRO_pure, StateT.run_pure, pure_bind]
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun lc => congrArg _ ?_
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun tB => congrArg _ ?_
  split_ifs with h
  · rfl
  · simp

omit [Fintype 𝔽] [Fintype Y] [Nonempty Y] in
open Classical in
/-- **The simulated game** (`Game_4`), unfolded: `Setup`, `𝒜`'s first stage, then, for an honest
pair, uniform `(t_A, t_B)` and `luSimRest` before `𝒜`'s guess. -/
theorem sim_eq (setup : ProbComp PP) (γ : ℝ)
    (hγ : 1 ≤ γ) (fam : PP → LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J → Prop)
    (sim : Sim PP TA TB (LNP22.Stmt R d κA m nr (n + n') s k N₀ (M + (kF + kF)) K) Pi X Y STape)
    (B : CALLA.ZKAdv PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) ((Fin m → R) × (Fin n → R))
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y) (r : STape) :
    Pr[= true | zkGameSimT setup (luArg Rg lp cp enc γ hγ fam) (luSim Rg lp enc sim) B r] =
      ∑' pp, Pr[= pp | setup] * ∑' oc, Pr[= oc | (runRO (B.choose pp)).run ∅] *
        (if LuHonest Rg lp fam pp oc.1.1 oc.1.2.1 then
          ∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] * ∑' tB, Pr[= tB | ($ᵗ TB : ProbComp TB)] *
            Pr[= true | (luSimRest Rg lp enc sim pp oc.1.1 r tA tB >>= fun π =>
              runRO (B.guess oc.1.2.2 π)).run' oc.2]
        else 0) := by
  simp only [zkGameSimT, game]
  rw [StateT.run'_eq, StateT.run_bind]
  rw [show StateT.run (liftM setup : RO X Y PP) ∅ = setup >>= fun pp => pure (pp, ∅) from rfl]
  simp only [bind_assoc, pure_bind, map_bind, StateT.run_bind]
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun pp => congrArg _ ?_
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun oc => congrArg _ ?_
  by_cases h : LuHonest Rg lp fam pp oc.1.1 oc.1.2.1
  · have h' : (luArg Rg lp cp enc γ hγ fam).Rh pp oc.1.1 oc.1.2.1 := h
    rw [if_pos h', if_pos h]
    simp only [luSim, bind_assoc, StateT.run_bind, StateT.run_monadLift, monadLift_self, pure_bind,
      map_bind]
    rw [probOutput_bind_eq_tsum]
    refine tsum_congr fun tA => congrArg _ ?_
    rw [probOutput_bind_eq_tsum]
    refine tsum_congr fun tB => congrArg _ ?_
    rw [StateT.run'_eq, StateT.run_bind, map_bind]
  · have h' : ¬ (luArg Rg lp cp enc γ hγ fam).Rh pp oc.1.1 oc.1.2.1 := h
    rw [if_neg h', if_neg h]
    simp

omit [Fintype Y] [Nonempty Y] [Fintype 𝔽] [SampleableType 𝔽] in
/-- The coin stage of the honest prover runs without touching the cache. -/
theorem luChB_run (σ : LuSt R 𝔽 q d κA m nr n n' s k N₀ M K N J μ κ (lp.tab.card + 2))
    (c₀ : (hSpec X Y).QueryCache) :
    (runRO (luChB Rg lp (X := X) (Y := Y) σ)).run c₀ =
      (fun lc => ((Fin.append σ.1.2.2 (writeE Rg lp.bF lp.hp lc.1 lc.2.1 lc.2.2), (σ.1, lc)), c₀)) <$>
        ($ᵗ (LCoin 𝔽 q μ κ (lp.tab.card + 2)) : ProbComp _) := by
  simp only [luChB, runRO_bind, StateT.run_bind]
  rw [show (liftM ($ᵗ (LCoin 𝔽 q μ κ (lp.tab.card + 2))) : OracleComp (spec X Y) _) =
    liftComp ($ᵗ (LCoin 𝔽 q μ κ (lp.tab.card + 2))) (spec X Y) from rfl, runRO_liftComp]
  simp [runRO_pure, StateT.run_pure, map_eq_bind_pure_comp]

/-- A computation all of whose branches output `true` with probability `0`. -/
theorem probOutput_bind_eq_zero {α : Type} (m : ProbComp α) (f : α → ProbComp Bool)
    (h : ∀ a ∈ support m, Pr[= true | f a] = 0) : Pr[= true | m >>= f] = 0 := by
  rw [probOutput_bind_eq_tsum]
  refine ENNReal.tsum_eq_zero.mpr fun a => ?_
  by_cases ha : a ∈ support m
  · rw [h a ha, mul_zero]
  · rw [probOutput_eq_zero_of_not_mem_support ha, zero_mul]

omit [Fintype Y] [Nonempty Y] [SampleableType TA] [SampleableType TB] [Fintype 𝔽] [SampleableType 𝔽]
  [SampleableType (LCoin 𝔽 q μ κ (lp.tab.card + 2))] in
/-- **The honest lookup rounds give an honest triple of LNP22** (as in `CP.lookup_complete`). -/
theorem cpRh_of_honest (setup : ProbComp PP)
    (fam : PP → LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J → Prop)
    (hRh : ∀ pp ∈ support setup, ∀ (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (w : (Fin m → R) × (Fin n → R)) (e : Fin n' → R) (ζ : Fin μ → 𝔽) (v g : 𝔽), fam pp x →
      RelLU Rg 1 (x.luOf lp.tab) w.1 w.2 →
      LNP22.Rel Rg 1 (x0' Rg lp.bF lp.hp (x.luOf lp.tab) x.pp' ζ v g) w.1 (Fin.append w.2 e) →
      cp.Rh pp w.1 (Fin.append w.2 e) (x0' Rg lp.bF lp.hp (x.luOf lp.tab) x.pp' ζ v g))
    (hα₀ : lp.hp.α₀ ∈ lp.tab) (pp : PP) (hpp : pp ∈ support setup)
    (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
    (w : (Fin m → R) × (Fin n → R)) (hon : LuHonest Rg lp fam pp x w)
    (lc : LCoin 𝔽 q μ κ (lp.tab.card + 2)) (tA : TA) (tB : TB) (c₀ : (hSpec X Y).QueryCache)
    (z) (hz : z ∈ support ((runRO (luChC Rg lp enc ((x, w), lc) tA tB)).run c₀)) :
    cp.Rh pp w.1 (Fin.append w.2 (writeE Rg lp.bF lp.hp lc.1 lc.2.1 lc.2.2)) z.1.1 := by
  obtain ⟨-, yl, sc, ζ, hz1, -⟩ := luChC_cache Rg lp enc _ tA tB c₀ hz
  rw [hz1]
  exact hRh pp hpp x w _ ζ _ _ hon.1 hon.2
    (hyper_complete Rg lp.bF (x.luOf lp.tab) lp.hp x.pp' w.1 w.2 hon.2
      hα₀ lc.1 lc.2.1 lc.2.2 (lp.lk yl).1 (lp.lk yl).2.1 (lp.lk yl).2.2 ζ).2.2

omit [SampleableType TA] [SampleableType TB] [Fintype 𝔽] [Fintype Y] [Nonempty Y] in
open Classical in
/-- **`Game_0` is LNP22's real game** for `luZKRed` (`fig:zk-hybrids`). -/
theorem real_eq_cpFalse (setup : ProbComp PP)
    (γ : ℝ) (hγ : 1 ≤ γ) (fam : PP → LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J → Prop)
    (sim : Sim PP TA TB (LNP22.Stmt R d κA m nr (n + n') s k N₀ (M + (kF + kF)) K) Pi X Y STape)
    (hRh : ∀ pp ∈ support setup, ∀ (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (w : (Fin m → R) × (Fin n → R)) (e : Fin n' → R) (ζ : Fin μ → 𝔽) (v g : 𝔽), fam pp x →
      RelLU Rg 1 (x.luOf lp.tab) w.1 w.2 →
      LNP22.Rel Rg 1 (x0' Rg lp.bF lp.hp (x.luOf lp.tab) x.pp' ζ v g) w.1 (Fin.append w.2 e) →
      cp.Rh pp w.1 (Fin.append w.2 e) (x0' Rg lp.bF lp.hp (x.luOf lp.tab) x.pp' ζ v g))
    (hα₀ : lp.hp.α₀ ∈ lp.tab)
    (B : CALLA.ZKAdv PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) ((Fin m → R) × (Fin n → R))
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y) (t : Tape) (s₀ : STape) :
    Pr[= true | zkGameRealT setup (luArg Rg lp cp enc γ hγ fam) B t] =
      Pr[= true | cp.zkGame setup sim (luZKRed Rg lp enc fam B) false (t, s₀)] := by
  simp only [zkGameRealT, CPArg.zkGame, game, luZKRed]
  rw [StateT.run'_eq, StateT.run_bind, StateT.run'_eq, StateT.run_bind]
  rw [show StateT.run (liftM setup : RO X Y PP) ∅ = setup >>= fun pp => pure (pp, ∅) from rfl]
  simp only [bind_assoc, pure_bind, map_bind, StateT.run_bind]
  refine probOutput_bind_congr fun pp hpp => ?_
  simp only [runRO_bind, runRO_pure, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
  refine probOutput_bind_congr fun oc hoc => ?_
  simp only [luChB_run, bind_map_left]
  by_cases h : LuHonest Rg lp fam pp oc.1.1 oc.1.2.1
  · have h' : (luArg Rg lp cp enc γ hγ fam).Rh pp oc.1.1 oc.1.2.1 := h
    rw [if_pos h']
    simp only [luArg, luProve, runRO_bind, runRO_pure, StateT.run_bind, bind_assoc,
      pure_bind, map_bind, luChB_run, bind_map_left]
    refine probOutput_bind_congr fun lc _ => ?_
    refine probOutput_bind_congr fun cc hcc => ?_
    rw [if_pos (cpRh_of_honest Rg lp cp enc setup fam hRh hα₀ pp hpp oc.1.1 oc.1.2.1 h lc _ _ _ cc
      hcc),
      if_neg (by decide)]
    simp only [h, if_true, StateT.run_bind, map_bind]
    rfl
  · have h' : ¬ (luArg Rg lp cp enc γ hγ fam).Rh pp oc.1.1 oc.1.2.1 := h
    rw [if_neg h']
    simp only [StateT.run_pure, map_pure, probOutput_pure, Bool.true_eq_false, if_false]
    symm
    refine probOutput_bind_eq_zero _ _ fun lc _ => probOutput_bind_eq_zero _ _ fun cc _ => ?_
    simp only [h, if_false, runRO_pure]
    split_ifs
    all_goals simp [StateT.run_pure]

omit [Fintype 𝔽] [Fintype Y] [Nonempty Y] in
open Classical in
/-- **`Game_1` is the hiding game with real commitments** for `luHideRed`: LNP22's simulated game
uses the prover's tape only through `(t_A, t_B)`. -/
theorem cpTrue_eq_hideFalse (setup : ProbComp PP)
    (fam : PP → LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J → Prop)
    (sim : Sim PP TA TB (LNP22.Stmt R d κA m nr (n + n') s k N₀ (M + (kF + kF)) K) Pi X Y STape)
    (hRh : ∀ pp ∈ support setup, ∀ (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (w : (Fin m → R) × (Fin n → R)) (e : Fin n' → R) (ζ : Fin μ → 𝔽) (v g : 𝔽), fam pp x →
      RelLU Rg 1 (x.luOf lp.tab) w.1 w.2 →
      LNP22.Rel Rg 1 (x0' Rg lp.bF lp.hp (x.luOf lp.tab) x.pp' ζ v g) w.1 (Fin.append w.2 e) →
      cp.Rh pp w.1 (Fin.append w.2 e) (x0' Rg lp.bF lp.hp (x.luOf lp.tab) x.pp' ζ v g))
    (hα₀ : lp.hp.α₀ ∈ lp.tab)
    (B : CALLA.ZKAdv PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) ((Fin m → R) × (Fin n → R))
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y) (t : Tape) (r : STape) :
    Pr[= true | cp.zkGame setup sim (luZKRed Rg lp enc fam B) true (t, r)] =
      Pr[= true | cp.hideGame setup (luHideRed Rg lp enc fam sim B) false (t, r)] := by
  simp only [CPArg.zkGame, CPArg.hideGame, game, luZKRed, luHideRed, if_true, Bool.false_eq_true,
    if_false]
  rw [StateT.run'_eq, StateT.run_bind, StateT.run'_eq, StateT.run_bind]
  rw [show StateT.run (liftM setup : RO X Y PP) ∅ = setup >>= fun pp => pure (pp, ∅) from rfl]
  simp only [bind_assoc, pure_bind, map_bind, StateT.run_bind]
  refine probOutput_bind_congr fun pp hpp => ?_
  simp only [runRO_bind, runRO_pure, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
  refine probOutput_bind_congr fun oc hoc => ?_
  simp only [luChB_run, bind_map_left]
  refine probOutput_bind_congr fun lc _ => ?_
  by_cases h : LuHonest Rg lp fam pp oc.1.1 oc.1.2.1
  · rw [if_pos h]
    simp only [StateT.run_bind, map_bind]
    refine probOutput_bind_congr fun cc hcc => ?_
    rw [if_pos (cpRh_of_honest Rg lp cp enc setup fam hRh hα₀ pp hpp oc.1.1 oc.1.2.1 h lc _ _ _ cc
      hcc)]
    simp only [h, if_true, StateT.run_bind, map_bind]
  · rw [if_neg h]
    simp only [StateT.run_pure, map_pure, probOutput_pure, Bool.true_eq_false, if_false]
    refine probOutput_bind_eq_zero _ _ fun cc _ => ?_
    simp only [h, if_false, runRO_pure]
    split_ifs
    all_goals simp [StateT.run_pure]

/-- Averages of `f + c` split. -/
theorem tsum_pr_add_const_le {α : Type} (m : ProbComp α) (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    ∑' a, Pr[= a | m] * (f a + c) ≤ ∑' a, Pr[= a | m] * f a + c := by
  simp_rw [mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
  exact add_le_add le_rfl (mul_le_of_le_one_left' tsum_probOutput_le_one)

/-- **`Game_2` and `Game_4` at one simulator tape** are `ε_mask + Q₁/#𝔽`-close. -/
theorem hide_sim_close [DecidableEq 𝔽] (setup : ProbComp PP) (γ : ℝ) (hγ : 1 ≤ γ)
    (fam : PP → LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J → Prop)
    (sim : Sim PP TA TB (LNP22.Stmt R d κA m nr (n + n') s k N₀ (M + (kF + kF)) K) Pi X Y STape)
    (henc : Function.Injective enc)
    (hTA : ∀ t : TA, Pr[= t | ($ᵗ TA : ProbComp TA)] ≤ (Fintype.card 𝔽 : ℝ≥0∞)⁻¹)
    (hα₀ : lp.hp.α₀ ∈ lp.tab) (h2 : (2 : 𝔽) ≠ 0)
    (hζU : (PMF.uniformOfFintype Y).map lp.ζ = PMF.uniformOfFintype 𝔽)
    (B : CALLA.ZKAdv PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) ((Fin m → R) × (Fin n → R))
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y)
    (Q₁ : ℕ) (hQ₁ : ∀ pp, IsQueryBoundP (B.choose pp) IsHQuery Q₁) (t : Tape) (r : STape) :
    Pr[= true | cp.hideGame setup (luHideRed Rg lp enc fam sim B) true (t, r)] ≤
        Pr[= true | zkGameSimT setup (luArg Rg lp cp enc γ hγ fam) (luSim Rg lp enc sim) B r] +
          (εMask μ κ kF q 𝔽 + Q₁ * (Fintype.card 𝔽 : ℝ≥0∞)⁻¹) ∧
      Pr[= true | zkGameSimT setup (luArg Rg lp cp enc γ hγ fam) (luSim Rg lp enc sim) B r] ≤
        Pr[= true | cp.hideGame setup (luHideRed Rg lp enc fam sim B) true (t, r)] +
          (εMask μ κ kF q 𝔽 + Q₁ * (Fintype.card 𝔽 : ℝ≥0∞)⁻¹) := by
  classical
  rw [hide_true_eq Rg lp cp enc setup fam sim B t r, sim_eq Rg lp cp enc setup γ hγ fam sim B r]
  set δ := εMask μ κ kF q 𝔽 + Q₁ * (Fintype.card 𝔽 : ℝ≥0∞)⁻¹
  have hpre : ∀ pp, ∀ oc ∈ support ((runRO (B.choose pp)).run ∅),
      (∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] *
          ∑' lc, Pr[= lc | ($ᵗ (LCoin 𝔽 q μ κ (lp.tab.card + 2)) : ProbComp _)] *
            ∑' tB, Pr[= tB | ($ᵗ TB : ProbComp TB)] *
              (if LuHonest Rg lp fam pp oc.1.1 oc.1.2.1 then Pr[= true | (do
                let c ← runRO (luChC Rg lp enc ((oc.1.1, oc.1.2.1), lc) tA tB)
                let πi ← sim.simP pp (tA, tB, c.1) r
                runRO (B.guess oc.1.2.2 (luMk lp tA tB c.2 πi))).run' oc.2] else 0)) ≤
        (if LuHonest Rg lp fam pp oc.1.1 oc.1.2.1 then
          ∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] * ∑' tB, Pr[= tB | ($ᵗ TB : ProbComp TB)] *
            Pr[= true | (luSimRest Rg lp enc sim pp oc.1.1 r tA tB >>= fun π =>
              runRO (B.guess oc.1.2.2 π)).run' oc.2]
        else 0) + δ ∧
      (if LuHonest Rg lp fam pp oc.1.1 oc.1.2.1 then
          ∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] * ∑' tB, Pr[= tB | ($ᵗ TB : ProbComp TB)] *
            Pr[= true | (luSimRest Rg lp enc sim pp oc.1.1 r tA tB >>= fun π =>
              runRO (B.guess oc.1.2.2 π)).run' oc.2]
        else 0) ≤
      (∑' tA, Pr[= tA | ($ᵗ TA : ProbComp TA)] *
          ∑' lc, Pr[= lc | ($ᵗ (LCoin 𝔽 q μ κ (lp.tab.card + 2)) : ProbComp _)] *
            ∑' tB, Pr[= tB | ($ᵗ TB : ProbComp TB)] *
              (if LuHonest Rg lp fam pp oc.1.1 oc.1.2.1 then Pr[= true | (do
                let c ← runRO (luChC Rg lp enc ((oc.1.1, oc.1.2.1), lc) tA tB)
                let πi ← sim.simP pp (tA, tB, c.1) r
                runRO (B.guess oc.1.2.2 (luMk lp tA tB c.2 πi))).run' oc.2] else 0)) + δ := by
    intro pp oc hoc
    by_cases h : LuHonest Rg lp fam pp oc.1.1 oc.1.2.1
    · simp only [h, if_true]
      obtain ⟨L, hL, hLp⟩ := runRO_cache_list (B.choose pp) Q₁ (hQ₁ pp) ∅ oc hoc
      exact prefix_close Rg lp enc henc hTA hα₀ h2 hζU sim B pp oc.1.1 oc.1.2.1 h.2 oc.1.2.2 r oc.2 Q₁
        L hL fun p hp => (hLp p hp).resolve_left (by simp)
    · simp [h]
  have hsum : ∀ (F G : PP → _ → ℝ≥0∞), (∀ pp, ∀ oc ∈ support ((runRO (B.choose pp)).run ∅),
      F pp oc ≤ G pp oc + δ) →
      ∑' pp, Pr[= pp | setup] * ∑' oc, Pr[= oc | (runRO (B.choose pp)).run ∅] * F pp oc ≤
        ∑' pp, Pr[= pp | setup] * ∑' oc, Pr[= oc | (runRO (B.choose pp)).run ∅] * G pp oc + δ := by
    intro F G hFG
    refine le_trans (ENNReal.tsum_le_tsum fun pp => mul_le_mul' le_rfl ?_)
      (tsum_pr_add_const_le setup _ δ)
    refine le_trans (ENNReal.tsum_le_tsum fun oc => ?_) (tsum_pr_add_const_le _ _ δ)
    by_cases hoc : oc ∈ support ((runRO (B.choose pp)).run ∅)
    · exact mul_le_mul' le_rfl (hFG pp oc hoc)
    · simp [probOutput_eq_zero_of_not_mem_support hoc]
  exact ⟨hsum _ _ fun pp oc hoc => (hpre pp oc hoc).1, hsum _ _ fun pp oc hoc => (hpre pp oc hoc).2⟩

end Tails

end Defs

section Thm

variable {X Y : Type} [DecidableEq X] [SampleableType Y] [Fintype Y] [Nonempty Y]
  {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽] [Algebra (ZMod q) 𝔽]
  [Fact q.Prime] {kF : ℕ}
  {μ κ N n' κA m nr n s k N₀ M K J : ℕ}
  {PP Wit' TA TB Pi Tape S₁ S₂ STape : Type} [SampleableType TA] [SampleableType TB]
  (lp : LuParams Y 𝔽 q d μ κ N n' kF J)
  (cp : LuCP R d κA m nr n n' s k N₀ M K kF PP Wit' TA TB Pi X Y Tape S₁ S₂)
  (enc : LuIn (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) TA TB 𝔽 μ (lp.tab.card + 2) J → X)
  [SampleableType (LCoin 𝔽 q μ κ (lp.tab.card + 2))]

/-- **Zero-knowledge of the lookup argument** (`thm:lookup`): against an adversary whose first
stage makes at most `Q₁` queries to `H`, the simulation advantage of `luSim` is at most
`Adv_LNP22 + Adv_MLWE + ε_mask + Q₁/#𝔽`, where `Adv_LNP22 = cp.zkAdv` of `luZKRed` and
`Adv_MLWE = cp.hideAdv` of `luHideRed`.
- The honest triples of LNP22 contain those of the lookup argument (`hRh`, as for completeness).
- `enc` is injective; `ζ_j`'s decoder is uniform (`hζU`); `2 ≠ 0` in `𝔽`; `α₀ ∈ 𝒯`.
- A uniform `t_A` takes each value with probability at most `1/#𝔽` (`hTA`). -/
theorem lookup_zk (setup : ProbComp PP) (γ : ℝ) (hγ : 1 ≤ γ)
    (fam : PP → LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J → Prop)
    (sim : Sim PP TA TB (LNP22.Stmt R d κA m nr (n + n') s k N₀ (M + (kF + kF)) K) Pi X Y STape)
    (hRh : ∀ pp ∈ support setup, ∀ (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
      (w : (Fin m → R) × (Fin n → R)) (e : Fin n' → R) (ζ : Fin μ → 𝔽) (v g : 𝔽), fam pp x →
      RelLU Rg 1 (x.luOf lp.tab) w.1 w.2 →
      LNP22.Rel Rg 1 (x0' Rg lp.bF lp.hp (x.luOf lp.tab) x.pp' ζ v g) w.1 (Fin.append w.2 e) →
      cp.Rh pp w.1 (Fin.append w.2 e) (x0' Rg lp.bF lp.hp (x.luOf lp.tab) x.pp' ζ v g))
    (hα₀ : lp.hp.α₀ ∈ lp.tab) (h2 : (2 : 𝔽) ≠ 0) (henc : Function.Injective enc)
    (hζU : (PMF.uniformOfFintype Y).map lp.ζ = PMF.uniformOfFintype 𝔽)
    (hTA : ∀ t : TA, Pr[= t | ($ᵗ TA : ProbComp TA)] ≤ (Fintype.card 𝔽 : ℝ≥0∞)⁻¹)
    (B : CALLA.ZKAdv PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) ((Fin m → R) × (Fin n → R))
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y)
    (Q₁ : ℕ) (hQ₁ : ∀ pp, IsQueryBoundP (B.choose pp) IsHQuery Q₁) :
    zkAdvT setup (luArg Rg lp cp enc γ hγ fam) sim.tapeD (luSim Rg lp enc sim) B ≤
      cp.zkAdv setup sim (luZKRed Rg lp enc fam B) + cp.hideAdv setup (luHideRed Rg lp enc fam sim B) +
        (εMask μ κ kF q 𝔽).toReal + Q₁ / Fintype.card 𝔽 := by
  classical
  set δ := εMask μ κ kF q 𝔽 + Q₁ * (Fintype.card 𝔽 : ℝ≥0∞)⁻¹ with hδ
  set D := cp.tapeD.bind fun t => sim.tapeD.map fun u => (t, u) with hD
  set G0 := mixPr cp.tapeD (zkGameRealT setup (luArg Rg lp cp enc γ hγ fam) B) true
  set G4 := mixPr sim.tapeD (zkGameSimT setup (luArg Rg lp cp enc γ hγ fam) (luSim Rg lp enc sim) B)
    true
  set G1 := mixPr D (cp.zkGame setup sim (luZKRed Rg lp enc fam B) true) true
  set H1 := mixPr D (cp.hideGame setup (luHideRed Rg lp enc fam sim B) true) true
  have h0 : G0 = mixPr D (cp.zkGame setup sim (luZKRed Rg lp enc fam B) false) true := by
    show mixPr cp.tapeD (zkGameRealT setup (luArg Rg lp cp enc γ hγ fam) B) true = _
    rw [← mixPr_prod_fst cp.tapeD sim.tapeD (zkGameRealT setup (luArg Rg lp cp enc γ hγ fam) B) true]
    exact mixPr_congr _ _ fun ts =>
      real_eq_cpFalse Rg lp cp enc setup γ hγ fam sim hRh hα₀ B ts.1 ts.2
  have h1 : G1 = mixPr D (cp.hideGame setup (luHideRed Rg lp enc fam sim B) false) true :=
    mixPr_congr _ _ fun ts => cpTrue_eq_hideFalse Rg lp cp enc setup fam sim hRh hα₀ B ts.1 ts.2
  have hG4 : G4 = mixPr D (fun ts => zkGameSimT setup (luArg Rg lp cp enc γ hγ fam)
      (luSim Rg lp enc sim) B ts.2) true := (mixPr_prod_snd cp.tapeD sim.tapeD _ true).symm
  have hHG : H1 ≤ G4 + δ := by
    rw [hG4]
    exact mixPr_le_add D _ _ true δ fun ts => (hide_sim_close Rg lp cp enc setup γ hγ fam sim henc hTA
      hα₀ h2 hζU B Q₁ hQ₁ ts.1 ts.2).1
  have hGH : G4 ≤ H1 + δ := by
    rw [hG4]
    exact mixPr_le_add D _ _ true δ fun ts => (hide_sim_close Rg lp cp enc setup γ hγ fam sim henc hTA
      hα₀ h2 hζU B Q₁ hQ₁ ts.1 ts.2).2
  have hFne : (Fintype.card 𝔽 : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hεne : εMask μ κ kF q 𝔽 ≠ ⊤ := by
    unfold εMask
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hFne,
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) ?_⟩
    exact pow_ne_zero _ (by exact_mod_cast (Fact.out : q.Prime).ne_zero)
  have hQne : (Q₁ : ℝ≥0∞) * (Fintype.card 𝔽 : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr hFne)
  have hδne : δ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hεne, hQne⟩
  have hδR : δ.toReal = (εMask μ κ kF q 𝔽).toReal + Q₁ / Fintype.card 𝔽 := by
    rw [hδ, ENNReal.toReal_add hεne hQne, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_mul_inv]
  have hH1 : |H1.toReal - G4.toReal| ≤ δ.toReal := by
    have hHne : H1 ≠ ⊤ := mixPr_ne_top _ _ _
    have hGne : G4 ≠ ⊤ := mixPr_ne_top _ _ _
    rw [abs_sub_le_iff]
    constructor
    · have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hGne, hδne⟩) hHG
      rw [ENNReal.toReal_add hGne hδne] at this
      linarith
    · have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hHne, hδne⟩) hGH
      rw [ENNReal.toReal_add hHne hδne] at this
      linarith
  have hzk : cp.zkAdv setup sim (luZKRed Rg lp enc fam B) = |G0.toReal - G1.toReal| := by
    rw [h0]; rfl
  have hhide : cp.hideAdv setup (luHideRed Rg lp enc fam sim B) = |G1.toReal - H1.toReal| := by
    rw [h1]; rfl
  unfold zkAdvT
  rw [hzk, hhide, add_assoc, ← hδR]
  calc |G0.toReal - G4.toReal| ≤ |G0.toReal - G1.toReal| + |G1.toReal - G4.toReal| :=
        abs_sub_le _ _ _
    _ ≤ |G0.toReal - G1.toReal| + (|G1.toReal - H1.toReal| + |H1.toReal - G4.toReal|) :=
        add_le_add le_rfl (abs_sub_le _ _ _)
    _ ≤ _ := by linarith

end Thm

end CALLA.CP
