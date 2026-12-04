import CALLA.Hyper.CA.ZK
import CALLA.Hyper.ZKAdaptive

/-! # Adaptive zero-knowledge of one CA attempt

The CA analogue of `hyper_zk_adaptive`. The adversary picks the parameters, the statement and the
witness after seeing the rows `M` (`mixD M`). The CA challenges
`((θ, τ, ψ), (λ, ξ, ε, ξ_inv, l), ζ)` are a function `chOf` of a seed `sd ← sdD`; in the
non-interactive argument the seed is the CA rounds' hash answers.

- **Hop 1** is `LNP22.attempt_zk_adaptive` at `x_0''(ζ, v, g, v_η)`, with the CA data in its
  outcome. The real mixture `mixCA M` draws the adversary's outcome, then the lookup coins (with
  `η_L`) and the seed. It outputs the extended witness and the honest CA messages (`honestCA`) when
  the weights are defined, and an aborted outcome, with the seed, when they are not.
- **Hops 2–3** swap the honest CA messages for the simulated ones (`simMixCA`: uniform `v`, `v_η`
  and `scPost`'s input). At a good `ζ` with defined weights the laws agree (`honestCA_law_eq`).
  The rest costs `Pr_sd[¬Good ζ] + n/#𝔽`, the second term because round `0`'s answer has `preP`'s
  law (`prob_preP_not_weightsDefined_le`).
-/

open MvPolynomial ENNReal

namespace CALLA.Hyper

open LNP22 Matrix CALLA.Arith

section Adaptive

variable {q d : ℕ} [NeZero d] [Fact q.Prime] {h : ℕ} {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽]
  {Y : Type} {n m L ℓ μ' μ'' κ n' nη kF κA r s k : ℕ}
  (cpa : CNIParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF κA r s k)
  {E A Sd : Type} (ppA : A → cpa.PPC) (xA : A → CALLA.Stmt (Fin h → ZMod q))

/-- The CA challenges of a seed: `(θ, τ, ψ)`, the lookup and reduction challenges, and `ζ`. -/
abbrev CNIParams.CCh (_cpa : CNIParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF κA r s k) : Type :=
  CAPre 𝔽 (256 / ℓ) × LkCh 𝔽 (n * h) μ' μ'' × (Fin (μ' + μ'') → 𝔽)

/-- The constraints `f` of `x_0''(ζ, v, g, v_η)` at the CA messages of the data `a`. -/
noncomputable abbrev CNIParams.cfA (a : A × Sd × cpa.CV) :
    Fin 0 → LNP22.Quad (LNP22.Wu (mWCA n m d) (0 + n' + nη)) (Rq q d) :=
  (cpa.cx0 (ppA a.1) (xA a.1) a.2.2.ζ a.2.2.v a.2.2.sc.2.2 a.2.2.vη).f

/-- The constraints `F` of `x_0''(ζ, v, g, v_η)` at the CA messages of the data `a`. -/
noncomputable abbrev CNIParams.cFA (a : A × Sd × cpa.CV) :
    Fin (0 + (kF + kF) + kF) → LNP22.Quad (LNP22.Wu (mWCA n m d) (0 + n' + nη)) (Rq q d) :=
  (cpa.cx0 (ppA a.1) (xA a.1) a.2.2.ζ a.2.2.v a.2.2.sc.2.2 a.2.2.vη).F

variable [Fintype 𝔽] (sdD : PMF Sd) (chOf : Sd → cpa.CCh)
  (mixD : Matrix (LNP22.Rows κA (0 + n' + nη) s k) (Fin r) (Rq q d) → PMF (E ⊕ (cpa.Wt × A)))

open Classical in
/-- **The real mixture**: the adversary's outcome; on an attempted one, uniform lookup coins (with
`η_L`) and the seed, then the extended witness and the honest CA messages, or an aborted outcome
with the seed when a weight is undefined. -/
noncomputable def CNIParams.mixCA (Mt : Matrix (LNP22.Rows κA (0 + n' + nη) s k) (Fin r) (Rq q d)) :
    PMF ((E ⊕ (A × Sd)) ⊕ (((Fin (mWCA n m d) → Rq q d) × (Fin (0 + n' + nη) → Rq q d)) ×
      (A × Sd × cpa.CV))) :=
  (mixD Mt).bind (Sum.elim (fun e => PMF.pure (Sum.inl (Sum.inl e))) fun wa =>
    (PMF.uniformOfFintype cpa.LC).bind fun lc => sdD.map fun sd =>
      if WeightsDefined (caDataL n (xA wa.2) wa.1) (chOf sd).1.2.2 (chOf sd).1.1 then
        Sum.inr (cpa.cw wa.1 lc (cpa.cη (xA wa.2) wa.1 (chOf sd).1 lc.2),
          (wa.2, sd, cpa.honestCA (ppA wa.2) (xA wa.2) wa.1 lc (chOf sd).1 (chOf sd).2.1
            (chOf sd).2.2))
      else Sum.inl (Sum.inr (wa.2, sd)))

/-- **The simulated mixture**: the adversary's outcome without the witness; on an attempted one,
the seed, uniform `v`, `v_η` and a uniform input of `scPost`, then the simulated CA messages. -/
noncomputable def CNIParams.simMixCA
    (Mt : Matrix (LNP22.Rows κA (0 + n' + nη) s k) (Fin r) (Rq q d)) :
    PMF ((E ⊕ (A × Sd)) ⊕ (A × Sd × cpa.CV)) :=
  (mixD Mt).bind (Sum.elim (fun e => PMF.pure (Sum.inl (Sum.inl e))) fun wa =>
    sdD.bind fun sd => (PMF.uniformOfFintype 𝔽).bind fun v => (PMF.uniformOfFintype 𝔽).bind
      fun vη => (PMF.uniformOfFintype (𝔽 × (Fin (μ' + μ'') → Fin ((tabCA q ℓ).card + 2) → 𝔽))).map
        fun u => Sum.inr (wa.2, sd, cpa.simViewCA (ppA wa.2) (xA wa.2) (chOf sd).1 (chOf sd).2.1
          (chOf sd).2.2 v vη u))

open Classical in
/-- An attempted outcome of the real mixture: the adversary's attempted outcome, lookup coins and
a seed with defined weights. -/
theorem CNIParams.mem_support_mixCA
    {Mt : Matrix (LNP22.Rows κA (0 + n' + nη) s k) (Fin r) (Rq q d)} {wa'}
    (hm : Sum.inr wa' ∈ (cpa.mixCA ppA xA sdD chOf mixD Mt).support) :
    ∃ wa, Sum.inr wa ∈ (mixD Mt).support ∧ ∃ (lc : cpa.LC) (sd : Sd),
      WeightsDefined (caDataL n (xA wa.2) wa.1) (chOf sd).1.2.2 (chOf sd).1.1 ∧
      wa' = (cpa.cw wa.1 lc (cpa.cη (xA wa.2) wa.1 (chOf sd).1 lc.2),
        (wa.2, sd, cpa.honestCA (ppA wa.2) (xA wa.2) wa.1 lc (chOf sd).1 (chOf sd).2.1
          (chOf sd).2.2)) := by
  rw [CNIParams.mixCA, PMF.mem_support_bind_iff] at hm
  obtain ⟨o, ho, hm⟩ := hm
  rcases o with e0 | wa
  · simp at hm
  · simp only [Sum.elim_inr, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hm
    obtain ⟨lc, -, sd, -, hsd⟩ := hm
    by_cases hW : WeightsDefined (caDataL n (xA wa.2) wa.1) (chOf sd).1.2.2 (chOf sd).1.1
    · rw [if_pos hW, Sum.inr.injEq] at hsd
      exact ⟨wa, ho, lc, sd, hW, hsd.symm⟩
    · rw [if_neg hW] at hsd
      exact absurd hsd (by simp)

open Classical in
/-- **Hops 2–3 for one outcome**: the honest CA messages (uniform lookup coins, then the seed) are
within `Pr_sd[¬(Good ζ ∧ weights defined)]` of the simulated ones. -/
theorem CNIParams.caHonest_swap_le [DecidableEq 𝔽] {ν : ℕ}
    (S : CAShape n m (L / ℓ) (256 / ℓ) (d / ℓ) μ' μ'' κ) (hℓd : ℓ ∣ d) (hd : d ∣ 256) (hL : L ≤ d)
    (hL' : cpa.hp.L = caLayout S) (hα₀ : cpa.hp.α₀ ∈ tabCA q ℓ) (h2 : (2 : 𝔽) ≠ 0) (a : A)
    (w : cpa.Wt) (hx : (xA a).length = n) (hR : RCALU ν L m ℓ (ppA a) (xA a) w) :
    ((PMF.uniformOfFintype cpa.LC).bind fun lc => sdD.map fun sd =>
        (if WeightsDefined (caDataL n (xA a) w) (chOf sd).1.2.2 (chOf sd).1.1 then
          Sum.inr (a, sd, cpa.honestCA (ppA a) (xA a) w lc (chOf sd).1 (chOf sd).2.1 (chOf sd).2.2)
        else Sum.inl (Sum.inr (a, sd)) : (E ⊕ (A × Sd)) ⊕ (A × Sd × cpa.CV))).etvDist
      (sdD.bind fun sd => (PMF.uniformOfFintype 𝔽).bind fun v => (PMF.uniformOfFintype 𝔽).bind
        fun vη => (PMF.uniformOfFintype (𝔽 × (Fin (μ' + μ'') → Fin ((tabCA q ℓ).card + 2) → 𝔽))).map
          fun u => Sum.inr (a, sd, cpa.simViewCA (ppA a) (xA a) (chOf sd).1 (chOf sd).2.1
            (chOf sd).2.2 v vη u)) ≤
      sdD.toOuterMeasure {sd | ¬ (cpa.hp.L.Good q (chOf sd).2.2 ∧
        WeightsDefined (caDataL n (xA a) w) (chOf sd).1.2.2 (chOf sd).1.1)} := by
  have hswap : ((PMF.uniformOfFintype cpa.LC).bind fun lc => sdD.map fun sd =>
      (if WeightsDefined (caDataL n (xA a) w) (chOf sd).1.2.2 (chOf sd).1.1 then
        Sum.inr (a, sd, cpa.honestCA (ppA a) (xA a) w lc (chOf sd).1 (chOf sd).2.1 (chOf sd).2.2)
      else Sum.inl (Sum.inr (a, sd)) : (E ⊕ (A × Sd)) ⊕ (A × Sd × cpa.CV))) =
      sdD.bind fun sd => (PMF.uniformOfFintype cpa.LC).map fun lc =>
        (if WeightsDefined (caDataL n (xA a) w) (chOf sd).1.2.2 (chOf sd).1.1 then
          Sum.inr (a, sd, cpa.honestCA (ppA a) (xA a) w lc (chOf sd).1 (chOf sd).2.1 (chOf sd).2.2)
        else Sum.inl (Sum.inr (a, sd)) : (E ⊕ (A × Sd)) ⊕ (A × Sd × cpa.CV)) := by
    simp only [PMF.map, Function.comp_def]
    rw [PMF.bind_comm]
  rw [hswap]
  refine etvDist_bind_le_of_eq_off _ _ _ _ fun sd hsd => ?_
  obtain ⟨hg, hW⟩ : cpa.hp.L.Good q (chOf sd).2.2 ∧
      WeightsDefined (caDataL n (xA a) w) (chOf sd).1.2.2 (chOf sd).1.1 := by
    simpa using hsd
  have h := cpa.honestCA_law_eq S hℓd hd hL hL' hα₀ h2 (ppA a) (xA a) w hx hR (chOf sd).1 hW
    (chOf sd).2.1 hg
  simp only [if_pos hW]
  calc (PMF.uniformOfFintype cpa.LC).map (fun lc => (Sum.inr (a, sd, cpa.honestCA (ppA a) (xA a) w
          lc (chOf sd).1 (chOf sd).2.1 (chOf sd).2.2) : (E ⊕ (A × Sd)) ⊕ (A × Sd × cpa.CV)))
      = ((PMF.uniformOfFintype cpa.LC).map fun lc => cpa.honestCA (ppA a) (xA a) w lc (chOf sd).1
          (chOf sd).2.1 (chOf sd).2.2).map fun V => Sum.inr (a, sd, V) := by
        rw [PMF.map_comp]
        rfl
    _ = _ := by
        rw [h]
        simp only [PMF.map_bind, scSim, PMF.map_comp]
        rfl

variable [Fintype (Rq q d)] (st₀ : cpa.LSt) (psiD : PMF (Fin r → Rq q d))
  (padD : PMF (Fin k → Rq q d))
  (chD : PMF (LNP22.Chal (Rq q d) q d k 0 (0 + (kF + kF) + kF) 0 st₀.mi))
  (hσ : 0 < st₀.σ) (hσρ : 0 < st₀.σρ) (hσi : ∀ i, 0 < st₀.σi i)

/-- **Adaptive zero-knowledge of one CA attempt** (`app:ca-security`, non-abort
honest-verifier, under `MLWE`), when the parameters, the statement and the witness depend on the
rows `M` and the CA challenges are `chOf` of a seed `sd ← sdD`.
- **The hypotheses**: on every attempted outcome of `mixD M`, a witness of `R^LU_CA` at a statement
  with `n` entries whose parameters' `x_0` fits `st₀`; the parameters fit `caLUStmt` (`S`, …); round
  `0`'s answer has `preP`'s law (`hpreD`); and `attempt_zk_adaptive`'s (`K = 0`).
- **Real** is `zkRealAd` at the real mixture `mixCA`; **Sim** is `zkSimAd` at the simulated
  mixture `simMixCA`, which uses no witness.
- **The bound** is `attempt_zk_adaptive`'s, `ε_RS + Adv^MLWE + ε_B`, plus `Pr_sd[¬Good ζ]` and
  `n/#𝔽` for an undefined weight. -/
theorem ca_zk_adaptive [NeZero q] [DecidableEq (Rq q d)] [DecidableEq 𝔽] {ν : ℕ}
    (lam : ℕ) {l : ℕ} (e : Fin l ⊕ LNP22.Rows κA (0 + n' + nη) s k ≃ Fin r)
    (S : CAShape n m (L / ℓ) (256 / ℓ) (d / ℓ) μ' μ'' κ) (hℓd : ℓ ∣ d) (hd : d ∣ 256) (hL : L ≤ d)
    (hL' : cpa.hp.L = caLayout S) (hα₀ : cpa.hp.α₀ ∈ tabCA q ℓ) (h2 : (2 : 𝔽) ≠ 0)
    (hpreD : sdD.map (fun sd => (chOf sd).1) = preP 𝔽 (256 / ℓ))
    (hR : ∀ Mt wa, Sum.inr wa ∈ (mixD Mt).support → (xA wa.2).length = n ∧
      RCALU ν L m ℓ (ppA wa.2) (xA wa.2) wa.1 ∧ cpa.CFits st₀ (ppA wa.2) (xA wa.2))
    (T Tρ : ℝ)
    (hT : ∀ Mt wa, Sum.inr wa ∈ (mixD Mt).support → ∀ ch ∈ chD.support,
      LNP22.inorm (LNP22.liftCoef (negacyclic q d) (ch.c • encodeCA n m ℓ (L / ℓ) wa.1)) ≤ T)
    (hTρ : ∀ ρ ∈ psiD.support, ∀ ch ∈ chD.support,
      LNP22.inorm (LNP22.liftCoef (negacyclic q d) (ch.c • ρ)) ≤ Tρ)
    (hch : ∀ ch ∈ chD.support, (negacyclic q d).star ch.c = ch.c)
    (hpad : ∀ s : Fin k → Rq q d, (∀ i, (negacyclic q d).ct (s i) = 0) → padD.map (· + s) = padD)
    (D₀ : Matrix (LNP22.Rows κA (0 + n' + nη) s k) (Fin r) (Rq q d) → E ⊕ (A × Sd) → PMF Bool)
    (D : Matrix (LNP22.Rows κA (0 + n' + nη) s k) (Fin r) (Rq q d) → A × Sd × cpa.CV →
      LNP22.View q st₀ → PMF Bool) :
    (LNP22.zkRealAd (negacyclic q d) st₀ (cpa.mixCA ppA xA sdD chOf mixD)
        (fun a => (ppA a.1).2.key.A) (cpa.cfA ppA xA) (cpa.cFA ppA xA) psiD padD chD hσ hσρ hσi
        (fun i => ENNReal.ofReal (LNP22.rejM (st₀.σi i) (Real.sqrt 337 * st₀.bound i) lam))
        (ENNReal.ofReal (LNP22.rejM st₀.σ T lam)) (ENNReal.ofReal (LNP22.rejM st₀.σρ Tρ lam))
        D₀ D).tvDist
      (LNP22.zkSimAd (negacyclic q d) st₀ (fun a => (ppA a.1).2.key.A) (cpa.cfA ppA xA)
        (cpa.cFA ppA xA) padD chD hσ hσρ hσi
        (fun i => ENNReal.ofReal (LNP22.rejM (st₀.σi i) (Real.sqrt 337 * st₀.bound i) lam))
        (ENNReal.ofReal (LNP22.rejM st₀.σ T lam)) (ENNReal.ofReal (LNP22.rejM st₀.σρ Tρ lam))
        (cpa.simMixCA ppA xA sdD chOf mixD) D₀ D) ≤
      LNP22.epsRS st₀ lam (fun i => Real.sqrt 337 * st₀.bound i) T Tρ +
        LNP22.mlweAdv (psiD.map (· ∘ e)) (LNP22.mlweRed e (LNP22.knapRedAd (negacyclic q d) st₀
          (cpa.mixCA ppA xA sdD chOf mixD) (fun a => (ppA a.1).2.key.A) (cpa.cfA ppA xA)
          (cpa.cFA ppA xA) padD chD hσ hσρ hσi
          (fun i => ENNReal.ofReal (LNP22.rejM (st₀.σi i) (Real.sqrt 337 * st₀.bound i) lam))
          (ENNReal.ofReal (LNP22.rejM st₀.σ T lam)) (ENNReal.ofReal (LNP22.rejM st₀.σρ Tρ lam))
          D₀ D)) +
        LNP22.epsB (Rq q d) e +
        ((sdD.map fun sd => (chOf sd).2.2).toOuterMeasure {ζ | ¬ cpa.hp.L.Good q ζ}).toReal +
        ((n : ℝ≥0∞) / Fintype.card 𝔽).toReal := by
  classical
  set Ms : Fin 0 → ℝ≥0∞ := fun i =>
    ENNReal.ofReal (LNP22.rejM (st₀.σi i) (Real.sqrt 337 * st₀.bound i) lam)
  set Mz := ENNReal.ofReal (LNP22.rejM st₀.σ T lam)
  set Mρ := ENNReal.ofReal (LNP22.rejM st₀.σρ Tρ lam)
  -- hop 1: the honest LNP22 attempt at `x_0''`
  have hrel : ∀ Mt wa', Sum.inr wa' ∈ (cpa.mixCA ppA xA sdD chOf mixD Mt).support →
      LNP22.Rel (negacyclic q d) 1 (LNP22.stAd st₀ (ppA wa'.2.1).2.key.A (cpa.cfA ppA xA wa'.2)
        (cpa.cFA ppA xA wa'.2)) wa'.1.1 wa'.1.2 := by
    intro Mt wa' hm
    obtain ⟨wa, hwa, lc, sd, hW, rfl⟩ := cpa.mem_support_mixCA ppA xA sdD chOf mixD hm
    obtain ⟨hx, hRL, hfit⟩ := hR Mt wa hwa
    have hc := (ca_complete cpa.bF S hℓd hd hL (cpa.πC (ppA wa.2)) hx wa.1 (hRL.1.symm.trans hx)
      hRL cpa.hp hL' hα₀ h2 cpa.ηp (ppA wa.2).2.key (chOf sd).1.2.2 (chOf sd).1.2.1 (chOf sd).1.1
      hW lc.2 lc.1.1 lc.1.2.1 lc.1.2.2 (chOf sd).2.1.1 (chOf sd).2.1.2.1
      ((chOf sd).2.1.2.2.1 : 𝔽) (chOf sd).2.1.2.2.2.1 (chOf sd).2.1.2.2.2.2 (chOf sd).2.2).2
    exact rel_stAd_of_eq (negacyclic q d)
      (st := cpa.cx0 (ppA wa.2) (xA wa.2) (chOf sd).2.2
        (cpa.honestCA (ppA wa.2) (xA wa.2) wa.1 lc (chOf sd).1 (chOf sd).2.1 (chOf sd).2.2).v
        (cpa.honestCA (ppA wa.2) (xA wa.2) wa.1 lc (chOf sd).1 (chOf sd).2.1 (chOf sd).2.2).sc.2.2
        (cpa.honestCA (ppA wa.2) (xA wa.2) wa.1 lc (chOf sd).1 (chOf sd).2.1 (chOf sd).2.2).vη)
      hfit.1 hfit.2.1 hfit.2.2.1 _ hc
  have hT' : ∀ Mt wa', Sum.inr wa' ∈ (cpa.mixCA ppA xA sdD chOf mixD Mt).support →
      ∀ ch ∈ chD.support, LNP22.inorm (LNP22.liftCoef (negacyclic q d) (ch.c • wa'.1.1)) ≤ T := by
    intro Mt wa' hm
    obtain ⟨wa, hwa, lc, sd, -, rfl⟩ := cpa.mem_support_mixCA ppA xA sdD chOf mixD hm
    exact hT Mt wa hwa
  have h1 := LNP22.attempt_zk_adaptive (negacyclic q d) st₀ (cpa.mixCA ppA xA sdD chOf mixD)
    (fun a => (ppA a.1).2.key.A) (cpa.cfA ppA xA) (cpa.cFA ppA xA) psiD padD chD hσ hσρ hσi lam e
    hrel Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) T Tρ hT' hTρ hch hpad D₀ D
  rw [Fin.sum_univ_zero] at h1
  -- hops 2–3: the mixtures
  set δG := (sdD.map fun sd => (chOf sd).2.2).toOuterMeasure {ζ | ¬ cpa.hp.L.Good q ζ} with hδG
  set δW : ℝ≥0∞ := (n : ℝ≥0∞) / Fintype.card 𝔽
  have hGt : δG ≠ ⊤ := ne_top_of_le_ne_top one_ne_top (LNP22.toOuterMeasure_le_one _ _)
  have hWt : δW ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top n)
    (by exact_mod_cast Fintype.card_ne_zero)
  have hmix : ∀ Mt, ((cpa.mixCA ppA xA sdD chOf mixD Mt).map (Sum.map id Prod.snd)).etvDist
      (cpa.simMixCA ppA xA sdD chOf mixD Mt) ≤ δG + δW := by
    intro Mt
    rw [CNIParams.mixCA, CNIParams.simMixCA, PMF.map_bind]
    refine etvDist_bind_le_of_le_on _ _ _ _ fun o ho => ?_
    rcases o with e0 | wa
    · simp only [Sum.elim_inl, PMF.pure_map, Sum.map_inl, id, PMF.etvDist_self]
      exact bot_le
    · obtain ⟨hx, hRL, -⟩ := hR Mt wa ho
      have hWb : sdD.toOuterMeasure {sd | ¬ WeightsDefined (caDataL n (xA wa.2) wa.1)
          (chOf sd).1.2.2 (chOf sd).1.1} ≤ δW := by
        have := prob_preP_not_weightsDefined_le (𝔽 := 𝔽) (caDataL n (xA wa.2) wa.1)
        rw [← hpreD, PMF.toOuterMeasure_map_apply] at this
        exact this
      have hbad : sdD.toOuterMeasure {sd | ¬ (cpa.hp.L.Good q (chOf sd).2.2 ∧
          WeightsDefined (caDataL n (xA wa.2) wa.1) (chOf sd).1.2.2 (chOf sd).1.1)} ≤ δG + δW := by
        refine (MeasureTheory.measure_mono (?_ : _ ⊆ {sd | ¬ cpa.hp.L.Good q (chOf sd).2.2} ∪
          {sd | ¬ WeightsDefined (caDataL n (xA wa.2) wa.1) (chOf sd).1.2.2 (chOf sd).1.1})).trans
          ((MeasureTheory.measure_union_le _ _).trans (add_le_add (le_of_eq ?_) hWb))
        · intro sd hsd
          by_cases hg : cpa.hp.L.Good q (chOf sd).2.2
          · exact Or.inr fun hW => hsd ⟨hg, hW⟩
          · exact Or.inl hg
        · rw [hδG, PMF.toOuterMeasure_map_apply]
          rfl
      refine le_trans (le_of_eq ?_) ((cpa.caHonest_swap_le (E := E) ppA xA sdD chOf S hℓd hd hL hL'
        hα₀ h2 wa.2 wa.1 hx hRL).trans hbad)
      simp only [Sum.elim_inr, PMF.map_bind, PMF.map_comp, Function.comp_def, apply_ite,
        Sum.map_inr, Sum.map_inl, id]
  have h2' := LNP22.zkSimAd_etv_le (negacyclic q d) st₀ (fun a => (ppA a.1).2.key.A)
    (cpa.cfA ppA xA) (cpa.cFA ppA xA) padD chD hσ hσρ hσi Ms Mz Mρ _ _ (δG + δW) hmix D₀ D
  have h2r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hGt, hWt⟩) h2'
  rw [← PMF.tvDist, ENNReal.toReal_add hGt hWt] at h2r
  refine (PMF.tvDist_triangle _ (LNP22.zkSimAd (negacyclic q d) st₀ (fun a => (ppA a.1).2.key.A)
    (cpa.cfA ppA xA) (cpa.cFA ppA xA) padD chD hσ hσρ hσi Ms Mz Mρ
    (fun Mt => (cpa.mixCA ppA xA sdD chOf mixD Mt).map (Sum.map id Prod.snd)) D₀ D) _).trans ?_
  linarith

end Adaptive

end CALLA.Hyper
