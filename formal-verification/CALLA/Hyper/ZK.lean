import CALLA.Hyper.KS
import CALLA.Hyper.MaskedEval
import CALLA.Hyper.SumCheckZK
import CALLA.LNP22.ZKMid

/-! # Zero-knowledge of HyperLNP22 (`app:lookup-zk`)

One attempt of HyperLNP22 (`fig:sc-protocol` around `fig:lnp22`) is honest-verifier
zero-knowledge, non-abort as LNP22's (`thm:lnp22` (ii)).
- **The real game** (`hyperReal`).
  1. The rows `M` are uniform.
  2. The masks `r` of `ẑ` and `G = libra g₀ gs` are uniform and written into `e` (`writeE`).
  3. The challenges `λ, ξ, ζ` are uniform, and `ε` is uniform on `𝔽ˣ`.
  4. The prover sends `σ_G`, the honest sum-check of `Q + εG`, `v = z̃(ζ)` and `g = G(ζ)`
     (`honestLU`).
  5. One LNP22 attempt runs on `x_0'(ζ, v, g)` with the witness `(x, m_u ++ e)`.
  6. The distinguisher sees `M`, the lookup messages and challenges, and the attempt's output.
- **The simulator** (`hyperSim`). It draws `v` uniformly, simulates the sum-check from
  `Q(ζ) = qVal … v` (`scSim`), and runs LNP22's `simAtt` on `x_0'(ζ, v, g)`. It uses no witness.
- **The proof** follows `fig:zk-hybrids`.
  1. **Hop 1** is `LNP22.attempt_zk_mid`, at the base statement `hst₀` and the law `mixReal` of the
     witness and the lookup messages (`hyperReal_eq`).
  2. The simulator of hop 1 is a post-processing of the lookup messages
     (`LNP22.zkSimMid_etv_le`).
  3. **Hops 2–3** compare the lookup messages' laws (`mid_etv_le`).
     - **Hop 2:** `sumcheck_zk` replaces the sum-check by `scSim` of `Q(ζ)`.
     - **Hop 3:** at a good `ζ`, `v` is uniform (`masked_uniform`). The bad `ζ` cost
       `prob_not_good_le`.

The distinguisher sees the lookup messages even when the attempt aborts, which is stronger than
hiding them on abort. -/

open MvPolynomial ENNReal

namespace CALLA.Hyper

variable {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : LNP22.CTRing q d R)

/-- The lookup part of the verifier's view: the challenges `λ, ξ, ε, ζ`, the claimed
`v = z̃(ζ)`, and the sum-check view `(σ_G, s_0, …, s_{μ−1}, g)`. -/
structure HView (𝔽 : Type) [Field 𝔽] (J μ D : ℕ) where
  lam : Fin J → 𝔽
  ξ : Fin μ → 𝔽
  ε : 𝔽ˣ
  ζ : Fin μ → 𝔽
  v : 𝔽
  sc : SCView 𝔽 μ D

section ZK

variable [Fact q.Prime] {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] {kF : ℕ}
  (bF : Module.Basis (Fin kF) (ZMod q) 𝔽) {μ κ N n' κA m nr n s k N₀ M K J : ℕ}
  (st : LUStmt R 𝔽 q d κA m nr n s k N₀ M K N J) (hp : HParams q d μ κ N n' kF (st.tab.card + 2))
  (pp' : LNP22.PP R κA m nr (n + n') s k)

variable (x : Fin m → R) (mu : Fin n → R)

/-- **The honest lookup messages**: `v = z̃(ζ)`, and the sum-check view of `Q + εG` for the mask
`G = libra g₀ gs`, with the challenges `λ, ξ, ε, ζ`. -/
noncomputable def honestLU (rm : (Fin κ → Bool) → ZMod q)
    (gg : 𝔽 × (Fin μ → Fin (st.tab.card + 2) → 𝔽)) (lam : Fin J → 𝔽) (ξ : Fin μ → 𝔽) (ε : 𝔽ˣ)
    (ζ : Fin μ → 𝔽) : HView 𝔽 J μ (st.tab.card + 2) where
  lam := lam
  ξ := ξ
  ε := ε
  ζ := ζ
  v := eval ζ (hp.L.ztil (zOf Rg st x mu) rm hp.α₀)
  sc := scReal (st.tab.card + 2) (lookQ hp.L st.tab hp.α₀ (zOf Rg st x mu) rm (batchφ lam st.φ) ξ)
    ε ζ gg.1 gg.2

/-- The constraints `f` of `x_0'(ζ, v, g)` at the lookup messages `a`. -/
noncomputable abbrev hfA (a : HView 𝔽 J μ (st.tab.card + 2)) :
    Fin N₀ → LNP22.Quad (LNP22.Wu m (n + n')) R :=
  (x0' Rg bF hp st pp' a.ζ a.v a.sc.2.2).f

/-- The constraints `F` of `x_0'(ζ, v, g)` at the lookup messages `a`. -/
noncomputable abbrev hFA (a : HView 𝔽 J μ (st.tab.card + 2)) :
    Fin (M + (kF + kF)) → LNP22.Quad (LNP22.Wu m (n + n')) R :=
  (x0' Rg bF hp st pp' a.ζ a.v a.sc.2.2).F

variable [Fintype 𝔽] [DecidableEq 𝔽]

/-- The law of the witness `(x, m_u ++ e)` and the honest lookup messages. -/
noncomputable def mixReal :
    PMF (((Fin m → R) × (Fin (n + n') → R)) × HView 𝔽 J μ (st.tab.card + 2)) :=
  (PMF.uniformOfFintype ((Fin κ → Bool) → ZMod q)).bind fun rm =>
  (PMF.uniformOfFintype (𝔽 × (Fin μ → Fin (st.tab.card + 2) → 𝔽))).bind fun gg =>
  (PMF.uniformOfFintype (Fin J → 𝔽)).bind fun lam =>
  (PMF.uniformOfFintype (Fin μ → 𝔽)).bind fun ξ =>
  (PMF.uniformOfFintype 𝔽ˣ).bind fun ε =>
  (PMF.uniformOfFintype (Fin μ → 𝔽)).bind fun ζ =>
    PMF.pure ((x, Fin.append mu (writeE Rg bF hp rm gg.1 gg.2)),
      honestLU Rg st hp x mu rm gg lam ξ ε ζ)

/-- The simulator's law of the lookup messages: uniform challenges, a uniform `v`, and `scSim`. -/
noncomputable def aSim : PMF (HView 𝔽 J μ (st.tab.card + 2)) :=
  (PMF.uniformOfFintype (Fin J → 𝔽)).bind fun lam =>
  (PMF.uniformOfFintype (Fin μ → 𝔽)).bind fun ξ =>
  (PMF.uniformOfFintype 𝔽ˣ).bind fun ε =>
  (PMF.uniformOfFintype (Fin μ → 𝔽)).bind fun ζ =>
  (PMF.uniformOfFintype 𝔽).bind fun v =>
    (scSim (st.tab.card + 2) (batchH lam st.H) ε ζ (qVal hp.L st.tab (batchφ lam st.φ) ξ ζ v)).map
      fun sc => ⟨lam, ξ, ε, ζ, v, sc⟩

/-- **At a good `ζ`, the honest lookup messages have the simulator's law**, for fixed challenges
`(λ, ξ, ε)`: `sumcheck_zk` replaces the sum-check view by `scSim` of `Q(ζ) = qVal … v`, since
`Σ_b Q(b) = H` for every mask (`hsum_lookQ_eq`), and `v = z̃(ζ)` is uniform (`masked_uniform`). -/
theorem honestLU_law_eq (hR : RelLU Rg 1 st x mu) (hα₀ : hp.α₀ ∈ st.tab) (h2 : (2 : 𝔽) ≠ 0)
    (lam : Fin J → 𝔽) (ξ : Fin μ → 𝔽) (ε : 𝔽ˣ) {ζ : Fin μ → 𝔽} (hg : hp.L.Good q ζ) :
    ((PMF.uniformOfFintype ((Fin κ → Bool) → ZMod q)).bind fun rm =>
      (PMF.uniformOfFintype (𝔽 × (Fin μ → Fin (st.tab.card + 2) → 𝔽))).bind fun gg =>
        PMF.pure (honestLU Rg st hp x mu rm gg lam ξ ε ζ)) =
      (PMF.uniformOfFintype 𝔽).bind fun v =>
        (scSim (st.tab.card + 2) (batchH lam st.H) ε ζ
          (qVal hp.L st.tab (batchφ lam st.φ) ξ ζ v)).map
          fun sc => (⟨lam, ξ, ε, ζ, v, sc⟩ : HView 𝔽 J μ (st.tab.card + 2)) := by
  have hsc : ∀ rm, ((PMF.uniformOfFintype (𝔽 × (Fin μ → Fin (st.tab.card + 2) → 𝔽))).bind fun gg =>
      PMF.pure (honestLU Rg st hp x mu rm gg lam ξ ε ζ)) =
        (scSim (st.tab.card + 2) (batchH lam st.H) ε ζ (qVal hp.L st.tab (batchφ lam st.φ) ξ ζ
          (eval ζ (hp.L.ztil (zOf Rg st x mu) rm hp.α₀)))).map
          fun sc => (⟨lam, ξ, ε, ζ, eval ζ (hp.L.ztil (zOf Rg st x mu) rm hp.α₀), sc⟩ :
            HView 𝔽 J μ (st.tab.card + 2)) := by
    intro rm
    rw [← eval_lookQ, ← sumcheck_zk _ (degreeOf_lookQ_only_le hp.L st.tab hp.α₀ (zOf Rg st x mu) rm
      (batchφ lam st.φ) ξ) (hsum_lookQ_eq hp.L st.tab hp.α₀ (zOf Rg st x mu) rm st.φ st.H hα₀
        hR.2.1 hR.2.2 lam ξ) ε.ne_zero h2 ζ, PMF.map_comp]
    rfl
  calc ((PMF.uniformOfFintype ((Fin κ → Bool) → ZMod q)).bind fun rm =>
        (PMF.uniformOfFintype (𝔽 × (Fin μ → Fin (st.tab.card + 2) → 𝔽))).bind fun gg =>
          PMF.pure (honestLU Rg st hp x mu rm gg lam ξ ε ζ))
      = ((PMF.uniformOfFintype ((Fin κ → Bool) → ZMod q)).map
          fun rm => eval ζ (hp.L.ztil (zOf Rg st x mu) rm hp.α₀)).bind fun v =>
          (scSim (st.tab.card + 2) (batchH lam st.H) ε ζ
            (qVal hp.L st.tab (batchφ lam st.φ) ξ ζ v)).map
            fun sc => (⟨lam, ξ, ε, ζ, v, sc⟩ : HView 𝔽 J μ (st.tab.card + 2)) := by
        rw [PMF.bind_map]
        exact congrArg _ (funext hsc)
    _ = _ := by rw [hp.L.masked_uniform hg]

/-- **Hops 2–3** on the lookup messages: their real law is within `Pr_ζ[ζ not good]` of the
simulator's. For each `(λ, ξ, ε, ζ)`:
- `sumcheck_zk` replaces the sum-check view by `scSim` of `Q(ζ) = qVal … v`, since `Σ_b Q(b) = H`
  for every mask (`hsum_lookQ_eq`);
- at a good `ζ`, `v = z̃(ζ)` is uniform (`masked_uniform`), so the two laws agree. -/
theorem mid_etv_le (hR : RelLU Rg 1 st x mu) (hα₀ : hp.α₀ ∈ st.tab) (h2 : (2 : 𝔽) ≠ 0) :
    ((mixReal Rg bF st hp x mu).map Prod.snd).etvDist (aSim st hp) ≤
      (PMF.uniformOfFintype (Fin μ → 𝔽)).toOuterMeasure {ζ | ¬ hp.L.Good q ζ} := by
  have hA : (mixReal Rg bF st hp x mu).map Prod.snd =
      (PMF.uniformOfFintype (Fin J → 𝔽)).bind fun lam =>
      (PMF.uniformOfFintype (Fin μ → 𝔽)).bind fun ξ =>
      (PMF.uniformOfFintype 𝔽ˣ).bind fun ε =>
      (PMF.uniformOfFintype (Fin μ → 𝔽)).bind fun ζ =>
      (PMF.uniformOfFintype ((Fin κ → Bool) → ZMod q)).bind fun rm =>
      (PMF.uniformOfFintype (𝔽 × (Fin μ → Fin (st.tab.card + 2) → 𝔽))).bind fun gg =>
        PMF.pure (honestLU Rg st hp x mu rm gg lam ξ ε ζ) := by
    simp only [mixReal, PMF.map_bind, PMF.pure_map]
    simp only [PMF.bind_comm (PMF.uniformOfFintype (𝔽 × (Fin μ → Fin (st.tab.card + 2) → 𝔽)))
      (PMF.uniformOfFintype (Fin J → 𝔽)),
      PMF.bind_comm (PMF.uniformOfFintype (𝔽 × (Fin μ → Fin (st.tab.card + 2) → 𝔽)))
        (PMF.uniformOfFintype (Fin μ → 𝔽)),
      PMF.bind_comm (PMF.uniformOfFintype (𝔽 × (Fin μ → Fin (st.tab.card + 2) → 𝔽)))
        (PMF.uniformOfFintype 𝔽ˣ)]
    simp only [PMF.bind_comm (PMF.uniformOfFintype ((Fin κ → Bool) → ZMod q))
      (PMF.uniformOfFintype (Fin J → 𝔽)),
      PMF.bind_comm (PMF.uniformOfFintype ((Fin κ → Bool) → ZMod q))
        (PMF.uniformOfFintype (Fin μ → 𝔽)),
      PMF.bind_comm (PMF.uniformOfFintype ((Fin κ → Bool) → ZMod q)) (PMF.uniformOfFintype 𝔽ˣ)]
  rw [hA, aSim]
  refine etvDist_bind_le_of_le _ _ _ _ fun lam => ?_
  refine etvDist_bind_le_of_le _ _ _ _ fun ξ => ?_
  refine etvDist_bind_le_of_le _ _ _ _ fun ε => ?_
  refine etvDist_bind_le_of_eq_off _ _ _ _ fun ζ hζ => ?_
  exact honestLU_law_eq Rg st hp x mu hR hα₀ h2 lam ξ ε (by simpa using hζ)

variable [Fintype R] (psiD : PMF (Fin nr → R)) (padD : PMF (Fin k → R))
  (chD : PMF (LNP22.Chal R q d k N₀ (M + (kF + kF)) K st.x0.mi))
  (hσ : 0 < st.x0.σ) (hσρ : 0 < st.x0.σρ) (hσi : ∀ i, 0 < st.x0.σi i) (Ms : Fin K → ℝ≥0∞)
  (Mz Mρ : ℝ≥0∞)

/-- **Real** (`Game_0` of `fig:zk-hybrids`): uniform rows `M`, uniform masks `r` and
`(g₀, gs)`, uniform challenges (`ε ≠ 0`), the honest lookup messages, then one LNP22 attempt on
`x_0'(ζ, v, g)` with the witness `(x, m_u ++ e)`. The distinguisher sees `M`, the lookup messages
and the attempt's output. -/
noncomputable def hyperReal
    (D : Matrix (LNP22.Rows κA (n + n') s k) (Fin nr) R → HView 𝔽 J μ (st.tab.card + 2) →
      Option (LNP22.Chal R q d k N₀ (M + (kF + kF)) K st.x0.mi ×
        LNP22.Transcript R κA m nr (n + n') s k K) → PMF Bool) : PMF Bool :=
  (PMF.uniformOfFintype (Matrix (LNP22.Rows κA (n + n') s k) (Fin nr) R)).bind fun Mt =>
  (PMF.uniformOfFintype ((Fin κ → Bool) → ZMod q)).bind fun rm =>
  (PMF.uniformOfFintype (𝔽 × (Fin μ → Fin (st.tab.card + 2) → 𝔽))).bind fun gg =>
  (PMF.uniformOfFintype (Fin J → 𝔽)).bind fun lam =>
  (PMF.uniformOfFintype (Fin μ → 𝔽)).bind fun ξ =>
  (PMF.uniformOfFintype 𝔽ˣ).bind fun ε =>
  (PMF.uniformOfFintype (Fin μ → 𝔽)).bind fun ζ =>
  psiD.bind fun ρ =>
    (LNP22.attempt Rg (LNP22.stOf (x0' Rg bF hp st pp' ζ
        (honestLU Rg st hp x mu rm gg lam ξ ε ζ).v
          (honestLU Rg st hp x mu rm gg lam ξ ε ζ).sc.2.2) Mt)
      ⟨x, Fin.append mu (writeE Rg bF hp rm gg.1 gg.2), ρ⟩ hσ hσρ hσi padD chD Ms Mz Mρ).bind
      (D Mt (honestLU Rg st hp x mu rm gg lam ξ ε ζ))

/-- **Sim** (`Game_3`): uniform rows `M`, uniform challenges, a uniform `v`, the sum-check
simulator on `Q(ζ) = qVal … v`, then LNP22's simulator on `x_0'(ζ, v, g)`. It uses no witness. -/
noncomputable def hyperSim
    (D : Matrix (LNP22.Rows κA (n + n') s k) (Fin nr) R → HView 𝔽 J μ (st.tab.card + 2) →
      Option (LNP22.Chal R q d k N₀ (M + (kF + kF)) K st.x0.mi ×
        LNP22.Transcript R κA m nr (n + n') s k K) → PMF Bool) : PMF Bool :=
  (PMF.uniformOfFintype (Matrix (LNP22.Rows κA (n + n') s k) (Fin nr) R)).bind fun Mt =>
  (PMF.uniformOfFintype (Fin J → 𝔽)).bind fun lam =>
  (PMF.uniformOfFintype (Fin μ → 𝔽)).bind fun ξ =>
  (PMF.uniformOfFintype 𝔽ˣ).bind fun ε =>
  (PMF.uniformOfFintype (Fin μ → 𝔽)).bind fun ζ =>
  (PMF.uniformOfFintype 𝔽).bind fun v =>
  (scSim (st.tab.card + 2) (batchH lam st.H) ε ζ (qVal hp.L st.tab (batchφ lam st.φ) ξ ζ v)).bind
    fun sc =>
    (LNP22.simAtt Rg (x0' Rg bF hp st pp' ζ v sc.2.2) padD chD hσ hσρ hσi Ms Mz Mρ Mt).bind
      (D Mt ⟨lam, ξ, ε, ζ, v, sc⟩)

/-- Real is the mixed real game of hop 1, at the base `hst₀` and the law `mixReal`. -/
theorem hyperReal_eq
    (D : Matrix (LNP22.Rows κA (n + n') s k) (Fin nr) R → HView 𝔽 J μ (st.tab.card + 2) →
      Option (LNP22.Chal R q d k N₀ (M + (kF + kF)) K st.x0.mi ×
        LNP22.Transcript R κA m nr (n + n') s k K) → PMF Bool) :
    hyperReal Rg bF st hp pp' x mu psiD padD chD hσ hσρ hσi Ms Mz Mρ D =
      LNP22.zkRealMid Rg (hst₀ Rg bF st hp pp') (mixReal Rg bF st hp x mu)
        (hfA Rg bF st hp pp') (hFA Rg bF st hp pp') psiD padD chD hσ hσρ hσi Ms Mz Mρ D := by
  simp only [hyperReal, LNP22.zkRealMid, mixReal, PMF.bind_bind, PMF.pure_bind]
  rfl

/-- Sim is the mixed simulator of hop 1 at the law `aSim`. -/
theorem hyperSim_eq
    (D : Matrix (LNP22.Rows κA (n + n') s k) (Fin nr) R → HView 𝔽 J μ (st.tab.card + 2) →
      Option (LNP22.Chal R q d k N₀ (M + (kF + kF)) K st.x0.mi ×
        LNP22.Transcript R κA m nr (n + n') s k K) → PMF Bool) :
    hyperSim Rg bF st hp pp' padD chD hσ hσρ hσi Ms Mz Mρ D =
      LNP22.zkSimMid Rg (hst₀ Rg bF st hp pp') (hfA Rg bF st hp pp') (hFA Rg bF st hp pp') padD chD
        hσ hσρ hσi Ms Mz Mρ (aSim st hp) D := by
  simp only [hyperSim, LNP22.zkSimMid, aSim, PMF.bind_bind, PMF.bind_map]
  rfl

/-- **Zero-knowledge of HyperLNP22** (`app:lookup-zk`): one attempt, honest
verifier, non-abort.
- **The hypotheses**:
  - a witness `(x, m_u)` of `R_LU(1)` and `α₀ ∈ 𝒯`;
  - `2 ≠ 0` in `𝔽` (the paper's `q` is odd);
  - LNP22's hypotheses of `attempt_zk_mlwe`: `hproj`, `T` bounding `c x`, `T_ρ` bounding `c ρ`,
    `c* = c`, and the pads.
- **The bound** is LNP22's, `Σ ε_i + ε_RS + Adv^MLWE + ε_B`, plus the masked-evaluation terms
  `(μ − κ)/#𝔽 + 2q^{k−2}/q^κ`, with `k` the size of the basis `bF`. This is the paper's
  `2q^{k−2−κ}` for `k ≥ 2`.
  - The `MLWE` adversary is one explicit reduction, `mlweRed e (knapRedMid … mixReal … D)`.
  - The distinguisher also sees the lookup messages when the attempt aborts. -/
theorem hyper_zk [DecidableEq R] (lamRS : ℕ) {l : ℕ}
    (e : Fin l ⊕ LNP22.Rows κA (n + n') s k ≃ Fin nr)
    (hR : RelLU Rg 1 st x mu) (hα₀ : hp.α₀ ∈ st.tab) (h2 : (2 : 𝔽) ≠ 0)
    (εi : Fin K → ℝ) (hεi : ∀ i, 0 ≤ εi i)
    (hproj : ∀ i, LNP22.ProjectionUpper q (chD.map fun ch => ch.Ri i) (ENNReal.ofReal (εi i)))
    (T Tρ : ℝ) (hT : ∀ ch ∈ chD.support, LNP22.inorm (LNP22.liftCoef Rg (ch.c • x)) ≤ T)
    (hTρ : ∀ ρ ∈ psiD.support, ∀ ch ∈ chD.support, LNP22.inorm (LNP22.liftCoef Rg (ch.c • ρ)) ≤ Tρ)
    (hch : ∀ ch ∈ chD.support, Rg.star ch.c = ch.c)
    (hpad : ∀ s : Fin k → R, (∀ i, Rg.ct (s i) = 0) → padD.map (· + s) = padD)
    (D : Matrix (LNP22.Rows κA (n + n') s k) (Fin nr) R → HView 𝔽 J μ (st.tab.card + 2) →
      Option (LNP22.Chal R q d k N₀ (M + (kF + kF)) K st.x0.mi ×
        LNP22.Transcript R κA m nr (n + n') s k K) → PMF Bool) :
    (hyperReal Rg bF st hp pp' x mu psiD padD chD hσ hσρ hσi
        (fun i => ENNReal.ofReal (LNP22.rejM (st.x0.σi i) (Real.sqrt 337 * st.x0.bound i) lamRS))
        (ENNReal.ofReal (LNP22.rejM st.x0.σ T lamRS))
        (ENNReal.ofReal (LNP22.rejM st.x0.σρ Tρ lamRS))
        D).tvDist
      (hyperSim Rg bF st hp pp' padD chD hσ hσρ hσi
        (fun i => ENNReal.ofReal (LNP22.rejM (st.x0.σi i) (Real.sqrt 337 * st.x0.bound i) lamRS))
        (ENNReal.ofReal (LNP22.rejM st.x0.σ T lamRS))
        (ENNReal.ofReal (LNP22.rejM st.x0.σρ Tρ lamRS))
        D) ≤
      ∑ i, εi i + LNP22.epsRS st.x0 lamRS (fun i => Real.sqrt 337 * st.x0.bound i) T Tρ +
        LNP22.mlweAdv (psiD.map (· ∘ e)) (LNP22.mlweRed e (LNP22.knapRedMid Rg
          (hst₀ Rg bF st hp pp') (mixReal Rg bF st hp x mu) (hfA Rg bF st hp pp')
          (hFA Rg bF st hp pp') padD chD hσ hσρ hσi
          (fun i => ENNReal.ofReal (LNP22.rejM (st.x0.σi i) (Real.sqrt 337 * st.x0.bound i) lamRS))
          (ENNReal.ofReal (LNP22.rejM st.x0.σ T lamRS))
          (ENNReal.ofReal (LNP22.rejM st.x0.σρ Tρ lamRS))
          D)) +
        LNP22.epsB R e + ((μ - κ : ℕ) : ℝ) / Fintype.card 𝔽 +
        ((2 * q ^ (kF - 2) : ℕ) : ℝ) / (q : ℝ) ^ κ := by
  set Ms : Fin K → ℝ≥0∞ := fun i =>
    ENNReal.ofReal (LNP22.rejM (st.x0.σi i) (Real.sqrt 337 * st.x0.bound i) lamRS)
  set Mz := ENNReal.ofReal (LNP22.rejM st.x0.σ T lamRS)
  set Mρ := ENNReal.ofReal (LNP22.rejM st.x0.σρ Tρ lamRS)
  set st₀ := hst₀ Rg bF st hp pp'
  set mixD := mixReal Rg bF st hp x mu
  have hsupp : ∀ wa ∈ mixD.support, ∃ rm gg lam ξ ε ζ,
      wa = ((x, Fin.append mu (writeE Rg bF hp rm gg.1 gg.2)),
        honestLU Rg st hp x mu rm gg lam ξ ε ζ) := by
    intro wa hwa
    simp only [mixD, mixReal, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hwa
    obtain ⟨rm, -, gg, -, lam, -, ξ, -, ε, -, ζ, -, rfl⟩ := hwa
    exact ⟨rm, gg, lam, ξ, ε, ζ, rfl⟩
  have hrel : ∀ wa ∈ mixD.support, LNP22.Rel Rg 1
      (LNP22.stF st₀ (hfA Rg bF st hp pp' wa.2) (hFA Rg bF st hp pp' wa.2)) wa.1.1 wa.1.2 := by
    intro wa hwa
    obtain ⟨rm, gg, lam, ξ, ε, ζ, rfl⟩ := hsupp wa hwa
    exact (hyper_complete Rg bF st hp pp' x mu hR hα₀ rm gg.1 gg.2 lam ξ ε ζ).2.2
  have hT' : ∀ wa ∈ mixD.support, ∀ ch ∈ chD.support,
      LNP22.inorm (LNP22.liftCoef Rg (ch.c • wa.1.1)) ≤ T := by
    intro wa hwa
    obtain ⟨rm, gg, lam, ξ, ε, ζ, rfl⟩ := hsupp wa hwa
    exact hT
  have h1 : (LNP22.zkRealMid Rg st₀ mixD (hfA Rg bF st hp pp') (hFA Rg bF st hp pp') psiD padD chD
      hσ hσρ hσi Ms Mz Mρ D).tvDist (LNP22.zkSimMid Rg st₀ (hfA Rg bF st hp pp')
        (hFA Rg bF st hp pp') padD chD hσ hσρ hσi Ms Mz Mρ (mixD.map Prod.snd) D) ≤
      ∑ i, εi i + LNP22.epsRS st.x0 lamRS (fun i => Real.sqrt 337 * st.x0.bound i) T Tρ +
        LNP22.mlweAdv (psiD.map (· ∘ e)) (LNP22.mlweRed e (LNP22.knapRedMid Rg st₀ mixD
          (hfA Rg bF st hp pp') (hFA Rg bF st hp pp') padD chD hσ hσρ hσi Ms Mz Mρ D)) +
        LNP22.epsB R e :=
    LNP22.attempt_zk_mid Rg st₀ mixD (hfA Rg bF st hp pp') (hFA Rg bF st hp pp') psiD padD chD
      hσ hσρ hσi lamRS e hrel εi hεi hproj T Tρ hT' hTρ hch hpad D
  have hk : Module.finrank (ZMod q) 𝔽 = kF :=
    (Module.finrank_eq_card_basis bF).trans (Fintype.card_fin kF)
  have hb := hp.L.prob_not_good_le hk
  have hq : (q : ℝ≥0∞) ^ κ ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero)
  have hF : (Fintype.card 𝔽 : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hfin1 : ((μ - κ : ℕ) : ℝ≥0∞) / (Fintype.card 𝔽 : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hF
  have hfin2 : ((2 * q ^ (kF - 2) : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ κ ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hq
  have hfin := ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩
  have h3 : (LNP22.zkSimMid Rg st₀ (hfA Rg bF st hp pp') (hFA Rg bF st hp pp') padD chD hσ hσρ hσi
      Ms Mz Mρ (mixD.map Prod.snd) D).tvDist (LNP22.zkSimMid Rg st₀ (hfA Rg bF st hp pp')
        (hFA Rg bF st hp pp') padD chD hσ hσρ hσi Ms Mz Mρ (aSim st hp) D) ≤
      ((μ - κ : ℕ) : ℝ) / Fintype.card 𝔽 + ((2 * q ^ (kF - 2) : ℕ) : ℝ) / (q : ℝ) ^ κ := by
    rw [PMF.tvDist]
    calc _ ≤ ((mixD.map Prod.snd).etvDist (aSim st hp)).toReal :=
          ENNReal.toReal_mono (PMF.etvDist_ne_top _ _)
            (LNP22.zkSimMid_etv_le Rg st₀ _ _ padD chD hσ hσρ
            hσi Ms Mz Mρ _ _ D)
      _ ≤ ((PMF.uniformOfFintype (Fin μ → 𝔽)).toOuterMeasure {ζ | ¬ hp.L.Good q ζ}).toReal :=
          ENNReal.toReal_mono (ne_top_of_le_ne_top hfin hb) (mid_etv_le Rg bF st hp x mu hR hα₀ h2)
      _ ≤ _ := ENNReal.toReal_mono hfin hb
      _ = _ := by
          rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_div, ENNReal.toReal_div,
            ENNReal.toReal_pow]
          simp only [ENNReal.toReal_natCast]
  rw [hyperReal_eq, hyperSim_eq]
  refine (PMF.tvDist_triangle _ (LNP22.zkSimMid Rg st₀ (hfA Rg bF st hp pp') (hFA Rg bF st hp pp')
    padD chD hσ hσρ hσi Ms Mz Mρ (mixD.map Prod.snd) D) _).trans ?_
  linarith

end ZK

end CALLA.Hyper
