import CALLA.Hyper.HStmt
import CALLA.Hyper.ZK
import CALLA.LNP22.ZKAdaptive

/-! # Adaptive zero-knowledge of one HyperLNP22 attempt

The adaptive form of `hyper_zk`: the adversary picks the statement and the witness after seeing the
rows `M` (`mixD M`), and the lookup challenges are a function `chOf` of a seed `sd ← sdD`. In the
non-interactive argument the seed is the lookup rounds' hash answers.

- **The statements** are `HStmt`s (`HStmt.lean`), `R_LU` statements without their table, over the
  fixed table `tab`. Their `R_LNP22` part has `st₀`'s projections, norm data and slots (`Fits`).
- **Hop 1** is `LNP22.attempt_zk_adaptive` with the lookup data in its outcome: the mixture
  `mixH M` draws the adversary's outcome, then the lookup coins and the seed, and outputs the
  extended witness `(x, m_u ++ e)` and the honest lookup messages (`honestLU`). The statement is
  `st₀` with `x_0'(ζ, v, g)`'s constraints at those messages.
- **Hops 2–3** swap the honest lookup messages for the simulated ones (`simMixH`: a uniform `v`,
  and `scPost` of a uniform input). At a good `ζ` the laws agree (`honestLU_law_eq`); the bad `ζ`
  cost `Pr_sd[¬Good ζ]`.
-/

open MvPolynomial ENNReal

namespace CALLA.Hyper

section Rel

variable {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : LNP22.CTRing q d R)
  {κ m r n s k N M K : ℕ}

/-- `R_LNP22` reads the constraints, the projections and the norm bounds: a statement with `st₀`'s
projections and norm bounds has `st₀`'s relation with its own constraints. -/
theorem rel_stAd_of_eq {st st₀ : LNP22.Stmt R d κ m r n s k N M K} (hmi : st.mi = st₀.mi)
    (hPm : HEq st.Pm st₀.Pm) (hb : st.bound = st₀.bound) (A : Matrix (Fin κ) (Fin m) R) {γ : ℝ}
    {x : Fin m → R} {mu : Fin n → R} (h : LNP22.Rel Rg γ st x mu) :
    LNP22.Rel Rg γ (LNP22.stAd st₀ A st.f st.F) x mu := by
  obtain ⟨pp, f, F, mi, Pm, bound, pos, σ, σρ, σi⟩ := st
  obtain ⟨pp₀, f₀, F₀, mi₀, Pm₀, bound₀, pos₀, σ₀, σρ₀, σi₀⟩ := st₀
  dsimp only at hmi hPm hb
  subst hmi hb
  cases hPm
  exact h

end Rel

/-! ## The adaptive games -/

section Adaptive

variable {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : LNP22.CTRing q d R)
  [Fact q.Prime] {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] {kF : ℕ}
  (bF : Module.Basis (Fin kF) (ZMod q) 𝔽) {μ κ N n' κA m nr n s k N₀ M K J : ℕ}
  (tab : Finset (ZMod q)) (hp : HParams q d μ κ N n' kF (tab.card + 2))
  {E A Sd : Type} (xA : A → HStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)

/-- The constraints `f` of `x_0'(ζ, v, g)` at the lookup messages of the data `a`. -/
noncomputable abbrev hfH (a : A × Sd × HView 𝔽 J μ (tab.card + 2)) :
    Fin N₀ → LNP22.Quad (LNP22.Wu m (n + n')) R :=
  (x0' Rg bF hp ((xA a.1).luOf tab) (xA a.1).pp' a.2.2.ζ a.2.2.v a.2.2.sc.2.2).f

/-- The constraints `F` of `x_0'(ζ, v, g)` at the lookup messages of the data `a`. -/
noncomputable abbrev hFH (a : A × Sd × HView 𝔽 J μ (tab.card + 2)) :
    Fin (M + (kF + kF)) → LNP22.Quad (LNP22.Wu m (n + n')) R :=
  (x0' Rg bF hp ((xA a.1).luOf tab) (xA a.1).pp' a.2.2.ζ a.2.2.v a.2.2.sc.2.2).F

/-- The simulated lookup messages at the challenges `ch`, for `v` and `scSim`'s input `u`. -/
noncomputable def simView (x : HStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
    (ch : (Fin J → 𝔽) × (Fin μ → 𝔽) × 𝔽ˣ × (Fin μ → 𝔽)) (v : 𝔽)
    (u : 𝔽 × (Fin μ → Fin (tab.card + 2) → 𝔽)) : HView 𝔽 J μ (tab.card + 2) :=
  ⟨ch.1, ch.2.1, ch.2.2.1, ch.2.2.2, v, scPost (tab.card + 2) (batchH ch.1 x.H) ch.2.2.1 ch.2.2.2
    (qVal hp.L tab (batchφ ch.1 x.φ) ch.2.1 ch.2.2.2 v) u⟩

variable [Fintype 𝔽] (sdD : PMF Sd) (chOf : Sd → (Fin J → 𝔽) × (Fin μ → 𝔽) × 𝔽ˣ × (Fin μ → 𝔽))
  (mixD : Matrix (LNP22.Rows κA (n + n') s k) (Fin nr) R →
    PMF (E ⊕ (((Fin m → R) × (Fin n → R)) × A)))

/-- **The real mixture**: the adversary's outcome; on an attempted one, uniform lookup coins and
the seed, then the extended witness and the honest lookup messages. -/
noncomputable def mixH (Mt : Matrix (LNP22.Rows κA (n + n') s k) (Fin nr) R) :
    PMF (E ⊕ (((Fin m → R) × (Fin (n + n') → R)) × (A × Sd × HView 𝔽 J μ (tab.card + 2)))) :=
  (mixD Mt).bind (Sum.elim (fun e => PMF.pure (Sum.inl e)) fun wa =>
    (PMF.uniformOfFintype (LCoin 𝔽 q μ κ (tab.card + 2))).bind fun lc => sdD.map fun sd =>
      Sum.inr ((wa.1.1, Fin.append wa.1.2 (writeE Rg bF hp lc.1 lc.2.1 lc.2.2)),
        (wa.2, sd, honestLU Rg ((xA wa.2).luOf tab) hp wa.1.1 wa.1.2 lc.1 lc.2 (chOf sd).1
          (chOf sd).2.1 (chOf sd).2.2.1 (chOf sd).2.2.2)))

/-- **The simulated mixture**: the adversary's outcome without the witness; on an attempted one,
the seed, a uniform `v` and a uniform input of `scSim`, then the simulated lookup messages. -/
noncomputable def simMixH (Mt : Matrix (LNP22.Rows κA (n + n') s k) (Fin nr) R) :
    PMF (E ⊕ (A × Sd × HView 𝔽 J μ (tab.card + 2))) :=
  (mixD Mt).bind (Sum.elim (fun e => PMF.pure (Sum.inl e)) fun wa =>
    sdD.bind fun sd => (PMF.uniformOfFintype 𝔽).bind fun v =>
      (PMF.uniformOfFintype (𝔽 × (Fin μ → Fin (tab.card + 2) → 𝔽))).map fun u =>
        Sum.inr (wa.2, sd, simView tab hp (xA wa.2) (chOf sd) v u))

/-- An attempted outcome of the real mixture: the adversary's attempted outcome, the lookup coins
and the seed. -/
theorem mem_support_mixH {Mt : Matrix (LNP22.Rows κA (n + n') s k) (Fin nr) R} {wa'}
    (h : Sum.inr wa' ∈ (mixH Rg bF tab hp xA sdD chOf mixD Mt).support) :
    ∃ wa, Sum.inr wa ∈ (mixD Mt).support ∧ ∃ (lc : LCoin 𝔽 q μ κ (tab.card + 2)) (sd : Sd),
      wa' = ((wa.1.1, Fin.append wa.1.2 (writeE Rg bF hp lc.1 lc.2.1 lc.2.2)),
        (wa.2, sd, honestLU Rg ((xA wa.2).luOf tab) hp wa.1.1 wa.1.2 lc.1 lc.2 (chOf sd).1
          (chOf sd).2.1 (chOf sd).2.2.1 (chOf sd).2.2.2)) := by
  rw [mixH, PMF.mem_support_bind_iff] at h
  obtain ⟨o, ho, h⟩ := h
  rcases o with e0 | wa
  · simp at h
  · simp only [Sum.elim_inr, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image,
      Sum.inr.injEq] at h
    obtain ⟨lc, -, sd, -, rfl⟩ := h
    exact ⟨wa, ho, lc, sd, rfl⟩

/-- **Hops 2–3 for one outcome**: the honest lookup messages (uniform lookup coins, then the seed)
are within `Pr_sd[¬Good ζ]` of the simulated ones. -/
theorem honest_swap_le [DecidableEq 𝔽] (x : HStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
    (w : (Fin m → R) × (Fin n → R)) (a : A) (hR : RelLU Rg 1 (x.luOf tab) w.1 w.2)
    (hα₀ : hp.α₀ ∈ tab) (h2 : (2 : 𝔽) ≠ 0) :
    ((PMF.uniformOfFintype (LCoin 𝔽 q μ κ (tab.card + 2))).bind fun lc => sdD.map fun sd =>
        (Sum.inr (a, sd, honestLU Rg (x.luOf tab) hp w.1 w.2 lc.1 lc.2 (chOf sd).1 (chOf sd).2.1
          (chOf sd).2.2.1 (chOf sd).2.2.2) : E ⊕ (A × Sd × HView 𝔽 J μ (tab.card + 2)))).etvDist
      (sdD.bind fun sd => (PMF.uniformOfFintype 𝔽).bind fun v =>
        (PMF.uniformOfFintype (𝔽 × (Fin μ → Fin (tab.card + 2) → 𝔽))).map fun u =>
          Sum.inr (a, sd, simView tab hp x (chOf sd) v u)) ≤
      sdD.toOuterMeasure {sd | ¬ hp.L.Good q (chOf sd).2.2.2} := by
  have hswap : ((PMF.uniformOfFintype (LCoin 𝔽 q μ κ (tab.card + 2))).bind fun lc =>
      sdD.map fun sd => (Sum.inr (a, sd, honestLU Rg (x.luOf tab) hp w.1 w.2 lc.1 lc.2 (chOf sd).1
        (chOf sd).2.1 (chOf sd).2.2.1 (chOf sd).2.2.2) :
          E ⊕ (A × Sd × HView 𝔽 J μ (tab.card + 2)))) =
      sdD.bind fun sd => (PMF.uniformOfFintype (LCoin 𝔽 q μ κ (tab.card + 2))).map fun lc =>
        Sum.inr (a, sd, honestLU Rg (x.luOf tab) hp w.1 w.2 lc.1 lc.2 (chOf sd).1 (chOf sd).2.1
          (chOf sd).2.2.1 (chOf sd).2.2.2) := by
    simp only [PMF.map, Function.comp_def]
    rw [PMF.bind_comm]
  rw [hswap]
  refine etvDist_bind_le_of_eq_off _ _ _ _ fun sd hsd => ?_
  have hg : hp.L.Good q (chOf sd).2.2.2 := by simpa using hsd
  have h := honestLU_law_eq Rg (x.luOf tab) hp w.1 w.2 hR hα₀ h2 (chOf sd).1 (chOf sd).2.1
    (chOf sd).2.2.1 hg
  rw [← LNP22.uniform_prod (α := (Fin κ → Bool) → ZMod q)
    (β := 𝔽 × (Fin μ → Fin (tab.card + 2) → 𝔽))]
  calc (((PMF.uniformOfFintype ((Fin κ → Bool) → ZMod q)).bind fun rm =>
          (PMF.uniformOfFintype (𝔽 × (Fin μ → Fin (tab.card + 2) → 𝔽))).map (rm, ·)).map fun lc =>
          (Sum.inr (a, sd, honestLU Rg (x.luOf tab) hp w.1 w.2 lc.1 lc.2 (chOf sd).1 (chOf sd).2.1
            (chOf sd).2.2.1 (chOf sd).2.2.2) : E ⊕ (A × Sd × HView 𝔽 J μ (tab.card + 2))))
      = ((PMF.uniformOfFintype ((Fin κ → Bool) → ZMod q)).bind fun rm =>
          (PMF.uniformOfFintype (𝔽 × (Fin μ → Fin (tab.card + 2) → 𝔽))).bind fun gg =>
            PMF.pure (honestLU Rg (x.luOf tab) hp w.1 w.2 rm gg (chOf sd).1 (chOf sd).2.1
              (chOf sd).2.2.1 (chOf sd).2.2.2)).map fun L =>
            (Sum.inr (a, sd, L) : E ⊕ (A × Sd × HView 𝔽 J μ (tab.card + 2))) := by
        simp only [PMF.map_bind, PMF.map_comp, PMF.pure_map]
        congr 1
    _ = ((PMF.uniformOfFintype 𝔽).bind fun v =>
          (scSim (tab.card + 2) (batchH (chOf sd).1 x.H) (chOf sd).2.2.1 (chOf sd).2.2.2
            (qVal hp.L tab (batchφ (chOf sd).1 x.φ) (chOf sd).2.1 (chOf sd).2.2.2 v)).map
            fun sc => (⟨(chOf sd).1, (chOf sd).2.1, (chOf sd).2.2.1, (chOf sd).2.2.2, v, sc⟩ :
              HView 𝔽 J μ (tab.card + 2))).map fun L =>
            (Sum.inr (a, sd, L) : E ⊕ (A × Sd × HView 𝔽 J μ (tab.card + 2))) := by
        have h' : ((PMF.uniformOfFintype ((Fin κ → Bool) → ZMod q)).bind fun rm =>
            (PMF.uniformOfFintype (𝔽 × (Fin μ → Fin (tab.card + 2) → 𝔽))).bind fun gg =>
              PMF.pure (honestLU Rg (x.luOf tab) hp w.1 w.2 rm gg (chOf sd).1 (chOf sd).2.1
                (chOf sd).2.2.1 (chOf sd).2.2.2)) =
            (PMF.uniformOfFintype 𝔽).bind fun v =>
              (scSim (tab.card + 2) (batchH (chOf sd).1 x.H) (chOf sd).2.2.1 (chOf sd).2.2.2
                (qVal hp.L tab (batchφ (chOf sd).1 x.φ) (chOf sd).2.1 (chOf sd).2.2.2 v)).map
                fun sc => (⟨(chOf sd).1, (chOf sd).2.1, (chOf sd).2.2.1, (chOf sd).2.2.2, v, sc⟩ :
                  HView 𝔽 J μ (tab.card + 2)) := h
        rw [h']
    _ = _ := by
        simp only [PMF.map_bind, scSim, PMF.map_comp]
        rfl

variable [Fintype R] (st₀ : LNP22.Stmt R d κA m nr (n + n') s k N₀ (M + (kF + kF)) K)
  (psiD : PMF (Fin nr → R)) (padD : PMF (Fin k → R))
  (chD : PMF (LNP22.Chal R q d k N₀ (M + (kF + kF)) K st₀.mi))
  (hσ : 0 < st₀.σ) (hσρ : 0 < st₀.σρ) (hσi : ∀ i, 0 < st₀.σi i)

/-- **Adaptive zero-knowledge of one HyperLNP22 attempt** (`app:lookup-zk`,
non-abort honest-verifier, under `MLWE`), when the statement and the witness depend on the rows
`M` and the lookup challenges are `chOf` of a seed `sd ← sdD`.
- **The hypotheses**: on every attempted outcome of `mixD M`, a witness of `R_LU(1)` for a
  statement that fits `st₀`; `α₀ ∈ 𝒯`; `2 ≠ 0` in `𝔽`; and `attempt_zk_adaptive`'s.
- **Real** is `zkRealAd` at the real mixture `mixH`; **Sim** is `zkSimAd` at the simulated
  mixture `simMixH`, which uses no witness.
- **The bound** is `attempt_zk_adaptive`'s, `Σ ε_i + ε_RS + Adv^MLWE + ε_B`, plus
  `Pr_sd[¬Good ζ]`. -/
theorem hyper_zk_adaptive [NeZero q] [DecidableEq R] [DecidableEq 𝔽] (lam : ℕ) {l : ℕ}
    (e : Fin l ⊕ LNP22.Rows κA (n + n') s k ≃ Fin nr)
    (hR : ∀ Mt wa, Sum.inr wa ∈ (mixD Mt).support →
      RelLU Rg 1 ((xA wa.2).luOf tab) wa.1.1 wa.1.2 ∧ Fits st₀ (xA wa.2).x0)
    (hα₀ : hp.α₀ ∈ tab) (h2 : (2 : 𝔽) ≠ 0) (εi : Fin K → ℝ) (hεi : ∀ i, 0 ≤ εi i)
    (hproj : ∀ i, LNP22.ProjectionUpper q (chD.map fun ch => ch.Ri i) (ENNReal.ofReal (εi i)))
    (T Tρ : ℝ)
    (hT : ∀ Mt wa, Sum.inr wa ∈ (mixD Mt).support →
      ∀ ch ∈ chD.support, LNP22.inorm (LNP22.liftCoef Rg (ch.c • wa.1.1)) ≤ T)
    (hTρ : ∀ ρ ∈ psiD.support, ∀ ch ∈ chD.support, LNP22.inorm (LNP22.liftCoef Rg (ch.c • ρ)) ≤ Tρ)
    (hch : ∀ ch ∈ chD.support, Rg.star ch.c = ch.c)
    (hpad : ∀ s : Fin k → R, (∀ i, Rg.ct (s i) = 0) → padD.map (· + s) = padD)
    (D₀ : Matrix (LNP22.Rows κA (n + n') s k) (Fin nr) R → E → PMF Bool)
    (D : Matrix (LNP22.Rows κA (n + n') s k) (Fin nr) R → A × Sd × HView 𝔽 J μ (tab.card + 2) →
      LNP22.View q st₀ → PMF Bool) :
    (LNP22.zkRealAd Rg st₀ (mixH Rg bF tab hp xA sdD chOf mixD) (fun a => (xA a.1).pp'.A)
        (hfH Rg bF tab hp xA) (hFH Rg bF tab hp xA) psiD padD chD hσ hσρ hσi
        (fun i => ENNReal.ofReal (LNP22.rejM (st₀.σi i) (Real.sqrt 337 * st₀.bound i) lam))
        (ENNReal.ofReal (LNP22.rejM st₀.σ T lam)) (ENNReal.ofReal (LNP22.rejM st₀.σρ Tρ lam))
        D₀ D).tvDist
      (LNP22.zkSimAd Rg st₀ (fun a => (xA a.1).pp'.A) (hfH Rg bF tab hp xA) (hFH Rg bF tab hp xA)
        padD chD hσ hσρ hσi
        (fun i => ENNReal.ofReal (LNP22.rejM (st₀.σi i) (Real.sqrt 337 * st₀.bound i) lam))
        (ENNReal.ofReal (LNP22.rejM st₀.σ T lam)) (ENNReal.ofReal (LNP22.rejM st₀.σρ Tρ lam))
        (simMixH tab hp xA sdD chOf mixD) D₀ D) ≤
      ∑ i, εi i + LNP22.epsRS st₀ lam (fun i => Real.sqrt 337 * st₀.bound i) T Tρ +
        LNP22.mlweAdv (psiD.map (· ∘ e)) (LNP22.mlweRed e (LNP22.knapRedAd Rg st₀
          (mixH Rg bF tab hp xA sdD chOf mixD) (fun a => (xA a.1).pp'.A) (hfH Rg bF tab hp xA)
          (hFH Rg bF tab hp xA) padD chD hσ hσρ hσi
          (fun i => ENNReal.ofReal (LNP22.rejM (st₀.σi i) (Real.sqrt 337 * st₀.bound i) lam))
          (ENNReal.ofReal (LNP22.rejM st₀.σ T lam)) (ENNReal.ofReal (LNP22.rejM st₀.σρ Tρ lam))
          D₀ D)) +
        LNP22.epsB R e +
        ((sdD.map fun sd => (chOf sd).2.2.2).toOuterMeasure {ζ | ¬ hp.L.Good q ζ}).toReal := by
  set Ms : Fin K → ℝ≥0∞ := fun i =>
    ENNReal.ofReal (LNP22.rejM (st₀.σi i) (Real.sqrt 337 * st₀.bound i) lam)
  set Mz := ENNReal.ofReal (LNP22.rejM st₀.σ T lam)
  set Mρ := ENNReal.ofReal (LNP22.rejM st₀.σρ Tρ lam)
  have hrel : ∀ Mt wa', Sum.inr wa' ∈ (mixH Rg bF tab hp xA sdD chOf mixD Mt).support →
      LNP22.Rel Rg 1 (LNP22.stAd st₀ (xA wa'.2.1).pp'.A (hfH Rg bF tab hp xA wa'.2)
        (hFH Rg bF tab hp xA wa'.2)) wa'.1.1 wa'.1.2 := by
    intro Mt wa' h
    obtain ⟨wa, hwa, lc, sd, rfl⟩ := mem_support_mixH Rg bF tab hp xA sdD chOf mixD h
    obtain ⟨hRL, hmi, hPm, hb, -⟩ := hR Mt wa hwa
    exact rel_stAd_of_eq Rg (st := x0' Rg bF hp ((xA wa.2).luOf tab) (xA wa.2).pp' (chOf sd).2.2.2
        (honestLU Rg ((xA wa.2).luOf tab) hp wa.1.1 wa.1.2 lc.1 lc.2 (chOf sd).1 (chOf sd).2.1
          (chOf sd).2.2.1 (chOf sd).2.2.2).v
        (honestLU Rg ((xA wa.2).luOf tab) hp wa.1.1 wa.1.2 lc.1 lc.2 (chOf sd).1 (chOf sd).2.1
          (chOf sd).2.2.1 (chOf sd).2.2.2).sc.2.2) hmi hPm hb _
      (hyper_complete Rg bF ((xA wa.2).luOf tab) hp (xA wa.2).pp' wa.1.1 wa.1.2 hRL hα₀ lc.1 lc.2.1
        lc.2.2 (chOf sd).1 (chOf sd).2.1 ((chOf sd).2.2.1 : 𝔽) (chOf sd).2.2.2).2.2
  have hT' : ∀ Mt wa', Sum.inr wa' ∈ (mixH Rg bF tab hp xA sdD chOf mixD Mt).support →
      ∀ ch ∈ chD.support, LNP22.inorm (LNP22.liftCoef Rg (ch.c • wa'.1.1)) ≤ T := by
    intro Mt wa' h
    obtain ⟨wa, hwa, lc, sd, rfl⟩ := mem_support_mixH Rg bF tab hp xA sdD chOf mixD h
    exact hT Mt wa hwa
  have h1 := LNP22.attempt_zk_adaptive Rg st₀ (mixH Rg bF tab hp xA sdD chOf mixD)
    (fun a => (xA a.1).pp'.A) (hfH Rg bF tab hp xA) (hFH Rg bF tab hp xA) psiD padD chD hσ hσρ hσi
    lam e hrel εi hεi hproj T Tρ hT' hTρ hch hpad D₀ D
  set δ := (sdD.map fun sd => (chOf sd).2.2.2).toOuterMeasure {ζ | ¬ hp.L.Good q ζ} with hδdef
  have hδ : δ ≠ ⊤ := ne_top_of_le_ne_top one_ne_top
    ((MeasureTheory.measure_mono (Set.subset_univ _)).trans (le_of_eq
      ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _))))
  have hmix : ∀ Mt, ((mixH Rg bF tab hp xA sdD chOf mixD Mt).map (Sum.map id Prod.snd)).etvDist
      (simMixH tab hp xA sdD chOf mixD Mt) ≤ δ := by
    intro Mt
    rw [mixH, simMixH, PMF.map_bind]
    refine etvDist_bind_le_of_le_on _ _ _ _ fun o ho => ?_
    rcases o with e0 | wa
    · simp only [Sum.elim_inl, PMF.pure_map, Sum.map_inl, id, PMF.etvDist_self]
      exact bot_le
    · obtain ⟨hRL, -⟩ := hR Mt wa ho
      simp only [Sum.elim_inr, PMF.map_bind, PMF.map_comp, Function.comp_def, Sum.map_inr]
      refine (honest_swap_le Rg tab hp sdD chOf (xA wa.2) wa.1 wa.2 hRL hα₀ h2).trans (le_of_eq ?_)
      rw [hδdef, PMF.toOuterMeasure_map_apply]
      rfl
  have h2' := LNP22.zkSimAd_etv_le Rg st₀ (fun a => (xA a.1).pp'.A) (hfH Rg bF tab hp xA)
    (hFH Rg bF tab hp xA) padD chD hσ hσρ hσi Ms Mz Mρ _ _ δ hmix D₀ D
  have h2r := ENNReal.toReal_mono hδ h2'
  rw [← PMF.tvDist] at h2r
  refine (PMF.tvDist_triangle _ (LNP22.zkSimAd Rg st₀ (fun a => (xA a.1).pp'.A)
    (hfH Rg bF tab hp xA) (hFH Rg bF tab hp xA) padD chD hσ hσρ hσi Ms Mz Mρ
    (fun Mt => (mixH Rg bF tab hp xA sdD chOf mixD Mt).map (Sum.map id Prod.snd)) D₀ D) _).trans ?_
  linarith

end Adaptive

end CALLA.Hyper
