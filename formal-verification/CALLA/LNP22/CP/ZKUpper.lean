import CALLA.LNP22.CP.ZKKnap

/-! # From the staged real prover to the simulator (`cp_zk`, hops 4–7)

`G3` is the game after hops 1–3: the stages before the proof, then the staged game whose outcome
is the first accepted of `T` real attempts with fresh answers (`realStagedV`).

- **Hop 4** (`G3_G4_le`): the real attempts against the ideal ones, `T·ε_RS`.
- **Hops 5–6a**: `knap₁_true`, `knap₁_false`, `uHide_ideal_eq_sim`.
- **Hop 7**: `zkGame_true_eq_hideGame_false` and `cp_hide`.

`upper_le`: `|G3 − Sim| ≤ T·ε_RS + Adv^mknap(zkRed₁) + Adv^mknap(cpHideRed (zkHide cpSim))`. -/

open ENNReal Matrix OracleComp OracleSpec

namespace CALLA.LNP22

section Upper

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M : ℕ} (pa : CPParams Y R q d κ m r n s k N M) {PP : Type}
  (keyOf : PP → CALLA.LNP22.PP R κ m r n s k) (Xo : Type) [SampleableType Y]
  [DecidableEq (CPXc Xo R Y d κ m r n s k N M)] [Inhabited Y] [Fintype R] [DecidableEq R]
  [Fintype Y] [Nonempty Y]
  (B : CP.ZKAdv PP (Fin m → R) (Fin n → R) (Stmt R d κ m r n s k N M 0) (Fin κ → R) (L n s → R)
    (CPProof R Y κ m r n s k) (CPX Xo R Y d κ m r n s k N M) Y)

/-- `ε_RS` at the parameters. -/
noncomputable def CPParams.epsR : ℝ≥0∞ :=
  ENNReal.ofReal (epsRS pa.st₀ pa.lam (fun i => Real.sqrt 337 * pa.st₀.bound i) pa.Tz pa.Tρ)

/-- **The proof stage after hops 1–3** at `pp` and `ρ`: the pads, then the staged game whose outcome
is the first accepted of `T` real attempts with fresh answers. -/
noncomputable def realStagedV (T : ℕ) (pp : PP) (ρ : Fin r → R) (x : Fin m → R) (mu : Fin n → R)
    (tA : Fin κ → R) (tB : L n s → R) (cns : Stmt R d κ m r n s k N M 0) (st : B.S₃)
    (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache) : ℝ≥0∞ :=
  ∑' p, pa.padD p * stagedV Xo c cns tA tB (fun y₀ y₁ =>
    (FS.firstD (cpRealA Rg pa (keyOf pp) cns.f cns.F (x, mu) ρ p y₀ y₁) T).map fun o =>
      ((keyOf pp).Bp *ᵥ ρ + p, p + s0 Rg pa cns x mu y₀, o)) (fun π => runRO (B.guess st π))

/-- **The game after hops 1–3.** -/
noncomputable def G3 (setup : ProbComp PP) (T : ℕ) : ℝ≥0∞ :=
  ∑' ρ, pa.psiD ρ * ∑' pp, Pr[= pp | setup] * Wf Rg pa keyOf Xo B pp
    (fun x => (keyOf pp).A *ᵥ x + (keyOf pp).Aρ *ᵥ ρ) (fun mu => (keyOf pp).B *ᵥ ρ + Sum.elim mu 0)
    (realStagedV Rg pa keyOf Xo B T pp ρ)

/-- **The game after hop 4** (`knap₁_true`'s). -/
noncomputable def G4 (setup : ProbComp PP) (T : ℕ) : ℝ≥0∞ :=
  ∑' ρ, pa.psiD ρ * ∑' pp, Pr[= pp | setup] * Wf Rg pa keyOf Xo B pp
    (fun x => (keyOf pp).A *ᵥ x + (keyOf pp).Aρ *ᵥ ρ) (fun mu => (keyOf pp).B *ᵥ ρ + Sum.elim mu 0)
    (fun x mu tA tB cns st c => ∑' ph, pa.phD T ph * uVal Rg pa Xo B T pp
      ((keyOf pp).Bp *ᵥ ρ, (keyOf pp).BΦ ⬝ᵥ ρ, ph.1, ph.2) x mu tA tB cns st c)

omit [DecidableEq R] [SampleableType Y] [Inhabited Y] [Fintype R] in
theorem idealD_map_eq (cns : Stmt R d κ m r n s k N M 0) (x : Fin m → R) (mu : Fin n → R)
    (tA : Fin κ → R) (tB : L n s → R) (uB : L n s → R) (up : Fin k → R) (uΦ : R) (p : Fin k → R)
    (y₀ y₁ : Y) :
    pa.idealD.map (fun a => (zOf a.1).map fun zz =>
        (trV Rg cns x mu tA tB uB up uΦ (chal3 pa.dc cns.mi ![y₀, y₁, a.2]) p zz, a.2)) =
      cpIdealA Rg pa cns x mu tA tB uB up uΦ p y₀ y₁ := by
  simp only [CPParams.idealD, cpIdealA, PMF.map_bind, PMF.map_comp]
  simp only [← PMF.bind_pure_comp, Function.comp_def]
  exact PMF.bind_comm _ _ _

omit [DecidableEq R] [Fintype R] in
/-- The hybrid's proof stage at fixed `u_p`, `u_Φ`, through `stagedV`. -/
theorem uVal_stagedV (T : ℕ) (pp : PP) (up : Fin k → R) (uΦ : R) (x : Fin m → R) (mu : Fin n → R)
    (tA : Fin κ → R) (tB : L n s → R) (cns : Stmt R d κ m r n s k N M 0) (st : B.S₃)
    (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache) :
    ∑' ph, pa.phD T ph * uVal Rg pa Xo B T pp (up, uΦ, ph.1, ph.2) x mu tA tB cns st c =
      ∑' p, pa.padD p * stagedV Xo c cns tA tB (fun y₀ y₁ =>
        (FS.firstD (cpIdealA Rg pa cns x mu tA tB (tB - Sum.elim mu 0) up uΦ p y₀ y₁) T).map
          fun o => (up + p, p + s0 Rg pa cns x mu y₀, o)) (fun π => runRO (B.guess st π)) := by
  simp only [CPParams.phD, tsum_bind_mul, tsum_map_mul]
  refine tsum_congr fun p => congrArg _ ?_
  refine (stagedP_mix Xo c cns tA tB (pmfPi fun _ : Fin T => pa.idealD)
    (fun h => uStrat Rg pa cns x mu tA tB (up, uΦ, p, h)) _).trans ?_
  congr 1
  funext y₀ y₁
  rw [← idealD_map_eq, ← FS.firstOf_law, PMF.map_comp]
  rfl

omit [DecidableEq R] in
/-- **Hop 4 at one honest outcome**, both ways: the real attempts against the ideal ones. -/
theorem hop4_outcome (T : ℕ) (pp : PP) (ρ : Fin r → R) (x : Fin m → R) (mu : Fin n → R)
    (cns : Stmt R d κ m r n s k N M 0) (st : B.S₃)
    (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (hR : CPRh Rg pa (keyOf pp) x mu cns)
    (hTρ : ∀ y, inorm (liftCoef Rg (pa.dc.c y • ρ)) ≤ pa.Tρ)
    (hch : ∀ y, Rg.star (pa.dc.c y) = pa.dc.c y) :
    realStagedV Rg pa keyOf Xo B T pp ρ x mu ((keyOf pp).A *ᵥ x + (keyOf pp).Aρ *ᵥ ρ)
        ((keyOf pp).B *ᵥ ρ + Sum.elim mu 0) cns st c ≤
      ∑' ph, pa.phD T ph * uVal Rg pa Xo B T pp ((keyOf pp).Bp *ᵥ ρ, (keyOf pp).BΦ ⬝ᵥ ρ, ph.1, ph.2)
        x mu ((keyOf pp).A *ᵥ x + (keyOf pp).Aρ *ᵥ ρ) ((keyOf pp).B *ᵥ ρ + Sum.elim mu 0) cns st c +
        T * pa.epsR ∧
    ∑' ph, pa.phD T ph * uVal Rg pa Xo B T pp ((keyOf pp).Bp *ᵥ ρ, (keyOf pp).BΦ ⬝ᵥ ρ, ph.1, ph.2)
        x mu ((keyOf pp).A *ᵥ x + (keyOf pp).Aρ *ᵥ ρ) ((keyOf pp).B *ᵥ ρ + Sum.elim mu 0) cns st c ≤
      realStagedV Rg pa keyOf Xo B T pp ρ x mu ((keyOf pp).A *ᵥ x + (keyOf pp).Aρ *ᵥ ρ)
        ((keyOf pp).B *ᵥ ρ + Sum.elim mu 0) cns st c + T * pa.epsR := by
  obtain ⟨f, F, rfl⟩ : ∃ f F, cns = stK pa.st₀ (keyOf pp) f F := ⟨_, _, hR.1⟩
  rw [uVal_stagedV]
  simp only [add_sub_cancel_right]
  have hT : ∀ p y₀ y₁, (FS.firstD (cpRealA Rg pa (keyOf pp) f F (x, mu) ρ p y₀ y₁) T).etvDist
      (FS.firstD (cpIdealA Rg pa (stK pa.st₀ (keyOf pp) f F) x mu
        ((keyOf pp).A *ᵥ x + (keyOf pp).Aρ *ᵥ ρ) ((keyOf pp).B *ᵥ ρ + Sum.elim mu 0)
        ((keyOf pp).B *ᵥ ρ) ((keyOf pp).Bp *ᵥ ρ) ((keyOf pp).BΦ ⬝ᵥ ρ) p y₀ y₁) T) ≤
      T * pa.epsR := fun p y₀ y₁ =>
    (firstD_etv_le _ _ T).trans (mul_le_mul' le_rfl (cpRealA_etv_le Rg pa (keyOf pp) f F (x, mu) ρ p
      y₀ y₁ hR.2.1.exact hch hR.2.2 hTρ))
  have hsum : ∀ X Z : (Fin k → R) → ℝ≥0∞, (∀ p, X p ≤ Z p + T * pa.epsR) →
      ∑' p, pa.padD p * X p ≤ ∑' p, pa.padD p * Z p + T * pa.epsR := fun X Z h => by
    calc _ ≤ ∑' p, pa.padD p * (Z p + T * pa.epsR) :=
          ENNReal.tsum_le_tsum fun p => mul_le_mul' le_rfl (h p)
      _ = _ := by simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe,
          one_mul]
  constructor
  · refine hsum _ _ fun p => ?_
    exact stagedV_le Xo c _ _ _ _ _ _ _ _ (fun y₀ y₁ => hT p y₀ y₁) _
  · refine hsum _ _ fun p => ?_
    exact stagedV_le Xo c _ _ _ _ _ _ _ _ (fun y₀ y₁ => (PMF.etvDist_comm _ _).trans_le
      (hT p y₀ y₁)) _

omit [Fintype R] [DecidableEq R] [Fintype Y] [Nonempty Y] [Inhabited Y] [SampleableType Y] in
/-- Averages of values that are close on the supports are close. -/
theorem mix_le {A P : Type} (μ : PMF A) (setup : ProbComp P) (F G : A → P → ℝ≥0∞) (ε : ℝ≥0∞)
    (h : ∀ a ∈ μ.support, ∀ pp ∈ support setup, F a pp ≤ G a pp + ε) :
    ∑' a, μ a * ∑' pp, Pr[= pp | setup] * F a pp ≤
      ∑' a, μ a * ∑' pp, Pr[= pp | setup] * G a pp + ε := by
  have hm : ∀ {x : P}, Pr[= x | setup] ≠ 0 → x ∈ support setup :=
    fun h => by by_contra h'; exact h ((probOutput_eq_zero_iff _ _).mpr h')
  calc _ ≤ ∑' a, μ a * (∑' pp, Pr[= pp | setup] * G a pp + ε) := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        rcases eq_or_ne (μ a) 0 with ha | ha
        · simp [ha]
        refine mul_le_mul' le_rfl ?_
        calc _ ≤ ∑' pp, Pr[= pp | setup] * (G a pp + ε) := by
              refine ENNReal.tsum_le_tsum fun pp => ?_
              rcases eq_or_ne (Pr[= pp | setup]) 0 with hp | hp
              · simp [hp]
              exact mul_le_mul' le_rfl (h a ((PMF.mem_support_iff _ _).mpr ha) pp (hm hp))
          _ ≤ _ := by
              simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right]
              exact add_le_add le_rfl (mul_le_of_le_one_left' tsum_probOutput_le_one)
    _ = _ := by simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

omit [DecidableEq R] in
/-- **Hop 4**: the games after hops 3 and 4 are within `T·ε_RS`, both ways. -/
theorem G3_G4_le (setup : ProbComp PP) (T : ℕ)
    (hTρ : ∀ ρ ∈ pa.psiD.support, ∀ y, inorm (liftCoef Rg (pa.dc.c y • ρ)) ≤ pa.Tρ)
    (hch : ∀ y, Rg.star (pa.dc.c y) = pa.dc.c y) :
    G3 Rg pa keyOf Xo B setup T ≤ G4 Rg pa keyOf Xo B setup T + T * pa.epsR ∧
      G4 Rg pa keyOf Xo B setup T ≤ G3 Rg pa keyOf Xo B setup T + T * pa.epsR := by
  constructor
  · exact mix_le pa.psiD setup _ _ _ fun ρ hρ pp _ => Wf_le Rg pa keyOf Xo B pp _ _ _ _ _
      fun a _ b _ c _ hR => (hop4_outcome Rg pa keyOf Xo B T pp ρ a.1.1 b.1.1 c.1.1 c.1.2 c.2 hR
        (hTρ ρ hρ) hch).1
  · exact mix_le pa.psiD setup _ _ _ fun ρ hρ pp _ => Wf_le Rg pa keyOf Xo B pp _ _ _ _ _
      fun a _ b _ c _ hR => (hop4_outcome Rg pa keyOf Xo B T pp ρ a.1.1 b.1.1 c.1.1 c.1.2 c.2 hR
        (hTρ ρ hρ) hch).2

omit [Fintype R] [DecidableEq R] [Fintype Y] [Nonempty Y] [Inhabited Y] [SampleableType Y] in
/-- Two values within `ε` of each other both ways, as reals. -/
theorem abs_toReal_sub_le {a b ε : ℝ≥0∞} (hb : b ≠ ⊤) (hε : ε ≠ ⊤) (h₁ : a ≤ b + ε)
    (h₂ : b ≤ a + ε) : |a.toReal - b.toReal| ≤ ε.toReal := by
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hb, hε⟩) h₁
  have e1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hb, hε⟩) h₁
  have e2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha, hε⟩) h₂
  rw [ENNReal.toReal_add hb hε] at e1
  rw [ENNReal.toReal_add ha hε] at e2
  rw [abs_sub_le_iff]
  constructor <;> linarith

omit [DecidableEq R] in
/-- **The simulator's idealized hiding game in the skeleton.** -/
theorem hideSim_true_eq [SampleableType (Fin κ → R)] [SampleableType (L n s → R)]
    (setup : ProbComp PP) (T : ℕ) :
    mixPr ((cpArg Rg pa keyOf Xo T).tapeD.bind fun t =>
        ((cpArg Rg pa keyOf Xo T).zkHide (cpSim Rg pa (PP := PP) Xo T) B).tapeD.map fun r => (t, r))
      ((cpArg Rg pa keyOf Xo T).hideGame setup
        ((cpArg Rg pa keyOf Xo T).zkHide (cpSim Rg pa (PP := PP) Xo T) B) true) true =
      ∑' pp, Pr[= pp | setup] * ∑' st, pa.simTapeD T st * WfU Rg pa keyOf Xo B pp
        (fun _ _ tA tB cns st₃ c => Pr[= true | ((cpSim Rg pa (PP := PP) Xo T).simP pp (tA, tB, cns) st >>=
          fun π => runRO (B.guess st₃ π)).run' c]) := by
  have hcore : ∀ pp st, Pr[= true | idealCore Xo
      ((cpArg Rg pa keyOf Xo T).zkHide (cpSim Rg pa (PP := PP) Xo T) B) pp st] =
      WfU Rg pa keyOf Xo B pp (fun x mu tA tB cns st₃ c => Pr[= true |
        ((cpSim Rg pa (PP := PP) Xo T).simP pp (tA, tB, cns) st >>=
          fun π => runRO (B.guess st₃ π)).run' c]) := fun pp st =>
    idealCore_zkHideP_eq Rg pa keyOf Xo B T (cpSim Rg pa (PP := PP) Xo T).tapeD
      (fun pp _ _ tA tB cns r => (cpSim Rg pa (PP := PP) Xo T).simP pp (tA, tB, cns) r) pp st
  unfold mixPr
  rw [tsum_bind_mul_eq]
  simp_rw [tsum_map_mul, hideGame_true_eq, hcore]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun pp => tsum_congr fun st => by
    rw [show ((cpArg Rg pa keyOf Xo T).zkHide (cpSim Rg pa (PP := PP) Xo T) B).tapeD =
      pa.simTapeD T from rfl]
    exact mul_left_comm _ _ _

omit [DecidableEq R] in
/-- **Hops 4–7**: the game after hops 1–3 is within `T·ε_RS` plus two knapsack advantages of the
simulated side. -/
theorem upper_le [SampleableType (Fin κ → R)] [SampleableType (L n s → R)] (T : ℕ)
    (setup : ProbComp PP) (S : Matrix (Rows κ n s k) (Fin r) R → ProbComp PP)
    (hS : FS.lawP setup = (PMF.uniformOfFintype _).bind fun Mt => FS.lawP (S Mt))
    (hkey : ∀ Mt, ∀ pp ∈ support (S Mt), keyOf pp = CALLA.LNP22.keyOf (keyOf pp).A Mt)
    (hTρ : ∀ ρ ∈ pa.psiD.support, ∀ y, inorm (liftCoef Rg (pa.dc.c y • ρ)) ≤ pa.Tρ)
    (hch : ∀ y, Rg.star (pa.dc.c y) = pa.dc.c y)
    (hpad : ∀ s : Fin k → R, (∀ i, Rg.ct (s i) = 0) → pa.padD.map (· + s) = pa.padD) :
    |(G3 Rg pa keyOf Xo B setup T).toReal -
        (mixPr ((cpArg Rg pa keyOf Xo T).tapes (cpSim Rg pa Xo T))
          ((cpArg Rg pa keyOf Xo T).zkGame setup (cpSim Rg pa Xo T) B true) true).toReal| ≤
      T * pa.epsR.toReal + mknapAdv pa.psiD (zkRed₁ Rg pa keyOf Xo B S T) +
        mknapAdv pa.psiD (cpHideRed keyOf Xo S
          ((cpArg Rg pa keyOf Xo T).zkHide (cpSim Rg pa (PP := PP) Xo T) B)) := by
  classical
  set B' := (cpArg Rg pa keyOf Xo T).zkHide (cpSim Rg pa (PP := PP) Xo T) B
  set D := (cpArg Rg pa keyOf Xo T).tapeD.bind fun t => B'.tapeD.map fun r => (t, r)
  have h34 := G3_G4_le Rg pa keyOf Xo B setup T hTρ hch
  have hk1 : G4 Rg pa keyOf Xo B setup T = mknapGame pa.psiD (zkRed₁ Rg pa keyOf Xo B S T) true true :=
    (knap₁_true Rg pa keyOf Xo B T setup S hS hkey).symm
  have hk2 : mknapGame pa.psiD (zkRed₁ Rg pa keyOf Xo B S T) false true =
      mixPr D ((cpArg Rg pa keyOf Xo T).hideGame setup B' true) true := by
    rw [knap₁_false Rg pa keyOf Xo B T setup S hS, hideSim_true_eq]
    exact tsum_congr fun pp => congrArg _ (uHide_ideal_eq_sim Rg pa keyOf Xo B T hpad pp)
  have hsim := CP.mixPr_zk_true_eq_hide_false setup (cpArg Rg pa keyOf Xo T)
    (cpSim Rg pa (PP := PP) Xo T) B
  have hcp := cp_hide Rg pa keyOf Xo T setup S hS hkey B'
  rw [CP.CPArg.hideAdv] at hcp
  have hadv : mknapAdv pa.psiD (zkRed₁ Rg pa keyOf Xo B S T) =
      |(mknapGame pa.psiD (zkRed₁ Rg pa keyOf Xo B S T) true true).toReal -
        (mknapGame pa.psiD (zkRed₁ Rg pa keyOf Xo B S T) false true).toReal| := by
    rw [mknapAdv, tvDist_bool]
  have hεt : (T : ℝ≥0∞) * pa.epsR ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    ENNReal.ofReal_ne_top
  have h4 : |(G3 Rg pa keyOf Xo B setup T).toReal - (G4 Rg pa keyOf Xo B setup T).toReal| ≤
      T * pa.epsR.toReal := by
    have := abs_toReal_sub_le (by rw [hk1]; exact PMF.apply_ne_top _ _) hεt h34.1 h34.2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
  rw [hsim]
  have htri : ∀ a b d e : ℝ, |a - e| ≤ |a - b| + |b - d| + |d - e| := fun a b d e => by
    calc |a - e| ≤ |a - b| + |b - e| := abs_sub_le _ _ _
      _ ≤ |a - b| + (|b - d| + |d - e|) := add_le_add le_rfl (abs_sub_le _ _ _)
      _ = _ := (add_assoc _ _ _).symm
  refine (htri _ (mknapGame pa.psiD (zkRed₁ Rg pa keyOf Xo B S T) true true).toReal
    (mixPr D ((cpArg Rg pa keyOf Xo T).hideGame setup B' true) true).toReal _).trans ?_
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [← hk1]; exact h4
  · rw [hadv, hk2]
  · rw [abs_sub_comm]; exact le_of_eq hcp

end Upper

end CALLA.LNP22
