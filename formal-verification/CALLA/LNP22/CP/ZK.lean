import CALLA.LNP22.CP.ZKLower

/-! # Zero-knowledge of the commit-then-prove LNP22 (`section:lnp22`, `cp_zk`)

`cp_zk`: the simulation advantage `Adv_LNP22` of `cpArg` against `cpSim` is at most
`(Q_A + Q_B + Q_C)·q^{−(d−1)k} + C(T,2)·collY + T·Q₂·gmax + T·ε_RS + Adv^mknap(zkRed₁) +
Adv^mknap(cpHideRed (zkHide cpSim))`.

- `Q_A`, `Q_B`, `Q_C` bound the adversary's queries to `H` at non-outer points in its three choices,
  `Q₂` in its guess.
- **Hops 1–3** (`lower_le`): the real game against `G3`, outcome by outcome (`prove_le`).
- **Hops 4–7** (`upper_le`): `G3` against the simulated side. -/

open ENNReal Matrix OracleComp OracleSpec

namespace CALLA.LNP22

section ZK

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M : ℕ} (pa : CPParams Y R q d κ m r n s k N M) {PP : Type}
  (keyOf : PP → CALLA.LNP22.PP R κ m r n s k) (Xo : Type) [SampleableType Y]
  [DecidableEq (CPXc Xo R Y d κ m r n s k N M)] [Inhabited Y] [Fintype R] [DecidableEq R]
  [Fintype Y] [Nonempty Y]
  (B : CP.ZKAdv PP (Fin m → R) (Fin n → R) (Stmt R d κ m r n s k N M 0) (Fin κ → R) (L n s → R)
    (CPProof R Y κ m r n s k) (CPX Xo R Y d κ m r n s k N M) Y)

/-- **The hit term**: `t_y`'s largest point mass, averaged over `Setup`'s `[A ‖ A_ρ]`. -/
noncomputable def gmax (setup : ProbComp PP) (Mat : PP → Matrix (Fin κ) (Fin m ⊕ Fin r) R) :
    ℝ≥0∞ :=
  ∑' pp, Pr[= pp | setup] * gmaxAt Rg pa (Mat pp)

omit [Fintype R] [DecidableEq R] [Fintype Y] [Nonempty Y] [Inhabited Y] [SampleableType Y] in
/-- Averages of values that are close on the supports, with a gap that depends on `pp`. -/
theorem mix_le' {A P : Type} (μ : PMF A) (setup : ProbComp P) (F G : A → P → ℝ≥0∞)
    (ε : P → ℝ≥0∞) (h : ∀ a ∈ μ.support, ∀ pp ∈ support setup, F a pp ≤ G a pp + ε pp) :
    ∑' a, μ a * ∑' pp, Pr[= pp | setup] * F a pp ≤
      ∑' a, μ a * ∑' pp, Pr[= pp | setup] * G a pp + ∑' pp, Pr[= pp | setup] * ε pp := by
  have hm : ∀ {x : P}, Pr[= x | setup] ≠ 0 → x ∈ support setup :=
    fun h => by by_contra h'; exact h ((probOutput_eq_zero_iff _ _).mpr h')
  calc _ ≤ ∑' a, μ a * (∑' pp, Pr[= pp | setup] * G a pp + ∑' pp, Pr[= pp | setup] * ε pp) := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        rcases eq_or_ne (μ a) 0 with ha | ha
        · simp [ha]
        refine mul_le_mul' le_rfl ?_
        rw [← ENNReal.tsum_add]
        refine ENNReal.tsum_le_tsum fun pp => ?_
        rcases eq_or_ne (Pr[= pp | setup]) 0 with hp | hp
        · simp [hp]
        rw [← mul_add]
        exact mul_le_mul' le_rfl (h a ((PMF.mem_support_iff _ _).mpr ha) pp (hm hp))
    _ = _ := by simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The real proof stage at `ρ`, over the pads and the attempts' components. -/
noncomputable def realVal (T : ℕ) (ρ : Fin r → R) (x : Fin m → R) (mu : Fin n → R)
    (_tA : Fin κ → R) (_tB : L n s → R) (cns : Stmt R d κ m r n s k N M 0) (st : B.S₃)
    (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache) : ℝ≥0∞ :=
  ∑' p, pa.padD p * ∑' att, (pmfPi fun _ : Fin T => pa.comps Rg) att *
    Pr[= true | (runRO (cpProve Rg pa Xo cns (x, mu) (⟨ρ, p, att⟩ : CPTape R d m r k pa.Bo T)) >>=
      fun π => runRO (B.guess st π)).run' c]

omit [DecidableEq R] in
/-- **The real game in the skeleton.** -/
theorem real_eq (T : ℕ) (setup : ProbComp PP) :
    mixPr ((cpArg Rg pa keyOf Xo T).tapes (cpSim Rg pa Xo T))
        ((cpArg Rg pa keyOf Xo T).zkGame setup (cpSim Rg pa Xo T) B false) true =
      ∑' ρ, pa.psiD ρ * ∑' pp, Pr[= pp | setup] * Wf Rg pa keyOf Xo B pp
        (fun x => (keyOf pp).A *ᵥ x + (keyOf pp).Aρ *ᵥ ρ)
        (fun mu => (keyOf pp).B *ᵥ ρ + Sum.elim mu 0) (realVal Rg pa Xo B T ρ) := by
  unfold mixPr CP.CPArg.tapes
  rw [tsum_bind_mul_eq]
  simp_rw [tsum_map_mul, zkGame_eq_Wf, Bool.false_eq_true, if_false]
  simp_rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simp only [cpArg, CPParams.tapeD]
  rw [tsum_bind_mul_eq]
  refine tsum_congr fun ρ => congrArg _ ?_
  rw [tsum_bind_mul_eq]
  simp_rw [tsum_map_mul]
  refine (tsum_congr fun p => congrArg _ (tsum_mul_tsum_comm _ _ _)).trans ?_
  refine (tsum_mul_tsum_comm _ _ _).trans ?_
  refine tsum_congr fun pp => congrArg _ ?_
  simp_rw [Wf_mix]
  rfl

omit [DecidableEq R] in
/-- **Hops 1–3 at an honest outcome**, both ways. -/
theorem outcome_le (T : ℕ) (pp : PP) (ρ : Fin r → R) (x : Fin m → R) (mu : Fin n → R)
    (cns : Stmt R d κ m r n s k N M 0) (st : B.S₃)
    (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (hR : CPRh Rg pa (keyOf pp) x mu cns) (S : Finset (CPX Xo R Y d κ m r n s k N M))
    (hS : ∀ z, c z ≠ none → z ∉ OuterPts Xo → z ∈ S) (Q₂ : ℕ)
    (hguess : ∀ π c', ∀ z ∈ support ((runRO (B.guess st π)).run c'),
      ∃ S' : Finset (CPX Xo R Y d κ m r n s k N M), S'.card ≤ Q₂ ∧
        ∀ x, z.2 x ≠ none → c' x = none → x ∉ OuterPts Xo → x ∈ S')
    (γ : ℝ≥0∞) (hγ : ∀ v, pa.padD v ≤ γ) :
    realVal Rg pa Xo B T ρ x mu ((keyOf pp).A *ᵥ x + (keyOf pp).Aρ *ᵥ ρ)
        ((keyOf pp).B *ᵥ ρ + Sum.elim mu 0) cns st c ≤
      realStagedV Rg pa keyOf Xo B T pp ρ x mu ((keyOf pp).A *ᵥ x + (keyOf pp).Aρ *ᵥ ρ)
        ((keyOf pp).B *ᵥ ρ + Sum.elim mu 0) cns st c +
        (S.card * γ + ((T.choose 2 : ℕ) * collYAt Rg pa (fromCols (keyOf pp).A (keyOf pp).Aρ) +
          T * Q₂ * gmaxAt Rg pa (fromCols (keyOf pp).A (keyOf pp).Aρ))) ∧
    realStagedV Rg pa keyOf Xo B T pp ρ x mu ((keyOf pp).A *ᵥ x + (keyOf pp).Aρ *ᵥ ρ)
        ((keyOf pp).B *ᵥ ρ + Sum.elim mu 0) cns st c ≤
      realVal Rg pa Xo B T ρ x mu ((keyOf pp).A *ᵥ x + (keyOf pp).Aρ *ᵥ ρ)
        ((keyOf pp).B *ᵥ ρ + Sum.elim mu 0) cns st c +
        (S.card * γ + ((T.choose 2 : ℕ) * collYAt Rg pa (fromCols (keyOf pp).A (keyOf pp).Aρ) +
          T * Q₂ * gmaxAt Rg pa (fromCols (keyOf pp).A (keyOf pp).Aρ))) := by
  obtain ⟨f, F, rfl⟩ : ∃ f F, cns = stK pa.st₀ (keyOf pp) f F := ⟨_, _, hR.1⟩
  exact prove_le Rg pa Xo (keyOf pp) f F (x, mu) T ρ c S hS (fun π => B.guess st π) Q₂ hguess γ hγ

omit [DecidableEq R] in
open Classical in
/-- **Hops 1–3**: the real game is within `(Q_A + Q_B + Q_C)·q^{−(d−1)k} + C(T,2)·collY +
T·Q₂·gmax` of `G3`, both ways. -/
theorem lower_le [NeZero q] (T : ℕ) (setup : ProbComp PP) (QA QB QC Q₂ : ℕ)
    (hQA : ∀ pp, IsQueryBoundP (B.chooseA pp) (fun t => ∃ x, x ∉ OuterPts Xo ∧ t = Sum.inr x) QA)
    (hQB : ∀ st tA, IsQueryBoundP (B.chooseB st tA)
      (fun t => ∃ x, x ∉ OuterPts Xo ∧ t = Sum.inr x) QB)
    (hQC : ∀ st tB, IsQueryBoundP (B.chooseC st tB)
      (fun t => ∃ x, x ∉ OuterPts Xo ∧ t = Sum.inr x) QC)
    (hQ₂ : ∀ st π, IsQueryBoundP (B.guess st π) (fun t => ∃ x, x ∉ OuterPts Xo ∧ t = Sum.inr x) Q₂)
    (hpad0 : ∀ p ∈ pa.padD.support, ∀ i, Rg.ct (p i) = 0)
    (hpad : ∀ s : Fin k → R, (∀ i, Rg.ct (s i) = 0) → pa.padD.map (· + s) = pa.padD) :
    mixPr ((cpArg Rg pa keyOf Xo T).tapes (cpSim Rg pa Xo T))
        ((cpArg Rg pa keyOf Xo T).zkGame setup (cpSim Rg pa Xo T) B false) true ≤
      G3 Rg pa keyOf Xo B setup T + (((QA + QB + QC : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) ^ ((d - 1) * k))⁻¹ +
        ((T.choose 2 : ℕ) * collY Rg pa setup (fun pp => fromCols (keyOf pp).A (keyOf pp).Aρ) +
          T * Q₂ * gmax Rg pa setup (fun pp => fromCols (keyOf pp).A (keyOf pp).Aρ))) ∧
    G3 Rg pa keyOf Xo B setup T ≤
      mixPr ((cpArg Rg pa keyOf Xo T).tapes (cpSim Rg pa Xo T))
          ((cpArg Rg pa keyOf Xo T).zkGame setup (cpSim Rg pa Xo T) B false) true +
        (((QA + QB + QC : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) ^ ((d - 1) * k))⁻¹ +
          ((T.choose 2 : ℕ) * collY Rg pa setup (fun pp => fromCols (keyOf pp).A (keyOf pp).Aρ) +
            T * Q₂ * gmax Rg pa setup (fun pp => fromCols (keyOf pp).A (keyOf pp).Aρ))) := by
  set γ : ℝ≥0∞ := ((q : ℝ≥0∞) ^ ((d - 1) * k))⁻¹
  have hγ : ∀ v, pa.padD v ≤ γ := padD_le Rg pa.padD hpad0 hpad
  set ε : PP → ℝ≥0∞ := fun pp => ((QA + QB + QC : ℕ) : ℝ≥0∞) * γ +
    ((T.choose 2 : ℕ) * collYAt Rg pa (fromCols (keyOf pp).A (keyOf pp).Aρ) +
      T * Q₂ * gmaxAt Rg pa (fromCols (keyOf pp).A (keyOf pp).Aρ))
  have hε : ∑' pp, Pr[= pp | setup] * ε pp ≤ ((QA + QB + QC : ℕ) : ℝ≥0∞) * γ +
      ((T.choose 2 : ℕ) * collY Rg pa setup (fun pp => fromCols (keyOf pp).A (keyOf pp).Aρ) +
        T * Q₂ * gmax Rg pa setup (fun pp => fromCols (keyOf pp).A (keyOf pp).Aρ)) := by
    simp only [ε, mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, collY, gmax]
    refine add_le_add (mul_le_of_le_one_left' tsum_probOutput_le_one) (add_le_add ?_ ?_)
    · rw [← ENNReal.tsum_mul_left]
      exact le_of_eq (tsum_congr fun pp => by ring)
    · rw [← ENNReal.tsum_mul_left]
      exact le_of_eq (tsum_congr fun pp => by ring)
  -- the cache after the three choices holds at most `Q_A + Q_B + Q_C` non-outer points
  have hpt : ∀ pp (fA : (Fin m → R) → Fin κ → R) (fB : (Fin n → R) → L n s → R),
      ∀ a ∈ support ((runRO (B.chooseA pp)).run ∅),
      ∀ b ∈ support ((runRO (B.chooseB a.1.2 (fA a.1.1))).run a.2),
      ∀ c ∈ support ((runRO (B.chooseC b.1.2 (fB b.1.1))).run b.2),
      ∃ S : Finset (CPX Xo R Y d κ m r n s k N M), S.card ≤ QA + QB + QC ∧
        ∀ z, c.2 z ≠ none → z ∉ OuterPts Xo → z ∈ S := by
    intro pp fA fB a ha b hb c hc
    obtain ⟨Na, hNa, ha'⟩ := runRO_newOut_card_le (OuterPts Xo) _ QA (hQA pp) ∅ a ha
    obtain ⟨Nb, hNb, hb'⟩ := runRO_newOut_card_le (OuterPts Xo) _ QB (hQB _ _) a.2 b hb
    obtain ⟨Nc, hNc, hc'⟩ := runRO_newOut_card_le (OuterPts Xo) _ QC (hQC _ _) b.2 c hc
    refine ⟨Na ∪ Nb ∪ Nc, (Finset.card_union_le _ _).trans (add_le_add
      ((Finset.card_union_le _ _).trans (add_le_add hNa hNb)) hNc), fun z hz hzo => ?_⟩
    by_cases hbz : b.2 z = none
    · exact Finset.mem_union_right _ (hc' z hz hbz hzo)
    by_cases haz : a.2 z = none
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hb' z hbz haz hzo))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (ha' z haz rfl hzo))
  have hguess : ∀ (st : B.S₃) π c', ∀ z ∈ support ((runRO (B.guess st π)).run c'),
      ∃ S' : Finset (CPX Xo R Y d κ m r n s k N M), S'.card ≤ Q₂ ∧
        ∀ x, z.2 x ≠ none → c' x = none → x ∉ OuterPts Xo → x ∈ S' :=
    fun st π c' z hz => runRO_newOut_card_le (OuterPts Xo) _ Q₂ (hQ₂ st π) c' z hz
  have hout : ∀ ρ pp, (Wf Rg pa keyOf Xo B pp (fun x => (keyOf pp).A *ᵥ x + (keyOf pp).Aρ *ᵥ ρ)
      (fun mu => (keyOf pp).B *ᵥ ρ + Sum.elim mu 0) (realVal Rg pa Xo B T ρ) ≤
      Wf Rg pa keyOf Xo B pp (fun x => (keyOf pp).A *ᵥ x + (keyOf pp).Aρ *ᵥ ρ)
        (fun mu => (keyOf pp).B *ᵥ ρ + Sum.elim mu 0) (realStagedV Rg pa keyOf Xo B T pp ρ) + ε pp) ∧
      (Wf Rg pa keyOf Xo B pp (fun x => (keyOf pp).A *ᵥ x + (keyOf pp).Aρ *ᵥ ρ)
        (fun mu => (keyOf pp).B *ᵥ ρ + Sum.elim mu 0) (realStagedV Rg pa keyOf Xo B T pp ρ) ≤
      Wf Rg pa keyOf Xo B pp (fun x => (keyOf pp).A *ᵥ x + (keyOf pp).Aρ *ᵥ ρ)
        (fun mu => (keyOf pp).B *ᵥ ρ + Sum.elim mu 0) (realVal Rg pa Xo B T ρ) + ε pp) := by
    intro ρ pp
    have key : ∀ a ∈ support ((runRO (B.chooseA pp)).run ∅),
        ∀ b ∈ support ((runRO (B.chooseB a.1.2
          ((keyOf pp).A *ᵥ a.1.1 + (keyOf pp).Aρ *ᵥ ρ))).run a.2),
        ∀ c ∈ support ((runRO (B.chooseC b.1.2
          ((keyOf pp).B *ᵥ ρ + Sum.elim b.1.1 0))).run b.2),
        CPRh Rg pa (keyOf pp) a.1.1 b.1.1 c.1.1 → ∀ hd : Bool,
          (if hd then realVal Rg pa Xo B T ρ a.1.1 b.1.1
              ((keyOf pp).A *ᵥ a.1.1 + (keyOf pp).Aρ *ᵥ ρ) ((keyOf pp).B *ᵥ ρ + Sum.elim b.1.1 0)
              c.1.1 c.1.2 c.2
            else realStagedV Rg pa keyOf Xo B T pp ρ a.1.1 b.1.1
              ((keyOf pp).A *ᵥ a.1.1 + (keyOf pp).Aρ *ᵥ ρ) ((keyOf pp).B *ᵥ ρ + Sum.elim b.1.1 0)
              c.1.1 c.1.2 c.2) ≤
          (if hd then realStagedV Rg pa keyOf Xo B T pp ρ a.1.1 b.1.1
              ((keyOf pp).A *ᵥ a.1.1 + (keyOf pp).Aρ *ᵥ ρ) ((keyOf pp).B *ᵥ ρ + Sum.elim b.1.1 0)
              c.1.1 c.1.2 c.2
            else realVal Rg pa Xo B T ρ a.1.1 b.1.1
              ((keyOf pp).A *ᵥ a.1.1 + (keyOf pp).Aρ *ᵥ ρ) ((keyOf pp).B *ᵥ ρ + Sum.elim b.1.1 0)
              c.1.1 c.1.2 c.2) + ε pp := by
      intro a ha b hb c hc hR hd
      obtain ⟨S, hS, hSz⟩ := hpt pp (fun x => (keyOf pp).A *ᵥ x + (keyOf pp).Aρ *ᵥ ρ)
        (fun mu => (keyOf pp).B *ᵥ ρ + Sum.elim mu 0) a ha b hb c hc
      have h := outcome_le Rg pa keyOf Xo B T pp ρ a.1.1 b.1.1 c.1.1 c.1.2 c.2 hR S hSz Q₂
        (hguess c.1.2) γ hγ
      have hle : (S.card : ℝ≥0∞) * γ + ((T.choose 2 : ℕ) * collYAt Rg pa
          (fromCols (keyOf pp).A (keyOf pp).Aρ) + T * Q₂ * gmaxAt Rg pa
            (fromCols (keyOf pp).A (keyOf pp).Aρ)) ≤ ε pp :=
        add_le_add (mul_le_mul' (by exact_mod_cast hS) le_rfl) le_rfl
      cases hd
      · exact h.2.trans (add_le_add le_rfl hle)
      · exact h.1.trans (add_le_add le_rfl hle)
    exact ⟨Wf_le Rg pa keyOf Xo B pp _ _ _ _ _ fun a ha b hb c hc hR =>
        key a ha b hb c hc hR true,
      Wf_le Rg pa keyOf Xo B pp _ _ _ _ _ fun a ha b hb c hc hR => key a ha b hb c hc hR false⟩
  rw [real_eq]
  unfold G3
  exact ⟨(mix_le' pa.psiD setup _ _ ε fun ρ _ pp _ => (hout ρ pp).1).trans (add_le_add le_rfl hε),
    (mix_le' pa.psiD setup _ _ ε fun ρ _ pp _ => (hout ρ pp).2).trans (add_le_add le_rfl hε)⟩

omit [DecidableEq R] in
open Classical in
/-- **Zero-knowledge of the commit-then-prove LNP22** (`section:lnp22`, `Adv_LNP22`): for a `Setup`
that draws the rows `M = [A_ρ; B; B_p; B_Φ]` uniformly first (`hS`, `hkey`), pads uniform on
`{ct = 0}` (`hpad0`, `hpad`), and an adversary with at most `Q_A`, `Q_B`, `Q_C` queries to `H` at
non-outer points in its three choices and `Q₂` in its guess, the simulation advantage against
`cpSim` is at most
- `(Q_A + Q_B + Q_C)·q^{−(d−1)k}`: a cached point carries the pads' `t_p`;
- `C(T,2)·collY + T·Q₂·gmax`: two attempts' `t_y` collide, or the guess hits an aborted attempt's
  point;
- `T·ε_RS`: rejection sampling in each attempt;
- two module knapsack advantages: the hybrid's `u = M ρ` (`zkRed₁`), and the hiding of `cm`
  against `zkHide cpSim` (`cpHideRed`). Each is at most `Adv^MLWE + ε_B`
  (`mknapAdv_le_mlweAdv`). -/
theorem cp_zk [NeZero q] [SampleableType (Fin κ → R)] [SampleableType (L n s → R)] (T : ℕ)
    (setup : ProbComp PP) (S : Matrix (Rows κ n s k) (Fin r) R → ProbComp PP)
    (hS : FS.lawP setup = (PMF.uniformOfFintype _).bind fun Mt => FS.lawP (S Mt))
    (hkey : ∀ Mt, ∀ pp ∈ support (S Mt), keyOf pp = CALLA.LNP22.keyOf (keyOf pp).A Mt)
    (hTρ : ∀ ρ ∈ pa.psiD.support, ∀ y, inorm (liftCoef Rg (pa.dc.c y • ρ)) ≤ pa.Tρ)
    (hch : ∀ y, Rg.star (pa.dc.c y) = pa.dc.c y)
    (hpad0 : ∀ p ∈ pa.padD.support, ∀ i, Rg.ct (p i) = 0)
    (hpad : ∀ s : Fin k → R, (∀ i, Rg.ct (s i) = 0) → pa.padD.map (· + s) = pa.padD)
    (QA QB QC Q₂ : ℕ)
    (hQA : ∀ pp, IsQueryBoundP (B.chooseA pp) (fun t => ∃ x, x ∉ OuterPts Xo ∧ t = Sum.inr x) QA)
    (hQB : ∀ st tA, IsQueryBoundP (B.chooseB st tA)
      (fun t => ∃ x, x ∉ OuterPts Xo ∧ t = Sum.inr x) QB)
    (hQC : ∀ st tB, IsQueryBoundP (B.chooseC st tB)
      (fun t => ∃ x, x ∉ OuterPts Xo ∧ t = Sum.inr x) QC)
    (hQ₂ : ∀ st π, IsQueryBoundP (B.guess st π)
      (fun t => ∃ x, x ∉ OuterPts Xo ∧ t = Sum.inr x) Q₂) :
    (cpArg Rg pa keyOf Xo T).zkAdv setup (cpSim Rg pa Xo T) B ≤
      (((QA + QB + QC : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) ^ ((d - 1) * k))⁻¹ +
        ((T.choose 2 : ℕ) * collY Rg pa setup (fun pp => fromCols (keyOf pp).A (keyOf pp).Aρ) +
          T * Q₂ * gmax Rg pa setup (fun pp => fromCols (keyOf pp).A (keyOf pp).Aρ))).toReal +
        T * pa.epsR.toReal + mknapAdv pa.psiD (zkRed₁ Rg pa keyOf Xo B S T) +
        mknapAdv pa.psiD (cpHideRed keyOf Xo S
          ((cpArg Rg pa keyOf Xo T).zkHide (cpSim Rg pa (PP := PP) Xo T) B)) := by
  set E : ℝ≥0∞ := ((QA + QB + QC : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) ^ ((d - 1) * k))⁻¹ +
    ((T.choose 2 : ℕ) * collY Rg pa setup (fun pp => fromCols (keyOf pp).A (keyOf pp).Aρ) +
      T * Q₂ * gmax Rg pa setup (fun pp => fromCols (keyOf pp).A (keyOf pp).Aρ))
  have hlow := lower_le Rg pa keyOf Xo B T setup QA QB QC Q₂ hQA hQB hQC hQ₂ hpad0 hpad
  have hup := upper_le Rg pa keyOf Xo B T setup S hS hkey hTρ hch hpad
  have hcoll : collY Rg pa setup (fun pp => fromCols (keyOf pp).A (keyOf pp).Aρ) ≠ ⊤ :=
    ne_top_of_le_ne_top one_ne_top ((ENNReal.tsum_le_tsum fun pp =>
      mul_le_mul' le_rfl (collYAt_le_one Rg pa _)).trans
        (by simp only [mul_one]; exact tsum_probOutput_le_one))
  have hgm : gmax Rg pa setup (fun pp => fromCols (keyOf pp).A (keyOf pp).Aρ) ≠ ⊤ :=
    ne_top_of_le_ne_top one_ne_top ((ENNReal.tsum_le_tsum fun pp =>
      mul_le_mul' le_rfl (gmaxAt_le_one Rg pa _)).trans
        (by simp only [mul_one]; exact tsum_probOutput_le_one))
  have hE : E ≠ ⊤ := by
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q)))),
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hcoll,
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
          (ENNReal.natCast_ne_top _)) hgm⟩⟩
  have hreal : mixPr ((cpArg Rg pa keyOf Xo T).tapes (cpSim Rg pa Xo T))
      ((cpArg Rg pa keyOf Xo T).zkGame setup (cpSim Rg pa Xo T) B false) true ≠ ⊤ :=
    ne_top_of_le_ne_top one_ne_top (mixPr_le_of_le _ _ _ 1 fun _ _ => probOutput_le_one)
  have h1 := abs_toReal_sub_le hreal hE hlow.2 hlow.1
  rw [CP.CPArg.zkAdv]
  calc _ ≤ |(mixPr ((cpArg Rg pa keyOf Xo T).tapes (cpSim Rg pa Xo T))
          ((cpArg Rg pa keyOf Xo T).zkGame setup (cpSim Rg pa Xo T) B false) true).toReal -
          (G3 Rg pa keyOf Xo B setup T).toReal| +
        |(G3 Rg pa keyOf Xo B setup T).toReal -
          (mixPr ((cpArg Rg pa keyOf Xo T).tapes (cpSim Rg pa Xo T))
            ((cpArg Rg pa keyOf Xo T).zkGame setup (cpSim Rg pa Xo T) B true) true).toReal| :=
        abs_sub_le _ _ _
    _ ≤ E.toReal + (T * pa.epsR.toReal + mknapAdv pa.psiD (zkRed₁ Rg pa keyOf Xo B S T) +
          mknapAdv pa.psiD (cpHideRed keyOf Xo S
            ((cpArg Rg pa keyOf Xo T).zkHide (cpSim Rg pa (PP := PP) Xo T) B))) :=
        add_le_add (by rw [abs_sub_comm]; exact h1) hup
    _ = _ := by ring

end ZK

end CALLA.LNP22
