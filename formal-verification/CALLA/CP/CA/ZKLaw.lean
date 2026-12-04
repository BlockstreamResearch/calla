import CALLA.CP.CA.Complete
import CALLA.CP.Lookup.ZK
import CALLA.Hyper.CA.ZKFacts

/-! # The law of the honest CA data (`app:ca-security`, zero-knowledge)

For fixed `(θ, τ, ψ)` with every weight defined, a fixed challenge and a good `ζ`, the honest CA
data (`CaParams.datR`: `σ_G`, the honest round polynomials of `Q_CA + εG`, `y = z̃(ζ)`,
`y_η = η̃(ζ')`, `g = G(ζ)`) over the uniform lookup coins and reserved weight has the simulator's
law (`CaParams.datS`: uniform `σ_G` and higher coefficients, uniform `y` and `y_η`, the rest from
the claim) (`CaParams.datR_law_eq`):
- **the sum-check** is the sum-check simulator of `Q_CA(ζ)` (`sumcheck_zk`), since
  `Σ_b Q_CA(b) = H` for every mask and every reserved weight (`hsum_QcaQ`);
- **`y` is uniform** in the masks of `ẑ` at a good `ζ` (`Layout.masked_uniform`);
- **`y_η` is uniform** in the reserved weight: `y_η = η̃₀(ζ') + η_L · Π_j ζ'_j`
  (`eval_mle_etaHon`, `prod_rowF_ne_zero`). -/

namespace CALLA.CP

open Hyper LNP22 MvPolynomial ENNReal CALLA.Arith

section Law

variable {Y : Type} {q d : ℕ} [NeZero d] [Fact q.Prime] {h : ℕ} {𝔽 : Type} [Field 𝔽]
  [Algebra (ZMod q) 𝔽] {n m L ℓ μ' μ'' κ n' nη kF κA r s k : ℕ}
  (ca : CaParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF)

/-- **The verifier's `Q_CA(ζ)`** from `y` and `y_η`. -/
noncomputable def CaParams.qcaOf (pp : CaPP q h d m n κA r s k n' nη)
    (x : CALLA.Stmt (Fin h → ZMod q)) (pr : CAPre 𝔽 (256 / ℓ)) (l : CaCh 𝔽 n h μ' μ'')
    (ζ : Fin (μ' + μ'') → 𝔽) (v vη : 𝔽) : 𝔽 :=
  qcaVal ca.hp.L (ca.cLU pp x).tab (ca.cLU pp x).φ (sgnV fun i : Fin n => sgnAt x i) (entV n)
    (evV (L / ℓ) (algebraMap (ZMod q) 𝔽 (2 ^ ℓ)) pr.2.1) (fpV (L / ℓ) pr.1) pr.2.2 l.1 l.2.1
    l.2.2.2.1 l.2.2.2.2 ζ v vη

/-- `Q_CA` without the mask, at the honest data. -/
noncomputable def CaParams.cQQ (pp : CaPP q h d m n κA r s k n' nη)
    (x : CALLA.Stmt (Fin h → ZMod q)) (w : List (EntryCA q d m ℓ (L / ℓ)))
    (lc : CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) (pr : CAPre 𝔽 (256 / ℓ)) (l : CaCh 𝔽 n h μ' μ'') :
    MvPolynomial (Fin (μ' + μ'')) 𝔽 :=
  QcaQ ca.hp.L (ca.cLU pp x).tab ca.hp.α₀ (ca.cz pp x w) lc.1.1 (ca.cLU pp x).φ
    (sgnV fun i : Fin n => sgnAt x i) (entV n) (ca.cη x w pr lc.2)
    (evV (L / ℓ) (algebraMap (ZMod q) 𝔽 (2 ^ ℓ)) pr.2.1) (fpV (L / ℓ) pr.1) pr.2.2 l.1 l.2.1
    l.2.2.2.1 l.2.2.2.2

theorem CaParams.cQ_eq (pp : CaPP q h d m n κA r s k n' nη) (x : CALLA.Stmt (Fin h → ZMod q))
    (w : List (EntryCA q d m ℓ (L / ℓ))) (lc : CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))
    (pr : CAPre 𝔽 (256 / ℓ)) (l : CaCh 𝔽 n h μ' μ'') :
    ca.cQ pp x w lc pr l = ca.cQQ pp x w lc pr l + C (l.2.2.1 : 𝔽) * libra lc.1.2.1 lc.1.2.2 := by
  unfold CaParams.cQ CaParams.cQQ
  exact Qca_eq_QcaQ ..

/-- **The honest CA data** for the coins `lc`, `(θ, τ, ψ)`, the challenge `ch` and `ζ`: what the
honest CA rounds (`caChC`) return. -/
noncomputable def CaParams.datR (pp : CaPP q h d m n κA r s k n' nη)
    (x : CALLA.Stmt (Fin h → ZMod q)) (w : List (EntryCA q d m ℓ (L / ℓ)))
    (lc : CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) (pr : CAPre 𝔽 (256 / ℓ)) (ch : CaCh 𝔽 n h μ' μ'')
    (ζ : Fin (μ' + μ'') → 𝔽) : CaData 𝔽 (CaCh 𝔽 n h μ' μ'') (μ' + μ'') (DCA q ℓ) :=
  (hsum (libra lc.1.2.1 lc.1.2.2), ch,
    fun i => coeffsOf (DCA q ℓ) (roundsAlong (honest (ca.cQ pp x w lc pr ch)) ζ i), ζ,
    ca.cv pp x w lc ζ, ca.cvη x w lc pr ζ, ca.cg lc ζ)

/-- The claim `u_0 = H + εσ_G` of the sum-check. -/
noncomputable def CaParams.u₀ (pp : CaPP q h d m n κA r s k n' nη)
    (x : CALLA.Stmt (Fin h → ZMod q)) (ch : CaCh 𝔽 n h μ' μ'') (σG : 𝔽) : 𝔽 :=
  batchH ch.1 (ca.cLU pp x).H + (ch.2.2.1 : 𝔽) * σG

/-- **The simulator's CA data** for `(σ_G, higher coefficients)`, `y`, `y_η`, the challenge `ch`
and `ζ`: the simulated rounds, and `g` from the final check. -/
noncomputable def CaParams.datS (pp : CaPP q h d m n κA r s k n' nη)
    (x : CALLA.Stmt (Fin h → ZMod q)) (pr : CAPre 𝔽 (256 / ℓ))
    (σa : 𝔽 × (Fin (μ' + μ'') → Fin (DCA q ℓ) → 𝔽)) (v vη : 𝔽) (ch : CaCh 𝔽 n h μ' μ'')
    (ζ : Fin (μ' + μ'') → 𝔽) : CaData 𝔽 (CaCh 𝔽 n h μ' μ'') (μ' + μ'') (DCA q ℓ) :=
  (σa.1, ch,
    fun i => coeffsOf (DCA q ℓ) (roundsAlong (simStrat (ca.u₀ pp x ch σa.1) σa.2) ζ i), ζ, v, vη,
    (finalClaim (ca.u₀ pp x ch σa.1) (simStrat (ca.u₀ pp x ch σa.1) σa.2) ζ -
      ca.qcaOf pp x pr ch ζ v vη) / (ch.2.2.1 : 𝔽))

/-- **The honest run's sum facts**: with a witness of `R^LU_CA` and defined weights, the lookups,
the weight constraints and the balance hold for every mask and every reserved weight. -/
theorem CaParams.honest_facts [DecidableEq 𝔽] {ν : ℕ}
    (Sh : CAShape n m (L / ℓ) (256 / ℓ) (d / ℓ) μ' μ'' κ) (hℓd : ℓ ∣ d) (hd : d ∣ 256)
    (hL : L ≤ d) (hL' : ca.hp.L = caLayout Sh) (pp : CaPP q h d m n κA r s k n' nη)
    (x : CALLA.Stmt (Fin h → ZMod q)) (w : List (EntryCA q d m ℓ (L / ℓ))) (hx : x.length = n)
    (hR : RCALU ν L m ℓ pp x w) (pr : CAPre 𝔽 (256 / ℓ))
    (hW : WeightsDefined (caDataL n x w) pr.2.2 pr.1) (lc : CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) :
    LookupOK (ca.cLU pp x).tab (ca.cz pp x w) (ca.cLU pp x).φ (ca.cLU pp x).H ∧
      WeightsOK ca.hp.L ca.hp.α₀ (ca.cz pp x w) lc.1.1 (entV n) (ca.cη x w pr lc.2)
        (fpV (L / ℓ) pr.1) pr.2.2 ∧
      BalOK ca.hp.L ca.hp.α₀ (ca.cz pp x w) lc.1.1 (sgnV fun i : Fin n => sgnAt x i)
        (ca.cη x w pr lc.2) (evV (L / ℓ) (algebraMap (ZMod q) 𝔽 (2 ^ ℓ)) pr.2.1) := by
  have hw : w.length = n := hR.1.symm.trans hx
  have hL'' : L / ℓ ≤ d := le_trans (Nat.div_le_self _ _) hL
  have hdec : decodeCA n m ℓ (L / ℓ) (encodeCA n m ℓ (L / ℓ) w) = w :=
    decodeCA_encodeCA hℓd hd hL'' w hw
  obtain ⟨-, hform, hbal⟩ := (rcalu_iff (πC pp) hx hw).mp hR
  have hrel : RelLU (negacyclic q d) 1 (ca.cLU pp x) (encodeCA n m ℓ (L / ℓ) w) Fin.elim0 :=
    (rel_caLU_iff hℓd hd hL 1 (πC pp) x _).mpr (by rw [hdec]; exact hform)
  have hSB := scalarBalance_of_Dpoly (caDataL n x w) pr.2.2 pr.1 pr.2.1
    ((balance_iff_Dpoly hL'' hx hw).mp hbal)
  have hD := caData_zOf (𝔽 := 𝔽) n m L ℓ (πC pp) x (encodeCA n m ℓ (L / ℓ) w)
  rw [hdec] at hD
  refine ⟨hrel.2, ?_, ?_⟩
  · unfold WeightsOK
    rw [hL']
    have := weights_etaHon Sh (fun i => sgnAt x i) (ca.cz pp x w) lc.1.1 ca.hp.α₀ (2 ^ ℓ) pr.2.2
      pr.1 lc.2 (by rw [CaParams.cz, CaParams.cLU, hD]; exact hW)
    rw [CaParams.cz, CaParams.cLU, hD] at this
    exact this
  · unfold BalOK
    rw [hL', hsum_Pbal_CA Sh (fun i => sgnAt x i) (ca.cz pp x w) lc.1.1 ca.hp.α₀ (2 ^ ℓ) pr.2.2
      pr.2.1 pr.1 (ca.cη x w pr lc.2) (fun i => by rw [CaParams.cz, CaParams.cLU, hD,
        CaParams.cη, etaHon_rowE]), CaParams.cz, CaParams.cLU, hD]
    exact hSB

/-- **At a good `ζ`, with defined weights, the honest CA data has the simulator's law**
(`app:ca-security`, zero-knowledge), for a fixed challenge. -/
theorem CaParams.datR_law_eq [DecidableEq 𝔽] [Fintype 𝔽] {ν : ℕ}
    (Sh : CAShape n m (L / ℓ) (256 / ℓ) (d / ℓ) μ' μ'' κ) (hℓd : ℓ ∣ d) (hd : d ∣ 256)
    (hL : L ≤ d) (hL' : ca.hp.L = caLayout Sh) (hα₀ : ca.hp.α₀ ∈ tabCA q ℓ) (h2 : (2 : 𝔽) ≠ 0)
    (pp : CaPP q h d m n κA r s k n' nη) (x : CALLA.Stmt (Fin h → ZMod q))
    (w : List (EntryCA q d m ℓ (L / ℓ))) (hx : x.length = n) (hR : RCALU ν L m ℓ pp x w)
    (pr : CAPre 𝔽 (256 / ℓ)) (hW : WeightsDefined (caDataL n x w) pr.2.2 pr.1)
    (ch : CaCh 𝔽 n h μ' μ'') {ζ : Fin (μ' + μ'') → 𝔽} (hg : ca.hp.L.Good q ζ) :
    (PMF.uniformOfFintype (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))).map
        (fun lc => ca.datR pp x w lc pr ch ζ) =
      (PMF.uniformOfFintype (𝔽 × (Fin (μ' + μ'') → Fin (DCA q ℓ) → 𝔽))).bind fun σa =>
        (PMF.uniformOfFintype 𝔽).bind fun v =>
          (PMF.uniformOfFintype 𝔽).map fun vη => ca.datS pp x pr σa v vη ch ζ := by
  set D := DCA q ℓ
  set toDat : 𝔽 → 𝔽 → SCView 𝔽 (μ' + μ'') D → CaData 𝔽 (CaCh 𝔽 n h μ' μ'') (μ' + μ'') D :=
    fun v vη sc => (sc.1, ch, sc.2.1, ζ, v, vη, sc.2.2) with htoDat
  set K : 𝔽 → 𝔽 → PMF (CaData 𝔽 (CaCh 𝔽 n h μ' μ'') (μ' + μ'') D) := fun v vη =>
    (scSim D (batchH ch.1 (ca.cLU pp x).H) (ch.2.2.1 : 𝔽) ζ (ca.qcaOf pp x pr ch ζ v vη)).map
      (toDat v vη) with hK
  set V : ((Fin κ → Bool) → ZMod q) → 𝔽 := fun rm => eval ζ (ca.hp.L.ztil (ca.cz pp x w) rm
    ca.hp.α₀)
  set Vη : 𝔽 → 𝔽 := fun ηL => eval (rowF ζ) (mle (ca.cη x w pr ηL))
  -- the sum-check, for each mask and reserved weight
  have hsc : ∀ rm ηL, (PMF.uniformOfFintype (𝔽 × (Fin (μ' + μ'') → Fin D → 𝔽))).map
      (fun gg => ca.datR pp x w ((rm, gg), ηL) pr ch ζ) = K (V rm) (Vη ηL) := by
    intro rm ηL
    obtain ⟨hok, hWo, hB⟩ := ca.honest_facts Sh hℓd hd hL hL' pp x w hx hR pr hW ((rm, 0), ηL)
    have hH := hsum_QcaQ ca.hp.L (ca.cLU pp x).tab ca.hp.α₀ (ca.cz pp x w) rm
      (ca.cLU pp x).φ (ca.cLU pp x).H (sgnV fun i : Fin n => sgnAt x i) (entV n)
      (ca.cη x w pr ηL) (evV (L / ℓ) (algebraMap (ZMod q) 𝔽 (2 ^ ℓ)) pr.2.1) (fpV (L / ℓ) pr.1)
      pr.2.2 h2 hα₀ hok hWo hB ch.1 ch.2.1 ch.2.2.2.1 ch.2.2.2.2
    have hDg := degreeOf_QcaQ_le ca.hp.L (ca.cLU pp x).tab ca.hp.α₀ (ca.cz pp x w) rm
      (ca.cLU pp x).φ (sgnV fun i : Fin n => sgnAt x i) (entV n) (ca.cη x w pr ηL)
      (evV (L / ℓ) (algebraMap (ZMod q) 𝔽 (2 ^ ℓ)) pr.2.1) (fpV (L / ℓ) pr.1) pr.2.2
      (two_le_card_tab_caLU hℓd (πC pp) x) ch.1 ch.2.1 ch.2.2.2.1 ch.2.2.2.2
    have hsz := sumcheck_zk (D := D) (ca.cQQ pp x w ((rm, 0), ηL) pr ch) hDg hH
      (ch.2.2.1).ne_zero h2 ζ
    have hev : eval ζ (ca.cQQ pp x w ((rm, 0), ηL) pr ch) =
        ca.qcaOf pp x pr ch ζ (V rm) (Vη ηL) := eval_QcaQ ..
    have hfun : (fun gg => ca.datR pp x w ((rm, gg), ηL) pr ch ζ) =
        toDat (V rm) (Vη ηL) ∘ fun p : 𝔽 × (Fin (μ' + μ'') → Fin D → 𝔽) =>
          scReal D (ca.cQQ pp x w ((rm, 0), ηL) pr ch) (ch.2.2.1 : 𝔽) ζ p.1 p.2 := by
      funext p
      simp only [Function.comp_apply, htoDat, scReal, CaParams.datR, ca.cQ_eq]
      rfl
    rw [hfun, ← PMF.map_comp, hsz, hev]
  -- the uniform law of `y_η`
  have hVη : (PMF.uniformOfFintype 𝔽).map Vη = PMF.uniformOfFintype 𝔽 := by
    have hc := prod_rowF_ne_zero Sh.hκ hg
    have hf : Vη = fun t => eval (rowF ζ) (mle (ca.cη x w pr 0)) + t * ∏ j, rowF ζ j :=
      funext fun t => eval_mle_etaHon (n_le_of_shape Sh) _ _ _ t _
    rw [hf]
    exact uniform_map_affine _ _ hc
  -- the simulator's post-processing is `datS`
  have hpt : ∀ v vη (σa : 𝔽 × (Fin (μ' + μ'') → Fin D → 𝔽)),
      toDat v vη (scPost D (batchH ch.1 (ca.cLU pp x).H) (ch.2.2.1 : 𝔽) ζ
        (ca.qcaOf pp x pr ch ζ v vη) σa) =
        ca.datS pp x pr σa v vη ch ζ := by
    intro v vη σa
    simp only [htoDat, scPost, CaParams.datS, CaParams.u₀, Prod.mk.injEq, true_and]
    refine ⟨funext fun i => (coeffsOf_simStrat _ _ _ i).symm, ?_⟩
    rw [finalClaim_simStrat]
  calc (PMF.uniformOfFintype (CaLC 𝔽 q (μ' + μ'') κ D)).map (fun lc => ca.datR pp x w lc pr ch ζ)
      = (PMF.uniformOfFintype ((Fin κ → Bool) → ZMod q)).bind fun rm =>
          (PMF.uniformOfFintype 𝔽).bind fun ηL => K (V rm) (Vη ηL) := by
        rw [← LNP22.uniform_prod, ← LNP22.uniform_prod, PMF.map_bind]
        simp only [PMF.bind_bind, PMF.map_comp, Function.comp_def]
        congr 1; funext rm
        calc _ = (PMF.uniformOfFintype (𝔽 × (Fin (μ' + μ'') → Fin D → 𝔽))).bind (fun gg =>
              (PMF.uniformOfFintype 𝔽).bind fun ηL =>
                PMF.pure (ca.datR pp x w ((rm, gg), ηL) pr ch ζ)) := by
              rw [PMF.bind_map]
              rfl
          _ = (PMF.uniformOfFintype 𝔽).bind (fun ηL =>
              (PMF.uniformOfFintype (𝔽 × (Fin (μ' + μ'') → Fin D → 𝔽))).bind fun gg =>
                PMF.pure (ca.datR pp x w ((rm, gg), ηL) pr ch ζ)) := PMF.bind_comm _ _ _
          _ = _ := by
              congr 1; funext ηL
              rw [← hsc rm ηL]
              rfl
    _ = ((PMF.uniformOfFintype ((Fin κ → Bool) → ZMod q)).map V).bind fun v =>
          ((PMF.uniformOfFintype 𝔽).map Vη).bind fun vη => K v vη := by
        rw [PMF.bind_map]
        congr 1; funext rm
        show _ = ((PMF.uniformOfFintype 𝔽).map Vη).bind fun vη => K (V rm) vη
        rw [PMF.bind_map]
        rfl
    _ = (PMF.uniformOfFintype 𝔽).bind fun v => (PMF.uniformOfFintype 𝔽).bind fun vη =>
          (PMF.uniformOfFintype (𝔽 × (Fin (μ' + μ'') → Fin D → 𝔽))).map fun σa =>
            ca.datS pp x pr σa v vη ch ζ := by
        rw [ca.hp.L.masked_uniform hg, hVη]
        congr 1; funext v; congr 1; funext vη
        simp only [hK, scSim, PMF.map_comp]
        congr 1
        funext σa
        exact hpt v vη σa
    _ = _ := by
        simp only [← PMF.bind_pure_comp, Function.comp_def]
        calc _ = (PMF.uniformOfFintype 𝔽).bind fun v =>
              (PMF.uniformOfFintype (𝔽 × (Fin (μ' + μ'') → Fin D → 𝔽))).bind fun σa =>
                (PMF.uniformOfFintype 𝔽).bind fun vη =>
                  PMF.pure (ca.datS pp x pr σa v vη ch ζ) := by
              congr 1; funext v; exact PMF.bind_comm _ _ _
          _ = _ := PMF.bind_comm _ _ _

end Law

end CALLA.CP
