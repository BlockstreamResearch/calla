import CALLA.Hyper.CA.Params
import CALLA.Hyper.CA.ZKFacts

/-! # The law of the honest CA messages

For fixed challenges, the honest CA messages (`honestCA`: `v = z̃(ζ)`, `v_η = η̃(ζ')` and the masked
sum-check of `Q_CA + εG`) have the simulator's law (`honestCA_law_eq`) at a good `ζ`, when the
weights are defined:
- **the sum-check** is `scSim` of `Q_CA(ζ) = qcaVal … v v_η` (`sumcheck_zk`), since
  `Σ_b Q_CA(b) = H` for every mask and every `η_L` (`hsum_QcaQ`, from the lookups, the weights and
  the balance);
- **`v` is uniform** in the masks of `ẑ` at a good `ζ` (`masked_uniform`);
- **`v_η` is uniform** in the last-row weight `η_L`: `v_η = η̃₀(ζ') + η_L · Π_j ζ'_j`
  (`eval_mle_etaHon`), and a good `ζ` has nonzero row coordinates since `κ ≤ μ''`.
-/

namespace CALLA.Hyper

open ENNReal LNP22 MvPolynomial Matrix CALLA.Arith


/-! ## The CA lookup view -/

/-- **The CA lookup view**: the CA challenge `(θ, τ, ψ)`, the lookup and reduction challenges, `ζ`,
`v`, `v_η`, and the sum-check view `(σ_G, rounds, g)`. -/
structure CView (𝔽 : Type) [Field 𝔽] (J μ' μ'' Lid D : ℕ) where
  pre : CAPre 𝔽 Lid
  lk : LkCh 𝔽 J μ' μ''
  ζ : Fin (μ' + μ'') → 𝔽
  v : 𝔽
  vη : 𝔽
  sc : SCView 𝔽 (μ' + μ'') D

section Law

variable {q d : ℕ} [NeZero d] [Fact q.Prime] {h : ℕ} {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽]
  {Y : Type} {n m L ℓ μ' μ'' κ n' nη kF κA r s k : ℕ}
  (cpa : CNIParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF κA r s k)

/-- The views' type. -/
abbrev CNIParams.CV (_cpa : CNIParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF κA r s k) : Type :=
  CView 𝔽 (n * h) μ' μ'' (256 / ℓ) ((tabCA q ℓ).card + 2)

/-- `Q_CA` without the mask, at the honest data and the challenges. -/
noncomputable def CNIParams.cQQ (pp : cpa.PPC) (x : CALLA.Stmt (Fin h → ZMod q)) (w : cpa.Wt)
    (lc : cpa.LC) (pr : CAPre 𝔽 (256 / ℓ)) (lk : LkCh 𝔽 (n * h) μ' μ'') :
    MvPolynomial (Fin (μ' + μ'')) 𝔽 :=
  QcaQ cpa.hp.L (cpa.cLU pp x).tab cpa.hp.α₀ (cpa.cz pp x w) lc.1.1 (cpa.cLU pp x).φ
    (sgnV fun i : Fin n => sgnAt x i) (entV n) (cpa.cη x w pr lc.2)
    (evV (L / ℓ) (algebraMap (ZMod q) 𝔽 (2 ^ ℓ)) pr.2.1) (fpV (L / ℓ) pr.1) pr.2.2 lk.1 lk.2.1
    lk.2.2.2.1 lk.2.2.2.2

/-- The verifier's `Q_CA(ζ)` from `v`, `v_η`. -/
noncomputable def CNIParams.qcaOf (pp : cpa.PPC) (x : CALLA.Stmt (Fin h → ZMod q))
    (pr : CAPre 𝔽 (256 / ℓ)) (lk : LkCh 𝔽 (n * h) μ' μ'') (ζ : Fin (μ' + μ'') → 𝔽) (v vη : 𝔽) :
    𝔽 :=
  qcaVal cpa.hp.L (cpa.cLU pp x).tab (cpa.cLU pp x).φ (sgnV fun i : Fin n => sgnAt x i) (entV n)
    (evV (L / ℓ) (algebraMap (ZMod q) 𝔽 (2 ^ ℓ)) pr.2.1) (fpV (L / ℓ) pr.1) pr.2.2 lk.1 lk.2.1
    lk.2.2.2.1 lk.2.2.2.2 ζ v vη

/-- **The honest CA messages** at the challenges: `v`, `v_η`, and the masked sum-check of
`Q_CA + εG`. -/
noncomputable def CNIParams.honestCA (pp : cpa.PPC) (x : CALLA.Stmt (Fin h → ZMod q))
    (w : cpa.Wt) (lc : cpa.LC) (pr : CAPre 𝔽 (256 / ℓ)) (lk : LkCh 𝔽 (n * h) μ' μ'')
    (ζ : Fin (μ' + μ'') → 𝔽) : cpa.CV :=
  ⟨pr, lk, ζ, cpa.cv pp x w lc ζ, cpa.cvη x w lc pr ζ,
    scReal _ (cpa.cQQ pp x w lc pr lk) (lk.2.2.1 : 𝔽) ζ lc.1.2.1 lc.1.2.2⟩

/-- **The simulated CA messages** from `v`, `v_η` and `scPost`'s input `u`: no witness. -/
noncomputable def CNIParams.simViewCA (pp : cpa.PPC) (x : CALLA.Stmt (Fin h → ZMod q))
    (pr : CAPre 𝔽 (256 / ℓ)) (lk : LkCh 𝔽 (n * h) μ' μ'') (ζ : Fin (μ' + μ'') → 𝔽) (v vη : 𝔽)
    (u : 𝔽 × (Fin (μ' + μ'') → Fin ((tabCA q ℓ).card + 2) → 𝔽)) : cpa.CV :=
  ⟨pr, lk, ζ, v, vη, scPost _ (batchH lk.1 (cpa.cLU pp x).H) (lk.2.2.1 : 𝔽) ζ
    (cpa.qcaOf pp x pr lk ζ v vη) u⟩

/-- **The honest run's sum facts**: with a witness of `R^LU_CA` and defined weights, the lookups,
the weight constraints and the balance hold for every mask and every `η_L` (`ca_complete`'s
argument). -/
theorem CNIParams.honest_facts [DecidableEq 𝔽] {ν : ℕ}
    (S : CAShape n m (L / ℓ) (256 / ℓ) (d / ℓ) μ' μ'' κ) (hℓd : ℓ ∣ d) (hd : d ∣ 256) (hL : L ≤ d)
    (hL' : cpa.hp.L = caLayout S) (pp : cpa.PPC) (x : CALLA.Stmt (Fin h → ZMod q)) (w : cpa.Wt)
    (hx : x.length = n) (hR : RCALU ν L m ℓ pp x w) (pr : CAPre 𝔽 (256 / ℓ))
    (hW : WeightsDefined (caDataL n x w) pr.2.2 pr.1) (lc : cpa.LC) :
    LookupOK (cpa.cLU pp x).tab (cpa.cz pp x w) (cpa.cLU pp x).φ (cpa.cLU pp x).H ∧
      WeightsOK cpa.hp.L cpa.hp.α₀ (cpa.cz pp x w) lc.1.1 (entV n) (cpa.cη x w pr lc.2)
        (fpV (L / ℓ) pr.1) pr.2.2 ∧
      BalOK cpa.hp.L cpa.hp.α₀ (cpa.cz pp x w) lc.1.1 (sgnV fun i : Fin n => sgnAt x i)
        (cpa.cη x w pr lc.2) (evV (L / ℓ) (algebraMap (ZMod q) 𝔽 (2 ^ ℓ)) pr.2.1) := by
  have hw : w.length = n := hR.1.symm.trans hx
  have hL'' : L / ℓ ≤ d := le_trans (Nat.div_le_self _ _) hL
  have hdec : decodeCA n m ℓ (L / ℓ) (encodeCA n m ℓ (L / ℓ) w) = w :=
    decodeCA_encodeCA hℓd hd hL'' w hw
  obtain ⟨-, hform, hbal⟩ := (rcalu_iff (cpa.πC pp) hx hw).mp hR
  have hrel : RelLU (negacyclic q d) 1 (cpa.cLU pp x) (encodeCA n m ℓ (L / ℓ) w) Fin.elim0 :=
    (rel_caLU_iff hℓd hd hL 1 (cpa.πC pp) x _).mpr (by rw [hdec]; exact hform)
  have hSB := scalarBalance_of_Dpoly (caDataL n x w) pr.2.2 pr.1 pr.2.1
    ((balance_iff_Dpoly hL'' hx hw).mp hbal)
  have hD := caData_zOf (𝔽 := 𝔽) n m L ℓ (cpa.πC pp) x (encodeCA n m ℓ (L / ℓ) w)
  rw [hdec] at hD
  refine ⟨hrel.2, ?_, ?_⟩
  · unfold WeightsOK
    rw [hL']
    have := weights_etaHon S (fun i => sgnAt x i) (cpa.cz pp x w) lc.1.1 cpa.hp.α₀ (2 ^ ℓ) pr.2.2
      pr.1 lc.2 (by rw [CNIParams.cz, CNIParams.cLU, hD]; exact hW)
    rw [CNIParams.cz, CNIParams.cLU, hD] at this
    exact this
  · unfold BalOK
    rw [hL', hsum_Pbal_CA S (fun i => sgnAt x i) (cpa.cz pp x w) lc.1.1 cpa.hp.α₀ (2 ^ ℓ) pr.2.2
      pr.2.1 pr.1 (cpa.cη x w pr lc.2) (fun i => by rw [CNIParams.cz, CNIParams.cLU, hD,
        CNIParams.cη, etaHon_rowE]), CNIParams.cz, CNIParams.cLU, hD]
    exact hSB

/-- **At a good `ζ`, with defined weights, the honest CA messages have the simulator's law**, for
fixed challenges: uniform `v`, uniform `v_η`, then `scSim` of `Q_CA(ζ) = qcaVal … v v_η`. -/
theorem CNIParams.honestCA_law_eq [DecidableEq 𝔽] [Fintype 𝔽] {ν : ℕ}
    (S : CAShape n m (L / ℓ) (256 / ℓ) (d / ℓ) μ' μ'' κ) (hℓd : ℓ ∣ d) (hd : d ∣ 256) (hL : L ≤ d)
    (hL' : cpa.hp.L = caLayout S) (hα₀ : cpa.hp.α₀ ∈ tabCA q ℓ) (h2 : (2 : 𝔽) ≠ 0)
    (pp : cpa.PPC) (x : CALLA.Stmt (Fin h → ZMod q)) (w : cpa.Wt) (hx : x.length = n)
    (hR : RCALU ν L m ℓ pp x w) (pr : CAPre 𝔽 (256 / ℓ))
    (hW : WeightsDefined (caDataL n x w) pr.2.2 pr.1) (lk : LkCh 𝔽 (n * h) μ' μ'')
    {ζ : Fin (μ' + μ'') → 𝔽} (hg : cpa.hp.L.Good q ζ) :
    (PMF.uniformOfFintype cpa.LC).map (fun lc => cpa.honestCA pp x w lc pr lk ζ) =
      (PMF.uniformOfFintype 𝔽).bind fun v => (PMF.uniformOfFintype 𝔽).bind fun vη =>
        (scSim _ (batchH lk.1 (cpa.cLU pp x).H) (lk.2.2.1 : 𝔽) ζ
          (cpa.qcaOf pp x pr lk ζ v vη)).map fun sc => (⟨pr, lk, ζ, v, vη, sc⟩ : cpa.CV) := by
  set D := (tabCA q ℓ).card + 2
  set K : 𝔽 → 𝔽 → PMF cpa.CV := fun v vη =>
    (scSim D (batchH lk.1 (cpa.cLU pp x).H) (lk.2.2.1 : 𝔽) ζ
      (cpa.qcaOf pp x pr lk ζ v vη)).map fun sc => (⟨pr, lk, ζ, v, vη, sc⟩ : cpa.CV)
  set V : ((Fin κ → Bool) → ZMod q) → 𝔽 := fun rm => eval ζ (cpa.hp.L.ztil (cpa.cz pp x w) rm
    cpa.hp.α₀)
  set Vη : 𝔽 → 𝔽 := fun ηL => eval (rowF ζ) (mle (cpa.cη x w pr ηL))
  -- the sum-check, for each mask and weight
  have hsc : ∀ rm ηL, (PMF.uniformOfFintype (𝔽 × (Fin (μ' + μ'') → Fin D → 𝔽))).map
      (fun gg => cpa.honestCA pp x w ((rm, gg), ηL) pr lk ζ) = K (V rm) (Vη ηL) := by
    intro rm ηL
    obtain ⟨hok, hWo, hB⟩ := cpa.honest_facts S hℓd hd hL hL' pp x w hx hR pr hW ((rm, 0), ηL)
    have hH := hsum_QcaQ cpa.hp.L (cpa.cLU pp x).tab cpa.hp.α₀ (cpa.cz pp x w) rm
      (cpa.cLU pp x).φ (cpa.cLU pp x).H (sgnV fun i : Fin n => sgnAt x i) (entV n)
      (cpa.cη x w pr ηL) (evV (L / ℓ) (algebraMap (ZMod q) 𝔽 (2 ^ ℓ)) pr.2.1) (fpV (L / ℓ) pr.1)
      pr.2.2 h2 hα₀ hok hWo hB lk.1 lk.2.1 lk.2.2.2.1 lk.2.2.2.2
    have hDg := degreeOf_QcaQ_le cpa.hp.L (cpa.cLU pp x).tab cpa.hp.α₀ (cpa.cz pp x w) rm
      (cpa.cLU pp x).φ (sgnV fun i : Fin n => sgnAt x i) (entV n) (cpa.cη x w pr ηL)
      (evV (L / ℓ) (algebraMap (ZMod q) 𝔽 (2 ^ ℓ)) pr.2.1) (fpV (L / ℓ) pr.1) pr.2.2
      (two_le_card_tab_caLU hℓd (cpa.πC pp) x) lk.1 lk.2.1 lk.2.2.2.1 lk.2.2.2.2
    have hsz := sumcheck_zk (D := D) _ hDg hH (lk.2.2.1).ne_zero h2 ζ
    rw [eval_QcaQ] at hsz
    have hfun : (fun gg => cpa.honestCA pp x w ((rm, gg), ηL) pr lk ζ) =
        (fun sc => (⟨pr, lk, ζ, V rm, Vη ηL, sc⟩ : cpa.CV)) ∘ fun p : 𝔽 × (Fin (μ' + μ'') →
          Fin D → 𝔽) => scReal D (QcaQ cpa.hp.L (cpa.cLU pp x).tab cpa.hp.α₀ (cpa.cz pp x w) rm
            (cpa.cLU pp x).φ (sgnV fun i : Fin n => sgnAt x i) (entV n) (cpa.cη x w pr ηL)
            (evV (L / ℓ) (algebraMap (ZMod q) 𝔽 (2 ^ ℓ)) pr.2.1) (fpV (L / ℓ) pr.1) pr.2.2 lk.1
            lk.2.1 lk.2.2.2.1 lk.2.2.2.2) (lk.2.2.1 : 𝔽) ζ p.1 p.2 := rfl
    rw [hfun, ← PMF.map_comp, hsz]
    rfl
  -- the uniform law of `v_η`
  have hVη : (PMF.uniformOfFintype 𝔽).map Vη = PMF.uniformOfFintype 𝔽 := by
    have hc := prod_rowF_ne_zero S.hκ hg
    have hf : Vη = fun t => eval (rowF ζ) (mle (cpa.cη x w pr 0)) + t * ∏ j, rowF ζ j :=
      funext fun t => eval_mle_etaHon (n_le_of_shape S) _ _ _ t _
    rw [hf]
    exact uniform_map_affine _ _ hc
  calc (PMF.uniformOfFintype cpa.LC).map (fun lc => cpa.honestCA pp x w lc pr lk ζ)
      = (PMF.uniformOfFintype ((Fin κ → Bool) → ZMod q)).bind fun rm =>
          (PMF.uniformOfFintype 𝔽).bind fun ηL => K (V rm) (Vη ηL) := by
        rw [← LNP22.uniform_prod, ← LNP22.uniform_prod, PMF.map_bind]
        simp only [PMF.bind_bind, PMF.map_comp, Function.comp_def]
        congr 1; funext rm
        calc _ = (PMF.uniformOfFintype (𝔽 × (Fin (μ' + μ'') → Fin D → 𝔽))).bind (fun gg =>
              (PMF.uniformOfFintype 𝔽).bind fun ηL =>
                PMF.pure (cpa.honestCA pp x w ((rm, gg), ηL) pr lk ζ)) := by
              rw [PMF.bind_map]
              rfl
          _ = (PMF.uniformOfFintype 𝔽).bind (fun ηL =>
              (PMF.uniformOfFintype (𝔽 × (Fin (μ' + μ'') → Fin D → 𝔽))).bind fun gg =>
                PMF.pure (cpa.honestCA pp x w ((rm, gg), ηL) pr lk ζ)) := PMF.bind_comm _ _ _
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
    _ = _ := by rw [cpa.hp.L.masked_uniform hg, hVη]

end Law

end CALLA.Hyper
