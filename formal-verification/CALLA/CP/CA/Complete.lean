import CALLA.CP.CA.Prot
import CALLA.CP.Lookup.Complete
import CALLA.CP.Lookup.ZK

/-! # Completeness of the CA argument (`thm:ca-protocol`, `app:ca-security`)

The first attempt without its restart is the completeness game of the commit-then-prove LNP22
with three choosers: the statement and witness, then the early challenge with the coins and the
weights (`caChB`), then the CA rounds (`caChC`), which query `H` at outer points only. The early
challenge is the first query, so it is uniform, and a weight is undefined with probability at
most `n/#𝔽` (`prob_preP_not_weightsDefined_le`). With every weight defined, the honest messages
pass the sum-check and the final check (`ca_complete`), and the verifier reads the outer
challenges from the prover's cache (`caVerify_eq`), so it accepts exactly when LNP22's verifier
does. The restarts are not used in the bound (design decision 7): the completeness error is that
of the commit-then-prove LNP22 plus `n/#𝔽`. -/

namespace CALLA.CP

open Hyper LNP22 MvPolynomial OracleComp OracleSpec ENNReal CALLA.Arith

variable {X Y : Type} [DecidableEq X] [SampleableType Y]

/-! ## Bounds by an event of the first draw -/

section Bounds

omit [DecidableEq X] [SampleableType Y] in
/-- **Paying a constant**: if every outcome of the first draw costs at most `δ` more, so does the
whole. -/
theorem probOutput_bind_le_add_const {α : Type} (oa : ProbComp α) (f g : α → ProbComp Bool)
    (b : Bool) (δ : ℝ≥0∞) (h : ∀ a ∈ support oa, Pr[= b | f a] ≤ Pr[= b | g a] + δ) :
    Pr[= b | oa >>= f] ≤ Pr[= b | oa >>= g] + δ := by
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  calc ∑' a, Pr[= a | oa] * Pr[= b | f a] ≤ ∑' a, Pr[= a | oa] * (Pr[= b | g a] + δ) :=
        ENNReal.tsum_le_tsum fun a => by
          by_cases ha : a ∈ support oa
          · exact mul_le_mul' le_rfl (h a ha)
          · rw [probOutput_eq_zero_of_not_mem_support ha, zero_mul, zero_mul]
    _ = ∑' a, Pr[= a | oa] * Pr[= b | g a] + (∑' a, Pr[= a | oa]) * δ := by
        simp_rw [mul_add]; rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
    _ ≤ _ := add_le_add_right (mul_le_of_le_one_left' tsum_probOutput_le_one) _

omit [DecidableEq X] [SampleableType Y] in
/-- **Paying for an event of the first draw**: off the event `E`, the first game is at most the
second. -/
theorem probOutput_bind_le_add_event {α : Type} (oa : ProbComp α) (f g : α → ProbComp Bool)
    (b : Bool) (E : α → Prop) (h : ∀ a ∈ support oa, ¬ E a → Pr[= b | f a] ≤ Pr[= b | g a]) :
    Pr[= b | oa >>= f] ≤ Pr[= b | oa >>= g] + Pr[E | oa] := by
  classical
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum, probEvent_eq_tsum_ite]
  calc ∑' a, Pr[= a | oa] * Pr[= b | f a]
      ≤ ∑' a, (Pr[= a | oa] * Pr[= b | g a] + if E a then Pr[= a | oa] else 0) :=
        ENNReal.tsum_le_tsum fun a => by
          by_cases ha : a ∈ support oa
          · by_cases hE : E a
            · simp only [hE, if_true]
              exact (mul_le_of_le_one_right' probOutput_le_one).trans le_add_self
            · simp only [hE, if_false, add_zero]
              exact mul_le_mul' le_rfl (h a ha hE)
          · simp [probOutput_eq_zero_of_not_mem_support ha]
    _ = _ := ENNReal.tsum_add

end Bounds

/-! ## The honest run -/

section Honest

variable {q d : ℕ} [NeZero d] [Fact q.Prime] {h : ℕ} {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽]
  {n m L ℓ μ' μ'' κ n' nη kF κA r s k : ℕ} {Wit' TA TB Pi Tape S₁ S₂ : Type}
  [Inhabited TA] [Inhabited TB] [Inhabited Pi]
  (ca : CaParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF)
  (cp : CaCP q d n m h κA r s k n' nη kF Wit' TA TB Pi X Y Tape S₁ S₂)
  (enc : CaIn (CALLA.Stmt (Fin h → ZMod q)) TA TB 𝔽 (CAPre 𝔽 (256 / ℓ)) (CaCh 𝔽 n h μ' μ'')
    (μ' + μ'') (DCA q ℓ) → X)
  [SampleableType (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))]

omit [SampleableType Y] [SampleableType (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))] in
/-- **The honest opening satisfies `x_0''`** at the honest `y`, `g`, `y_η`, for any weights:
LNP22's constraints read the evaluations only (`rel_x0''_iff`), not the weight constraints. -/
theorem CaParams.rel_cx0 {ν : ℕ} (hℓd : ℓ ∣ d) (hd : d ∣ 256) (hL : L ≤ d)
    (pp : CaPP q h d m n κA r s k n' nη) (x : CALLA.Stmt (Fin h → ZMod q))
    (w : List (EntryCA q d m ℓ (L / ℓ))) (hx : x.length = n) (hR : RCALU ν L m ℓ pp x w)
    (lc : CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) (pr : CAPre 𝔽 (256 / ℓ)) (ζ : Fin (μ' + μ'') → 𝔽) :
    LNP22.Rel (negacyclic q d) 1
      (ca.cx0 pp x ζ (ca.cv pp x w lc ζ) (ca.cg lc ζ) (ca.cvη x w lc pr ζ))
      (encodeCA n m ℓ (L / ℓ) w) (ca.cm lc (ca.cη x w pr lc.2)) := by
  have hw : w.length = n := hR.1.symm.trans hx
  have hL'' : L / ℓ ≤ d := le_trans (Nat.div_le_self _ _) hL
  have hdec := decodeCA_encodeCA (m := m) hℓd hd hL'' w hw
  obtain ⟨-, hform, -⟩ := (rcalu_iff pp hx hw).mp hR
  have hrel : RelLU (negacyclic q d) 1 (ca.cLU pp x) (encodeCA n m ℓ (L / ℓ) w) Fin.elim0 :=
    (rel_caLU_iff hℓd hd hL 1 (πC pp) x _).mpr (by rw [hdec]; exact hform)
  unfold CaParams.cx0 CaParams.cm CaParams.cv CaParams.cg CaParams.cvη CaParams.cz
  rw [rel_x0''_iff, maskOf_writeE, Gof_writeE, etaOf_writeEta]
  exact ⟨hrel.1, rfl, rfl, rfl⟩

omit [SampleableType Y] [SampleableType (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))] in
/-- **The honest messages pass** the sum-check and the final check when every weight is defined
(`ca_complete`). -/
theorem CaParams.acc_hon {ν : ℕ} (S : CAShape n m (L / ℓ) (256 / ℓ) (d / ℓ) μ' μ'' κ)
    (hℓd : ℓ ∣ d) (hd : d ∣ 256) (hL : L ≤ d) (hL' : ca.hp.L = caLayout S)
    (hα₀ : ca.hp.α₀ ∈ tabCA q ℓ) (h2 : (2 : 𝔽) ≠ 0) (pp : CaPP q h d m n κA r s k n' nη)
    (x : CALLA.Stmt (Fin h → ZMod q)) (w : List (EntryCA q d m ℓ (L / ℓ))) (hx : x.length = n)
    (hR : RCALU ν L m ℓ pp x w) (lc : CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))
    (pr : CAPre 𝔽 (256 / ℓ)) (hW : WeightsDefined (caDataL n x w) pr.2.2 pr.1)
    (ch : CaCh 𝔽 n h μ' μ'') (ζ : Fin (μ' + μ'') → 𝔽)
    (sc : Fin (μ' + μ'') → Fin (DCA q ℓ + 1) → 𝔽)
    (hsc : ∀ i, sc i = coeffsOf (DCA q ℓ) (roundsAlong (honest (ca.cQ pp x w lc pr ch)) ζ i)) :
    ca.acc pp x pr (hsum (libra lc.1.2.1 lc.1.2.2)) ch sc ζ (ca.cv pp x w lc ζ)
      (ca.cvη x w lc pr ζ) (ca.cg lc ζ) := by
  letI : DecidableEq 𝔽 := Classical.decEq 𝔽
  obtain ⟨hA, -⟩ := ca_complete ca.bF S hℓd hd hL (πC pp) hx w (hR.1.symm.trans hx) hR ca.hp hL'
    hα₀ h2 ca.ηp pp.2.key pr.2.2 pr.2.1 pr.1 hW lc.2 lc.1.1 lc.1.2.1 lc.1.2.2 ch.1 ch.2.1
    (ch.2.2.1 : 𝔽) ch.2.2.2.1 ch.2.2.2.2 ζ
  have hpoly : (fun j => polyOf (sc j)) = roundsAlong (honest (ca.cQ pp x w lc pr ch)) ζ :=
    funext fun j => by rw [hsc j]; exact polyOf_coeffsOf _ (roundsOK_deg hA.1 j)
  unfold CaParams.acc AcceptsCA scStrat
  rw [hpoly]
  exact ⟨(roundsOK_along _ _ _ _).mp hA.1, hA.2.trans (finalClaim_along _ _ _)⟩

omit [SampleableType (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))] [Inhabited TA] [Inhabited TB] in
/-- **The cache after the CA rounds**: the challenge query's answer `yl`, each round's answer, the
honest round polynomials along `ζ`, and the statement `x_0''(ζ, y, g, y_η)` with the honest
values. -/
theorem caChC_cache (pp : CaPP q h d m n κA r s k n' nη)
    (σ : CaSt q d h m ℓ L × CAPre 𝔽 (256 / ℓ) × CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ)) (tA : TA)
    (tB : TB) (c : (hSpec X Y).QueryCache) {z}
    (hz : z ∈ support ((runRO (caChC ca enc pp σ tA tB)).run c)) :
    c ≤ z.2 ∧ ∃ (yl : Y) (sc : Fin (μ' + μ'') → Fin (DCA q ℓ + 1) → 𝔽) (ζ : Fin (μ' + μ'') → 𝔽),
      z.1 = (ca.cx0 pp σ.1.1 ζ (ca.cv pp σ.1.1 σ.1.2 σ.2.2 ζ) (ca.cg σ.2.2 ζ)
          (ca.cvη σ.1.1 σ.1.2 σ.2.2 σ.2.1 ζ),
        (hsum (libra σ.2.2.1.2.1 σ.2.2.1.2.2), ca.lk yl, sc, ζ, ca.cv pp σ.1.1 σ.1.2 σ.2.2 ζ,
          ca.cvη σ.1.1 σ.1.2 σ.2.2 σ.2.1 ζ, ca.cg σ.2.2 ζ)) ∧
      z.2 (enc (σ.1.1, tA, some (σ.2.1, tB, hsum (libra σ.2.2.1.2.1 σ.2.2.1.2.2), none))) =
        some yl ∧
      (∀ i, ∃ y, z.2 (enc (σ.1.1, tA, some (σ.2.1, tB, hsum (libra σ.2.2.1.2.1 σ.2.2.1.2.2),
        some (ca.lk yl, pfx sc ζ i)))) = some y ∧ ζ i = ca.ζ y) ∧
      (∀ i, sc i = coeffsOf (DCA q ℓ)
        (roundsAlong (honest (ca.cQ pp σ.1.1 σ.1.2 σ.2.2 σ.2.1 (ca.lk yl))) ζ i)) := by
  simp only [caChC] at hz
  obtain ⟨b, hb, hz⟩ := mem_support_runRO_bind hz
  obtain ⟨a, ha, hz⟩ := mem_support_runRO_bind hz
  simp only [runRO_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  obtain ⟨hb1, hb2⟩ := hashQ_cached hb
  obtain ⟨hle, h1, h2, -⟩ := scProve_cache _ _ _ (μ' + μ'') _ a ha
  exact ⟨hb2.trans hle, b.1, a.1.1, a.1.2, rfl, QueryCache.le_def.mp hle hb1,
    fun i => h1 i i.isLt, fun i => h2 i i.isLt⟩

omit [SampleableType (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))] in
/-- **The verifier from the prover's cache** has the law of LNP22's verifier: LNP22's verifier
runs first, then the outer challenges are read from the cache, and the outer checks pass. -/
theorem caVerify_eq (pp : CaPP q h d m n κA r s k n' nη) (x : CALLA.Stmt (Fin h → ZMod q))
    (π : CaPf TA TB 𝔽 Pi q n h ℓ μ' μ'') (c : (hSpec X Y).QueryCache) (yp yl : Y)
    (hx : x.length = n) (hp0 : c (enc (x, π.tA, none)) = some yp) (hpre : ca.pre yp = π.pre)
    (hl0 : c (enc (x, π.tA, some (π.pre, π.tB, π.σG, none))) = some yl) (hch : ca.lk yl = π.ch)
    (hr : ∀ i, ∃ y, c (enc (x, π.tA, some (π.pre, π.tB, π.σG, some (π.ch, pfx π.sc π.ζ i)))) =
      some y ∧ π.ζ i = ca.ζ y)
    (hacc : ca.acc pp x π.pre π.σG π.ch π.sc π.ζ π.v π.vη π.g) :
    ∀ b, Pr[= b | (runRO (caVerify ca cp enc pp x (some π))).run' c] =
      Pr[= b | (runRO (cp.verify pp (π.tA, π.tB, ca.cx0 pp x π.ζ π.v π.g π.vη) π.πi)).run' c] := by
  choose ys hys hζ using hr
  have hall : (fun i : Fin (μ' + μ'') => if (i : ℕ) < μ' + μ'' then some (ys i) else none) =
      fun i => some (ys i) := funext fun i => by simp
  have hok : x.length = n ∧ ca.pre yp = π.pre ∧ ca.lk yl = π.ch ∧
      (∀ j, ((fun i : Fin (μ' + μ'') => some (ys i)) j).map ca.ζ = some (π.ζ j)) ∧
      ca.acc pp x π.pre π.σG π.ch π.sc π.ζ π.v π.vη π.g :=
    ⟨hx, hpre, hch, fun j => by simp [hζ j], hacc⟩
  intro b
  have hv : runRO (cp.verify pp (π.tA, π.tB, ca.cx0 pp x π.ζ π.v π.g π.vη) π.πi) =
      runRO (cp.verify pp (π.tA, π.tB, ca.cx0 pp x π.ζ π.v π.g π.vη) π.πi) >>= pure :=
    (bind_pure _).symm
  simp only [caVerify, CaParams.caLSt, caPi, caOuterO, Option.elim, caOuter, runRO_bind, bind_assoc]
  conv_rhs => rw [hv]
  refine run'_bind_congr fun p hp => ?_
  have hle := FS.runRO_cache_mono _ c p hp
  simp only [StateT.run'_eq, StateT.run_bind]
  rw [FS.runRO_hashQ_some _ p.2 yp (QueryCache.le_def.mp hle hp0), pure_bind,
    FS.runRO_hashQ_some _ p.2 yl (QueryCache.le_def.mp hle hl0), pure_bind,
    askAll_cached _ p.2 ys (fun i => QueryCache.le_def.mp hle (hys i)) (μ' + μ''), pure_bind, hall]
  simp only [hok, runRO_pure, StateT.run_pure]
  simp only [and_true, implies_true, decide_true, pure_bind, Bool.true_and, Prod.mk.eta]

variable [Fintype 𝔽] [DecidableEq 𝔽] [Fintype Y] [Nonempty Y]

/-- **Completeness of the CA argument** (`thm:ca-protocol`): on average over `Setup`, its
completeness error is at most that of the commit-then-prove LNP22 plus `n/#𝔽`, the probability
that the first attempt meets an undefined weight, for any number `T` of restarts.

The hypotheses: the parameters fit `caLUStmt` (`S`, `hℓd`, `hd`, `hL`, `hL'`, `hα₀`, `h2`), as
for `ca_complete`; the decoder of `(θ, τ, ψ)` is uniform (`hpre`); the commit-then-prove LNP22
has completeness error `ε` for choosers that query `H` at outer points only (`hcp`), and the
honest openings of `x_0''` of a witness of `R^LU_CA` are honest triples (`hRh`). -/
theorem caprot_complete (setup : ProbComp (CaPP q h d m n κA r s k n' nη)) (ν T : ℕ)
    (S : CAShape n m (L / ℓ) (256 / ℓ) (d / ℓ) μ' μ'' κ)
    (hℓd : ℓ ∣ d) (hd : d ∣ 256) (hL : L ≤ d) (hL' : ca.hp.L = caLayout S)
    (hα₀ : ca.hp.α₀ ∈ tabCA q ℓ) (h2 : (2 : 𝔽) ≠ 0)
    (hpre : (PMF.uniformOfFintype Y).map ca.pre = preP 𝔽 (256 / ℓ)) (ε : ℝ≥0∞)
    (hcp : cp.CompletenessErrorAvg setup (Set.range enc) ε)
    (hRh : ∀ pp ∈ support setup, ∀ x (w : List (EntryCA q d m ℓ (L / ℓ)))
      (mb : Fin (0 + n' + nη) → Rq q d) (ζ : Fin (μ' + μ'') → 𝔽) (v g vη : 𝔽), x.length = n →
      RCALU ν L m ℓ pp x w →
      LNP22.Rel (negacyclic q d) 1 (ca.cx0 pp x ζ v g vη) (encodeCA n m ℓ (L / ℓ) w) mb →
      cp.Rh pp (encodeCA n m ℓ (L / ℓ) w) mb (ca.cx0 pp x ζ v g vη)) :
    (caArg ca cp enc ν T).CompletenessErrorAvg setup (ε + (n : ℝ≥0∞) / Fintype.card 𝔽) := by
  intro ch hch
  set σ₀ : CAPre 𝔽 (256 / ℓ) × CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ) := Classical.arbitrary _
  set chA : CaPP q h d m n κA r s k n' nη → OracleComp (spec X Y)
      ((Fin (mWCA n m d) → Rq q d) ×
        (CaSt q d h m ℓ L × CAPre 𝔽 (256 / ℓ) × CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))) :=
    fun pp => (fun xw => (encodeCA n m ℓ (L / ℓ) xw.2, (xw, σ₀))) <$> liftComp (ch pp) (spec X Y)
    with hchA
  have hWA : ∀ pp, Within (chA pp) (Set.range enc) := fun pp => by
    classical
    unfold Within
    rw [hchA, isQueryBoundP_map_iff]
    exact within_liftComp _ _
  have hWB : ∀ (σ : CaSt q d h m ℓ L × CAPre 𝔽 (256 / ℓ) × CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))
      (tA : TA),
      Within (caChB ca enc (X := X) (Y := Y) σ tA) (Set.range enc) := fun σ tA =>
    within_bind (within_hashQ (Set.mem_range_self _)) fun _ =>
      within_bind (within_liftComp _ _) fun _ => within_pure _ _
  have hWC : ∀ (pp : CaPP q h d m n κA r s k n' nη)
      (σ : CaSt q d h m ℓ L × CAPre 𝔽 (256 / ℓ) × CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))
      (tA : TA) (tB : TB), Within (caChC ca enc pp σ tA tB) (Set.range enc) := fun pp σ tA tB =>
    within_bind (within_hashQ (Set.mem_range_self _)) fun _ =>
      within_bind (within_scProve _ _ _ (fun _ => Set.mem_range_self _) _) fun _ =>
        within_pure _ _
  have hhon : ∀ pp ∈ support setup, ∀ t ∈ cp.tapeD.support, ∀ a ∈ support (chA pp),
      ∀ b ∈ support (caChB ca enc (X := X) (Y := Y) a.2 (cp.commitA pp a.1 t).1),
      ∀ c ∈ support (caChC ca enc pp b.2 (cp.commitA pp a.1 t).1
        (cp.commitB pp (cp.commitA pp a.1 t).2 b.1).1), cp.Rh pp a.1 b.1 c.1 := by
    intro pp hpp t _ a ha b hb c hc
    rw [hchA, support_map, support_liftComp] at ha
    obtain ⟨xw, hxw, rfl⟩ := ha
    simp only [caChB, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hb
    obtain ⟨yp, -, lc, -, rfl⟩ := hb
    simp only [caChC, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hc
    obtain ⟨yl, -, a, -, rfl⟩ := hc
    obtain ⟨hx, hR⟩ := hch pp hpp xw hxw
    exact hRh pp hpp xw.1 xw.2 _ a.2 _ _ _ hx hR
      (ca.rel_cx0 hℓd hd hL pp xw.1 xw.2 hx hR lc (ca.pre yp) a.2)
  have hCP := hcp _ _ chA (fun _ σ tA => caChB ca enc σ tA)
    (fun pp σ tA tB => caChC ca enc pp σ tA tB) hWA (fun _ σ tA => hWB σ tA)
    (fun pp σ tA tB => hWC pp σ tA tB) hhon
  refine le_trans (mixPr_le_add _ _ (fun t => cp.completeGame setup chA
    (fun _ σ tA => caChB ca enc σ tA) (fun pp σ tA tB => caChC ca enc pp σ tA tB) t.1) false
      ((n : ℝ≥0∞) / Fintype.card 𝔽) fun t => ?_) ?_
  swap
  · exact (congrArg (· + _) (mixPr_prod_fst cp.tapeD (piD cp.tapeD T) _ false)).trans_le
      (add_le_add_left hCP _)
  unfold CPArg.completeGame
  refine probOutput_bind_le_add_const _ _ _ _ _ fun pp hpp => ?_
  have hA : (runRO (chA pp)).run ∅ =
      (fun xw => ((encodeCA n m ℓ (L / ℓ) xw.2, (xw, σ₀)), ∅)) <$> ch pp := by
    rw [hchA]
    unfold runRO
    rw [simulateQ_map, StateT.run_map]
    rw [← runRO, runRO_liftComp, Functor.map_map]
  simp only [game, StateT.run'_eq, StateT.run_bind, map_bind, hA, bind_map_left]
  refine probOutput_bind_le_add_const _ _ _ _ _ fun xw hxw => ?_
  obtain ⟨hx, hR⟩ := hch pp hpp xw hxw
  simp only [caArg, caProve, caAtt, caChB, runRO_bind, bind_assoc, StateT.run_bind, map_bind]
  refine (probOutput_bind_le_add_event _ _ _ false
    (fun p => ¬ WeightsDefined (caDataL n xw.1 xw.2) (ca.pre p.1).2.2 (ca.pre p.1).1)
    fun p hp hW => ?_).trans (add_le_add_right ?_ _)
  swap
  · -- the early challenge is the first query: a weight is undefined w.p. at most `n/#𝔽`
    have hb := prob_preP_not_weightsDefined_le (𝔽 := 𝔽) (caDataL n xw.1 xw.2)
    rw [← hpre, PMF.toOuterMeasure_map_apply] at hb
    rw [FS.runRO_hashQ_none _ _ rfl, probEvent_map, LNP22.probEvent_uniform]
    exact hb
  rw [not_not] at hW
  rw [if_pos hW]
  simp only [runRO_bind, StateT.run_bind, bind_assoc, runRO_pure, StateT.run_pure, pure_bind,
    Option.elim, Prod.mk.eta]
  refine le_of_eq (probOutput_bind_congr fun lc hlc => probOutput_bind_congr fun cz hcz =>
    probOutput_bind_congr fun πs hπ => ?_)
  obtain ⟨hp1, -⟩ := hashQ_cached hp
  have hl1 := FS.runRO_cache_mono _ _ _ hlc
  obtain ⟨hcl, yl, sc, ζ, hc1, h0, hr, hsc⟩ := caChC_cache ca enc pp _ _ _ _ hcz
  have hle := FS.runRO_cache_mono _ _ _ hπ
  rw [hc1]
  have hacc := ca.acc_hon S hℓd hd hL hL' hα₀ h2 pp xw.1 xw.2 hx hR lc.1 (ca.pre p.1) hW
    (ca.lk yl) ζ sc hsc
  have h := caVerify_eq ca cp enc pp xw.1
    ⟨(cp.commitA pp (encodeCA n m ℓ (L / ℓ) xw.2) t.1).1, ca.pre p.1,
      (cp.commitB pp (cp.commitA pp (encodeCA n m ℓ (L / ℓ) xw.2) t.1).2
        (ca.cm lc.1 (ca.cη xw.1 xw.2 (ca.pre p.1) lc.1.2))).1,
      hsum (libra lc.1.1.2.1 lc.1.1.2.2), ca.lk yl, sc, ζ, ca.cv pp xw.1 xw.2 lc.1 ζ,
      ca.cvη xw.1 xw.2 lc.1 (ca.pre p.1) ζ, ca.cg lc.1 ζ, πs.1⟩ πs.2 p.1 yl hx
    (QueryCache.le_def.mp (hl1.trans (hcl.trans hle)) hp1) rfl
    (QueryCache.le_def.mp hle h0) rfl (fun i => by
      obtain ⟨y, hy, hζ⟩ := hr i
      exact ⟨y, QueryCache.le_def.mp hle hy, hζ⟩) hacc
  simp only [StateT.run'_eq] at h
  exact h false

end Honest

end CALLA.CP
