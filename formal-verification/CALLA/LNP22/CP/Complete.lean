import CALLA.LNP22.CP.Prot
import CALLA.LNP22.NIComplete

/-! # Completeness of the commit-then-prove LNP22 (`fig:lnp22`, restarts from step 5)

`cp_complete`: on average over `Setup`, the commit-then-prove LNP22 `cpArg` with at most `T`
attempts of steps 5–7 has completeness error at most
`(1 − accB)^T + T·ε_c + C(T,2)·collY`, for choosers that query `H` only at outer points.

- `1 − accB` bounds one attempt's abort probability at a fresh challenge (`attempt_accept`).
- `ε_c` bounds an accepted transcript failing the check (`attOut_bad_le`).
- `collY` bounds two attempts hashing the same `(t_y, t_Φ, v)`, through `t_y = A y + A_ρ y_ρ`
  alone (`collYAt`, averaged over `Setup`'s `[A ‖ A_ρ]`). On such a cache hit the second attempt's
  challenge is not fresh. -/

open ENNReal Matrix OracleComp OracleSpec

namespace CALLA.LNP22

section Coll

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M : ℕ} (pa : CPParams Y R q d κ m r n s k N M) [Fintype R]

/-- `t_y = A y + A_ρ y_ρ` of an attempt's components under the matrix `[A ‖ A_ρ]`. -/
noncomputable def tyOf (Mt : Matrix (Fin κ) (Fin m ⊕ Fin r) R) (a : CPComps R d m r pa.Bo) :
    Fin κ → R :=
  Mt *ᵥ Sum.elim (ofIntCoef Rg a.2.1.1) (ofIntCoef Rg a.2.2.1)

open Classical in
/-- The probability that one attempt's `t_y` is `z`. -/
noncomputable def gTy (Mt : Matrix (Fin κ) (Fin m ⊕ Fin r) R) (z : Fin κ → R) : ℝ≥0∞ :=
  ∑' a, pa.comps Rg a * if tyOf Rg pa Mt a = z then 1 else 0

/-- **Two attempts' `t_y` collide**, at the matrix `[A ‖ A_ρ]`. -/
noncomputable def collYAt (Mt : Matrix (Fin κ) (Fin m ⊕ Fin r) R) : ℝ≥0∞ :=
  ∑' a, pa.comps Rg a * gTy Rg pa Mt (tyOf Rg pa Mt a)

/-- **The collision term**: `collYAt` averaged over `Setup`'s `[A ‖ A_ρ]` (`Mat pp`). -/
noncomputable def collY {PP : Type} (setup : ProbComp PP)
    (Mat : PP → Matrix (Fin κ) (Fin m ⊕ Fin r) R) : ℝ≥0∞ :=
  ∑' pp, Pr[= pp | setup] * collYAt Rg pa (Mat pp)

/-- The masks `(y, y_ρ)` of an attempt's components. -/
noncomputable def maskOf (a : CPComps R d m r pa.Bo) : Fin m ⊕ Fin r → R :=
  Sum.elim (ofIntCoef Rg a.2.1.1) (ofIntCoef Rg a.2.2.1)

open Classical in
/-- **Two attempts draw the same masks** `(y, y_ρ)` (at most the largest point mass of
`D_σ^{md} × D_{σ_ρ}^{rd}`). -/
noncomputable def collM : ℝ≥0∞ :=
  ∑' a, pa.comps Rg a * ∑' a', pa.comps Rg a' * if maskOf Rg pa a' = maskOf Rg pa a then 1 else 0

/-- **A uniform matrix kills a nonzero vector with probability at most `ε^κ`**, if a uniform row
does with probability at most `ε` (the rows are independent). -/
theorem uniform_mulVec_eq_zero_le {ι : Type} [Fintype ι] [DecidableEq ι] (ε : ℝ≥0∞)
    (hrow : ∀ u : ι → R, u ≠ 0 →
      (PMF.uniformOfFintype (ι → R)).toOuterMeasure {a | a ⬝ᵥ u = 0} ≤ ε)
    (u : ι → R) (hu : u ≠ 0) :
    (PMF.uniformOfFintype (Matrix (Fin κ) ι R)).toOuterMeasure {Mt | Mt *ᵥ u = 0} ≤ ε ^ κ := by
  classical
  have e : {Mt : Matrix (Fin κ) ι R // Mt *ᵥ u = 0} ≃ (Fin κ → {a : ι → R // a ⬝ᵥ u = 0}) :=
    { toFun := fun M i => ⟨M.1 i, congrFun M.2 i⟩
      invFun := fun g => ⟨fun i => (g i).1, funext fun i => (g i).2⟩
      left_inv := fun M => rfl
      right_inv := fun g => rfl }
  have hrow' := hrow u hu
  rw [PMF.toOuterMeasure_uniformOfFintype_apply] at hrow' ⊢
  have hc : Fintype.card {Mt : Matrix (Fin κ) ι R | Mt *ᵥ u = 0} =
      Fintype.card {a : ι → R | a ⬝ᵥ u = 0} ^ κ := by
    rw [show Fintype.card {Mt : Matrix (Fin κ) ι R | Mt *ᵥ u = 0} =
        Fintype.card {Mt : Matrix (Fin κ) ι R // Mt *ᵥ u = 0} from
          Fintype.card_congr (Equiv.refl _),
      Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
    rfl
  have hN : Fintype.card (Matrix (Fin κ) ι R) = Fintype.card (ι → R) ^ κ := by
    show Fintype.card (Fin κ → ι → R) = _
    rw [Fintype.card_fun, Fintype.card_fin]
  rw [hc, hN, Nat.cast_pow, Nat.cast_pow, div_eq_mul_inv, ENNReal.inv_pow, ← mul_pow,
    ← div_eq_mul_inv]
  exact pow_le_pow_left₀ (zero_le) hrow' κ

end Coll

section Consist

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M : ℕ}

/-- **The messages before rounds 0 and 1** read only the pads and `ψ`: not the attempt's masks, nor
`ϑ` and `c`. -/
theorem cpfx_eq_of_lt (i : Fin 3) (hi : (i : ℕ) < 2) (st : Stmt R d κ m r n s k N M 0)
    (wt wt' : Wit R m n r) (hwt : wt = wt') (co co' : Coins R m r k 0) (hp : co.p = co'.p)
    (ch ch' : Chal R q d k N M 0 st.mi) (hψ : (i : ℕ) = 1 → ch.ψ = ch'.ψ) :
    cpfx i (prove Rg st wt co ch) = cpfx i (prove Rg st wt' co' ch') := by
  subst hwt
  obtain ⟨yi, p, y, yρ⟩ := co
  obtain ⟨yi', p', y', yρ'⟩ := co'
  obtain ⟨Ri, ψ, ϑ, c⟩ := ch
  obtain ⟨Ri', ψ', ϑ', c'⟩ := ch'
  obtain rfl : yi = yi' := Subsingleton.elim _ _
  obtain rfl : Ri = Ri' := Subsingleton.elim _ _
  simp only at hp
  subst hp
  fin_cases i
  · rfl
  · obtain rfl : ψ = ψ' := hψ rfl
    rfl
  · simp at hi

/-- **The messages before round 2** read the challenges only through `ψ` and `ϑ`. -/
theorem cpfx_two_eq (st : Stmt R d κ m r n s k N M 0) (wt : Wit R m n r) (co : Coins R m r k 0)
    (ch ch' : Chal R q d k N M 0 st.mi) (hψ : ch.ψ = ch'.ψ) (hϑ : ch.ϑ = ch'.ϑ) :
    cpfx 2 (prove Rg st wt co ch) = cpfx 2 (prove Rg st wt co ch') := by
  obtain ⟨Ri, ψ, ϑ, c⟩ := ch
  obtain ⟨Ri', ψ', ϑ', c'⟩ := ch'
  obtain rfl : Ri = Ri' := Subsingleton.elim _ _
  simp only at hψ hϑ
  subst hψ hϑ
  rfl

variable (pa : CPParams Y R q d κ m r n s k N M) {PP : Type}
  (keyOf : PP → CALLA.LNP22.PP R κ m r n s k) (Xo : Type)

/-- **The prover's points are the verifier's**: for an attempt with the components `a` accepted at
the answers `![y₀, y₁, y₂]`, the verifier's round-`i` point of the proof is the prover's round-`i`
query (rounds 0 and 1 with any components). -/
theorem cpPoints (pp : PP) (cns : Stmt R d κ m r n s k N M 0) (w : (Fin m → R) × (Fin n → R))
    {T : ℕ} (t : CPTape R d m r k pa.Bo T) (a : CPComps R d m r pa.Bo) (y₀ y₁ y₂ : Y)
    (o : Chal R q d k N M 0 cns.mi × Transcript R κ m r n s k 0)
    (h : attCh Rg cns w (t.coin a) (chal3 pa.dc cns.mi ![y₀, y₁, y₂]) = some o)
    (tA : Fin κ → R) (tB : L n s → R) (htA : tA = o.2.tA) (htB : tB = o.2.tB)
    (a₀ : CPComps R d m r pa.Bo) (z₀ z₁ z₂ : Y) :
    ((0 : Fin 3), (cpFS Rg pa keyOf Xo).chain.preOf pp (tA, tB, cns) (o.2, ![y₀, y₁, y₂]) 0) =
        cpPre Rg pa Xo cns w (t.coin a₀) 0 ![z₀, z₁, z₂] ∧
      ((1 : Fin 3), (cpFS Rg pa keyOf Xo).chain.preOf pp (tA, tB, cns) (o.2, ![y₀, y₁, y₂]) 1) =
        cpPre Rg pa Xo cns w (t.coin a₀) 1 ![y₀, z₁, z₂] ∧
      ((2 : Fin 3), (cpFS Rg pa keyOf Xo).chain.preOf pp (tA, tB, cns) (o.2, ![y₀, y₁, y₂]) 2) =
        cpPre Rg pa Xo cns w (t.coin a) 2 ![y₀, y₁, z₂] := by
  obtain rfl := attCh_eq_some Rg h
  subst htA htB
  set ys : Fin 3 → Y := ![y₀, y₁, y₂]
  have e0 := cpfx_eq_of_lt Rg 0 (by decide) cns (witOf w (t.coin a)) (witOf w (t.coin a₀)) rfl
    (coinsOf Rg (t.coin a)) (coinsOf Rg (t.coin a₀)) rfl (chal3 pa.dc cns.mi ys)
    (chal3 pa.dc cns.mi ![z₀, z₁, z₂]) (by simp)
  have e1 := cpfx_eq_of_lt Rg 1 (by decide) cns (witOf w (t.coin a)) (witOf w (t.coin a₀)) rfl
    (coinsOf Rg (t.coin a)) (coinsOf Rg (t.coin a₀)) rfl (chal3 pa.dc cns.mi ys)
    (chal3 pa.dc cns.mi ![y₀, z₁, z₂]) (fun _ => rfl)
  have e2 := cpfx_two_eq Rg cns (witOf w (t.coin a)) (coinsOf Rg (t.coin a))
    (chal3 pa.dc cns.mi ys) (chal3 pa.dc cns.mi ![y₀, y₁, z₂]) rfl rfl
  refine ⟨?_, ?_, ?_⟩
  · show ((0 : Fin 3), (Sum.inr (cns, _), _)) = ((0 : Fin 3), (Sum.inr (cns, _), _))
    rw [e0]
    congr 2
  · show ((1 : Fin 3), (Sum.inr (cns, _), _)) = ((1 : Fin 3), (Sum.inr (cns, _), _))
    rw [e1]
    congr 2
    funext j; fin_cases j <;> simp [FS.before, ys]
  · show ((2 : Fin 3), (Sum.inr (cns, _), _)) = ((2 : Fin 3), (Sum.inr (cns, _), _))
    rw [e2]
    congr 2
    funext j; fin_cases j <;> simp [FS.before, ys]

end Consist

section Attempt

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M : ℕ} (pa : CPParams Y R q d κ m r n s k N M) [Fintype R]
  (key : CALLA.LNP22.PP R κ m r n s k) (f : Fin N → Quad (Wu m n) R) (F : Fin M → Quad (Wu m n) R)

/-- **At pinned constraints, one attempt's components read at their offsets are `attComp`**
(`comps_map_reads` without projections). -/
theorem comps_map_reads_stK (w : (Fin m → R) × (Fin n → R)) (ρ : Fin r → R) (p : Fin k → R)
    (ch : Chal R q d k N M 0 pa.st₀.mi) :
    (pa.comps Rg).map (fun cc => reads Rg (stK pa.st₀ key f F) w
        (⟨ρ, p, cc.1, cc.2.1, cc.2.2⟩ : NICoin R d m r k 0 pa.Bo) ch) =
      attComp Rg (stK pa.st₀ key f F) ⟨w.1, w.2, ρ⟩ pa.hσ pa.hσρ pa.hσi ch pa.Ms pa.Mz pa.Mρ := by
  set st := stK pa.st₀ key f F
  set wt : Wit R m n r := ⟨w.1, w.2, ρ⟩
  rw [NIParams.comps]
  refine (prod3_map _ _ _
    (fun (a : Fin 0 → (Fin 256 → ℤ) × (OffIdx pa.Bo → Bool)) i =>
      readRej (a i) (idxI pa.Bo (offI Rg st wt ch i)))
    (fun b => readRej b (ch.c • w.1)) (fun b => readRej b (ch.c • ρ))).trans ?_
  rw [pmfPi_map (fun i => rejCoin (pa.st₀.σi i) (pa.hσi i) (pa.Ms i) (offOf pa.Bo))
    (fun i x => readRej x (idxI pa.Bo (offI Rg st wt ch i)))]
  simp only [rejCoin_map_readRej]
  rw [attComp]
  exact congrArg (fun g => prod3 (pmfPi g) _ _) (funext fun i => i.elim0)

/-- One attempt's output at the challenges `ch`, over its components. -/
theorem comps_map_attCh (w : (Fin m → R) × (Fin n → R)) {T : ℕ} (t : CPTape R d m r k pa.Bo T)
    (ch : Chal R q d k N M 0 pa.st₀.mi) :
    (pa.comps Rg).map (fun a => attCh Rg (stK pa.st₀ key f F) w (t.coin a) ch) =
      (attComp Rg (stK pa.st₀ key f F) ⟨w.1, w.2, t.ρ⟩ pa.hσ pa.hσρ pa.hσi ch pa.Ms pa.Mz
        pa.Mρ).map (attOut Rg (stK pa.st₀ key f F) ⟨w.1, w.2, t.ρ⟩ ch t.p) := by
  rw [← comps_map_reads_stK Rg pa key f F w t.ρ t.p ch, PMF.map_comp]
  rfl

/-- **One attempt aborts with probability at most `1 − accB`** at a challenge with short offsets
(`attempt_accept` at fixed pads and challenge). -/
theorem attCh_abort_le (w : (Fin m → R) × (Fin n → R)) {T : ℕ} (t : CPTape R d m r k pa.Bo T)
    (ch : Chal R q d k N M 0 pa.st₀.mi) (hTz : inorm (liftCoef Rg (ch.c • w.1)) ≤ pa.Tz)
    (hTρ : inorm (liftCoef Rg (ch.c • t.ρ)) ≤ pa.Tρ) :
    ((pa.comps Rg).map (fun a => attCh Rg (stK pa.st₀ key f F) w (t.coin a) ch)).toOuterMeasure
      {o | o = none} ≤ 1 - accB pa.toNIParams := by
  rw [comps_map_attCh]
  set st := stK pa.st₀ key f F
  set wt : Wit R m n r := ⟨w.1, w.2, t.ρ⟩
  have hlow := attempt_accept Rg st wt pa.hσ pa.hσρ pa.hσi (PMF.pure t.p) (PMF.pure ch) pa.lam
    (fun i => Real.sqrt 337 * pa.st₀.bound i) pa.Tz pa.Tρ 0 (by
      rw [PMF.toOuterMeasure_pure_apply, if_neg]
      simp only [Set.mem_setOf_eq, not_not]
      exact ⟨fun i => i.elim0, hTz, hTρ⟩)
  simp only [attempt, PMF.pure_bind, tsub_zero, one_mul] at hlow
  set μ := (attComp Rg st wt pa.hσ pa.hσρ pa.hσi ch pa.Ms pa.Mz pa.Mρ).map
    (attOut Rg st wt ch t.p)
  have hsplit : μ.toOuterMeasure {o | o = none} + μ.toOuterMeasure {o | o.isSome} = 1 := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    rw [show {o : View q st | o.isSome} = {o | o = none}ᶜ by ext o; cases o <;> simp]
    simp_rw [Set.indicator_self_add_compl_apply]
    exact PMF.tsum_coe μ
  have hne : μ.toOuterMeasure {o | o.isSome} ≠ ⊤ :=
    ne_top_of_le_ne_top one_ne_top (hsplit ▸ le_add_self)
  calc _ = 1 - μ.toOuterMeasure {o | o.isSome} := ENNReal.eq_sub_of_add_eq hne hsplit
    _ ≤ _ := tsub_le_tsub_left hlow 1

/-- **An accepted attempt fails the check with probability at most `ε_c`** (`attOut_bad_le`). -/
theorem attCh_bad_le [NeZero q] (w : (Fin m → R) × (Fin n → R)) {T : ℕ}
    (t : CPTape R d m r k pa.Bo T) (ch : Chal R q d k N M 0 pa.st₀.mi)
    (hw : Rel Rg 1 (stK pa.st₀ key f F) w.1 w.2) (hc : Rg.star ch.c = ch.c)
    (hp : ∀ i, Rg.ct (t.p i) = 0) (hTz : 0 ≤ pa.Tz) (hTρ : 0 ≤ pa.Tρ) :
    ((pa.comps Rg).map (fun a => attCh Rg (stK pa.st₀ key f F) w (t.coin a) ch)).toOuterMeasure
      {o | ∃ ch tr, o = some (ch, tr) ∧ ¬ verify Rg (stK pa.st₀ key f F) ch tr} ≤
      ENNReal.ofReal (epsC m r d 0) := by
  rw [comps_map_attCh]
  exact attOut_bad_le Rg (stK pa.st₀ key f F) ⟨w.1, w.2, t.ρ⟩ pa.hσ pa.hσρ pa.hσi hw.exact ch hc
    t.p hp pa.Ms pa.Mz pa.Mρ (fun i => i.elim0)
    (ENNReal.one_le_ofReal.mpr (one_le_rejM _ pa.hσ hTz _))
    (ENNReal.one_le_ofReal.mpr (one_le_rejM _ pa.hσρ hTρ _))

end Attempt

/-! ## The attempts of steps 5–7 -/

theorem tsum_pmfPi_succ {α : Type} (μ : PMF α) (T : ℕ) (Φ : (Fin (T + 1) → α) → ℝ≥0∞) :
    ∑' a, pmfPi (fun _ : Fin (T + 1) => μ) a * Φ a =
      ∑' a₀, μ a₀ * ∑' a', pmfPi (fun _ : Fin T => μ) a' * Φ (Fin.cons a₀ a') := by
  show ∑' a, (μ.bind fun x => (pmfPi fun _ : Fin T => μ).map (Fin.cons x)) a * Φ a = _
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a₀ => ?_
  rw [ENNReal.tsum_mul_left, tsum_map_mul]

section Loop

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M : ℕ} (pa : CPParams Y R q d κ m r n s k N M) (Xo : Type)

/-- `t_y` of a hash input's messages, if they reach round 2. -/
def tyPt (pt : CPX Xo R Y d κ m r n s k N M) : Option (Fin κ → R) :=
  match pt.2.1 with
  | Sum.inr c => (c.2.2.bind fun x => x.2).map fun m4 => m4.1
  | Sum.inl _ => none

variable [Fintype R] (key : CALLA.LNP22.PP R κ m r n s k) (f : Fin N → Quad (Wu m n) R)
  (F : Fin M → Quad (Wu m n) R)

omit [Fintype R] in
theorem tyPt_cpPre_two (w : (Fin m → R) × (Fin n → R)) {T : ℕ} (t : CPTape R d m r k pa.Bo T)
    (a : CPComps R d m r pa.Bo) (ys : Fin 3 → Y) :
    tyPt Xo (cpPre Rg pa Xo (stK pa.st₀ key f F) w (t.coin a) 2 ys) =
      some (tyOf Rg pa (fromCols key.A key.Aρ) a) := by
  simp [tyPt, cpPre, cpfx, prove, msg4, tyOf, coinsOf, CPTape.coin, stK]

omit [Fintype R] in
theorem tyPt_cpPre_lt (cns : Stmt R d κ m r n s k N M 0) (w : (Fin m → R) × (Fin n → R))
    (c : NICoin R d m r k 0 pa.Bo) (i : Fin 3) (hi : (i : ℕ) < 2) (ys : Fin 3 → Y) :
    tyPt Xo (cpPre Rg pa Xo cns w c i ys) = none := by
  fin_cases i
  · rfl
  · rfl
  · simp at hi

end Loop

section LoopMain

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M : ℕ} (pa : CPParams Y R q d κ m r n s k N M) {PP : Type}
  (keyOf : PP → CALLA.LNP22.PP R κ m r n s k) (Xo : Type)
  [SampleableType Y] [Inhabited Y] [DecidableEq (CPXc Xo R Y d κ m r n s k N M)]
  (key : CALLA.LNP22.PP R κ m r n s k) (f : Fin N → Quad (Wu m n) R) (F : Fin M → Quad (Wu m n) R)
  (w : (Fin m → R) × (Fin n → R)) {T₀ : ℕ} (t : CPTape R d m r k pa.Bo T₀) (y₀ y₁ : Y)

/-- **The loop's invariant**: the cache holds `y₀`, `y₁` at the prover's points of rounds 0 and 1,
and the `t_y` of every cached point lies in `S`. -/
def LoopInv (s : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (S : Finset (Fin κ → R)) : Prop :=
  s (cpPre Rg pa Xo (stK pa.st₀ key f F) w (t.coin default) 0 ![default, default, default]) =
      some y₀ ∧
    s (cpPre Rg pa Xo (stK pa.st₀ key f F) w (t.coin default) 1 ![y₀, default, default]) =
      some y₁ ∧
    ∀ pt z, (s pt).isSome → tyPt Xo pt = some z → z ∈ S

omit [SampleableType Y] [Inhabited Y] [DecidableEq (CPXc Xo R Y d κ m r n s k N M)] in
open Classical in
/-- **The check of an accepted attempt is `LNP22.verify`**, at `pp` with the key `key`. -/
theorem cpCheck_acc (pp : PP) (hkey : keyOf pp = key) (a : CPComps R d m r pa.Bo) (ys : Fin 3 → Y)
    (o : Chal R q d k N M 0 pa.st₀.mi × Transcript R κ m r n s k 0)
    (h : attCh Rg (stK pa.st₀ key f F) w (t.coin a) (chal3 pa.dc pa.st₀.mi ys) = some o) :
    (cpFS Rg pa keyOf Xo).chain.check pp
        (key.A *ᵥ w.1 + key.Aρ *ᵥ t.ρ, key.B *ᵥ t.ρ + Sum.elim w.2 0, stK pa.st₀ key f F) ys
        (o.2, ys) =
      decide (verify Rg (stK pa.st₀ key f F) (chal3 pa.dc pa.st₀.mi ys) o.2) := by
  obtain rfl := attCh_eq_some Rg h
  simp [FS.FSProt.chain, cpFS, Pinned, hkey, prove, msg1, com, longMsg, placeY_eq_zero, witOf,
    coinsOf, CPTape.coin, stK]

open Classical in
/-- **The verifier rereads an accepted attempt** from a cache with its three points. -/
theorem cpVerify_acc (pp : PP) (hkey : keyOf pp = key)
    (s' : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache) (a : CPComps R d m r pa.Bo)
    (y₂ : Y) (o : Chal R q d k N M 0 pa.st₀.mi × Transcript R κ m r n s k 0)
    (h : attCh Rg (stK pa.st₀ key f F) w (t.coin a) (chal3 pa.dc pa.st₀.mi ![y₀, y₁, y₂]) =
      some o)
    (h0 : s' (cpPre Rg pa Xo (stK pa.st₀ key f F) w (t.coin default) 0
      ![default, default, default]) = some y₀)
    (h1 : s' (cpPre Rg pa Xo (stK pa.st₀ key f F) w (t.coin default) 1 ![y₀, default, default]) =
      some y₁)
    (h2 : s' (cpPre Rg pa Xo (stK pa.st₀ key f F) w (t.coin a) 2 ![y₀, y₁, default]) = some y₂) :
    (runRO (FS.fsVerify (cpFS Rg pa keyOf Xo).chain pp
        (key.A *ᵥ w.1 + key.Aρ *ᵥ t.ρ, key.B *ᵥ t.ρ + Sum.elim w.2 0, stK pa.st₀ key f F)
        (some (o.2, ![y₀, y₁, y₂])))).run' s' =
      pure (decide (verify Rg (stK pa.st₀ key f F) (chal3 pa.dc pa.st₀.mi ![y₀, y₁, y₂]) o.2)) := by
  have hcm : key.A *ᵥ w.1 + key.Aρ *ᵥ t.ρ = o.2.tA ∧ key.B *ᵥ t.ρ + Sum.elim w.2 0 = o.2.tB := by
    obtain rfl := attCh_eq_some Rg h
    simp [prove, msg1, com, longMsg, placeY_eq_zero, witOf, coinsOf, CPTape.coin, stK]
  have hpts := cpPoints Rg pa keyOf Xo pp (stK pa.st₀ key f F) w t a y₀ y₁ y₂ o h
    (key.A *ᵥ w.1 + key.Aρ *ᵥ t.ρ) (key.B *ᵥ t.ρ + Sum.elim w.2 0) hcm.1 hcm.2 default default
    default default
  simp only [FS.fsVerify]
  rw [run'_runRO_bind, FS.runRO_askRounds_cached s' _ ![y₀, y₁, y₂] fun i => by
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [hpts.1]; exact h0
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one]
      rw [hpts.2.1]; exact h1
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
        ]
      rw [hpts.2.2]; exact h2]
  simp only [pure_bind, runRO_pure, StateT.run'_eq, StateT.run_pure, map_pure]
  rw [cpCheck_acc Rg pa keyOf Xo key f F w t pp hkey a _ o h]

variable [Fintype R]

/-- **The loop's bound** from a cache whose cached `t_y` lie in `S`. -/
noncomputable def loopB (T : ℕ) (S : Finset (Fin κ → R)) : ℝ≥0∞ :=
  (1 - accB pa.toNIParams) ^ T + T * ENNReal.ofReal (epsC m r d 0) +
    T * ∑ z ∈ S, gTy Rg pa (fromCols key.A key.Aρ) z +
      T.choose 2 * collYAt Rg pa (fromCols key.A key.Aρ)

open Classical in
/-- The attempt with the components `a` at the answers `![y₀, y₁, y₂]` aborts. -/
noncomputable def noneI (a : CPComps R d m r pa.Bo) (y₂ : Y) : ℝ≥0∞ :=
  if attCh Rg (stK pa.st₀ key f F) w (t.coin a)
      (chal3 pa.dc (stK pa.st₀ key f F).mi ![y₀, y₁, y₂]) ∈
    {o | o = none} then 1 else 0

open Classical in
/-- The attempt with the components `a` at the answers `![y₀, y₁, y₂]` is accepted and fails the
check. -/
noncomputable def badI (a : CPComps R d m r pa.Bo) (y₂ : Y) : ℝ≥0∞ :=
  if attCh Rg (stK pa.st₀ key f F) w (t.coin a)
      (chal3 pa.dc (stK pa.st₀ key f F).mi ![y₀, y₁, y₂]) ∈
    {o | ∃ ch tr, o = some (ch, tr) ∧ ¬ verify Rg (stK pa.st₀ key f F) ch tr} then 1 else 0

theorem tsum_mul_ind_eq {α β : Type} (μ : PMF α) (g : α → β) (E : Set β) [DecidablePred (· ∈ E)] :
    ∑' a, μ a * (if g a ∈ E then 1 else 0) = (μ.map g).toOuterMeasure E := by
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun a => ?_
  by_cases h : g a ∈ E <;> simp [h]

omit [SampleableType Y] [Inhabited Y] in
open Classical in
theorem loopB_insert (T : ℕ) (S : Finset (Fin κ → R)) {z : Fin κ → R} (hz : z ∉ S) :
    loopB Rg pa key T (insert z S) =
      loopB Rg pa key T S + T * gTy Rg pa (fromCols key.A key.Aρ) z := by
  simp only [loopB, Finset.sum_insert hz]
  ring

omit [SampleableType Y] [Inhabited Y] in
theorem loopB_succ (T : ℕ) (S : Finset (Fin κ → R)) :
    ∑ z ∈ S, gTy Rg pa (fromCols key.A key.Aρ) z + ENNReal.ofReal (epsC m r d 0) +
        (1 - accB pa.toNIParams) * loopB Rg pa key T S +
        T * collYAt Rg pa (fromCols key.A key.Aρ) ≤
      loopB Rg pa key (T + 1) S := by
  set a := 1 - accB pa.toNIParams
  set e := ENNReal.ofReal (epsC m r d 0)
  set G := ∑ z ∈ S, gTy Rg pa (fromCols key.A key.Aρ) z
  set c := collYAt Rg pa (fromCols key.A key.Aρ)
  have ha : a ≤ 1 := tsub_le_self
  have hC : (((T + 1).choose 2 : ℕ) : ℝ≥0∞) = T.choose 2 + T := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right, Nat.cast_add, add_comm]
  have hmul : a * loopB Rg pa key T S ≤ a ^ (T + 1) + T * e + T * G + T.choose 2 * c := by
    simp only [loopB]
    rw [mul_add, mul_add, mul_add, pow_succ', ← mul_assoc a, ← mul_assoc a, ← mul_assoc a]
    gcongr <;> exact mul_le_of_le_one_left' ha
  calc _ ≤ G + e + (a ^ (T + 1) + T * e + T * G + T.choose 2 * c) + T * c := by gcongr
    _ = loopB Rg pa key (T + 1) S := by
      simp only [loopB, hC, Nat.cast_add, Nat.cast_one]
      ring

/-- **The attempts of steps 5–7 fail with probability at most `loopB`**, from a cache meeting the
invariant: averaged over the attempts' components, all `T` abort, or an accepted transcript fails
the check, or an attempt hashes a `t_y` that is cached (in `S`, or from an earlier attempt). -/
theorem cpLoop_fail_le [NeZero q] [Fintype Y] [Nonempty Y] (pp : PP) (hkey : keyOf pp = key)
    (hw : Rel Rg 1 (stK pa.st₀ key f F) w.1 w.2)
    (hTz : ∀ y, inorm (liftCoef Rg (pa.dc.c y • w.1)) ≤ pa.Tz)
    (hTρ : ∀ y, inorm (liftCoef Rg (pa.dc.c y • t.ρ)) ≤ pa.Tρ)
    (hch : ∀ y, Rg.star (pa.dc.c y) = pa.dc.c y) (hp : ∀ i, Rg.ct (t.p i) = 0) :
    ∀ (T : ℕ) (s : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
      (S : Finset (Fin κ → R)), LoopInv Rg pa Xo key f F w t y₀ y₁ s S →
      ∑' a, pmfPi (fun _ : Fin T => pa.comps Rg) a *
        Pr[= false | (runRO (cpLoop Rg pa Xo (stK pa.st₀ key f F) w t y₀ y₁ T a >>= fun π =>
          FS.fsVerify (cpFS Rg pa keyOf Xo).chain pp
            (key.A *ᵥ w.1 + key.Aρ *ᵥ t.ρ, key.B *ᵥ t.ρ + Sum.elim w.2 0, stK pa.st₀ key f F)
              π)).run' s] ≤
        loopB Rg pa key T S := by
  classical
  set Mt := fromCols key.A key.Aρ
  set V := fun π => FS.fsVerify (cpFS Rg pa keyOf Xo).chain pp
    (key.A *ᵥ w.1 + key.Aρ *ᵥ t.ρ, key.B *ᵥ t.ρ + Sum.elim w.2 0, (stK pa.st₀ key f F)) π
  have hTz0 : 0 ≤ pa.Tz := (Real.sqrt_nonneg _).trans (hTz default)
  have hTρ0 : 0 ≤ pa.Tρ := (Real.sqrt_nonneg _).trans (hTρ default)
  intro T
  induction T with
  | zero =>
    intro s S _
    calc _ ≤ ∑' a, pmfPi (fun _ : Fin 0 => pa.comps Rg) a * 1 :=
          ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl probOutput_le_one
      _ = 1 := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ _ := by simp [loopB]
  | succ T ih =>
    intro s S hI
    rw [tsum_pmfPi_succ]
    set P2 := fun a₀ => cpPre Rg pa Xo (stK pa.st₀ key f F) w (t.coin a₀) 2 ![y₀, y₁, default]
    have hstep : ∀ a₀, ∑' a', pmfPi (fun _ : Fin T => pa.comps Rg) a' *
        Pr[= false | (runRO (cpLoop Rg pa Xo (stK pa.st₀ key f F) w t y₀ y₁ (T + 1)
          (Fin.cons a₀ a') >>= V)).run'
          s] ≤
        (if tyOf Rg pa Mt a₀ ∈ S then 1 else 0) +
          ∑' y₂, Pr[= y₂ | ($ᵗ Y : ProbComp Y)] *
            (badI Rg pa key f F w t y₀ y₁ a₀ y₂ + noneI Rg pa key f F w t y₀ y₁ a₀ y₂ *
              (loopB Rg pa key T S + T * gTy Rg pa Mt (tyOf Rg pa Mt a₀))) := by
      intro a₀
      by_cases hS : tyOf Rg pa Mt a₀ ∈ S
      · rw [if_pos hS]
        calc _ ≤ ∑' a', pmfPi (fun _ : Fin T => pa.comps Rg) a' * 1 :=
              ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl probOutput_le_one
          _ = 1 := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          _ ≤ _ := le_self_add
      rw [if_neg hS, zero_add]
      have hfresh : s (P2 a₀) = none := by
        by_contra hne
        exact hS (hI.2.2 _ _ (Option.ne_none_iff_isSome.mp hne)
          (tyPt_cpPre_two Rg pa Xo key f F w t a₀ _))
      have hX : ∀ a', Pr[= false | (runRO (cpLoop Rg pa Xo (stK pa.st₀ key f F) w t y₀ y₁ (T + 1)
          (Fin.cons a₀ a') >>= V)).run' s] = ∑' y₂, Pr[= y₂ | ($ᵗ Y : ProbComp Y)] *
            Pr[= false | (runRO (((attCh Rg (stK pa.st₀ key f F) w (t.coin a₀)
                (chal3 pa.dc (stK pa.st₀ key f F).mi ![y₀, y₁, y₂])).elim
              (cpLoop Rg pa Xo (stK pa.st₀ key f F) w t y₀ y₁ T a')
              fun o => pure (some (o.2, ![y₀, y₁, y₂]))) >>= V)).run'
              (s.cacheQuery (P2 a₀) y₂)] := by
        intro a'
        simp only [cpLoop, Fin.cons_zero, Fin.tail_cons, bind_assoc]
        rw [run'_runRO_bind, FS.runRO_hashQ_none _ _ hfresh, bind_map_left,
          probOutput_bind_eq_tsum]
      have hne0 : ∀ a₀, (cpPre Rg pa Xo (stK pa.st₀ key f F) w (t.coin default) 0
          ![default, default, default])
          ≠ P2 a₀ := fun a₀ h => (by decide : (0 : Fin 3) ≠ 2) (congrArg Prod.fst h)
      have hne1 : ∀ a₀, (cpPre Rg pa Xo (stK pa.st₀ key f F) w (t.coin default) 1
          ![y₀, default, default])
          ≠ P2 a₀ := fun a₀ h => (by decide : (1 : Fin 3) ≠ 2) (congrArg Prod.fst h)
      have hY : ∀ y₂, ∑' a', pmfPi (fun _ : Fin T => pa.comps Rg) a' *
          Pr[= false | (runRO (((attCh Rg (stK pa.st₀ key f F) w (t.coin a₀)
                (chal3 pa.dc (stK pa.st₀ key f F).mi ![y₀, y₁, y₂])).elim
              (cpLoop Rg pa Xo (stK pa.st₀ key f F) w t y₀ y₁ T a')
              fun o => pure (some (o.2, ![y₀, y₁, y₂]))) >>= V)).run'
            (s.cacheQuery (P2 a₀) y₂)] ≤
          badI Rg pa key f F w t y₀ y₁ a₀ y₂ + noneI Rg pa key f F w t y₀ y₁ a₀ y₂ *
            (loopB Rg pa key T S + T * gTy Rg pa Mt (tyOf Rg pa Mt a₀)) := by
        intro y₂
        rcases ho : attCh Rg (stK pa.st₀ key f F) w (t.coin a₀)
            (chal3 pa.dc (stK pa.st₀ key f F).mi ![y₀, y₁, y₂]) with _ | o
        · have hI' : LoopInv Rg pa Xo key f F w t y₀ y₁ (s.cacheQuery (P2 a₀) y₂)
              (insert (tyOf Rg pa Mt a₀) S) := by
            refine ⟨?_, ?_, fun pt z hpt hz => ?_⟩
            · rw [QueryCache.cacheQuery_of_ne _ _ (hne0 a₀)]; exact hI.1
            · rw [QueryCache.cacheQuery_of_ne _ _ (hne1 a₀)]; exact hI.2.1
            · by_cases hpe : pt = P2 a₀
              · subst hpe
                rw [tyPt_cpPre_two Rg pa Xo key f F w t a₀ _, Option.some.injEq] at hz
                rw [← hz]; exact Finset.mem_insert_self _ _
              · rw [QueryCache.cacheQuery_of_ne _ _ hpe] at hpt
                exact Finset.mem_insert_of_mem (hI.2.2 pt z hpt hz)
          have h := ih _ _ hI'
          rw [loopB_insert Rg pa key T S hS] at h
          have ho' : attCh Rg (stK pa.st₀ key f F) w (t.coin a₀)
              (chal3 pa.dc (stK pa.st₀ key f F).mi ![y₀, y₁, y₂]) = none := ho
          simp only [badI, noneI, ho', Set.mem_setOf_eq, reduceCtorEq, false_and, exists_false,
            if_false, if_true, zero_add, one_mul]
          exact h
        · have hv := cpVerify_acc Rg pa keyOf Xo key f F w t y₀ y₁ pp hkey
            (s.cacheQuery (P2 a₀) y₂) a₀ y₂ o ho
            (by rw [QueryCache.cacheQuery_of_ne _ _ (hne0 a₀)]; exact hI.1)
            (by rw [QueryCache.cacheQuery_of_ne _ _ (hne1 a₀)]; exact hI.2.1)
            (QueryCache.cacheQuery_self _ _ _)
          simp only [Option.elim_some, pure_bind]
          rw [show (runRO (V (some (o.2, ![y₀, y₁, y₂])))).run' (s.cacheQuery (P2 a₀) y₂) =
            pure (decide (verify Rg (stK pa.st₀ key f F)
              (chal3 pa.dc (stK pa.st₀ key f F).mi ![y₀, y₁, y₂]) o.2)) from hv,
            ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          obtain rfl := attCh_eq_some Rg ho
          by_cases hver : verify Rg (stK pa.st₀ key f F)
              (chal3 pa.dc (stK pa.st₀ key f F).mi ![y₀, y₁, y₂])
              (prove Rg (stK pa.st₀ key f F) (witOf w (t.coin a₀)) (coinsOf Rg (t.coin a₀))
                (chal3 pa.dc (stK pa.st₀ key f F).mi ![y₀, y₁, y₂]))
          · simp [badI, noneI, ho, hver]
          · simp [badI, noneI, ho, hver]
      calc _ = ∑' a', pmfPi (fun _ : Fin T => pa.comps Rg) a' *
            ∑' y₂, Pr[= y₂ | ($ᵗ Y : ProbComp Y)] *
              Pr[= false | (runRO (((attCh Rg (stK pa.st₀ key f F) w (t.coin a₀)
                (chal3 pa.dc (stK pa.st₀ key f F).mi ![y₀, y₁, y₂])).elim
              (cpLoop Rg pa Xo (stK pa.st₀ key f F) w t y₀ y₁ T a')
              fun o => pure (some (o.2, ![y₀, y₁, y₂]))) >>= V)).run'
                (s.cacheQuery (P2 a₀) y₂)] := tsum_congr fun a' => by rw [hX a']
        _ = ∑' y₂, Pr[= y₂ | ($ᵗ Y : ProbComp Y)] * ∑' a', pmfPi (fun _ : Fin T => pa.comps Rg) a' *
              Pr[= false | (runRO (((attCh Rg (stK pa.st₀ key f F) w (t.coin a₀)
                (chal3 pa.dc (stK pa.st₀ key f F).mi ![y₀, y₁, y₂])).elim
              (cpLoop Rg pa Xo (stK pa.st₀ key f F) w t y₀ y₁ T a')
              fun o => pure (some (o.2, ![y₀, y₁, y₂]))) >>= V)).run'
                (s.cacheQuery (P2 a₀) y₂)] := by
          simp_rw [← ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_comm]
          exact tsum_congr fun _ => tsum_congr fun _ => by ring
        _ ≤ _ := ENNReal.tsum_le_tsum fun y₂ => mul_le_mul' le_rfl (hY y₂)
    set μ := pa.comps Rg
    set u : Y → ℝ≥0∞ := fun y₂ => Pr[= y₂ | ($ᵗ Y : ProbComp Y)]
    set L := loopB Rg pa key T S
    set g := fun a₀ => gTy Rg pa Mt (tyOf Rg pa Mt a₀)
    set bI := badI Rg pa key f F w t y₀ y₁
    set nI := noneI Rg pa key f F w t y₀ y₁
    have hu1 : ∑' y₂, u y₂ ≤ 1 := tsum_probOutput_le_one
    have hn1 : ∀ a₀ y₂, nI a₀ y₂ ≤ 1 := fun a₀ y₂ => by
      simp only [nI, noneI]; split_ifs <;> simp
    have h1 : ∑' a₀, μ a₀ * (if tyOf Rg pa Mt a₀ ∈ S then 1 else 0) ≤
        ∑ z ∈ S, gTy Rg pa Mt z := by
      refine le_of_eq ?_
      calc _ = ∑' a₀, μ a₀ * ∑ z ∈ S, (if tyOf Rg pa Mt a₀ = z then (1 : ℝ≥0∞) else 0) :=
            tsum_congr fun a₀ => by rw [Finset.sum_ite_eq]
        _ = ∑ z ∈ S, ∑' a₀, μ a₀ * (if tyOf Rg pa Mt a₀ = z then (1 : ℝ≥0∞) else 0) := by
            simp_rw [Finset.mul_sum]
            exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
        _ = _ := rfl
    have h2 : ∑' a₀, μ a₀ * ∑' y₂, u y₂ * bI a₀ y₂ ≤ ENNReal.ofReal (epsC m r d 0) := by
      calc _ = ∑' y₂, u y₂ * ∑' a₀, μ a₀ * bI a₀ y₂ := by
            simp_rw [← ENNReal.tsum_mul_left]
            rw [ENNReal.tsum_comm]
            exact tsum_congr fun _ => tsum_congr fun _ => by ring
        _ ≤ ∑' y₂, u y₂ * ENNReal.ofReal (epsC m r d 0) :=
            ENNReal.tsum_le_tsum fun y₂ => mul_le_mul' le_rfl (by
              simp only [bI, badI]
              rw [tsum_mul_ind_eq]
              exact attCh_bad_le Rg pa key f F w t _ hw (hch _) hp hTz0 hTρ0)
        _ ≤ _ := by rw [ENNReal.tsum_mul_right]; exact mul_le_of_le_one_left' hu1
    have h3 : ∑' a₀, μ a₀ * ∑' y₂, u y₂ * (nI a₀ y₂ * L) ≤ (1 - accB pa.toNIParams) * L := by
      calc _ = (∑' y₂, u y₂ * ∑' a₀, μ a₀ * nI a₀ y₂) * L := by
            simp_rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
            rw [ENNReal.tsum_comm]
            exact tsum_congr fun _ => tsum_congr fun _ => by ring
        _ ≤ (∑' y₂, u y₂ * (1 - accB pa.toNIParams)) * L :=
            mul_le_mul' (ENNReal.tsum_le_tsum fun y₂ => mul_le_mul' le_rfl (by
              simp only [nI, noneI]
              rw [tsum_mul_ind_eq]
              exact attCh_abort_le Rg pa key f F w t _ (hTz _) (hTρ _))) le_rfl
        _ ≤ _ := by
            rw [ENNReal.tsum_mul_right]
            exact mul_le_mul' (mul_le_of_le_one_left' hu1) le_rfl
    have h4 : ∑' a₀, μ a₀ * ∑' y₂, u y₂ * (nI a₀ y₂ * (T * g a₀)) ≤
        T * collYAt Rg pa Mt := by
      calc _ ≤ ∑' a₀, μ a₀ * (T * g a₀) := ENNReal.tsum_le_tsum fun a₀ => mul_le_mul' le_rfl (by
            calc ∑' y₂, u y₂ * (nI a₀ y₂ * (T * g a₀)) = (∑' y₂, u y₂ * nI a₀ y₂) * (T * g a₀) := by
                  rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun _ => by ring
              _ ≤ 1 * (T * g a₀) := mul_le_mul' ((ENNReal.tsum_le_tsum fun y₂ =>
                  mul_le_of_le_one_right' (hn1 a₀ y₂)).trans hu1) le_rfl
              _ = T * g a₀ := one_mul _)
        _ = _ := by
            simp_rw [mul_left_comm _ (T : ℝ≥0∞)]
            rw [ENNReal.tsum_mul_left]
            rfl
    calc _ ≤ ∑' a₀, μ a₀ * ((if tyOf Rg pa Mt a₀ ∈ S then 1 else 0) +
          ∑' y₂, u y₂ * (bI a₀ y₂ + nI a₀ y₂ * (L + T * g a₀))) :=
          ENNReal.tsum_le_tsum fun a₀ => mul_le_mul' le_rfl (hstep a₀)
      _ = ∑' a₀, μ a₀ * (if tyOf Rg pa Mt a₀ ∈ S then 1 else 0) +
            ∑' a₀, μ a₀ * ∑' y₂, u y₂ * bI a₀ y₂ +
            ∑' a₀, μ a₀ * ∑' y₂, u y₂ * (nI a₀ y₂ * L) +
            ∑' a₀, μ a₀ * ∑' y₂, u y₂ * (nI a₀ y₂ * (T * g a₀)) := by
          rw [← ENNReal.tsum_add, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
          refine tsum_congr fun a₀ => ?_
          simp only [mul_add, ENNReal.tsum_add]
          ring
      _ ≤ ∑ z ∈ S, gTy Rg pa Mt z + ENNReal.ofReal (epsC m r d 0) +
            (1 - accB pa.toNIParams) * L + T * collYAt Rg pa Mt :=
          add_le_add (add_le_add (add_le_add h1 h2) h3) h4
      _ ≤ _ := loopB_succ Rg pa key T S
end LoopMain

section Avg

theorem tsum_swap_le {Tp P : Type} (D : PMF Tp) (setup : ProbComp P) (X : Tp → P → ℝ≥0∞)
    (b : P → ℝ≥0∞) (h : ∀ pp ∈ support setup, ∑' t, D t * X t pp ≤ b pp) :
    ∑' t, D t * ∑' pp, Pr[= pp | setup] * X t pp ≤ ∑' pp, Pr[= pp | setup] * b pp := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun pp => ?_
  by_cases hpp : pp ∈ support setup
  · calc _ = Pr[= pp | setup] * ∑' t, D t * X t pp := by
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun _ => by ring
      _ ≤ _ := mul_le_mul' le_rfl (h pp hpp)
  · simp [probOutput_eq_zero_of_not_mem_support hpp]

theorem tsum_bind_mul_eq {α β : Type} (μ : PMF α) (f : α → PMF β) (Φ : β → ℝ≥0∞) :
    ∑' b, (μ.bind f) b * Φ b = ∑' a, μ a * ∑' b, f a b * Φ b := by
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun a => by rw [ENNReal.tsum_mul_left]

theorem tsum_mul_le_of_mem_support {α : Type} (μ : PMF α) (g : α → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ a ∈ μ.support, g a ≤ c) : ∑' a, μ a * g a ≤ c := by
  classical
  calc _ ≤ ∑' a, μ a * c := ENNReal.tsum_le_tsum fun a => by
        rcases eq_or_ne (μ a) 0 with ha | ha
        · simp [ha]
        · exact mul_le_mul' le_rfl (h a ((PMF.mem_support_iff _ _).mpr ha))
    _ = c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **A step that does not read the averaged variable**: if, after every outcome of `m`, the
average over `μ` is at most `c`, so is the average of the composed game. -/
theorem tsum_mul_probOutput_bind_le {α β : Type} (μ : PMF α) (m : ProbComp β)
    (Φ : α → β → ProbComp Bool) (c : ℝ≥0∞)
    (h : ∀ b ∈ support m, ∑' a, μ a * Pr[= false | Φ a b] ≤ c) :
    ∑' a, μ a * Pr[= false | m >>= Φ a] ≤ c := by
  simp_rw [probOutput_bind_eq_tsum, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  calc _ = ∑' b, Pr[= b | m] * ∑' a, μ a * Pr[= false | Φ a b] := by
        simp_rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun _ => tsum_congr fun _ => by ring
    _ ≤ ∑' b, Pr[= b | m] * c := ENNReal.tsum_le_tsum fun b => by
        by_cases hb : b ∈ support m
        · exact mul_le_mul' le_rfl (h b hb)
        · simp [probOutput_eq_zero_of_not_mem_support hb]
    _ ≤ c := by rw [ENNReal.tsum_mul_right]; exact mul_le_of_le_one_left' tsum_probOutput_le_one

end Avg

section WithinCache

variable {X Y : Type} [DecidableEq X] [SampleableType Y]

open Classical in
/-- **A run that queries `H` only at points of `D` caches only points of `D`** (beyond those
already cached). -/
theorem runRO_within_cache {α : Type} (oa : OracleComp (spec X Y) α) (D : Set X)
    (h : CP.Within oa D) : ∀ (s : (hSpec X Y).QueryCache), ∀ z ∈ support ((runRO oa).run s),
      ∀ x, z.2 x ≠ none → s x = none → x ∈ D := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s z hz x hx hs
    simp only [runRO, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    rw [hz] at hx
    exact absurd hs hx
  | query_bind t mx ih =>
    intro s z hz x hx hs
    unfold CP.Within at h
    rw [isQueryBoundP_query_bind_iff] at h
    rw [FS.runRO_query_bind, support_bind, Set.mem_iUnion₂] at hz
    obtain ⟨p, hp, hz⟩ := hz
    rcases t with n | x'
    · have hpt : ¬ (∃ y, y ∉ D ∧ (Sum.inl n : ℕ ⊕ X) = Sum.inr y) := by simp
      have hb := h.2 p.1
      rw [if_neg hpt] at hb
      rw [← FS.mem_support_roImpl_inl hp] at hs
      exact ih p.1 hb p.2 z hz x hx hs
    · have hx'D : x' ∈ D := by
        by_contra hn
        rcases h.1 with h1 | h1
        · exact h1 ⟨x', hn, rfl⟩
        · exact absurd h1 (lt_irrefl 0)
      have hpt : ¬ (∃ y, y ∉ D ∧ (Sum.inr x' : ℕ ⊕ X) = Sum.inr y) := by
        rintro ⟨y, hy, he⟩
        cases he
        exact hy hx'D
      have hb := h.2 p.1
      rw [if_neg hpt] at hb
      cases hs' : s x' with
      | some y =>
        obtain rfl := FS.mem_support_roImpl_inr_some hs' hp
        exact ih y hb s z hz x hx hs
      | none =>
        obtain ⟨u, rfl⟩ := FS.mem_support_roImpl_inr_none hs' hp
        by_cases hxx : x = x'
        · rw [hxx]; exact hx'D
        · exact ih u hb _ z hz x hx (by
            show s.cacheQuery x' u x = none
            rw [QueryCache.cacheQuery_of_ne _ _ hxx]; exact hs)

end WithinCache

section CollBound

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M : ℕ} (pa : CPParams Y R q d κ m r n s k N M) [Fintype R]

/-- **The collision term is at most `collM + ε^κ`** for a `Setup` that draws `[A ‖ A_ρ]`
uniformly first (`hS`, `hA`, as `CP.caprot_ks`): two attempts' `t_y` agree only if their masks
`(y, y_ρ)` do (`collM`), or `[A ‖ A_ρ]` kills their nonzero difference, which a uniform row does
with probability at most `ε` (`hrow`; `q^{−d/2}` for `R_q ≅ 𝔽_{q^{d/2}}²`). -/
theorem collY_le {PP : Type} (setup : ProbComp PP) (Mat : PP → Matrix (Fin κ) (Fin m ⊕ Fin r) R)
    (S : Matrix (Fin κ) (Fin m ⊕ Fin r) R → ProbComp PP)
    (hS : FS.lawP setup = (PMF.uniformOfFintype _).bind fun Mt => FS.lawP (S Mt))
    (hA : ∀ Mt, ∀ pp ∈ support (S Mt), Mat pp = Mt) (ε : ℝ≥0∞)
    (hrow : ∀ u : Fin m ⊕ Fin r → R, u ≠ 0 →
      (PMF.uniformOfFintype (Fin m ⊕ Fin r → R)).toOuterMeasure {a | a ⬝ᵥ u = 0} ≤ ε) :
    collY Rg pa setup Mat ≤ collM Rg pa + ε ^ κ := by
  classical
  set μ := pa.comps Rg
  set U := PMF.uniformOfFintype (Matrix (Fin κ) (Fin m ⊕ Fin r) R)
  set v := maskOf Rg pa
  set I2 : Matrix (Fin κ) (Fin m ⊕ Fin r) R → CPComps R d m r pa.Bo → CPComps R d m r pa.Bo →
      ℝ≥0∞ := fun Mt a a' => if v a' ≠ v a ∧ Mt *ᵥ (v a' - v a) = 0 then 1 else 0
  have hstep1 : collY Rg pa setup Mat ≤ ∑' Mt, U Mt * collYAt Rg pa Mt := by
    have hL : ∀ pp, Pr[= pp | setup] = ∑' Mt, U Mt * FS.lawP (S Mt) pp := fun pp => by
      rw [← FS.lawP_apply, hS, PMF.bind_apply]
    unfold collY
    simp_rw [hL, ← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    refine ENNReal.tsum_le_tsum fun Mt => ?_
    simp_rw [mul_assoc]
    rw [ENNReal.tsum_mul_left]
    refine mul_le_mul' le_rfl (tsum_mul_le_of_mem_support _ _ _ fun pp hpp => ?_)
    have hm : pp ∈ support (S Mt) := by
      by_contra hn
      exact (PMF.mem_support_iff _ _).mp hpp
        (by rw [FS.lawP_apply]; exact probOutput_eq_zero_of_not_mem_support hn)
    rw [hA Mt pp hm]
  have hpt : ∀ Mt a a', (if tyOf Rg pa Mt a' = tyOf Rg pa Mt a then (1 : ℝ≥0∞) else 0) ≤
      (if v a' = v a then 1 else 0) + I2 Mt a a' := by
    intro Mt a a'
    by_cases h1 : v a' = v a
    · calc (if tyOf Rg pa Mt a' = tyOf Rg pa Mt a then (1 : ℝ≥0∞) else 0) ≤ 1 := by
            split_ifs <;> simp
        _ = (if v a' = v a then 1 else 0) := (if_pos h1).symm
        _ ≤ _ := le_self_add
    · by_cases h2 : tyOf Rg pa Mt a' = tyOf Rg pa Mt a
      · have h3 : Mt *ᵥ (v a' - v a) = 0 := by
          rw [Matrix.mulVec_sub, sub_eq_zero]; exact h2
        simp [I2, h1, h2, h3]
      · simp [h2]
  have hker : ∀ a a', ∑' Mt, U Mt * I2 Mt a a' ≤ ε ^ κ := by
    intro a a'
    by_cases h1 : v a' = v a
    · simp [I2, h1]
    · have e := tsum_mul_ind_eq U id {Mt | Mt *ᵥ (v a' - v a) = 0}
      rw [PMF.map_id] at e
      calc _ = ∑' Mt, U Mt * (if id Mt ∈ {Mt | Mt *ᵥ (v a' - v a) = 0} then 1 else 0) :=
            tsum_congr fun Mt => by simp [I2, h1]
        _ = _ := e
        _ ≤ _ := uniform_mulVec_eq_zero_le ε hrow _ (sub_ne_zero.mpr h1)
  have hcoll : ∀ Mt, collYAt Rg pa Mt ≤ collM Rg pa + ∑' a, μ a * ∑' a', μ a' * I2 Mt a a' := by
    intro Mt
    calc collYAt Rg pa Mt
        = ∑' a, μ a * ∑' a', μ a' * (if tyOf Rg pa Mt a' = tyOf Rg pa Mt a then 1 else 0) := rfl
      _ ≤ ∑' a, μ a * ∑' a', μ a' * ((if v a' = v a then 1 else 0) + I2 Mt a a') :=
          ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl
            (ENNReal.tsum_le_tsum fun a' => mul_le_mul' le_rfl (hpt Mt a a'))
      _ = _ := by
          simp_rw [mul_add, ENNReal.tsum_add]
          simp_rw [mul_add, ENNReal.tsum_add]
          rfl
  calc _ ≤ ∑' Mt, U Mt * collYAt Rg pa Mt := hstep1
    _ ≤ ∑' Mt, U Mt * (collM Rg pa + ∑' a, μ a * ∑' a', μ a' * I2 Mt a a') :=
        ENNReal.tsum_le_tsum fun Mt => mul_le_mul' le_rfl (hcoll Mt)
    _ = (∑' Mt, U Mt) * collM Rg pa + ∑' a, μ a * ∑' a', μ a' * ∑' Mt, U Mt * I2 Mt a a' := by
        simp_rw [mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
        congr 1
        simp_rw [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun a => ?_
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun _ => tsum_congr fun _ => by ring
    _ ≤ 1 * collM Rg pa + ∑' a, μ a * ∑' a', μ a' * ε ^ κ :=
        add_le_add (by rw [PMF.tsum_coe]) (ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl
          (ENNReal.tsum_le_tsum fun a' => mul_le_mul' le_rfl (hker a a')))
    _ = collM Rg pa + ε ^ κ := by
        simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end CollBound

section Prover

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M : ℕ} (pa : CPParams Y R q d κ m r n s k N M) {PP : Type}
  (keyOf : PP → CALLA.LNP22.PP R κ m r n s k) (Xo : Type)
  [SampleableType Y] [Inhabited Y] [DecidableEq (CPXc Xo R Y d κ m r n s k N M)]

omit [SampleableType Y] [DecidableEq (CPXc Xo R Y d κ m r n s k N M)] in
/-- **The loop reads the tape only through `ρ` and the pads.** -/
theorem cpLoop_tape (cns : Stmt R d κ m r n s k N M 0) (w : (Fin m → R) × (Fin n → R))
    {T₀ T₁ : ℕ} (t : CPTape R d m r k pa.Bo T₀) (t' : CPTape R d m r k pa.Bo T₁)
    (hρ : t.ρ = t'.ρ) (hp : t.p = t'.p) (y₀ y₁ : Y) :
    ∀ (T : ℕ) (a : Fin T → CPComps R d m r pa.Bo),
      cpLoop Rg pa Xo cns w t y₀ y₁ T a = cpLoop Rg pa Xo cns w t' y₀ y₁ T a
  | 0, _ => rfl
  | T + 1, a => by
    have hc : t.coin (a 0) = t'.coin (a 0) := by simp [CPTape.coin, hρ, hp]
    simp only [cpLoop, hc, cpLoop_tape cns w t t' hρ hp y₀ y₁ T]

variable [Fintype R] (key : CALLA.LNP22.PP R κ m r n s k) (f : Fin N → Quad (Wu m n) R)
  (F : Fin M → Quad (Wu m n) R)

/-- **The honest prover, then the verifier, fail with probability at most `loopB T ∅`**, from a
cache that holds only outer points: the points of `ψ` and `ϑ` are fresh, and then the attempts
start from the loop's invariant with no cached `t_y`. -/
theorem cpProve_fail_le [NeZero q] [Fintype Y] [Nonempty Y] (pp : PP) (hkey : keyOf pp = key)
    (w : (Fin m → R) × (Fin n → R)) (ρ : Fin r → R) (p : Fin k → R) (T : ℕ)
    (hw : Rel Rg 1 (stK pa.st₀ key f F) w.1 w.2)
    (hTz : ∀ y, inorm (liftCoef Rg (pa.dc.c y • w.1)) ≤ pa.Tz)
    (hTρ : ∀ y, inorm (liftCoef Rg (pa.dc.c y • ρ)) ≤ pa.Tρ)
    (hch : ∀ y, Rg.star (pa.dc.c y) = pa.dc.c y) (hp : ∀ i, Rg.ct (p i) = 0)
    (s : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (hs : ∀ pt, s pt ≠ none → pt ∈ OuterPts Xo) :
    ∑' att, pmfPi (fun _ : Fin T => pa.comps Rg) att *
      Pr[= false | (runRO (cpProve Rg pa Xo (stK pa.st₀ key f F) w
          (⟨ρ, p, att⟩ : CPTape R d m r k pa.Bo T) >>= fun π =>
        FS.fsVerify (cpFS Rg pa keyOf Xo).chain pp
          (key.A *ᵥ w.1 + key.Aρ *ᵥ ρ, key.B *ᵥ ρ + Sum.elim w.2 0, stK pa.st₀ key f F)
            π)).run' s] ≤
      loopB Rg pa key T ∅ := by
  classical
  set t₀ : CPTape R d m r k pa.Bo 0 := ⟨ρ, p, fun i => i.elim0⟩
  set V := fun π => FS.fsVerify (cpFS Rg pa keyOf Xo).chain pp
    (key.A *ᵥ w.1 + key.Aρ *ᵥ ρ, key.B *ᵥ ρ + Sum.elim w.2 0, stK pa.st₀ key f F) π
  set P0 := cpPre Rg pa Xo (stK pa.st₀ key f F) w (t₀.coin default) 0 ![default, default, default]
  set P1 := fun y₀ : Y =>
    cpPre Rg pa Xo (stK pa.st₀ key f F) w (t₀.coin default) 1 ![y₀, default, default]
  have hdef : (default : Fin 3 → Y) = ![default, default, default] := by
    funext i; fin_cases i <;> rfl
  have hout : ∀ (i : Fin 3) ys (c : NICoin R d m r k 0 pa.Bo),
      s (cpPre Rg pa Xo (stK pa.st₀ key f F) w c i ys) = none := fun i ys c => by
    by_contra hne
    exact notMem_outerPts Xo rfl (hs _ hne)
  have h01 : ∀ y₀, P0 ≠ P1 y₀ := fun y₀ h => (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst h)
  have hout2 : ∀ (c c' : NICoin R d m r k 0 pa.Bo) (ys ys' : Fin 3 → Y) (y : Y),
      (s.cacheQuery (cpPre Rg pa Xo (stK pa.st₀ key f F) w c 0 ys) y)
        (cpPre Rg pa Xo (stK pa.st₀ key f F) w c' 1 ys') = none := fun c c' ys ys' y => by
    rw [QueryCache.cacheQuery_of_ne _ _ fun h =>
      (by decide : (1 : Fin 3) ≠ 0) (congrArg Prod.fst h)]
    exact hout _ _ _
  have hX : ∀ att : Fin T → CPComps R d m r pa.Bo,
      Pr[= false | (runRO (cpProve Rg pa Xo (stK pa.st₀ key f F) w
          (⟨ρ, p, att⟩ : CPTape R d m r k pa.Bo T) >>= V)).run' s] =
        ∑' y₀, Pr[= y₀ | ($ᵗ Y : ProbComp Y)] * ∑' y₁, Pr[= y₁ | ($ᵗ Y : ProbComp Y)] *
          Pr[= false | (runRO (cpLoop Rg pa Xo (stK pa.st₀ key f F) w t₀ y₀ y₁ T att >>= V)).run'
            ((s.cacheQuery P0 y₀).cacheQuery (P1 y₀) y₁)] := by
    intro att
    simp only [cpProve, bind_assoc]
    rw [hdef, run'_runRO_bind, FS.runRO_hashQ_none _ _ (hout _ _ _), bind_map_left,
      probOutput_bind_eq_tsum]
    refine tsum_congr fun y₀ => ?_
    congr 1
    rw [run'_runRO_bind, FS.runRO_hashQ_none _ _ (hout2 _ _ _ _ _), bind_map_left,
      probOutput_bind_eq_tsum]
    refine tsum_congr fun y₁ => ?_
    dsimp only
    rw [cpLoop_tape Rg pa Xo _ w (⟨ρ, p, att⟩ : CPTape R d m r k pa.Bo T) t₀ rfl rfl y₀ y₁ T att]
    rfl
  have hI : ∀ y₀ y₁, LoopInv Rg pa Xo key f F w t₀ y₀ y₁
      ((s.cacheQuery P0 y₀).cacheQuery (P1 y₀) y₁) ∅ := by
    intro y₀ y₁
    refine ⟨?_, QueryCache.cacheQuery_self _ _ _, fun pt z hpt hz => ?_⟩
    · rw [QueryCache.cacheQuery_of_ne _ _ (h01 y₀), QueryCache.cacheQuery_self]
    · by_cases h1 : pt = P1 y₀
      · rw [h1, tyPt_cpPre_lt Rg pa Xo _ w _ 1 (by decide)] at hz
        exact absurd hz (by simp)
      rw [QueryCache.cacheQuery_of_ne _ _ h1] at hpt
      by_cases h0 : pt = P0
      · rw [h0, tyPt_cpPre_lt Rg pa Xo _ w _ 0 (by decide)] at hz
        exact absurd hz (by simp)
      rw [QueryCache.cacheQuery_of_ne _ _ h0] at hpt
      obtain ⟨xo, hxo⟩ := hs pt (Option.ne_none_iff_isSome.mpr hpt)
      simp [tyPt, hxo] at hz
  calc _ = ∑' y₀, Pr[= y₀ | ($ᵗ Y : ProbComp Y)] * ∑' y₁, Pr[= y₁ | ($ᵗ Y : ProbComp Y)] *
        ∑' att, pmfPi (fun _ : Fin T => pa.comps Rg) att *
          Pr[= false | (runRO (cpLoop Rg pa Xo (stK pa.st₀ key f F) w t₀ y₀ y₁ T att >>= V)).run'
            ((s.cacheQuery P0 y₀).cacheQuery (P1 y₀) y₁)] := by
        simp_rw [hX, ← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun y₀ => ?_
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun _ => tsum_congr fun _ => by ring
    _ ≤ ∑' y₀, Pr[= y₀ | ($ᵗ Y : ProbComp Y)] * ∑' y₁, Pr[= y₁ | ($ᵗ Y : ProbComp Y)] *
        loopB Rg pa key T ∅ :=
        ENNReal.tsum_le_tsum fun y₀ => mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun y₁ =>
          mul_le_mul' le_rfl (cpLoop_fail_le Rg pa keyOf Xo key f F w t₀ y₀ y₁ pp hkey hw hTz
            hTρ hch hp T _ ∅ (hI y₀ y₁)))
    _ ≤ ∑' y₀, Pr[= y₀ | ($ᵗ Y : ProbComp Y)] * loopB Rg pa key T ∅ :=
        ENNReal.tsum_le_tsum fun y₀ => mul_le_mul' le_rfl (by
          rw [ENNReal.tsum_mul_right]; exact mul_le_of_le_one_left' tsum_probOutput_le_one)
    _ ≤ loopB Rg pa key T ∅ := by
        rw [ENNReal.tsum_mul_right]; exact mul_le_of_le_one_left' tsum_probOutput_le_one

end Prover

section Complete

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [NeZero q] [Algebra (ZMod q) R]
  (Rg : CTRing q d R) {κ m r n s k N M : ℕ} (pa : CPParams Y R q d κ m r n s k N M) {PP : Type}
  (keyOf : PP → CALLA.LNP22.PP R κ m r n s k) (Xo : Type) [Fintype R]
  [Fintype Y] [Nonempty Y] [SampleableType Y] [Inhabited Y]
  [DecidableEq (CPXc Xo R Y d κ m r n s k N M)]

/-- **Completeness of the commit-then-prove LNP22** (`thm:lnp22`, restarts from step 5), on
average over `Setup`, for choosers that query `H` only at outer points. -/
theorem cp_complete (setup : ProbComp PP) (T : ℕ) (D : Set (CPX Xo R Y d κ m r n s k N M))
    (hD : D ⊆ OuterPts Xo)
    (hTρ : ∀ ρ ∈ pa.psiD.support, ∀ y, inorm (liftCoef Rg (pa.dc.c y • ρ)) ≤ pa.Tρ)
    (hch : ∀ y, Rg.star (pa.dc.c y) = pa.dc.c y)
    (hpad0 : ∀ p ∈ pa.padD.support, ∀ i, Rg.ct (p i) = 0) :
    (cpArg Rg pa keyOf Xo T).CompletenessErrorAvg setup D
      ((1 - accB pa.toNIParams) ^ T + T * ENNReal.ofReal (epsC m r d 0) +
        T.choose 2 * collY Rg pa setup fun pp => fromCols (keyOf pp).A (keyOf pp).Aρ) := by
  classical
  intro St St' chA chB chC hA hB hC hRh
  set A0 := (1 - accB pa.toNIParams) ^ T + T * ENNReal.ofReal (epsC m r d 0)
  unfold mixPr CP.CPArg.completeGame
  simp_rw [probOutput_bind_eq_tsum]
  refine (tsum_swap_le _ _ _ (fun pp => A0 + T.choose 2 *
    collYAt Rg pa (fromCols (keyOf pp).A (keyOf pp).Aρ)) fun pp hpp => ?_).trans ?_
  · simp only [cpArg, CPParams.tapeD]
    rw [tsum_bind_mul_eq]
    refine tsum_mul_le_of_mem_support _ _ _ fun ρ hρ => ?_
    rw [tsum_bind_mul_eq]
    refine tsum_mul_le_of_mem_support _ _ _ fun p hp => ?_
    rw [tsum_map_mul]
    simp only [game, StateT.run'_eq, StateT.run_bind, map_bind]
    refine tsum_mul_probOutput_bind_le _ _ _ _ fun z1 hz1 => ?_
    refine tsum_mul_probOutput_bind_le _ _ _ _ fun z2 hz2 => ?_
    refine tsum_mul_probOutput_bind_le _ _ _ _ fun z3 hz3 => ?_
    -- the honest triple
    obtain ⟨att₀, hatt₀⟩ := (pmfPi fun _ : Fin T => pa.comps Rg).support_nonempty
    have ht₀ : (⟨ρ, p, att₀⟩ : CPTape R d m r k pa.Bo T) ∈
        (cpArg Rg pa keyOf Xo T).tapeD.support := by
      simp only [cpArg, CPParams.tapeD, PMF.mem_support_bind_iff, PMF.support_map,
        Set.mem_image]
      exact ⟨ρ, hρ, p, hp, att₀, hatt₀, rfl⟩
    obtain ⟨hpin, hw, hTz⟩ := hRh pp hpp _ ht₀ z1.1 (mem_support_runRO_run _ _ _ hz1)
      z2.1 (mem_support_runRO_run _ _ _ hz2) z3.1 (mem_support_runRO_run _ _ _ hz3)
    -- the choosers cache only points of `D`
    have hc1 : ∀ x, z1.2 x ≠ none → x ∈ D := fun x hx =>
      runRO_within_cache _ D (hA pp) ∅ z1 hz1 x hx rfl
    have hc2 : ∀ x, z2.2 x ≠ none → x ∈ D := fun x hx => by
      by_cases h : z1.2 x = none
      · exact runRO_within_cache _ D (hB _ _ _) z1.2 z2 hz2 x hx h
      · exact hc1 x h
    have hc3 : ∀ x, z3.2 x ≠ none → x ∈ D := fun x hx => by
      by_cases h : z2.2 x = none
      · exact runRO_within_cache _ D (hC _ _ _ _) z2.2 z3 hz3 x hx h
      · exact hc2 x h
    obtain ⟨f, F, hcns⟩ : ∃ f F, z3.1.1 = stK pa.st₀ (keyOf pp) f F := ⟨_, _, hpin⟩
    rw [hcns] at hw ⊢
    calc _ = ∑' att, pmfPi (fun _ : Fin T => pa.comps Rg) att *
          Pr[= false | (runRO (cpProve Rg pa Xo (stK pa.st₀ (keyOf pp) f F) (z1.1.1, z2.1.1)
              (⟨ρ, p, att⟩ : CPTape R d m r k pa.Bo T) >>= fun π =>
            FS.fsVerify (cpFS Rg pa keyOf Xo).chain pp
              ((keyOf pp).A *ᵥ z1.1.1 + (keyOf pp).Aρ *ᵥ ρ,
                (keyOf pp).B *ᵥ ρ + Sum.elim z2.1.1 0, stK pa.st₀ (keyOf pp) f F) π)).run' z3.2] :=
          tsum_congr fun att => by rw [run'_runRO_bind]; rfl
      _ ≤ loopB Rg pa (keyOf pp) T ∅ :=
          cpProve_fail_le Rg pa keyOf Xo (keyOf pp) f F pp rfl (z1.1.1, z2.1.1) ρ p T hw hTz
            (hTρ ρ hρ) hch (hpad0 p hp) z3.2 fun pt h => hD (hc3 pt h)
      _ ≤ _ := le_of_eq (by simp [loopB, A0])
  · set C : ℝ≥0∞ := ((T.choose 2 : ℕ) : ℝ≥0∞)
    calc _ = ∑' pp, Pr[= pp | setup] * A0 + ∑' pp, Pr[= pp | setup] *
          (C * collYAt Rg pa (fromCols (keyOf pp).A (keyOf pp).Aρ)) := by
          simp_rw [mul_add]; exact ENNReal.tsum_add
      _ = (∑' pp, Pr[= pp | setup]) * A0 +
            C * collY Rg pa setup fun pp => fromCols (keyOf pp).A (keyOf pp).Aρ := by
          rw [ENNReal.tsum_mul_right]
          congr 1
          simp_rw [mul_left_comm _ C]
          rw [ENNReal.tsum_mul_left]
          rfl
      _ ≤ 1 * A0 + C * collY Rg pa setup fun pp => fromCols (keyOf pp).A (keyOf pp).Aρ :=
          add_le_add (mul_le_mul' tsum_probOutput_le_one le_rfl) le_rfl
      _ = _ := by rw [one_mul]

end Complete

end CALLA.LNP22
