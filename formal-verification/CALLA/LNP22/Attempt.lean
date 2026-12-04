import CALLA.Core.PMF
import CALLA.LNP22.GaussianNorm
import CALLA.LNP22.Rejection
import CALLA.LNP22.Completeness

/-! # One attempt of the honest LNP22 prover -/

namespace CALLA.LNP22

open ENNReal Matrix

/-! ## Integer coefficient vectors -/

section Lift

variable {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)

/-- The centred lift of the coefficients of `v ∈ R^m`, as one integer vector of length `m·d`. -/
def liftCoef {m : ℕ} (v : Fin m → R) : Fin (m * d) → ℤ :=
  fun t => ZMod.valMinAbs (Rg.coef (v (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2)

/-- An integer vector of length `m·d`, read as the coefficients of an element of `R^m`. -/
noncomputable def ofIntCoef {m : ℕ} (a : Fin (m * d) → ℤ) : Fin m → R :=
  fun i => Rg.coef.symm (fun e => (a (finProdFinEquiv (i, e)) : ZMod q))

theorem cnorm_eq_inorm_liftCoef {m : ℕ} (v : Fin m → R) : cnorm Rg v = inorm (liftCoef Rg v) := by
  unfold cnorm inorm liftCoef
  congr 1
  rw [← Fintype.sum_prod_type', ← (finProdFinEquiv (m := m) (n := d)).sum_comp]
  simp

/-- The centred lift never increases an entry: `|valMinAbs (n mod q)| ≤ |n|`. -/
theorem abs_valMinAbs_intCast_le [NeZero q] (n : ℤ) :
    |(((n : ZMod q).valMinAbs : ℤ) : ℝ)| ≤ |(n : ℝ)| := by
  have h := ZMod.natAbs_min_of_le_div_two q ((n : ZMod q).valMinAbs) n
    (by simp [ZMod.coe_valMinAbs]) (ZMod.natAbs_valMinAbs_le _)
  have : |((n : ZMod q).valMinAbs : ℤ)| ≤ |n| := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; exact_mod_cast h
  exact_mod_cast this

/-- **Lifting never lengthens**: the `R`-norm of `v + a` is at most the integer norm of
`liftCoef v + a`, for every `a`. -/
theorem cnorm_add_ofIntCoef_le [NeZero q] {m : ℕ} (v : Fin m → R) (a : Fin (m * d) → ℤ) :
    cnorm Rg (v + ofIntCoef Rg a) ≤ inorm (liftCoef Rg v + a) := by
  rw [cnorm_eq_inorm_liftCoef]
  unfold inorm
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun t _ => ?_)
  rw [← sq_abs, ← sq_abs ((((liftCoef Rg v + a) t : ℤ)) : ℝ)]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  have : liftCoef Rg (v + ofIntCoef Rg a) t =
      ((((liftCoef Rg v + a) t : ℤ) : ZMod q)).valMinAbs := by
    simp only [liftCoef, ofIntCoef, Pi.add_apply, map_add, LinearEquiv.apply_symm_apply,
      Prod.mk.eta, Equiv.apply_symm_apply, Int.cast_add, ZMod.coe_valMinAbs]
  rw [this]
  exact abs_valMinAbs_intCast_le _

end Lift

/-! ## One rejection-sampled component -/

section Sub

variable (σ : ℝ) (hσ : 0 < σ)

/-- One component of an attempt: `y ← D^n_σ`, then `Rej` on `z = y + v` (offset `v`); `some y` if
it accepts, `none` otherwise. -/
noncomputable def subAtt {n : ℕ} (M : ℝ≥0∞) (v : Fin n → ℤ) : PMF (Option (Fin n → ℤ)) :=
  (dgauss σ hσ n 0).bind fun y =>
    (coin (rejAcc σ hσ M (y + v) v)).map fun b => if b then some y else none

theorem dgauss_pos (n : ℕ) (v z : Fin n → ℤ) : 0 < dgauss σ hσ n v z := by
  rw [dgauss_apply]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ =>
    (LatticeCrypto.discreteGaussianDist_pos σ _ hσ _).ne')

open Classical in
private theorem subAtt_some {n : ℕ} (M : ℝ≥0∞) (v y : Fin n → ℤ) :
    subAtt σ hσ M v (some y) = dgauss σ hσ n 0 y * min (rejAcc σ hσ M (y + v) v) 1 := by
  rw [subAtt, PMF.bind_apply, tsum_eq_single y]
  · rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp [coin_true]
  · intro y' hy'
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp [Ne.symm hy']

/-- **An accepted component is no likelier to be long than a Gaussian**. -/
theorem subAtt_some_le {n : ℕ} (M : ℝ≥0∞) (v : Fin n → ℤ) (hM : 1 ≤ M) (E : Set (Fin n → ℤ)) :
    (subAtt σ hσ M v).toOuterMeasure {o | ∃ y, o = some y ∧ y + v ∈ E} ≤
      (dgauss σ hσ n 0).toOuterMeasure E := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_option _ ENNReal.summable]
  rw [Set.indicator_apply, if_neg (by rintro ⟨y, h1, -⟩; simp at h1), zero_add]
  calc ∑' y, Set.indicator {o | ∃ y, o = some y ∧ y + v ∈ E} (subAtt σ hσ M v) (some y)
      ≤ ∑' y, E.indicator (dgauss σ hσ n 0) (y + v) := by
        refine ENNReal.tsum_le_tsum fun y => ?_
        rw [Set.indicator_apply, Set.indicator_apply]
        by_cases hy : y + v ∈ E
        · rw [if_pos ⟨y, rfl, hy⟩, if_pos hy, subAtt_some]
          have h0 := (dgauss_pos σ hσ n 0 y).ne'
          have ht : dgauss σ hσ n 0 y ≠ ⊤ := PMF.apply_ne_top _ _
          calc dgauss σ hσ n 0 y * min (rejAcc σ hσ M (y + v) v) 1
              ≤ dgauss σ hσ n 0 y * rejAcc σ hσ M (y + v) v := by gcongr; exact min_le_left _ _
            _ = dgauss σ hσ n 0 (y + v) / M := by
                rw [rejAcc, dgauss_sub σ hσ n v (y + v), add_sub_cancel_right, div_eq_mul_inv,
                  div_eq_mul_inv, ENNReal.mul_inv (Or.inr ht) (Or.inr h0),
                  show dgauss σ hσ n 0 y * (dgauss σ hσ n 0 (y + v) * (M⁻¹ *
                    (dgauss σ hσ n 0 y)⁻¹)) = dgauss σ hσ n 0 (y + v) * M⁻¹ *
                    (dgauss σ hσ n 0 y * (dgauss σ hσ n 0 y)⁻¹) by ring,
                  ENNReal.mul_inv_cancel h0 ht, mul_one]
            _ ≤ dgauss σ hσ n 0 (y + v) := ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' hM)
        · rw [if_neg (by rintro ⟨y', h1, h2⟩; cases h1; exact hy h2)]
          exact zero_le
    _ = (dgauss σ hσ n 0).toOuterMeasure E := by
        rw [PMF.toOuterMeasure_apply]
        exact (Equiv.addRight v).tsum_eq (E.indicator (dgauss σ hσ n 0))

/-- **Acceptance of one component** (`lemma:rejection-sampling`). -/
theorem subAtt_accept {n : ℕ} (v : Fin n → ℤ) (T : ℝ) (lam : ℕ) (hv : normZ v ≤ T) :
    ENNReal.ofReal ((1 - (2⁻¹ : ℝ) ^ lam) / rejM σ T lam) ≤
      (subAtt σ hσ (ENNReal.ofReal (rejM σ T lam)) v).toOuterMeasure {o | o.isSome} := by
  have key : (subAtt σ hσ (ENNReal.ofReal (rejM σ T lam)) v).map Option.isSome =
      (rsReal σ hσ n T lam (PMF.pure v)).map Option.isSome := by
    rw [subAtt, rsReal, PMF.pure_bind, PMF.map_bind, PMF.map_bind]
    congr 1; ext1 y
    rw [PMF.map_comp, PMF.map_comp]
    congr 1; funext b; cases b <;> rfl
  have hset : {o : Option (Fin n → ℤ) | o.isSome} = Option.isSome ⁻¹' {true} := by
    ext o; simp
  have hset' : {o : Option ((Fin n → ℤ) × (Fin n → ℤ)) | o.isSome} = Option.isSome ⁻¹' {true} := by
    ext o; simp
  rw [hset, ← PMF.toOuterMeasure_map_apply, key, PMF.toOuterMeasure_map_apply, ← hset']
  exact rejection_accept_rs σ hσ n T lam (PMF.pure v) (by simpa using hv)

end Sub

/-! ## The attempt -/

/-- `some` of the whole vector if every coordinate is `some`, else `none`. -/
def optPi {K : ℕ} {α : Type} (a : Fin K → Option α) : Option (Fin K → α) :=
  if h : ∀ i, (a i).isSome then some fun i => (a i).get (h i) else none

theorem optPi_eq_some {K : ℕ} {α : Type} {a : Fin K → Option α} {f : Fin K → α}
    (h : optPi a = some f) (i : Fin K) : a i = some (f i) := by
  unfold optPi at h
  split_ifs at h with hs
  cases h
  simp

/-- Three independent samples. -/
noncomputable def prod3 {α β γ : Type} (A : PMF α) (B : PMF β) (C : PMF γ) : PMF (α × β × γ) :=
  A.bind fun a => B.bind fun b => C.map fun c => (a, b, c)

/-- Three independent samples: the probability that each lies in its set is the product. -/
theorem prod3_prod {α β γ : Type} (A : PMF α) (B : PMF β) (C : PMF γ) (SA : Set α) (SB : Set β)
    (SC : Set γ) :
    (prod3 A B C).toOuterMeasure
        {x | x.1 ∈ SA ∧ x.2.1 ∈ SB ∧ x.2.2 ∈ SC} =
      A.toOuterMeasure SA * B.toOuterMeasure SB * C.toOuterMeasure SC := by
  classical
  have hC : ∀ a b, (C.map fun c => (a, b, c)).toOuterMeasure {x | x.1 ∈ SA ∧ x.2.1 ∈ SB ∧ x.2.2 ∈ SC} =
      if a ∈ SA ∧ b ∈ SB then C.toOuterMeasure SC else 0 := by
    intro a b
    rw [PMF.toOuterMeasure_map_apply]
    split_ifs with h
    · congr 1; ext c; simp [h.1, h.2]
    · rw [← MeasureTheory.measure_empty (μ := C.toOuterMeasure)]
      congr 1; ext c; simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false,
        iff_false]
      tauto
  have hB : ∀ a, (B.bind fun b => C.map fun c => (a, b, c)).toOuterMeasure
      {x | x.1 ∈ SA ∧ x.2.1 ∈ SB ∧ x.2.2 ∈ SC} =
      if a ∈ SA then B.toOuterMeasure SB * C.toOuterMeasure SC else 0 := by
    intro a
    rw [PMF.toOuterMeasure_bind_apply]
    simp_rw [hC]
    generalize C.toOuterMeasure SC = c
    split_ifs with ha
    · rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
      congr 1; ext b
      rw [Set.indicator_apply]
      split_ifs <;> simp_all
    · simp [ha]
  rw [prod3, PMF.toOuterMeasure_bind_apply]
  simp_rw [hB]
  rw [mul_assoc]
  generalize B.toOuterMeasure SB * C.toOuterMeasure SC = c
  rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
  congr 1; ext a
  rw [Set.indicator_apply]
  split_ifs with ha <;> simp

theorem optPi_isSome {K : ℕ} {α : Type} (a : Fin K → Option α) :
    (optPi a).isSome ↔ ∀ i, (a i).isSome := by
  unfold optPi
  split_ifs with h <;> simp [h]

section Attempt

variable {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M K : ℕ} (st : Stmt R d κ m r n s k N M K) (wt : Wit R m n r)

/-- The offset of `z_i`: `R_i coef(Π_i x)` over `ℤ`, as in `msg2`. -/
def offI (ch : Chal R q d k N M K st.mi) (i : Fin K) : Fin 256 → ℤ :=
  ch.Ri i *ᵥ fun ke => ZMod.valMinAbs (coefPi Rg st wt.x i ke)

/-- The output of an attempt from its components: the challenges and the honest transcript if every
`Rej` accepted, `none` otherwise. -/
noncomputable def attOut (ch : Chal R q d k N M K st.mi) (p : Fin k → R)
    (x : (Fin K → Option (Fin 256 → ℤ)) × Option (Fin (m * d) → ℤ) × Option (Fin (r * d) → ℤ)) :
    Option (Chal R q d k N M K st.mi × Transcript R κ m r n s k K) :=
  (optPi x.1).bind fun yi => x.2.1.bind fun y => x.2.2.map fun yρ =>
    (ch, prove Rg st wt ⟨yi, p, ofIntCoef Rg y, ofIntCoef Rg yρ⟩ ch)

variable (hσ : 0 < st.σ) (hσρ : 0 < st.σρ) (hσi : ∀ i, 0 < st.σi i)

/-- The `K + 2` rejection-sampled components of an attempt, independent given the challenges:
`z_i` (offset `R_i coef(Π_i x)`), `z` (offset `c x`) and `z_ρ` (offset `c ρ`). -/
noncomputable def attComp (ch : Chal R q d k N M K st.mi) (Ms : Fin K → ℝ≥0∞) (Mz Mρ : ℝ≥0∞) :
    PMF ((Fin K → Option (Fin 256 → ℤ)) × Option (Fin (m * d) → ℤ) × Option (Fin (r * d) → ℤ)) :=
  prod3 (pmfPi fun i => subAtt (st.σi i) (hσi i) (Ms i) (offI Rg st wt ch i))
    (subAtt st.σ hσ Mz (liftCoef Rg (ch.c • wt.x))) (subAtt st.σρ hσρ Mρ (liftCoef Rg (ch.c • wt.ρ)))

/-- **One attempt** of the honest prover of `fig:lnp22`, with LNP22's projection rounds (`K = 0`
gives `fig:lnp22` itself): challenges `ch ← chD`, pads `p ← padD`, then the rejection-sampled
components; `none` if any `Rej` rejects. -/
noncomputable def attempt (padD : PMF (Fin k → R)) (chD : PMF (Chal R q d k N M K st.mi))
    (Ms : Fin K → ℝ≥0∞) (Mz Mρ : ℝ≥0∞) :
    PMF (Option (Chal R q d k N M K st.mi × Transcript R κ m r n s k K)) :=
  chD.bind fun ch => padD.bind fun p =>
    (attComp Rg st wt hσ hσρ hσi ch Ms Mz Mρ).map (attOut Rg st wt ch p)

theorem attComp_fst (ch) (Ms Mz Mρ) :
    (attComp Rg st wt hσ hσρ hσi ch Ms Mz Mρ).map Prod.fst =
      pmfPi fun i => subAtt (st.σi i) (hσi i) (Ms i) (offI Rg st wt ch i) := by
  rw [attComp, prod3, PMF.map_bind]
  simp_rw [PMF.map_bind, PMF.map_comp]
  simp only [Function.comp_def, map_fun_const, PMF.bind_const]
  exact PMF.bind_pure _

theorem attComp_snd_fst (ch) (Ms Mz Mρ) :
    (attComp Rg st wt hσ hσρ hσi ch Ms Mz Mρ).map (fun x => x.2.1) =
      subAtt st.σ hσ Mz (liftCoef Rg (ch.c • wt.x)) := by
  rw [attComp, prod3, PMF.map_bind]
  simp_rw [PMF.map_bind, PMF.map_comp]
  simp only [Function.comp_def, map_fun_const, PMF.bind_pure, PMF.bind_const]

theorem attComp_snd_snd (ch) (Ms Mz Mρ) :
    (attComp Rg st wt hσ hσρ hσi ch Ms Mz Mρ).map (fun x => x.2.2) =
      subAtt st.σρ hσρ Mρ (liftCoef Rg (ch.c • wt.ρ)) := by
  rw [attComp, prod3, PMF.map_bind]
  simp_rw [PMF.map_bind, PMF.map_comp]
  simp only [Function.comp_def, PMF.bind_const]
  exact PMF.map_id _

end Attempt

/-- The completeness error of one attempt: `K·gtail 256 + gtail (m d) + gtail (r d)`. -/
noncomputable def epsC (m r d K : ℕ) : ℝ := K * gtail 256 + gtail (m * d) + gtail (r * d)

theorem gtail_nonneg (n : ℕ) : 0 ≤ gtail n := by unfold gtail; positivity

/-- The second part of the projection lemma (LNP22, Lemma 2.9), as a property of a sampler of
`256 × ι` integer matrices: for every `w ∈ [±q/2]^ι`, `‖R w‖ ≤ √337 ‖w‖` except with probability
`ε`. Like `Projection`, it is a hypothesis. -/
def ProjectionUpper (q : ℕ) {ι : Type} [Fintype ι] (sampR : PMF (Matrix (Fin 256) ι ℤ)) (ε : ℝ≥0∞) :
    Prop :=
  ∀ w : ι → ℤ, (∀ t, |(w t : ℝ)| ≤ q / 2) →
    sampR.toOuterMeasure {R | Real.sqrt 337 * inorm w < inorm (R *ᵥ w)} ≤ ε

/-- A centred lift lies in `[±q/2]`. -/
theorem abs_valMinAbs_le_half {q : ℕ} [NeZero q] (a : ZMod q) :
    |((a.valMinAbs : ℤ) : ℝ)| ≤ q / 2 := by
  have h := ZMod.natAbs_valMinAbs_le a
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  calc (a.valMinAbs.natAbs : ℝ) ≤ ((q / 2 : ℕ) : ℝ) := by exact_mod_cast h
    _ ≤ q / 2 := Nat.cast_div_le

section Complete

variable {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M K : ℕ} (st : Stmt R d κ m r n s k N M K) (wt : Wit R m n r)
  (hσ : 0 < st.σ) (hσρ : 0 < st.σρ) (hσi : ∀ i, 0 < st.σi i)

/-- For fixed challenges with `c* = c` and pads with `ct = 0`, the probability that the attempt does
not abort and the verifier rejects it is at most `ε_c`. -/
theorem attOut_bad_le [NeZero q] (hw : ExactRel Rg st wt.x wt.mu) (ch : Chal R q d k N M K st.mi)
    (hc : Rg.star ch.c = ch.c) (p : Fin k → R) (hp : ∀ i, Rg.ct (p i) = 0)
    (Ms : Fin K → ℝ≥0∞) (Mz Mρ : ℝ≥0∞) (hMs : ∀ i, 1 ≤ Ms i) (hMz : 1 ≤ Mz) (hMρ : 1 ≤ Mρ) :
    ((attComp Rg st wt hσ hσρ hσi ch Ms Mz Mρ).map (attOut Rg st wt ch p)).toOuterMeasure
        {o | ∃ ch tr, o = some (ch, tr) ∧ ¬ verify Rg st ch tr} ≤ ENNReal.ofReal (epsC m r d K) := by
  set Si : Fin K → Set (Option (Fin 256 → ℤ)) := fun i =>
    {o | ∃ y, o = some y ∧ y + offI Rg st wt ch i ∈
      {z | st.σi i * Real.sqrt (2 * ((256 : ℕ) : ℝ)) < normZ z}} with hSi
  set Sz : Set (Option (Fin (m * d) → ℤ)) :=
    {o | ∃ y, o = some y ∧ y + liftCoef Rg (ch.c • wt.x) ∈
      {z | st.σ * Real.sqrt (2 * ((m * d : ℕ) : ℝ)) < normZ z}} with hSz
  set Sρ : Set (Option (Fin (r * d) → ℤ)) :=
    {o | ∃ y, o = some y ∧ y + liftCoef Rg (ch.c • wt.ρ) ∈
      {z | st.σρ * Real.sqrt (2 * ((r * d : ℕ) : ℝ)) < normZ z}} with hSρ
  have hmd : (2 * (m : ℝ) * d) = 2 * ((m * d : ℕ) : ℝ) := by push_cast; ring
  have hrd : (2 * (r : ℝ) * d) = 2 * ((r * d : ℕ) : ℝ) := by push_cast; ring
  -- an exact lift turns a failing `R_q` norm into a failing integer norm
  have hlift : ∀ {mm : ℕ} (v : Fin mm → R) (y : Fin (mm * d) → ℤ) (B : ℝ),
      B < cnorm Rg (v + ofIntCoef Rg y) → B < normZ (y + liftCoef Rg v) := by
    intro mm v y B hfail
    have h := cnorm_add_ofIntCoef_le Rg v y
    rw [add_comm (liftCoef Rg v) y] at h
    exact hfail.trans_le h
  rw [PMF.toOuterMeasure_map_apply]
  have hsub : attOut Rg st wt ch p ⁻¹' {o | ∃ ch tr, o = some (ch, tr) ∧ ¬ verify Rg st ch tr} ⊆
      ((⋃ i, (fun x => x.1 i) ⁻¹' Si i) ∪ (fun x => x.2.1) ⁻¹' Sz) ∪ (fun x => x.2.2) ⁻¹' Sρ := by
    rintro ⟨ys, oy, oyρ⟩ ⟨ch', tr, hout, hnv⟩
    simp only [attOut] at hout
    obtain ⟨yi, hyi, hout⟩ := Option.bind_eq_some_iff.mp hout
    obtain ⟨y, hy, hout⟩ := Option.bind_eq_some_iff.mp hout
    obtain ⟨yρ, hyρ, hout⟩ := Option.map_eq_some_iff.mp hout
    simp only [Prod.mk.injEq] at hout
    obtain ⟨rfl, rfl⟩ := hout
    rw [verify_prove_iff Rg st wt _ ch hw hp hc] at hnv
    simp only [normsOK, not_and_or, not_forall, not_le] at hnv
    rcases hnv with ⟨i, hi⟩ | hz | hzρ
    · refine Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨i, yi i, optPi_eq_some hyi i, ?_⟩))
      show st.σi i * Real.sqrt (2 * ((256 : ℕ) : ℝ)) < normZ (yi i + offI Rg st wt ch i)
      have h512 : (2 * ((256 : ℕ) : ℝ)) = 512 := by norm_num
      rw [h512, add_comm]
      exact hi
    · refine Or.inl (Or.inr ⟨y, hy, ?_⟩)
      show st.σ * Real.sqrt (2 * ((m * d : ℕ) : ℝ)) < normZ (y + liftCoef Rg (ch.c • wt.x))
      rw [← hmd]
      exact hlift _ _ _ hz
    · refine Or.inr ⟨yρ, hyρ, ?_⟩
      show st.σρ * Real.sqrt (2 * ((r * d : ℕ) : ℝ)) < normZ (yρ + liftCoef Rg (ch.c • wt.ρ))
      rw [← hrd]
      exact hlift _ _ _ hzρ
  have hmarg_i : ∀ i, (attComp Rg st wt hσ hσρ hσi ch Ms Mz Mρ).toOuterMeasure
      ((fun x => x.1 i) ⁻¹' Si i) ≤ ENNReal.ofReal (gtail 256) := by
    intro i
    rw [← PMF.toOuterMeasure_map_apply,
      show (fun x : (Fin K → Option (Fin 256 → ℤ)) × Option (Fin (m * d) → ℤ) ×
        Option (Fin (r * d) → ℤ) => x.1 i) = (fun a => a i) ∘ Prod.fst from rfl,
      ← PMF.map_comp, attComp_fst, pmfPi_map_eval]
    exact (subAtt_some_le _ _ _ _ (hMs i) _).trans (dgauss_norm_tail_sqrt2 _ (hσi i) 256)
  have hmarg_z : (attComp Rg st wt hσ hσρ hσi ch Ms Mz Mρ).toOuterMeasure
      ((fun x => x.2.1) ⁻¹' Sz) ≤ ENNReal.ofReal (gtail (m * d)) := by
    rw [← PMF.toOuterMeasure_map_apply, attComp_snd_fst]
    exact (subAtt_some_le _ _ _ _ hMz _).trans (dgauss_norm_tail_sqrt2 _ hσ (m * d))
  have hmarg_ρ : (attComp Rg st wt hσ hσρ hσi ch Ms Mz Mρ).toOuterMeasure
      ((fun x => x.2.2) ⁻¹' Sρ) ≤ ENNReal.ofReal (gtail (r * d)) := by
    rw [← PMF.toOuterMeasure_map_apply, attComp_snd_snd]
    exact (subAtt_some_le _ _ _ _ hMρ _).trans (dgauss_norm_tail_sqrt2 _ hσρ (r * d))
  calc _ ≤ (attComp Rg st wt hσ hσρ hσi ch Ms Mz Mρ).toOuterMeasure
        (((⋃ i, (fun x => x.1 i) ⁻¹' Si i) ∪ (fun x => x.2.1) ⁻¹' Sz) ∪ (fun x => x.2.2) ⁻¹' Sρ) :=
        MeasureTheory.measure_mono hsub
    _ ≤ (∑ i, (attComp Rg st wt hσ hσρ hσi ch Ms Mz Mρ).toOuterMeasure ((fun x => x.1 i) ⁻¹' Si i) +
          (attComp Rg st wt hσ hσρ hσi ch Ms Mz Mρ).toOuterMeasure ((fun x => x.2.1) ⁻¹' Sz)) +
          (attComp Rg st wt hσ hσρ hσi ch Ms Mz Mρ).toOuterMeasure ((fun x => x.2.2) ⁻¹' Sρ) := by
        refine (MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        exact (MeasureTheory.measure_union_le _ _).trans
          (add_le_add (MeasureTheory.measure_iUnion_fintype_le _ _) le_rfl)
    _ ≤ (∑ _i : Fin K, ENNReal.ofReal (gtail 256) + ENNReal.ofReal (gtail (m * d))) +
          ENNReal.ofReal (gtail (r * d)) := by
        exact add_le_add (add_le_add (Finset.sum_le_sum fun i _ => hmarg_i i) hmarg_z) hmarg_ρ
    _ = ENNReal.ofReal (epsC m r d K) := by
        rw [epsC, ENNReal.ofReal_add (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (gtail_nonneg _))
            (gtail_nonneg _)) (gtail_nonneg _),
          ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (gtail_nonneg _)) (gtail_nonneg _),
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Completeness of one attempt** (`thm:lnp22`, `prop:lnp22` (3), option A): for every witness
satisfying the exact constraints, challenges with `c* = c` and pads with `ct(p_i) = 0`, the
probability that an attempt does not abort **and** the verifier rejects it (a joint probability) is
at most `ε_c = K·gtail 256 + gtail (md) + gtail (rd)`. No condition on `q` is needed: the centred
lift never lengthens a vector (`cnorm_add_ofIntCoef_le`). -/
theorem attempt_complete [NeZero q] (padD : PMF (Fin k → R)) (chD : PMF (Chal R q d k N M K st.mi))
    (Ms : Fin K → ℝ≥0∞) (Mz Mρ : ℝ≥0∞) (hw : ExactRel Rg st wt.x wt.mu)
    (hch : ∀ ch ∈ chD.support, Rg.star ch.c = ch.c)
    (hpad : ∀ p ∈ padD.support, ∀ i, Rg.ct (p i) = 0)
    (hMs : ∀ i, 1 ≤ Ms i) (hMz : 1 ≤ Mz) (hMρ : 1 ≤ Mρ) :
    (attempt Rg st wt hσ hσρ hσi padD chD Ms Mz Mρ).toOuterMeasure
        {o | ∃ ch tr, o = some (ch, tr) ∧ ¬ verify Rg st ch tr} ≤ ENNReal.ofReal (epsC m r d K) := by
  rw [attempt, PMF.toOuterMeasure_bind_apply]
  calc _ ≤ ∑' ch, chD ch * ENNReal.ofReal (epsC m r d K) := by
        refine ENNReal.tsum_le_tsum fun ch => ?_
        by_cases hch0 : chD ch = 0
        · simp [hch0]
        gcongr
        rw [PMF.toOuterMeasure_bind_apply]
        calc _ ≤ ∑' p, padD p * ENNReal.ofReal (epsC m r d K) := by
              refine ENNReal.tsum_le_tsum fun p => ?_
              by_cases hp0 : padD p = 0
              · simp [hp0]
              gcongr
              exact attOut_bad_le Rg st wt hσ hσρ hσi hw ch
                (hch ch ((PMF.mem_support_iff _ _).mpr hch0)) p
                (hpad p ((PMF.mem_support_iff _ _).mpr hp0)) Ms Mz Mρ hMs hMz hMρ
          _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The offsets of an attempt are short: `‖R_i coef(Π_i x)‖ ≤ T_i`, `‖c x‖ ≤ T`, `‖c ρ‖ ≤ T_ρ`. -/
def OffShort (ch : Chal R q d k N M K st.mi) (Ti : Fin K → ℝ) (T Tρ : ℝ) : Prop :=
  (∀ i, inorm (offI Rg st wt ch i) ≤ Ti i) ∧ inorm (liftCoef Rg (ch.c • wt.x)) ≤ T ∧
    inorm (liftCoef Rg (ch.c • wt.ρ)) ≤ Tρ

theorem attOut_isSome (ch : Chal R q d k N M K st.mi) (p : Fin k → R)
    (x : (Fin K → Option (Fin 256 → ℤ)) × Option (Fin (m * d) → ℤ) × Option (Fin (r * d) → ℤ)) :
    (attOut Rg st wt ch p x).isSome ↔ (∀ i, (x.1 i).isSome) ∧ x.2.1.isSome ∧ x.2.2.isSome := by
  obtain ⟨ys, oy, oyρ⟩ := x
  simp only [attOut]
  rw [← optPi_isSome]
  cases optPi ys <;> cases oy <;> cases oyρ <;> simp

/-- **Acceptance of one attempt**: given the challenges, the `K + 2` rejections are independent, and
each accepts with probability at least `(1 − 2^{−λ})/M_j` when its offset is short; so an attempt
does not abort with probability at least `(1 − δ) · Π_j (1 − 2^{−λ})/M_j`, where `δ` bounds the
probability that some offset is long. -/
theorem attempt_accept (padD : PMF (Fin k → R)) (chD : PMF (Chal R q d k N M K st.mi)) (lam : ℕ)
    (Ti : Fin K → ℝ) (T Tρ : ℝ) (δ : ℝ≥0∞)
    (hδ : chD.toOuterMeasure {ch | ¬ OffShort Rg st wt ch Ti T Tρ} ≤ δ) :
    (1 - δ) * ((∏ i, ENNReal.ofReal ((1 - (2⁻¹ : ℝ) ^ lam) / rejM (st.σi i) (Ti i) lam)) *
      ENNReal.ofReal ((1 - (2⁻¹ : ℝ) ^ lam) / rejM st.σ T lam) *
      ENNReal.ofReal ((1 - (2⁻¹ : ℝ) ^ lam) / rejM st.σρ Tρ lam)) ≤
    (attempt Rg st wt hσ hσρ hσi padD chD (fun i => ENNReal.ofReal (rejM (st.σi i) (Ti i) lam))
      (ENNReal.ofReal (rejM st.σ T lam)) (ENNReal.ofReal (rejM st.σρ Tρ lam))).toOuterMeasure
      {o | o.isSome} := by
  set Ms : Fin K → ℝ≥0∞ := fun i => ENNReal.ofReal (rejM (st.σi i) (Ti i) lam) with hMs
  set Mz := ENNReal.ofReal (rejM st.σ T lam)
  set Mρ := ENNReal.ofReal (rejM st.σρ Tρ lam)
  set Pb : ℝ≥0∞ := (∏ i, ENNReal.ofReal ((1 - (2⁻¹ : ℝ) ^ lam) / rejM (st.σi i) (Ti i) lam)) *
      ENNReal.ofReal ((1 - (2⁻¹ : ℝ) ^ lam) / rejM st.σ T lam) *
      ENNReal.ofReal ((1 - (2⁻¹ : ℝ) ^ lam) / rejM st.σρ Tρ lam) with hPb
  set Sall : Set ((Fin K → Option (Fin 256 → ℤ)) × Option (Fin (m * d) → ℤ) ×
      Option (Fin (r * d) → ℤ)) := {x | (∀ i, (x.1 i).isSome) ∧ x.2.1.isSome ∧ x.2.2.isSome}
  have hgiven : ∀ ch, (attComp Rg st wt hσ hσρ hσi ch Ms Mz Mρ).toOuterMeasure Sall =
      (∏ i, (subAtt (st.σi i) (hσi i) (Ms i) (offI Rg st wt ch i)).toOuterMeasure {o | o.isSome}) *
        (subAtt st.σ hσ Mz (liftCoef Rg (ch.c • wt.x))).toOuterMeasure {o | o.isSome} *
        (subAtt st.σρ hσρ Mρ (liftCoef Rg (ch.c • wt.ρ))).toOuterMeasure {o | o.isSome} := by
    intro ch
    have h := prod3_prod (pmfPi fun i => subAtt (st.σi i) (hσi i) (Ms i) (offI Rg st wt ch i))
      (subAtt st.σ hσ Mz (liftCoef Rg (ch.c • wt.x)))
      (subAtt st.σρ hσρ Mρ (liftCoef Rg (ch.c • wt.ρ)))
      {ys | ∀ i, ys i ∈ {o : Option (Fin 256 → ℤ) | o.isSome}} {o | o.isSome} {o | o.isSome}
    rw [pmfPi_prod] at h
    exact h
  have hlow : ∀ ch, OffShort Rg st wt ch Ti T Tρ →
      Pb ≤ (attComp Rg st wt hσ hσρ hσi ch Ms Mz Mρ).toOuterMeasure Sall := by
    intro ch hsh
    rw [hgiven, hPb]
    gcongr with i
    · exact subAtt_accept _ (hσi i) _ (Ti i) lam (hsh.1 i)
    · exact subAtt_accept _ hσ _ T lam hsh.2.1
    · exact subAtt_accept _ hσρ _ Tρ lam hsh.2.2
  have hinner : ∀ ch, (padD.bind fun p => (attComp Rg st wt hσ hσρ hσi ch Ms Mz Mρ).map
      (attOut Rg st wt ch p)).toOuterMeasure {o | o.isSome} =
      (attComp Rg st wt hσ hσρ hσi ch Ms Mz Mρ).toOuterMeasure Sall := by
    intro ch
    rw [PMF.toOuterMeasure_bind_apply]
    have hp : ∀ p, ((attComp Rg st wt hσ hσρ hσi ch Ms Mz Mρ).map (attOut Rg st wt ch p)).toOuterMeasure
        {o | o.isSome} = (attComp Rg st wt hσ hσρ hσi ch Ms Mz Mρ).toOuterMeasure Sall := by
      intro p
      rw [PMF.toOuterMeasure_map_apply]
      congr 1; ext x
      exact attOut_isSome Rg st wt ch p x
    simp_rw [hp]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hsplit : chD.toOuterMeasure {ch | OffShort Rg st wt ch Ti T Tρ} +
      chD.toOuterMeasure {ch | ¬ OffShort Rg st wt ch Ti T Tρ} = 1 := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    rw [show {ch | ¬ OffShort Rg st wt ch Ti T Tρ} = {ch | OffShort Rg st wt ch Ti T Tρ}ᶜ from rfl]
    simp_rw [Set.indicator_self_add_compl_apply]
    exact PMF.tsum_coe chD
  have hne : chD.toOuterMeasure {ch | ¬ OffShort Rg st wt ch Ti T Tρ} ≠ ⊤ :=
    ne_top_of_le_ne_top one_ne_top (hsplit ▸ le_add_self)
  rw [attempt, PMF.toOuterMeasure_bind_apply]
  simp_rw [hinner]
  calc (1 - δ) * Pb ≤ chD.toOuterMeasure {ch | OffShort Rg st wt ch Ti T Tρ} * Pb := by
        gcongr
        rw [ENNReal.eq_sub_of_add_eq hne hsplit]
        exact tsub_le_tsub_left hδ 1
    _ = ∑' ch, {ch | OffShort Rg st wt ch Ti T Tρ}.indicator chD ch * Pb := by
        rw [PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right]
    _ ≤ ∑' ch, chD ch * (attComp Rg st wt hσ hσρ hσi ch Ms Mz Mρ).toOuterMeasure Sall :=
        ENNReal.tsum_le_tsum fun ch => by
          classical
          rw [Set.indicator_apply]
          split_ifs with h
          · gcongr
            exact hlow ch h
          · rw [zero_mul]
            exact zero_le

/-- **Long offsets at the paper's `T_i`**: with `T_i = √337·B_i`, an offset of an attempt is long
with probability at most `Σ_i ε_i`. `R_LNP22(1)` gives `‖Π_i x‖ ≤ B_i`, `ProjectionUpper` gives
`‖R_i coef(Π_i x)‖ ≤ √337‖Π_i x‖` except with probability `ε_i`, and `T`, `T_ρ` bound `c x`, `c ρ`
on the challenge support. -/
theorem offLong_le_proj [NeZero q] (chD : PMF (Chal R q d k N M K st.mi))
    (hrel : Rel Rg 1 st wt.x wt.mu) (εi : Fin K → ℝ≥0∞)
    (hproj : ∀ i, ProjectionUpper q (chD.map fun ch => ch.Ri i) (εi i))
    (T Tρ : ℝ) (hT : ∀ ch ∈ chD.support, inorm (liftCoef Rg (ch.c • wt.x)) ≤ T)
    (hTρ : ∀ ch ∈ chD.support, inorm (liftCoef Rg (ch.c • wt.ρ)) ≤ Tρ) :
    chD.toOuterMeasure {ch | ¬ OffShort Rg st wt ch (fun i => Real.sqrt 337 * st.bound i) T Tρ} ≤
      ∑ i, εi i := by
  have hrb : ∀ i, cnorm Rg (st.Pm i *ᵥ wt.x) ≤ st.bound i := fun i => by
    simpa using hrel.2.2 i
  set w : (i : Fin K) → Fin (st.mi i) × Fin d → ℤ :=
    fun i ke => ZMod.valMinAbs (coefPi Rg st wt.x i ke) with hw_def
  have hw : ∀ i, inorm (w i) = cnorm Rg (st.Pm i *ᵥ wt.x) := by
    intro i
    simp only [hw_def, inorm, cnorm, coefPi]
    rw [Fintype.sum_prod_type]
  rw [← PMF.toOuterMeasure_apply_inter_support]
  calc _ ≤ chD.toOuterMeasure
        (⋃ i, (fun ch : Chal R q d k N M K st.mi => ch.Ri i) ⁻¹'
          {R | Real.sqrt 337 * inorm (w i) < inorm (R *ᵥ w i)}) := by
        refine MeasureTheory.measure_mono ?_
        rintro ch ⟨hns, hsupp⟩
        simp only [Set.mem_setOf_eq, OffShort, not_and_or, not_forall, not_le] at hns
        rcases hns with ⟨i, hi⟩ | hz | hzρ
        · refine Set.mem_iUnion.mpr ⟨i, ?_⟩
          show Real.sqrt 337 * inorm (w i) < inorm (ch.Ri i *ᵥ w i)
          calc Real.sqrt 337 * inorm (w i) ≤ Real.sqrt 337 * st.bound i := by
                gcongr; rw [hw]; exact hrb i
            _ < inorm (offI Rg st wt ch i) := hi
        · exact absurd (hT ch hsupp) (not_le.mpr hz)
        · exact absurd (hTρ ch hsupp) (not_le.mpr hzρ)
    _ ≤ ∑ i, chD.toOuterMeasure ((fun ch : Chal R q d k N M K st.mi => ch.Ri i) ⁻¹'
          {R | Real.sqrt 337 * inorm (w i) < inorm (R *ᵥ w i)}) :=
        MeasureTheory.measure_iUnion_fintype_le _ _
    _ ≤ ∑ i, εi i := Finset.sum_le_sum fun i _ => by
        rw [← PMF.toOuterMeasure_map_apply]
        exact hproj i (w i) fun ke => abs_valMinAbs_le_half _

/-- **Acceptance at the paper's offsets**: with `T_i = √337·B_i` (`R_LNP22(1)` gives
`‖Π_i x‖ ≤ B_i`, and `ProjectionUpper` gives `‖R_i coef(Π_i x)‖ ≤ √337‖Π_i x‖` except with
probability `ε_i`), and `T`, `T_ρ` bounding `c x`, `c ρ` on the challenge support, an attempt does
not abort with probability at least `(1 − Σ_i ε_i) · Π_j (1 − 2^{−λ})/M_j`. -/
theorem attempt_accept_proj [NeZero q] (padD : PMF (Fin k → R))
    (chD : PMF (Chal R q d k N M K st.mi)) (lam : ℕ) (hrel : Rel Rg 1 st wt.x wt.mu)
    (εi : Fin K → ℝ≥0∞) (hproj : ∀ i, ProjectionUpper q (chD.map fun ch => ch.Ri i) (εi i))
    (T Tρ : ℝ) (hT : ∀ ch ∈ chD.support, inorm (liftCoef Rg (ch.c • wt.x)) ≤ T)
    (hTρ : ∀ ch ∈ chD.support, inorm (liftCoef Rg (ch.c • wt.ρ)) ≤ Tρ) :
    (1 - ∑ i, εi i) *
      ((∏ i, ENNReal.ofReal ((1 - (2⁻¹ : ℝ) ^ lam) / rejM (st.σi i) (Real.sqrt 337 * st.bound i) lam)) *
      ENNReal.ofReal ((1 - (2⁻¹ : ℝ) ^ lam) / rejM st.σ T lam) *
      ENNReal.ofReal ((1 - (2⁻¹ : ℝ) ^ lam) / rejM st.σρ Tρ lam)) ≤
    (attempt Rg st wt hσ hσρ hσi padD chD
      (fun i => ENNReal.ofReal (rejM (st.σi i) (Real.sqrt 337 * st.bound i) lam))
      (ENNReal.ofReal (rejM st.σ T lam)) (ENNReal.ofReal (rejM st.σρ Tρ lam))).toOuterMeasure
      {o | o.isSome} := by
  exact attempt_accept Rg st wt hσ hσρ hσi padD chD lam (fun i => Real.sqrt 337 * st.bound i) T Tρ _
    (offLong_le_proj Rg st wt chD hrel εi hproj T Tρ hT hTρ)

end Complete

end CALLA.LNP22
