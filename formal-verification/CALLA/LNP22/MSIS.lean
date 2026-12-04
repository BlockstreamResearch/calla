import CALLA.LNP22.Soundness

/-! # LNP22: the MSIS branch and the summary of extraction (`thm:lnp22`)

A tree's opening depends on its last responses, so the bad sets are evaluated on the opening
`O = T'.opening` of a first tree `T'` with the same `t_A`. The probability bounds of
`Probability.lean` apply only if `T'` does not depend on the challenges of `T` (for instance, `T'`
extracted from the first message alone); `rel_or_msis` does not require this (it also holds for
`T' = T`), and providing it is the task of the extractor, which is not formalized. Two kernel
vectors of `[A ‖ A_ρ]` appear:

* `T.ker = (c₁-c₀)(z₂-z₀) - (c₂-c₀)(z₁-z₀)` (`Extraction.lean`), zero iff the three responses of `T`
  have a common mask;
* `ker2 T T' = (c₁-c₀)(z'₁-z'₀) - (c'₁-c'₀)(z₁-z₀) = (c'₁-c'₀) · diffKer`, zero iff `T`'s opening
  is `O` (`ker2_eq`).

Both have norms at most `4 η β` (for `z`) and `4 η β_ρ` (for `z_ρ`) when the verifier's norm checks
pass (`β = σ √(2md)`, `β_ρ = σ_ρ √(2rd)`) and every challenge difference `c` satisfies
`‖c v‖ ≤ η ‖v‖` (`ShortMul`, an assumption on the challenge set).

`rel_or_msis` sums up: for two accepting trees with the same `t_A`, outside the bad sets of `T`'s
challenges, `O` is a witness of `R_LNP22(γ)` or one of the two kernel vectors is a nonzero MSIS
solution of these norms. -/

open Matrix

namespace CALLA.LNP22

/-! ## Centered norms -/

/-- **The triangle inequality for the centred lift**: `|lift(a − b)| ≤ |lift a| + |lift b|`. -/
theorem natAbs_valMinAbs_sub_le {q : ℕ} (a b : ZMod q) :
    (a - b).valMinAbs.natAbs ≤ a.valMinAbs.natAbs + b.valMinAbs.natAbs := by
  rw [sub_eq_add_neg]
  refine (ZMod.natAbs_valMinAbs_add_le a (-b)).trans ?_
  rw [← ZMod.natAbs_valMinAbs_neg b]
  exact Int.natAbs_add_le _ _

theorem sq_valMinAbs_sub_le {q : ℕ} (a b : ZMod q) :
    (((a - b).valMinAbs : ℤ) : ℝ) ^ 2 ≤
      2 * ((a.valMinAbs : ℤ) : ℝ) ^ 2 + 2 * ((b.valMinAbs : ℤ) : ℝ) ^ 2 := by
  have h := natAbs_valMinAbs_sub_le a b
  have hc : (((a - b).valMinAbs).natAbs : ℝ) ≤ (a.valMinAbs).natAbs + (b.valMinAbs).natAbs := by
    exact_mod_cast h
  have hsq : ∀ z : ℤ, ((z : ℝ)) ^ 2 = ((z.natAbs : ℕ) : ℝ) ^ 2 := fun z => by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [hsq, hsq a.valMinAbs, hsq b.valMinAbs]
  have h0 : (0 : ℝ) ≤ ((a - b).valMinAbs).natAbs := Nat.cast_nonneg _
  nlinarith [mul_le_mul hc hc h0 (by positivity),
    sq_nonneg (((a.valMinAbs).natAbs : ℝ) - (b.valMinAbs).natAbs)]

variable {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M K : ℕ}

/-- The `ℓ₂` norm of one element of `R`, coefficients lifted to `(-q/2, q/2]`. -/
noncomputable def rnorm (v : R) : ℝ :=
  Real.sqrt (∑ e, ((ZMod.valMinAbs (n := q) (Rg.coef v e) : ℤ) : ℝ) ^ 2)

/-- Multiplication by `c` scales norms by at most `η`. -/
def ShortMul (η : ℝ) (c : R) : Prop := ∀ v, rnorm Rg (c * v) ≤ η * rnorm Rg v

theorem cnorm_eq_sqrt {ι : Type} [Fintype ι] (v : ι → R) :
    cnorm Rg v = Real.sqrt (∑ i, rnorm Rg (v i) ^ 2) := by
  simp only [cnorm, rnorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

theorem cnorm_smul_le {ι : Type} [Fintype ι] {η : ℝ} (hη : 0 ≤ η) {c : R}
    (hc : ShortMul Rg η c) (v : ι → R) : cnorm Rg (c • v) ≤ η * cnorm Rg v := by
  rw [cnorm_eq_sqrt, cnorm_eq_sqrt, ← Real.sqrt_sq hη, ← Real.sqrt_mul (sq_nonneg η),
    Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hc (v i)) 2

theorem cnorm_sub_le {ι : Type} [Fintype ι] {a : ℝ} {u w : ι → R} (hu : cnorm Rg u ≤ a)
    (hw : cnorm Rg w ≤ a) : cnorm Rg (u - w) ≤ 2 * a := by
  have ha : 0 ≤ a := (Real.sqrt_nonneg _).trans hu
  have hsq : ∀ v : ι → R,
      cnorm Rg v ^ 2 = ∑ i, ∑ e, ((ZMod.valMinAbs (n := q) (Rg.coef (v i) e) : ℤ) : ℝ) ^ 2 :=
    fun v => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hu2 : cnorm Rg u ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu 2
  have hw2 : cnorm Rg w ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hw 2
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * a)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ∑ e, ((ZMod.valMinAbs (n := q) (Rg.coef ((u - w) i) e) : ℤ) : ℝ) ^ 2
      ≤ ∑ i, ∑ e, (2 * ((ZMod.valMinAbs (n := q) (Rg.coef (u i) e) : ℤ) : ℝ) ^ 2 +
          2 * ((ZMod.valMinAbs (n := q) (Rg.coef (w i) e) : ℤ) : ℝ) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun e _ => by
          simp only [Pi.sub_apply, map_sub]
          exact sq_valMinAbs_sub_le _ _
    _ = 2 * cnorm Rg u ^ 2 + 2 * cnorm Rg w ^ 2 := by
        simp only [hsq, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (2 * a) ^ 2 := by nlinarith [hu2, hw2]

/-- `‖a (u - u') - b (w - w')‖ ≤ 4 η β` for `a, b` with `ShortMul η` and `u, u', w, w'` of norms
at most `β`. -/
theorem cnorm_cross_le {ι : Type} [Fintype ι] {η β : ℝ} (hη : 0 ≤ η) {a b : R}
    (ha : ShortMul Rg η a) (hb : ShortMul Rg η b) {u u' w w' : ι → R} (hu : cnorm Rg u ≤ β)
    (hu' : cnorm Rg u' ≤ β) (hw : cnorm Rg w ≤ β) (hw' : cnorm Rg w' ≤ β) :
    cnorm Rg (a • (u - u') - b • (w - w')) ≤ 4 * η * β := by
  have h1 := (cnorm_smul_le Rg hη ha _).trans
    (mul_le_mul_of_nonneg_left (cnorm_sub_le Rg hu hu') hη)
  have h2 := (cnorm_smul_le Rg hη hb _).trans
    (mul_le_mul_of_nonneg_left (cnorm_sub_le Rg hw hw') hη)
  calc _ ≤ 2 * (η * (2 * β)) := cnorm_sub_le Rg h1 h2
    _ = 4 * η * β := by ring

/-! ## The two kernel vectors -/

namespace Tree

variable {st : Stmt R d κ m r n s k N M K}

/-- The opening `(x̄, ρ̄)` of `t_A` extracted from a tree. -/
noncomputable def opening (T : Tree R q d κ m r n s k N M K st.mi) : Opening R m r :=
  ⟨T.xbar, T.ρbar⟩

/-- The kernel vector of two trees: `(c₁-c₀)(z'₁-z'₀) - (c'₁-c'₀)(z₁-z₀)` (and its `ρ` part). -/
def ker2 (T T' : Tree R q d κ m r n s k N M K st.mi) : (Fin m → R) × (Fin r → R) :=
  ((T.c 1 - T.c 0) • (T'.z 1 - T'.z 0) - (T'.c 1 - T'.c 0) • (T.z 1 - T.z 0),
    (T.c 1 - T.c 0) • (T'.zρ 1 - T'.zρ 0) - (T'.c 1 - T'.c 0) • (T.zρ 1 - T.zρ 0))

variable {T T' : Tree R q d κ m r n s k N M K st.mi}

omit [NeZero d] [Algebra (ZMod q) R] in
theorem ker2_eq (h01' : IsUnit (T'.c 1 - T'.c 0)) :
    ker2 T T' = (T'.c 1 - T'.c 0) • T.diffKer T'.opening := by
  refine Prod.ext ?_ ?_
  · simp only [ker2, diffKer, opening, Prod.smul_fst]
    conv_rhs => rw [smul_sub, smul_comm (T'.c 1 - T'.c 0) (T.c 1 - T.c 0), smul_xbar h01']
  · simp only [ker2, diffKer, opening, Prod.smul_snd]
    conv_rhs => rw [smul_sub, smul_comm (T'.c 1 - T'.c 0) (T.c 1 - T.c 0), smul_ρbar h01']

theorem ker2_mem (hT : T.Accepts Rg) (hT' : T'.Accepts Rg) (hA : T'.tA = T.tA)
    (h01' : IsUnit (T'.c 1 - T'.c 0)) :
    st.pp.A *ᵥ (ker2 T T').1 + st.pp.Aρ *ᵥ (ker2 T T').2 = 0 := by
  have hO : T.tA = st.pp.A *ᵥ T'.opening.x + st.pp.Aρ *ᵥ T'.opening.ρ := by
    rw [← hA]; exact opening_eq hT' h01'
  rw [ker2_eq h01', Prod.smul_fst, Prod.smul_snd, mulVec_smul, mulVec_smul, ← smul_add,
    diffKer_mem hT hO, smul_zero]

omit [NeZero d] [Algebra (ZMod q) R] in
theorem ker2_eq_zero_iff (h01' : IsUnit (T'.c 1 - T'.c 0)) :
    ker2 T T' = 0 ↔ T.diffKer T'.opening = 0 := by
  rw [ker2_eq h01', h01'.smul_eq_zero]

/-- **Norms of the first kernel vector.** -/
theorem cnorm_ker_le {η : ℝ} (hη : 0 ≤ η) (hN : ∀ i, normsOK Rg st (T.tr i))
    (hs : ∀ i j, ShortMul Rg η (T.c i - T.c j)) :
    cnorm Rg T.ker.1 ≤ 4 * η * (st.σ * Real.sqrt (2 * m * d)) ∧
      cnorm Rg T.ker.2 ≤ 4 * η * (st.σρ * Real.sqrt (2 * r * d)) :=
  ⟨cnorm_cross_le Rg hη (hs 1 0) (hs 2 0) (hN 2).2.1 (hN 0).2.1 (hN 1).2.1 (hN 0).2.1,
    cnorm_cross_le Rg hη (hs 1 0) (hs 2 0) (hN 2).2.2 (hN 0).2.2 (hN 1).2.2 (hN 0).2.2⟩

/-- **Norms of the second kernel vector.** -/
theorem cnorm_ker2_le {η : ℝ} (hη : 0 ≤ η) (hN : ∀ i, normsOK Rg st (T.tr i))
    (hN' : ∀ i, normsOK Rg st (T'.tr i)) (hs : ShortMul Rg η (T.c 1 - T.c 0))
    (hs' : ShortMul Rg η (T'.c 1 - T'.c 0)) :
    cnorm Rg (ker2 T T').1 ≤ 4 * η * (st.σ * Real.sqrt (2 * m * d)) ∧
      cnorm Rg (ker2 T T').2 ≤ 4 * η * (st.σρ * Real.sqrt (2 * r * d)) :=
  ⟨cnorm_cross_le Rg hη hs hs' (hN' 1).2.1 (hN' 0).2.1 (hN 1).2.1 (hN 0).2.1,
    cnorm_cross_le Rg hη hs hs' (hN' 1).2.2 (hN' 0).2.2 (hN 1).2.2 (hN 0).2.2⟩

/-! ## Summary -/

/-- **Extraction from two trees (scope A of `thm:lnp22`).** Two accepting trees with the same
`t_A`, norms checked, self-conjugate challenges with invertible differences in `T`, and challenge
differences with `ShortMul η`. The first tree `T'` fixes the opening `O = T'.opening`, on which the
bad sets of `T`'s challenges are evaluated (their probability bounds need `T'` independent of
`T`'s challenges, which this statement does not express). If no challenge of `T` is bad, then `O`
is a witness of
`R_LNP22(γ)`, or a nonzero kernel vector of `[A ‖ A_ρ]` with norms at most `4 η σ √(2md)` and
`4 η σ_ρ √(2rd)` exists (an MSIS solution). -/
theorem rel_or_msis [NeZero q] (γ : ℝ) {η : ℝ} (hη : 0 ≤ η) (hT : T.Accepts Rg)
    (hT' : T'.Accepts Rg) (hA : T'.tA = T.tA) (hN : ∀ i, normsOK Rg st (T.tr i))
    (hN' : ∀ i, normsOK Rg st (T'.tr i)) (h01 : IsUnit (T.c 1 - T.c 0))
    (h02 : IsUnit (T.c 2 - T.c 0)) (h12 : IsUnit (T.c 2 - T.c 1))
    (h01' : IsUnit (T'.c 1 - T'.c 0)) (hc : ∀ i, Rg.star (T.c i) = T.c i)
    (hs : ∀ i j, ShortMul Rg η (T.c i - T.c j)) (hs' : ShortMul Rg η (T'.c 1 - T'.c 0))
    (hR : ¬ RBad Rg st T'.opening T.tB γ T.Ri)
    (hψ : ¬ ψBad Rg st T'.opening T.tB T.tp T.Ri T.zs T.ψ)
    (hϑ : ¬ ϑBad Rg st T'.opening T.tB T.tp T.Ri T.zs T.ψ T.phat T.ϑ) :
    Rel Rg γ st T'.opening.x (mOf st T'.opening T.tB ∘ Sum.inl) ∨
      ∃ u : (Fin m → R) × (Fin r → R), u ≠ 0 ∧ st.pp.A *ᵥ u.1 + st.pp.Aρ *ᵥ u.2 = 0 ∧
        cnorm Rg u.1 ≤ 4 * η * (st.σ * Real.sqrt (2 * m * d)) ∧
        cnorm Rg u.2 ≤ 4 * η * (st.σρ * Real.sqrt (2 * r * d)) := by
  by_cases hk : T.ker = 0
  · by_cases hd : T.diffKer T'.opening = 0
    · exact Or.inl (rel_of_tree γ hT (hN 0) h01 h02 h12 hc hk hd hR hψ hϑ)
    · exact Or.inr ⟨ker2 T T', fun h => hd ((ker2_eq_zero_iff h01').mp h),
        ker2_mem Rg hT hT' hA h01', cnorm_ker2_le Rg hη hN hN' (hs 1 0) hs'⟩
  · exact Or.inr ⟨T.ker, hk, ker_mem hT, cnorm_ker_le Rg hη hN hs⟩

end Tree

end CALLA.LNP22
