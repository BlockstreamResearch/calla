import CALLA.Hyper.Lookup

/-! # `P_bal`, `P_inv` and `prop:ca-reduction` (`subsec:ca-protocol`, `app:ca-proofs`)

The hypercube `{0,1}^μ`, `μ = μ' + μ''`, is read as a matrix: the first `μ'` variables (the row
variables `T'`) select a row, the last `μ''` (the column variables `T''`) a column, so a point is
the binary expansion of its row followed by that of its column. `Z` is the digit matrix; `sgn`,
`ent`, `η` are row vectors and `ev`, `fp` column vectors.

* `Pbal = sgñ(T')·η̃(T')·ev~(T'')·z̃(T)` and
  `Pinv = eq(ξ, T')·sel'(T')·(η̃(T')·(2^{−μ''}ψ − fp~(T'')·z̃(T)) − 2^{−μ''}·ent~(T'))`;
* `hsum_Pbal`: `Σ_b Pbal(b) = Σ_{i,j} sgn_i η_i Z_{ij} ev_j`; `hsum_Pinv`: `Σ_b Pinv(b) =
  Σ_i eq(ξ, i) e_i` with `e_i = η_i (ψ − (Z fp)_i) − ent_i` at every row but the last (`errInv`);
* `reduction_complete` (`prop:ca-reduction` (i)) and the degree bounds (iii). -/

namespace CALLA.Hyper

open MvPolynomial Finset

variable {q : ℕ} {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] {μ' μ'' : ℕ}

/-! ## Rows and columns -/

/-- The row of a point: its first `μ'` coordinates. -/
def rowPt (b : Fin (μ' + μ'') → Bool) : Fin μ' → Bool := fun i => b (Fin.castAdd μ'' i)

/-- The column of a point: its last `μ''` coordinates. -/
def colPt (b : Fin (μ' + μ'') → Bool) : Fin μ'' → Bool := fun j => b (Fin.natAdd μ' j)

@[simp] theorem rowPt_append (r : Fin μ' → Bool) (c : Fin μ'' → Bool) :
    rowPt (Fin.append r c) = r := by
  funext i; simp [rowPt]

@[simp] theorem colPt_append (r : Fin μ' → Bool) (c : Fin μ'' → Bool) :
    colPt (Fin.append r c) = c := by
  funext j; simp [colPt]

/-- A polynomial in the row variables. -/
noncomputable def liftR (p : MvPolynomial (Fin μ') 𝔽) : MvPolynomial (Fin (μ' + μ'')) 𝔽 :=
  rename (Fin.castAdd μ'') p

/-- A polynomial in the column variables. -/
noncomputable def liftC (p : MvPolynomial (Fin μ'') 𝔽) : MvPolynomial (Fin (μ' + μ'')) 𝔽 :=
  rename (Fin.natAdd μ') p

theorem eval_liftR_pt (p : MvPolynomial (Fin μ') 𝔽) (b : Fin (μ' + μ'') → Bool) :
    eval (pt b) (liftR (μ'' := μ'') p) = eval (pt (rowPt b)) p := by
  rw [liftR, eval_rename]; rfl

theorem eval_liftC_pt (p : MvPolynomial (Fin μ'') 𝔽) (b : Fin (μ' + μ'') → Bool) :
    eval (pt b) (liftC (μ' := μ') p) = eval (pt (colPt b)) p := by
  rw [liftC, eval_rename]; rfl

/-- `Σ_b g(b) = Σ_{row} Σ_{column} g(row, column)`. -/
theorem hsum_split (g : MvPolynomial (Fin (μ' + μ'')) 𝔽) :
    hsum g = ∑ r : Fin μ' → Bool, ∑ c : Fin μ'' → Bool, eval (pt (Fin.append r c)) g := by
  rw [hsum, ← (Fin.appendEquiv μ' μ'').sum_comp, Fintype.sum_prod_type]
  rfl

/-- The multilinear extension of the digit matrix. -/
noncomputable def ztM (Z : (Fin μ' → Bool) → (Fin μ'' → Bool) → ZMod q) :
    MvPolynomial (Fin (μ' + μ'')) 𝔽 :=
  mle fun b => algebraMap (ZMod q) 𝔽 (Z (rowPt b) (colPt b))

theorem eval_ztM_pt (Z : (Fin μ' → Bool) → (Fin μ'' → Bool) → ZMod q) (r : Fin μ' → Bool)
    (c : Fin μ'' → Bool) :
    eval (pt (Fin.append r c)) (ztM (𝔽 := 𝔽) Z) = algebraMap (ZMod q) 𝔽 (Z r c) := by
  rw [ztM, eval_mle_pt, rowPt_append, colPt_append]

/-! ## The two terms -/

/-- `P_bal = sgñ(T')·η̃(T')·ev~(T'')·z̃(T', T'')` (`subsec:ca-protocol`). -/
noncomputable def Pbal (sgn η : (Fin μ' → Bool) → 𝔽) (ev : (Fin μ'' → Bool) → 𝔽)
    (Z : (Fin μ' → Bool) → (Fin μ'' → Bool) → ZMod q) : MvPolynomial (Fin (μ' + μ'')) 𝔽 :=
  liftR (mle sgn) * liftR (mle η) * liftC (mle ev) * ztM Z

/-- `2^{−μ''}`. -/
noncomputable def inv2 (𝔽 : Type) [Field 𝔽] (μ'' : ℕ) : 𝔽 := ((2 : 𝔽) ^ μ'')⁻¹

/-- `P_inv = eq(ξ, T')·sel'(T')·(η̃(T')·(2^{−μ''}ψ − fp~(T'')·z̃(T)) − 2^{−μ''}·ent~(T'))`
(`subsec:ca-protocol`), with `sel' = 1 − T'_1 ⋯ T'_{μ'}`. -/
noncomputable def Pinv (ξ : Fin μ' → 𝔽) (ψ : 𝔽) (η ent : (Fin μ' → Bool) → 𝔽)
    (fp : (Fin μ'' → Bool) → 𝔽) (Z : (Fin μ' → Bool) → (Fin μ'' → Bool) → ZMod q) :
    MvPolynomial (Fin (μ' + μ'')) 𝔽 :=
  liftR (eqMv ξ) * liftR (sel μ' 0) *
    (liftR (mle η) * (C (inv2 𝔽 μ'' * ψ) - liftC (mle fp) * ztM Z) - C (inv2 𝔽 μ'') * liftR (mle ent))

/-- The weight constraint of row `i`, `η_i (ψ − (Z fp)_i) − ent_i`, at every row but the last. -/
noncomputable def errInv (ψ : 𝔽) (η ent : (Fin μ' → Bool) → 𝔽) (fp : (Fin μ'' → Bool) → 𝔽)
    (Z : (Fin μ' → Bool) → (Fin μ'' → Bool) → ZMod q) (i : Fin μ' → Bool) : 𝔽 :=
  if IsMask 0 i then 0 else η i * (ψ - ∑ j, algebraMap (ZMod q) 𝔽 (Z i j) * fp j) - ent i

/-- **`Σ_b P_bal(b) = (sgn ∘ η)ᵀ Z ev`.** -/
theorem hsum_Pbal (sgn η : (Fin μ' → Bool) → 𝔽) (ev : (Fin μ'' → Bool) → 𝔽)
    (Z : (Fin μ' → Bool) → (Fin μ'' → Bool) → ZMod q) :
    hsum (Pbal sgn η ev Z) = ∑ i, ∑ j, sgn i * η i * algebraMap (ZMod q) 𝔽 (Z i j) * ev j := by
  rw [hsum_split]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [Pbal, map_mul, eval_liftR_pt, eval_liftC_pt, eval_ztM_pt, rowPt_append, colPt_append,
    eval_mle_pt]
  ring

/-- **`Σ_b P_inv(b) = Σ_i eq(ξ, i) e_i`**, `e_i` the weight constraint of row `i` and `0` at the
last row; the factor `2^{−μ''}` cancels the `2^{μ''}` columns (`2 ≠ 0` in `𝔽`). -/
theorem hsum_Pinv (h2 : (2 : 𝔽) ≠ 0) (ξ : Fin μ' → 𝔽) (ψ : 𝔽) (η ent : (Fin μ' → Bool) → 𝔽)
    (fp : (Fin μ'' → Bool) → 𝔽) (Z : (Fin μ' → Bool) → (Fin μ'' → Bool) → ZMod q) :
    hsum (Pinv ξ ψ η ent fp Z) = ∑ i, eqF ξ (pt i) * errInv ψ η ent fp Z i := by
  rw [hsum_split]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hcard : ((Fintype.card (Fin μ'' → Bool) : ℕ) : 𝔽) * inv2 𝔽 μ'' = 1 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, inv2,
      mul_inv_cancel₀ (pow_ne_zero _ h2)]
  simp only [Pinv, map_mul, map_sub, eval_C, eval_liftR_pt, eval_liftC_pt, eval_ztM_pt,
    rowPt_append, colPt_append, eval_mle_pt, eval_eqMv, eval_sel_pt]
  rw [← Finset.mul_sum]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold errInv
  split_ifs with hm
  · simp
  · have hs : ∑ c : Fin μ'' → Bool, η r * (fp c * algebraMap (ZMod q) 𝔽 (Z r c)) =
        η r * ∑ j, algebraMap (ZMod q) 𝔽 (Z r j) * fp j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hs]
    linear_combination (eqF ξ (pt r) * (η r * ψ - ent r)) * hcard

/-- **`prop:ca-reduction` (i)**: with the weight constraints at every row but the last and the
scalar balance, `Σ_b (λ_bal P_bal + λ_inv P_inv)(b) = 0`. -/
theorem reduction_complete (h2 : (2 : 𝔽) ≠ 0) (ξ : Fin μ' → 𝔽) (ψ : 𝔽)
    (sgn η ent : (Fin μ' → Bool) → 𝔽) (ev fp : (Fin μ'' → Bool) → 𝔽)
    (Z : (Fin μ' → Bool) → (Fin μ'' → Bool) → ZMod q) (hinv : ∀ i, errInv ψ η ent fp Z i = 0)
    (hbal : ∑ i, ∑ j, sgn i * η i * algebraMap (ZMod q) 𝔽 (Z i j) * ev j = 0) (lb li : 𝔽) :
    hsum (C lb * Pbal sgn η ev Z + C li * Pinv ξ ψ η ent fp Z) = 0 := by
  rw [hsum_add, hsum_C_mul, hsum_C_mul, hsum_Pbal, hsum_Pinv h2, hbal]
  simp [hinv]

/-! ## Degrees (`prop:ca-reduction` (iii)) -/

theorem degreeOf_rename_other {σ τ : Type} [DecidableEq τ] {f : σ → τ} (hf : Function.Injective f) {v : τ}
    (hv : ∀ s, f s ≠ v) (p : MvPolynomial σ 𝔽) : degreeOf v (rename f p) = 0 := by
  classical
  rw [degreeOf_def, degrees_rename_of_injective hf, Multiset.count_eq_zero]
  intro h
  obtain ⟨s, -, hs⟩ := Multiset.mem_map.mp h
  exact hv s hs

theorem castAdd_ne_natAdd (i : Fin μ') (j : Fin μ'') : Fin.castAdd μ'' i ≠ Fin.natAdd μ' j := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

theorem degreeOf_liftR_row (p : MvPolynomial (Fin μ') 𝔽) (i : Fin μ') :
    degreeOf (Fin.castAdd μ'' i) (liftR (μ'' := μ'') p) = degreeOf i p :=
  degreeOf_rename_of_injective (Fin.castAdd_injective _ _) i

theorem degreeOf_liftR_col (p : MvPolynomial (Fin μ') 𝔽) (j : Fin μ'') :
    degreeOf (Fin.natAdd μ' j) (liftR (μ'' := μ'') p) = 0 :=
  degreeOf_rename_other (Fin.castAdd_injective _ _) (fun i => castAdd_ne_natAdd i j) p

theorem degreeOf_liftC_col (p : MvPolynomial (Fin μ'') 𝔽) (j : Fin μ'') :
    degreeOf (Fin.natAdd μ' j) (liftC (μ' := μ') p) = degreeOf j p :=
  degreeOf_rename_of_injective (Fin.natAdd_injective _ _) j

theorem degreeOf_liftC_row (p : MvPolynomial (Fin μ'') 𝔽) (i : Fin μ') :
    degreeOf (Fin.castAdd μ'' i) (liftC (μ' := μ') p) = 0 :=
  degreeOf_rename_other (Fin.natAdd_injective _ _) (fun j h => castAdd_ne_natAdd i j h.symm) p

/-- `P_bal` has degree at most `4` (in fact `3`) in every row variable. -/
theorem degreeOf_Pbal_row (sgn η : (Fin μ' → Bool) → 𝔽) (ev : (Fin μ'' → Bool) → 𝔽)
    (Z : (Fin μ' → Bool) → (Fin μ'' → Bool) → ZMod q) (i : Fin μ') :
    degreeOf (Fin.castAdd μ'' i) (Pbal sgn η ev Z) ≤ 4 := by
  unfold Pbal
  set v := Fin.castAdd μ'' i with hv
  have m1 := degreeOf_mul_le v (liftR (mle sgn) * liftR (mle η) * liftC (mle ev)) (ztM (𝔽 := 𝔽) Z)
  have m2 := degreeOf_mul_le v (liftR (μ'' := μ'') (mle sgn) * liftR (mle η)) (liftC (mle ev))
  have m3 := degreeOf_mul_le v (liftR (μ'' := μ'') (mle sgn)) (liftR (mle η))
  have a1 := degreeOf_liftR_row (μ'' := μ'') (mle sgn) i
  have a2 := degreeOf_liftR_row (μ'' := μ'') (mle η) i
  have a3 := degreeOf_liftC_row (μ' := μ') (mle ev) i
  have b1 := degreeOf_mle_le sgn i
  have b2 := degreeOf_mle_le η i
  have b4 := degreeOf_mle_le (fun b => algebraMap (ZMod q) 𝔽 (Z (rowPt b) (colPt b))) v
  rw [← ztM] at b4
  rw [← hv] at a1 a2 a3
  omega

/-- `P_bal` has degree at most `2` in every column variable. -/
theorem degreeOf_Pbal_col (sgn η : (Fin μ' → Bool) → 𝔽) (ev : (Fin μ'' → Bool) → 𝔽)
    (Z : (Fin μ' → Bool) → (Fin μ'' → Bool) → ZMod q) (j : Fin μ'') :
    degreeOf (Fin.natAdd μ' j) (Pbal sgn η ev Z) ≤ 2 := by
  unfold Pbal
  set v := Fin.natAdd μ' j with hv
  have m1 := degreeOf_mul_le v (liftR (mle sgn) * liftR (mle η) * liftC (mle ev)) (ztM (𝔽 := 𝔽) Z)
  have m2 := degreeOf_mul_le v (liftR (μ'' := μ'') (mle sgn) * liftR (mle η)) (liftC (mle ev))
  have m3 := degreeOf_mul_le v (liftR (μ'' := μ'') (mle sgn)) (liftR (mle η))
  have a1 := degreeOf_liftR_col (μ'' := μ'') (mle sgn) j
  have a2 := degreeOf_liftR_col (μ'' := μ'') (mle η) j
  have a3 := degreeOf_liftC_col (μ' := μ') (mle ev) j
  have b3 := degreeOf_mle_le ev j
  have b4 := degreeOf_mle_le (fun b => algebraMap (ZMod q) 𝔽 (Z (rowPt b) (colPt b))) v
  rw [← ztM] at b4
  rw [← hv] at a1 a2 a3
  omega

/-- `P_inv` has degree at most `4` in every row variable. -/
theorem degreeOf_Pinv_row (ξ : Fin μ' → 𝔽) (ψ : 𝔽) (η ent : (Fin μ' → Bool) → 𝔽)
    (fp : (Fin μ'' → Bool) → 𝔽) (Z : (Fin μ' → Bool) → (Fin μ'' → Bool) → ZMod q) (i : Fin μ') :
    degreeOf (Fin.castAdd μ'' i) (Pinv ξ ψ η ent fp Z) ≤ 4 := by
  unfold Pinv
  set v := Fin.castAdd μ'' i with hv
  set E : MvPolynomial (Fin (μ' + μ'')) 𝔽 := liftR (eqMv ξ) with hE
  set S : MvPolynomial (Fin (μ' + μ'')) 𝔽 := liftR (sel μ' 0) with hS
  set Hη : MvPolynomial (Fin (μ' + μ'')) 𝔽 := liftR (mle η) with hHη
  set Hf : MvPolynomial (Fin (μ' + μ'')) 𝔽 := liftC (mle fp) with hHf
  set Zt : MvPolynomial (Fin (μ' + μ'')) 𝔽 := ztM Z with hZt
  set He : MvPolynomial (Fin (μ' + μ'')) 𝔽 := liftR (mle ent) with hHe
  have m1 := degreeOf_mul_le v (E * S) (Hη * (C (inv2 𝔽 μ'' * ψ) - Hf * Zt) - C (inv2 𝔽 μ'') * He)
  have m2 := degreeOf_mul_le v E S
  have s1 := degreeOf_sub_le v (Hη * (C (inv2 𝔽 μ'' * ψ) - Hf * Zt)) (C (inv2 𝔽 μ'') * He)
  have m3 := degreeOf_mul_le v Hη (C (inv2 𝔽 μ'' * ψ) - Hf * Zt)
  have s2 := degreeOf_sub_le v (C (inv2 𝔽 μ'' * ψ)) (Hf * Zt)
  have m4 := degreeOf_mul_le v Hf Zt
  have c1 := degreeOf_C_mul_le He v (inv2 𝔽 μ'')
  have c2 : degreeOf v (C (inv2 𝔽 μ'' * ψ) : MvPolynomial (Fin (μ' + μ'')) 𝔽) = 0 := degreeOf_C _ _
  have a1 : degreeOf v E ≤ 1 := by rw [hv, hE, degreeOf_liftR_row]; exact degreeOf_eqMv_le ξ i
  have a2 : degreeOf v S ≤ 1 := by rw [hv, hS, degreeOf_liftR_row]; exact degreeOf_sel_le i
  have a3 : degreeOf v Hη ≤ 1 := by rw [hv, hHη, degreeOf_liftR_row]; exact degreeOf_mle_le η i
  have a4 : degreeOf v Hf = 0 := by rw [hv, hHf]; exact degreeOf_liftC_row _ i
  have a5 : degreeOf v Zt ≤ 1 := by rw [hZt]; exact degreeOf_mle_le _ v
  have a6 : degreeOf v He ≤ 1 := by rw [hv, hHe, degreeOf_liftR_row]; exact degreeOf_mle_le ent i
  omega

/-- `P_inv` has degree at most `2` in every column variable. -/
theorem degreeOf_Pinv_col (ξ : Fin μ' → 𝔽) (ψ : 𝔽) (η ent : (Fin μ' → Bool) → 𝔽)
    (fp : (Fin μ'' → Bool) → 𝔽) (Z : (Fin μ' → Bool) → (Fin μ'' → Bool) → ZMod q) (j : Fin μ'') :
    degreeOf (Fin.natAdd μ' j) (Pinv ξ ψ η ent fp Z) ≤ 2 := by
  unfold Pinv
  set v := Fin.natAdd μ' j with hv
  set E : MvPolynomial (Fin (μ' + μ'')) 𝔽 := liftR (eqMv ξ) with hE
  set S : MvPolynomial (Fin (μ' + μ'')) 𝔽 := liftR (sel μ' 0) with hS
  set Hη : MvPolynomial (Fin (μ' + μ'')) 𝔽 := liftR (mle η) with hHη
  set Hf : MvPolynomial (Fin (μ' + μ'')) 𝔽 := liftC (mle fp) with hHf
  set Zt : MvPolynomial (Fin (μ' + μ'')) 𝔽 := ztM Z with hZt
  set He : MvPolynomial (Fin (μ' + μ'')) 𝔽 := liftR (mle ent) with hHe
  have m1 := degreeOf_mul_le v (E * S) (Hη * (C (inv2 𝔽 μ'' * ψ) - Hf * Zt) - C (inv2 𝔽 μ'') * He)
  have m2 := degreeOf_mul_le v E S
  have s1 := degreeOf_sub_le v (Hη * (C (inv2 𝔽 μ'' * ψ) - Hf * Zt)) (C (inv2 𝔽 μ'') * He)
  have m3 := degreeOf_mul_le v Hη (C (inv2 𝔽 μ'' * ψ) - Hf * Zt)
  have s2 := degreeOf_sub_le v (C (inv2 𝔽 μ'' * ψ)) (Hf * Zt)
  have m4 := degreeOf_mul_le v Hf Zt
  have c1 := degreeOf_C_mul_le He v (inv2 𝔽 μ'')
  have c2 : degreeOf v (C (inv2 𝔽 μ'' * ψ) : MvPolynomial (Fin (μ' + μ'')) 𝔽) = 0 := degreeOf_C _ _
  have a1 : degreeOf v E = 0 := by rw [hv, hE]; exact degreeOf_liftR_col _ j
  have a2 : degreeOf v S = 0 := by rw [hv, hS]; exact degreeOf_liftR_col _ j
  have a3 : degreeOf v Hη = 0 := by rw [hv, hHη]; exact degreeOf_liftR_col _ j
  have a4 : degreeOf v Hf ≤ 1 := by rw [hv, hHf, degreeOf_liftC_col]; exact degreeOf_mle_le fp j
  have a5 : degreeOf v Zt ≤ 1 := by rw [hZt]; exact degreeOf_mle_le _ v
  have a6 : degreeOf v He = 0 := by rw [hv, hHe]; exact degreeOf_liftR_col _ j
  omega

/-! ## `prop:ca-reduction` (ii) -/

/-- The case split of `prop:ca-reduction` (ii): if `Σ_b Q(b) ≠ H`, or a weight constraint or the
scalar balance fails, and the sum of `Q + λ_bal P_bal + λ_inv P_inv` is `H`, then either a weight
constraint fails while `Σ_b P_inv(b) = 0` (the `ξ_inv`-event), or the two sums are not both zero
and `(λ_bal, λ_inv)` is a root of a nonzero affine form (the `λ`-event). -/
theorem reduction_cases (ξ : Fin μ' → 𝔽) (ψ : 𝔽) (sgn η ent : (Fin μ' → Bool) → 𝔽)
    (ev fp : (Fin μ'' → Bool) → 𝔽) (Z : (Fin μ' → Bool) → (Fin μ'' → Bool) → ZMod q)
    (SQ H : 𝔽) (l : Fin 2 → 𝔽)
    (h : SQ ≠ H ∨ (∃ i, errInv ψ η ent fp Z i ≠ 0) ∨ hsum (Pbal sgn η ev Z) ≠ 0)
    (hacc : SQ + l 0 * hsum (Pbal sgn η ev Z) + l 1 * hsum (Pinv ξ ψ η ent fp Z) = H) :
    ((∃ i, errInv ψ η ent fp Z i ≠ 0) ∧ hsum (Pinv ξ ψ η ent fp Z) = 0) ∨
      ((hsum (Pbal sgn η ev Z) ≠ 0 ∨ hsum (Pinv ξ ψ η ent fp Z) ≠ 0) ∧
        l 0 * hsum (Pbal sgn η ev Z) + l 1 * hsum (Pinv ξ ψ η ent fp Z) = H - SQ) := by
  rcases em (hsum (Pbal sgn η ev Z) = 0 ∧ hsum (Pinv ξ ψ η ent fp Z) = 0) with hz | hz
  · left
    rw [hz.1, hz.2, mul_zero, mul_zero, add_zero, add_zero] at hacc
    rcases h with h | h | h
    · exact absurd hacc h
    · exact ⟨h, hz.2⟩
    · exact absurd hz.1 h
  · right
    exact ⟨not_and_or.mp hz, by linear_combination hacc⟩

section Bounds

variable [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽]

open OracleComp ENNReal

/-- **The `ξ_inv`-bound** (`prop:ca-reduction` (ii)): if a weight constraint fails at some row but
the last, `Σ_b P_inv(b) = 0` with probability at most `μ'/#𝔽` over `ξ_inv`, for any `η`. -/
theorem prob_badXiInv_le (h2 : (2 : 𝔽) ≠ 0) (ψ : 𝔽) (η ent : (Fin μ' → Bool) → 𝔽)
    (fp : (Fin μ'' → Bool) → 𝔽) (Z : (Fin μ' → Bool) → (Fin μ'' → Bool) → ZMod q)
    (h : ∃ i, errInv ψ η ent fp Z i ≠ 0) :
    Pr[fun ξ => hsum (Pinv ξ ψ η ent fp Z) = 0 | $ᵗ (Fin μ' → 𝔽)] ≤
      (μ' : ℝ≥0∞) / Fintype.card 𝔽 := by
  simp only [hsum_Pinv h2]
  exact zeroCheck_prob _ h

omit [Algebra (ZMod q) 𝔽] in
/-- **The `λ`-bound** (`prop:ca-reduction` (ii)): a nonzero affine form in uniform
`(λ_bal, λ_inv)` takes a given value with probability at most `1/#𝔽`. -/
theorem prob_lin2_le (A B c : 𝔽) (h : A ≠ 0 ∨ B ≠ 0) :
    Pr[fun l : Fin 2 → 𝔽 => l 0 * A + l 1 * B = c | $ᵗ (Fin 2 → 𝔽)] ≤ 1 / Fintype.card 𝔽 := by
  classical
  have hcard : #{l : Fin 2 → 𝔽 | l 0 * A + l 1 * B = c} ≤ Fintype.card 𝔽 := by
    have hext : ∀ l l' : Fin 2 → 𝔽, l 0 = l' 0 → l 1 = l' 1 → l = l' := fun l l' h0 h1 =>
      funext fun t => by fin_cases t <;> assumption
    rcases h with hA | hB
    · refine (Finset.card_le_card_of_injOn (fun l => l 1) (fun _ _ => Finset.mem_univ _)
        fun l hl l' hl' h1 => hext l l' ?_ h1).trans (by simp)
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hl hl'
      exact mul_right_cancel₀ hA (by linear_combination hl - hl' - B * h1)
    · refine (Finset.card_le_card_of_injOn (fun l => l 0) (fun _ _ => Finset.mem_univ _)
        fun l hl l' hl' h0 => hext l l' h0 ?_).trans (by simp)
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hl hl'
      exact mul_right_cancel₀ hB (by linear_combination hl - hl' - A * h0)
  have := prob_le_of_card (𝔽 := 𝔽) (μ := 2)
    (p := fun l : Fin 2 → 𝔽 => l 0 * A + l 1 * B = c) 1 (by
      rw [one_mul, pow_two]; exact Nat.mul_le_mul_right _ hcard)
  simpa using this

omit [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽] [Algebra (ZMod q) 𝔽] [Field 𝔽] in
/-- The two bounds of `prop:ca-reduction` (ii) add up to `(μ' + 1)/#𝔽`. -/
theorem reduction_err (𝔽 : Type) [Fintype 𝔽] :
    (μ' : ℝ≥0∞) / Fintype.card 𝔽 + 1 / Fintype.card 𝔽 = ((μ' + 1 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 := by
  rw [ENNReal.div_add_div_same]; push_cast; rfl

end Bounds

end CALLA.Hyper
