import CALLA.Hyper.CA.KS
import CALLA.Hyper.ZK
import CALLA.Hyper.MaskedEval

/-! # Facts for the zero-knowledge of the CA protocol

The parameter-free part of the law of the honest CA messages (`app:ca-security`, zero-knowledge):
- `QcaQ`, `Q_CA` without the mask, whose sum is the batched claim with the lookups, the weights and
  the balance (`hsum_QcaQ`);
- the last-row weight `η_L` enters `v_η = η̃(ζ')` affinely with the slope `Π_j ζ'_j`
  (`eval_mle_etaHon`), which is nonzero at a good `ζ` (`prod_rowF_ne_zero`), so `v_η` is uniform
  (`uniform_map_affine`). -/

namespace CALLA.Hyper

open ENNReal LNP22 MvPolynomial Matrix CALLA.Arith

/-! ## `Q_CA` without the mask -/

section Poly

variable {q : ℕ} [Fact q.Prime] {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] {μ' μ'' κ N J : ℕ}
  (L : Layout (μ' + μ'') κ N) (𝒯 : Finset (ZMod q)) (α₀ : ZMod q) (z : Fin N → ZMod q)
  (r : (Fin κ → Bool) → ZMod q) (φ : Fin J → Fin N → ZMod q → 𝔽) (H : Fin J → 𝔽)
  (sgn ent η : (Fin μ' → Bool) → 𝔽) (ev fp : (Fin μ'' → Bool) → 𝔽) (ψ : 𝔽)

/-- **`Q_CA` without the mask**: `Q + λ_bal P_bal + λ_inv P_inv`. -/
noncomputable def QcaQ (lam : Fin J → 𝔽) (ξ : Fin (μ' + μ'') → 𝔽) (ξinv : Fin μ' → 𝔽)
    (l : Fin 2 → 𝔽) : MvPolynomial (Fin (μ' + μ'')) 𝔽 :=
  lookQ L 𝒯 α₀ z r (batchφ lam φ) ξ + C (l 0) * Pbal sgn η ev (Zof L z r α₀) +
    C (l 1) * Pinv ξinv ψ η ent fp (Zof L z r α₀)

theorem Qca_eq_QcaQ (g₀ : 𝔽) (gs : Fin (μ' + μ'') → Fin (𝒯.card + 2) → 𝔽) (lam : Fin J → 𝔽)
    (ξ : Fin (μ' + μ'') → 𝔽) (ε : 𝔽) (ξinv : Fin μ' → 𝔽) (l : Fin 2 → 𝔽) :
    Qca L 𝒯 α₀ z r φ g₀ gs sgn ent η ev fp ψ lam ξ ε ξinv l =
      QcaQ L 𝒯 α₀ z r φ sgn ent η ev fp ψ lam ξ ξinv l + C ε * libra g₀ gs := by
  simp only [Qca, Qε, QcaQ]
  ring

theorem degreeOf_QcaQ_le (h𝒯 : 2 ≤ 𝒯.card) (lam : Fin J → 𝔽) (ξ : Fin (μ' + μ'') → 𝔽)
    (ξinv : Fin μ' → 𝔽) (l : Fin 2 → 𝔽) (i : Fin (μ' + μ'')) :
    degreeOf i (QcaQ L 𝒯 α₀ z r φ sgn ent η ev fp ψ lam ξ ξinv l) ≤ 𝒯.card + 2 := by
  have h := degreeOf_Qca_le L 𝒯 α₀ z r φ 0 (fun _ _ => 0) sgn ent η ev fp ψ h𝒯 lam ξ 0 ξinv l i
  rwa [Qca_eq_QcaQ, map_zero, zero_mul, add_zero] at h

theorem eval_QcaQ (lam : Fin J → 𝔽) (ξ : Fin (μ' + μ'') → 𝔽) (ξinv : Fin μ' → 𝔽)
    (l : Fin 2 → 𝔽) (ζ : Fin (μ' + μ'') → 𝔽) :
    eval ζ (QcaQ L 𝒯 α₀ z r φ sgn ent η ev fp ψ lam ξ ξinv l) =
      qcaVal L 𝒯 φ sgn ent ev fp ψ lam ξ ξinv l ζ (eval ζ (L.ztil z r α₀))
        (eval (rowF ζ) (mle η)) := by
  have h := eval_Qca L 𝒯 α₀ z r φ 0 (fun _ _ => 0) sgn ent η ev fp ψ lam ξ 0 ξinv l ζ
  rwa [Qca_eq_QcaQ, map_zero, zero_mul, add_zero, zero_mul, add_zero] at h

/-- **The sum of `Q_CA`** is the batched claim, with the lookups, the weights and the balance. -/
theorem hsum_QcaQ (h2 : (2 : 𝔽) ≠ 0) (hα₀ : α₀ ∈ 𝒯) (hok : LookupOK 𝒯 z φ H)
    (hW : WeightsOK L α₀ z r ent η fp ψ) (hB : BalOK L α₀ z r sgn η ev) (lam : Fin J → 𝔽)
    (ξ : Fin (μ' + μ'') → 𝔽) (ξinv : Fin μ' → 𝔽) (l : Fin 2 → 𝔽) :
    hsum (QcaQ L 𝒯 α₀ z r φ sgn ent η ev fp ψ lam ξ ξinv l) = batchH lam H := by
  have hsumφ : ∑ j, batchφ lam φ j (z j) = batchH lam H := by
    simp only [batchφ, batchH]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, hok.2 i]
  have hc := (cB_eq_zero_iff L 𝒯 α₀ z r (batchφ lam φ) (batchH lam H) hα₀).mpr ⟨hok.1, hsumφ⟩
  have hQ : hsum (lookQ L 𝒯 α₀ z r (batchφ lam φ) ξ) = batchH lam H := by
    have := hsum_lookQ L 𝒯 α₀ z r (batchφ lam φ) ξ (batchH lam H)
    simp only [hc, mul_zero, Finset.sum_const_zero, sub_eq_zero] at this
    exact this
  have hW' : ∀ i, errInv ψ η ent fp (Zof L z r α₀) i = 0 := hW
  have hB' : hsum (Pbal sgn η ev (Zof L z r α₀)) = 0 := hB
  have hI : hsum (Pinv ξinv ψ η ent fp (Zof L z r α₀)) = 0 := by
    rw [hsum_Pinv h2]
    simp [hW']
  simp only [QcaQ, hsum_add, hsum_C_mul, hQ, hB', hI, mul_zero, add_zero]

end Poly

/-! ## The last-row weight -/

section Weight

/-- The last row is row `2^μ' − 1`. -/
theorem rowNum_ones {μ' : ℕ} : rowNum (fun _ : Fin μ' => true) = 2 ^ μ' - 1 :=
  (bitsEquiv_eq_true_iff μ' ((bitsEquiv μ').symm fun _ => true)).mp fun i => by simp

variable {q : ℕ} [Fact q.Prime] {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] {Lid μ' n : ℕ}

/-- **The honest weights read `η_L` only at the last row**, when it is no entry row. -/
theorem etaHon_ηL (hn : n ≤ 2 ^ μ' - 1) (a : Fin n → Fin Lid → ZMod q) (ψ : 𝔽) (θ : Fin Lid → 𝔽)
    (ηL : 𝔽) (b : Fin μ' → Bool) :
    etaHon n a ψ θ ηL b = etaHon n a ψ θ 0 b + if b = (fun _ => true) then ηL else 0 := by
  unfold etaHon
  by_cases hb : b = fun _ => true
  · subst hb
    have h : ¬ rowNum (fun _ : Fin μ' => true) < n := by rw [rowNum_ones]; omega
    have hm : IsMask 0 (fun _ : Fin μ' => true) := fun _ _ => rfl
    rw [dif_neg h, dif_neg h, if_pos hm, if_pos hm, if_pos rfl, zero_add]
  · have hm : ¬ IsMask 0 b := fun h => hb (funext fun i => h i (by simp))
    rw [if_neg hb, add_zero]
    split_ifs <;> rfl

/-- `eq((1, …, 1), ζ') = Π_j ζ'_j`. -/
theorem eqF_ones (v : Fin μ' → 𝔽) : eqF (pt (fun _ : Fin μ' => true)) v = ∏ j, v j := by
  simp [eqF, pt, bitF]

/-- **`v_η` is affine in `η_L`**: `η̃(ζ') = η̃₀(ζ') + η_L · Π_j ζ'_j`. -/
theorem eval_mle_etaHon (hn : n ≤ 2 ^ μ' - 1) (a : Fin n → Fin Lid → ZMod q) (ψ : 𝔽)
    (θ : Fin Lid → 𝔽) (ηL : 𝔽) (v : Fin μ' → 𝔽) :
    eval v (mle (etaHon n a ψ θ ηL)) = eval v (mle (etaHon n a ψ θ 0)) + ηL * ∏ j, v j := by
  rw [eval_mle, eval_mle, ← eqF_ones]
  simp only [etaHon_ηL hn a ψ θ ηL, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- An affine map with a nonzero slope keeps the uniform law. -/
theorem uniform_map_affine [Fintype 𝔽] (a c : 𝔽) (hc : c ≠ 0) :
    (PMF.uniformOfFintype 𝔽).map (fun t => a + t * c) = PMF.uniformOfFintype 𝔽 :=
  LNP22.uniform_map_equiv
    ⟨fun t => a + t * c, fun u => (u - a) / c,
      fun t => by simp only [add_sub_cancel_left, mul_div_cancel_right₀ _ hc],
      fun u => by simp only [div_mul_cancel₀ _ hc, add_sub_cancel]⟩

end Weight

section Row

variable {𝔽 : Type} [Field 𝔽] {q : ℕ} [Fact q.Prime] [Algebra (ZMod q) 𝔽] {μ' μ'' κ : ℕ}

/-- **At a good `ζ` the row coordinates are nonzero**, since the masks' coordinates are columns
(`κ ≤ μ''`). -/
theorem prod_rowF_ne_zero {N : ℕ} {Lay : Layout (μ' + μ'') κ N} (hκ : κ ≤ μ'')
    {ζ : Fin (μ' + μ'') → 𝔽} (hg : Lay.Good q ζ) : ∏ j, rowF ζ j ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => hg.1 (Fin.castAdd μ'' j) (by simp; omega)

end Row

end CALLA.Hyper
