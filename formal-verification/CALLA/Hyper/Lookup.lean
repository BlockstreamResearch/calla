import CALLA.Hyper.SumCheck
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Algebra.Field.ZMod

/-! # HyperLNP22: the lookup polynomial `Q` (`subsec:lookups`, `fig:sc-protocol`)

Over a field `𝔽` with `ZMod q → 𝔽` (`q` prime), for a table `𝒯 ⊆ ℤ_q`:

* `tableZ 𝒯 = Π_{α ∈ 𝒯} (X − α)` and the Lagrange polynomials `lag 𝒯 α`;
* the layout (`Layout`): the mask points `{1}^{μ−κ} × {0,1}^κ` (variable `0` is `T_1`), an
  injective placement of the `N` real entries off the mask points, and a public `α₀` everywhere
  else, as `subsec:ca-protocol` states it; `zhat` is `ẑ`, `ztil` is `z̃`;
* `sel = 1 − T_1 ⋯ T_{μ−κ}`, `phiT` is `φ̃_α`, and
  `lookQ = eq(ξ, T)·sel·Z_𝒯(z̃) + Σ_{α ∈ 𝒯} φ̃_α·δ_α(z̃)`;
* `qVal`: the verifier's `Q(ζ)`, from public data and the claimed `v` in place of `z̃(ζ)`
  (`eval_lookQ`);
* `degreeOf_lookQ_le`: `lemma:q-degree`, `D = #𝒯 + 2`. -/

namespace CALLA.Hyper

open MvPolynomial Finset

variable {q : ℕ} [Fact q.Prime] {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] {μ κ N : ℕ}

/-! ## Univariate polynomials composed with multivariate ones -/

section Compose

variable {σ : Type}

theorem degreeOf_aeval_le (f : Polynomial 𝔽) (p : MvPolynomial σ 𝔽) (i : σ) :
    degreeOf i (Polynomial.aeval p f) ≤ f.natDegree * degreeOf i p := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun n hn => ?_)
  rw [smul_eq_C_mul]
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_pow_le _ _ _).trans ?_)
  exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))

theorem eval_aeval (ζ : σ → 𝔽) (p : MvPolynomial σ 𝔽) (f : Polynomial 𝔽) :
    eval ζ (Polynomial.aeval p f) = f.eval (eval ζ p) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n a => simp [MvPolynomial.algebraMap_eq]

end Compose

/-! ## The table polynomials -/

section Table

theorem algebraMap_injective : Function.Injective (algebraMap (ZMod q) 𝔽) :=
  (algebraMap (ZMod q) 𝔽).injective

/-- `Z_𝒯 = Π_{α ∈ 𝒯} (X − α)`. -/
noncomputable def tableZ (𝒯 : Finset (ZMod q)) : Polynomial 𝔽 :=
  ∏ α ∈ 𝒯, (Polynomial.X - Polynomial.C (algebraMap (ZMod q) 𝔽 α))

theorem tableZ_eval_eq_zero_iff (𝒯 : Finset (ZMod q)) (x : ZMod q) :
    (tableZ 𝒯 : Polynomial 𝔽).eval (algebraMap (ZMod q) 𝔽 x) = 0 ↔ x ∈ 𝒯 := by
  simp [tableZ, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero,
    algebraMap_injective.eq_iff]

theorem natDegree_tableZ (𝒯 : Finset (ZMod q)) : (tableZ 𝒯 : Polynomial 𝔽).natDegree = 𝒯.card := by
  rw [tableZ, Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
  simp

/-- The Lagrange polynomial `δ_α` of `𝒯`. -/
noncomputable def lag (𝒯 : Finset (ZMod q)) (α : ZMod q) : Polynomial 𝔽 :=
  Lagrange.basis 𝒯 (algebraMap (ZMod q) 𝔽) α

theorem lag_eval {𝒯 : Finset (ZMod q)} {α β : ZMod q} (hα : α ∈ 𝒯) (hβ : β ∈ 𝒯) :
    (lag 𝒯 α : Polynomial 𝔽).eval (algebraMap (ZMod q) 𝔽 β) = if α = β then 1 else 0 := by
  unfold lag
  split_ifs with h
  · subst h; exact Lagrange.eval_basis_self algebraMap_injective.injOn hα
  · exact Lagrange.eval_basis_of_ne h hβ

theorem natDegree_lag_le {𝒯 : Finset (ZMod q)} {α : ZMod q} (hα : α ∈ 𝒯) :
    (lag 𝒯 α : Polynomial 𝔽).natDegree ≤ 𝒯.card - 1 :=
  (Lagrange.natDegree_basis algebraMap_injective.injOn hα).le

end Table

/-! ## The layout -/

/-- The mask points `{1}^{μ−κ} × {0,1}^κ`: variables `0, …, μ−κ−1` are `true`. -/
def IsMask (κ : ℕ) (b : Fin μ → Bool) : Prop := ∀ i : Fin μ, (i : ℕ) < μ - κ → b i = true

instance (κ : ℕ) (b : Fin μ → Bool) : Decidable (IsMask κ b) := by
  unfold IsMask; infer_instance

/-- The mask point with last `κ` variables `b'`. -/
def maskPt (μ : ℕ) (b' : Fin κ → Bool) : Fin μ → Bool :=
  fun i => if h : (i : ℕ) < μ - κ then true else b' ⟨i - (μ - κ), by have := i.2; omega⟩

theorem isMask_maskPt (b' : Fin κ → Bool) : IsMask κ (maskPt μ b') :=
  fun i hi => by simp [maskPt, hi]

/-- Where the `N` real entries sit: an injective placement off the mask points. -/
structure Layout (μ κ N : ℕ) where
  hκ : κ ≤ μ
  pos : Fin N ↪ (Fin μ → Bool)
  pos_not_mask : ∀ j, ¬ IsMask κ (pos j)

namespace Layout

variable (L : Layout μ κ N)

/-- The last `κ` variables of a point. -/
def maskIdx (b : Fin μ → Bool) : Fin κ → Bool :=
  fun i => b ⟨μ - κ + i, by have := i.2; have := L.hκ; omega⟩

theorem maskIdx_maskPt (b' : Fin κ → Bool) : L.maskIdx (maskPt μ b') = b' := by
  funext i
  simp only [maskIdx, maskPt]
  rw [dif_neg (by omega)]
  congr 1; ext; simp

theorem maskPt_maskIdx {b : Fin μ → Bool} (hb : IsMask κ b) : maskPt μ (L.maskIdx b) = b := by
  funext i
  by_cases h : (i : ℕ) < μ - κ
  · simp [maskPt, h, hb i h]
  · simp only [maskPt, maskIdx, dif_neg h]
    congr 1; ext; simp; omega

open Classical in
/-- `ẑ`: the masks at the mask points, `z_j` at the point of entry `j`, `α₀` elsewhere. -/
noncomputable def zhat (z : Fin N → ZMod q) (r : (Fin κ → Bool) → ZMod q) (α₀ : ZMod q)
    (b : Fin μ → Bool) : ZMod q :=
  if IsMask κ b then r (L.maskIdx b) else if h : ∃ j, L.pos j = b then z h.choose else α₀

omit [Fact q.Prime] in
theorem zhat_mask (z : Fin N → ZMod q) (r : (Fin κ → Bool) → ZMod q) (α₀ : ZMod q)
    {b : Fin μ → Bool} (hb : IsMask κ b) : L.zhat z r α₀ b = r (L.maskIdx b) := by
  simp [zhat, hb]

omit [Fact q.Prime] in
theorem zhat_pos (z : Fin N → ZMod q) (r : (Fin κ → Bool) → ZMod q) (α₀ : ZMod q) (j : Fin N) :
    L.zhat z r α₀ (L.pos j) = z j := by
  have h : ∃ j', L.pos j' = L.pos j := ⟨j, rfl⟩
  rw [zhat, if_neg (L.pos_not_mask j), dif_pos h, L.pos.injective h.choose_spec]

omit [Fact q.Prime] in
theorem zhat_pad (z : Fin N → ZMod q) (r : (Fin κ → Bool) → ZMod q) (α₀ : ZMod q)
    {b : Fin μ → Bool} (hb : ¬ IsMask κ b) (hp : ∀ j, L.pos j ≠ b) : L.zhat z r α₀ b = α₀ := by
  rw [zhat, if_neg hb, dif_neg (fun ⟨j, hj⟩ => hp j hj)]

open Classical in
/-- `φ_b(α)`: `φ_j(α)` at the point of entry `j`, `0` elsewhere. -/
noncomputable def phiAt (φ : Fin N → ZMod q → 𝔽) (α : ZMod q) (b : Fin μ → Bool) : 𝔽 :=
  if h : ∃ j, L.pos j = b then φ h.choose α else 0

omit [Fact q.Prime] [Algebra (ZMod q) 𝔽] in
theorem phiAt_pos (φ : Fin N → ZMod q → 𝔽) (α : ZMod q) (j : Fin N) :
    L.phiAt φ α (L.pos j) = φ j α := by
  have h : ∃ j', L.pos j' = L.pos j := ⟨j, rfl⟩
  rw [phiAt, dif_pos h, L.pos.injective h.choose_spec]

omit [Fact q.Prime] [Algebra (ZMod q) 𝔽] in
theorem phiAt_of_ne (φ : Fin N → ZMod q → 𝔽) (α : ZMod q) {b : Fin μ → Bool}
    (hp : ∀ j, L.pos j ≠ b) : L.phiAt φ α b = 0 := by
  rw [phiAt, dif_neg (fun ⟨j, hj⟩ => hp j hj)]

/-- `φ̃_α = Σ_b eq(b, T) φ_b(α)`. -/
noncomputable def phiT (φ : Fin N → ZMod q → 𝔽) (α : ZMod q) : MvPolynomial (Fin μ) 𝔽 :=
  mle (L.phiAt φ α)

/-- `z̃`, the multilinear extension of `ẑ`. -/
noncomputable def ztil (z : Fin N → ZMod q) (r : (Fin κ → Bool) → ZMod q) (α₀ : ZMod q) :
    MvPolynomial (Fin μ) 𝔽 :=
  mle fun b => algebraMap (ZMod q) 𝔽 (L.zhat z r α₀ b)

theorem degreeOf_ztil_le (z : Fin N → ZMod q) (r : (Fin κ → Bool) → ZMod q) (α₀ : ZMod q)
    (i : Fin μ) : degreeOf i (L.ztil z r α₀ : MvPolynomial (Fin μ) 𝔽) ≤ 1 :=
  degreeOf_mle_le _ i

end Layout

/-! ## The selector -/

/-- `sel = 1 − T_1 ⋯ T_{μ−κ}`. -/
noncomputable def sel (μ κ : ℕ) : MvPolynomial (Fin μ) 𝔽 :=
  1 - ∏ i ∈ univ.filter (fun i : Fin μ => (i : ℕ) < μ - κ), X i

theorem eval_sel_pt (b : Fin μ → Bool) :
    eval (pt b) (sel μ κ : MvPolynomial (Fin μ) 𝔽) = if IsMask κ b then 0 else 1 := by
  simp only [sel, map_sub, map_one, map_prod, eval_X, pt]
  split_ifs with h
  · rw [Finset.prod_eq_one fun i hi => by simp [h i (by simpa using hi), bitF], sub_self]
  · simp only [IsMask, not_forall] at h
    obtain ⟨i, hi, hb⟩ := h
    rw [Finset.prod_eq_zero (i := i) (by simpa using hi) (by simp [bitF, hb]), sub_zero]

theorem degreeOf_sel_le (i : Fin μ) : degreeOf i (sel μ κ : MvPolynomial (Fin μ) 𝔽) ≤ 1 := by
  unfold sel
  refine (degreeOf_sub_le _ _ _).trans (max_le (by simp) ?_)
  refine (degreeOf_prod_le _ _ _).trans ?_
  simp only [degreeOf_X]
  rw [Finset.sum_ite_eq]
  split_ifs <;> simp

/-! ## Batching and `Q` -/

/-- `φ_j := Σ_i λ_i φ_{i,j}`. -/
def batchφ {J : ℕ} (lam : Fin J → 𝔽) (φ : Fin J → Fin N → ZMod q → 𝔽) : Fin N → ZMod q → 𝔽 :=
  fun j α => ∑ i, lam i * φ i j α

/-- `H := Σ_i λ_i H_i`. -/
def batchH {J : ℕ} (lam : Fin J → 𝔽) (H : Fin J → 𝔽) : 𝔽 := ∑ i, lam i * H i

/-- `Q = eq(ξ, T)·sel·Z_𝒯(z̃) + Σ_{α ∈ 𝒯} φ̃_α·δ_α(z̃)`. -/
noncomputable def lookQ (L : Layout μ κ N) (𝒯 : Finset (ZMod q)) (α₀ : ZMod q)
    (z : Fin N → ZMod q) (r : (Fin κ → Bool) → ZMod q) (φ : Fin N → ZMod q → 𝔽)
    (ξ : Fin μ → 𝔽) : MvPolynomial (Fin μ) 𝔽 :=
  eqMv ξ * sel μ κ * Polynomial.aeval (L.ztil z r α₀ : MvPolynomial (Fin μ) 𝔽) (tableZ 𝒯 : Polynomial 𝔽) +
    ∑ α ∈ 𝒯, L.phiT φ α * Polynomial.aeval (L.ztil z r α₀ : MvPolynomial (Fin μ) 𝔽) (lag 𝒯 α : Polynomial 𝔽)

/-- The verifier's `Q(ζ)`, with the claimed `v` in place of `z̃(ζ)`: public data only. -/
noncomputable def qVal (L : Layout μ κ N) (𝒯 : Finset (ZMod q)) (φ : Fin N → ZMod q → 𝔽)
    (ξ ζ : Fin μ → 𝔽) (v : 𝔽) : 𝔽 :=
  eqF ξ ζ * eval ζ (sel μ κ) * (tableZ 𝒯).eval v +
    ∑ α ∈ 𝒯, eval ζ (L.phiT φ α) * (lag 𝒯 α).eval v

theorem eval_lookQ (L : Layout μ κ N) (𝒯 : Finset (ZMod q)) (α₀ : ZMod q) (z : Fin N → ZMod q)
    (r : (Fin κ → Bool) → ZMod q) (φ : Fin N → ZMod q → 𝔽) (ξ ζ : Fin μ → 𝔽) :
    eval ζ (lookQ L 𝒯 α₀ z r φ ξ) = qVal L 𝒯 φ ξ ζ (eval ζ (L.ztil z r α₀)) := by
  simp [lookQ, qVal, eval_eqMv, eval_aeval]

/-- **`lemma:q-degree`**: `Q + εG` has degree at most `D = #𝒯 + 2` in each variable. -/
theorem degreeOf_lookQ_le (L : Layout μ κ N) (𝒯 : Finset (ZMod q)) (α₀ : ZMod q)
    (z : Fin N → ZMod q) (r : (Fin κ → Bool) → ZMod q) (φ : Fin N → ZMod q → 𝔽)
    (ξ : Fin μ → 𝔽) (ε g₀ : 𝔽) (gs : Fin μ → Fin (𝒯.card + 2) → 𝔽) (i : Fin μ) :
    degreeOf i (lookQ L 𝒯 α₀ z r φ ξ + C ε * libra g₀ gs) ≤ 𝒯.card + 2 := by
  have hz := L.degreeOf_ztil_le (𝔽 := 𝔽) z r α₀ i
  have h1 : degreeOf i (eqMv ξ * sel μ κ * Polynomial.aeval (L.ztil z r α₀ : MvPolynomial (Fin μ) 𝔽) (tableZ 𝒯 : Polynomial 𝔽)) ≤
      𝒯.card + 2 := by
    have hm1 := degreeOf_mul_le i (eqMv ξ * sel μ κ) (Polynomial.aeval (L.ztil z r α₀ : MvPolynomial (Fin μ) 𝔽) (tableZ 𝒯 : Polynomial 𝔽))
    have hm2 := degreeOf_mul_le i (eqMv ξ) (sel μ κ : MvPolynomial (Fin μ) 𝔽)
    have he := degreeOf_eqMv_le ξ i
    have hs := degreeOf_sel_le (𝔽 := 𝔽) (κ := κ) i
    have ha := degreeOf_aeval_le (tableZ 𝒯 : Polynomial 𝔽) (L.ztil z r α₀) i
    rw [natDegree_tableZ] at ha
    have hc := ha.trans (by simpa using Nat.mul_le_mul_left 𝒯.card hz)
    omega
  have h2 : degreeOf i (∑ α ∈ 𝒯, L.phiT φ α * Polynomial.aeval (L.ztil z r α₀ : MvPolynomial (Fin μ) 𝔽) (lag 𝒯 α : Polynomial 𝔽)) ≤
      𝒯.card + 2 := by
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun α hα => ?_)
    have hm := degreeOf_mul_le i (L.phiT φ α) (Polynomial.aeval (L.ztil z r α₀ : MvPolynomial (Fin μ) 𝔽) (lag 𝒯 α : Polynomial 𝔽))
    have hp : degreeOf i (L.phiT φ α) ≤ 1 := degreeOf_mle_le _ i
    have ha := degreeOf_aeval_le (lag 𝒯 α : Polynomial 𝔽) (L.ztil z r α₀) i
    have hl := natDegree_lag_le (𝔽 := 𝔽) hα
    have hc := ha.trans ((Nat.mul_le_mul_left _ hz).trans (by simpa using hl))
    omega
  have h3 : degreeOf i (C ε * libra g₀ gs) ≤ 𝒯.card + 2 :=
    (degreeOf_C_mul_le _ _ _).trans (degreeOf_libra_le g₀ gs i)
  exact (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_add_le _ _ _).trans (max_le h1 h2)) h3)

/-! ## `lemma:q-brackets` and completeness -/

theorem hsum_add {μ : ℕ} (p p' : MvPolynomial (Fin μ) 𝔽) : hsum (p + p') = hsum p + hsum p' := by
  simp [hsum, Finset.sum_add_distrib]

theorem hsum_C_mul {μ : ℕ} (a : 𝔽) (p : MvPolynomial (Fin μ) 𝔽) : hsum (C a * p) = a * hsum p := by
  simp [hsum, Finset.mul_sum]

/-- `C = Σ_b Σ_{α ∈ 𝒯} φ̃_α(b) δ_α(ẑ_b)`. -/
noncomputable def bigC (L : Layout μ κ N) (𝒯 : Finset (ZMod q)) (α₀ : ZMod q)
    (z : Fin N → ZMod q) (r : (Fin κ → Bool) → ZMod q) (φ : Fin N → ZMod q → 𝔽) : 𝔽 :=
  ∑ b : Fin μ → Bool, ∑ α ∈ 𝒯,
    L.phiAt φ α b * (lag 𝒯 α : Polynomial 𝔽).eval (algebraMap (ZMod q) 𝔽 (L.zhat z r α₀ b))

/-- `c_b = sel(b) Z_𝒯(ẑ_b) + C − H` (`lemma:q-brackets`). -/
noncomputable def cB (L : Layout μ κ N) (𝒯 : Finset (ZMod q)) (α₀ : ZMod q)
    (z : Fin N → ZMod q) (r : (Fin κ → Bool) → ZMod q) (φ : Fin N → ZMod q → 𝔽) (Hb : 𝔽)
    (b : Fin μ → Bool) : 𝔽 :=
  eval (pt b) (sel μ κ) * (tableZ 𝒯 : Polynomial 𝔽).eval (algebraMap (ZMod q) 𝔽 (L.zhat z r α₀ b)) +
    bigC L 𝒯 α₀ z r φ - Hb

/-- **`lemma:q-brackets`**, first claim: `Σ_b Q(b) − H = Σ_b eq(ξ, b) c_b`. -/
theorem hsum_lookQ (L : Layout μ κ N) (𝒯 : Finset (ZMod q)) (α₀ : ZMod q) (z : Fin N → ZMod q)
    (r : (Fin κ → Bool) → ZMod q) (φ : Fin N → ZMod q → 𝔽) (ξ : Fin μ → 𝔽) (Hb : 𝔽) :
    hsum (lookQ L 𝒯 α₀ z r φ ξ) - Hb = ∑ b, eqF ξ (pt b) * cB L 𝒯 α₀ z r φ Hb b := by
  have hb : ∀ b, eval (pt b) (lookQ L 𝒯 α₀ z r φ ξ) =
      eqF ξ (pt b) * (eval (pt b) (sel μ κ) *
        (tableZ 𝒯 : Polynomial 𝔽).eval (algebraMap (ZMod q) 𝔽 (L.zhat z r α₀ b))) +
      ∑ α ∈ 𝒯, L.phiAt φ α b *
        (lag 𝒯 α : Polynomial 𝔽).eval (algebraMap (ZMod q) 𝔽 (L.zhat z r α₀ b)) := by
    intro b
    rw [eval_lookQ]
    simp only [qVal, Layout.ztil, Layout.phiT, eval_mle_pt]
    ring
  have h1 := sum_eqF ξ
  simp only [hsum, hb, Finset.sum_add_distrib, cB, mul_add, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, h1, one_mul]
  rw [bigC]

theorem bigC_eq (L : Layout μ κ N) (𝒯 : Finset (ZMod q)) (α₀ : ZMod q) (z : Fin N → ZMod q)
    (r : (Fin κ → Bool) → ZMod q) (φ : Fin N → ZMod q → 𝔽) (hz : ∀ j, z j ∈ 𝒯) :
    bigC L 𝒯 α₀ z r φ = ∑ j, φ j (z j) := by
  have h0 : ∀ b ∈ (univ : Finset (Fin μ → Bool)), b ∉ univ.map L.pos →
      ∑ α ∈ 𝒯, L.phiAt φ α b *
        (lag 𝒯 α : Polynomial 𝔽).eval (algebraMap (ZMod q) 𝔽 (L.zhat z r α₀ b)) = 0 := by
    intro b _ hb
    have hp : ∀ j, L.pos j ≠ b := fun j hj => hb (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩)
    simp [L.phiAt_of_ne _ _ hp]
  rw [bigC, ← Finset.sum_subset (Finset.subset_univ _) h0, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [L.phiAt_pos, L.zhat_pos]
  rw [Finset.sum_eq_single (z j)]
  · rw [lag_eval (hz j) (hz j), if_pos rfl, mul_one]
  · intro α hα hne; rw [lag_eval hα (hz j), if_neg hne, mul_zero]
  · intro h; exact absurd (hz j) h

/-- `lemma:q-brackets`, second claim, forward direction (no hypothesis on `α₀`): if all `c_b`
vanish, then `z ∈ 𝒯^N` and the table sum holds. -/
theorem lookup_of_cB_eq_zero (L : Layout μ κ N) (𝒯 : Finset (ZMod q)) (α₀ : ZMod q)
    (z : Fin N → ZMod q) (r : (Fin κ → Bool) → ZMod q) (φ : Fin N → ZMod q → 𝔽) (Hb : 𝔽)
    (h : ∀ b, cB L 𝒯 α₀ z r φ Hb b = 0) : (∀ j, z j ∈ 𝒯) ∧ ∑ j, φ j (z j) = Hb := by
  have hC : bigC L 𝒯 α₀ z r φ = Hb := by
    have hm := h (maskPt μ fun _ : Fin κ => false)
    rw [cB, eval_sel_pt, if_pos (isMask_maskPt _), zero_mul, zero_add, sub_eq_zero] at hm
    exact hm
  have hz : ∀ j, z j ∈ 𝒯 := by
    intro j
    have hj := h (L.pos j)
    rw [cB, eval_sel_pt, if_neg (L.pos_not_mask j), one_mul, hC, add_sub_cancel_right,
      L.zhat_pos] at hj
    exact (tableZ_eval_eq_zero_iff 𝒯 (z j)).mp hj
  exact ⟨hz, (bigC_eq L 𝒯 α₀ z r φ hz).symm.trans hC⟩

/-- **`lemma:q-brackets`**, second claim: all `c_b` vanish iff `z ∈ 𝒯^N` and the table sum holds. -/
theorem cB_eq_zero_iff (L : Layout μ κ N) (𝒯 : Finset (ZMod q)) (α₀ : ZMod q)
    (z : Fin N → ZMod q) (r : (Fin κ → Bool) → ZMod q) (φ : Fin N → ZMod q → 𝔽) (Hb : 𝔽)
    (hα₀ : α₀ ∈ 𝒯) :
    (∀ b, cB L 𝒯 α₀ z r φ Hb b = 0) ↔ (∀ j, z j ∈ 𝒯) ∧ ∑ j, φ j (z j) = Hb := by
  refine ⟨lookup_of_cB_eq_zero L 𝒯 α₀ z r φ Hb, ?_⟩
  rintro ⟨hz, hs⟩ b
  have hC : bigC L 𝒯 α₀ z r φ = Hb := (bigC_eq L 𝒯 α₀ z r φ hz).trans hs
  rw [cB, hC, add_sub_cancel_right, eval_sel_pt]
  split_ifs with hb
  · exact zero_mul _
  · rw [one_mul, tableZ_eval_eq_zero_iff]
    by_cases hp : ∃ j, L.pos j = b
    · obtain ⟨j, rfl⟩ := hp
      rw [L.zhat_pos]; exact hz j
    · rw [L.zhat_pad z r α₀ hb (fun j hj => hp ⟨j, hj⟩)]; exact hα₀

/-- The true claim of the lookup sum-check: with `z ∈ 𝒯^N`, every table sum, and `α₀ ∈ 𝒯`,
`Σ_b Q(b) = H` for every mask `r` and all `λ, ξ`. -/
theorem hsum_lookQ_eq (L : Layout μ κ N) (𝒯 : Finset (ZMod q)) (α₀ : ZMod q)
    (z : Fin N → ZMod q) (r : (Fin κ → Bool) → ZMod q) {J : ℕ} (φ : Fin J → Fin N → ZMod q → 𝔽)
    (H : Fin J → 𝔽) (hα₀ : α₀ ∈ 𝒯) (hz : ∀ j, z j ∈ 𝒯) (hH : ∀ i, ∑ j, φ i j (z j) = H i)
    (lam : Fin J → 𝔽) (ξ : Fin μ → 𝔽) :
    hsum (lookQ L 𝒯 α₀ z r (batchφ lam φ) ξ) = batchH lam H := by
  have hsumφ : ∑ j, batchφ lam φ j (z j) = batchH lam H := by
    simp only [batchφ, batchH]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, hH i]
  have hc := (cB_eq_zero_iff L 𝒯 α₀ z r (batchφ lam φ) (batchH lam H) hα₀).mpr ⟨hz, hsumφ⟩
  have := hsum_lookQ L 𝒯 α₀ z r (batchφ lam φ) ξ (batchH lam H)
  simp only [hc, mul_zero, Finset.sum_const_zero, sub_eq_zero] at this
  exact this

/-- `Q` alone has degree at most `#𝒯 + 2` in each variable. -/
theorem degreeOf_lookQ_only_le (L : Layout μ κ N) (𝒯 : Finset (ZMod q)) (α₀ : ZMod q)
    (z : Fin N → ZMod q) (r : (Fin κ → Bool) → ZMod q) (φ : Fin N → ZMod q → 𝔽) (ξ : Fin μ → 𝔽)
    (i : Fin μ) : degreeOf i (lookQ L 𝒯 α₀ z r φ ξ) ≤ 𝒯.card + 2 := by
  simpa using degreeOf_lookQ_le L 𝒯 α₀ z r φ ξ 0 0 0 i

/-- **Completeness** of the lookup sum-check: with `z ∈ 𝒯^N`, every table sum, and the honest
`σ_G = Σ_b G(b)`, the honest sum-check on `Q + εG` from `u_0 = H + εσ_G` passes every round and
the final check `Q(ζ)[v := z̃(ζ)] + ε G(ζ) = u_μ` holds. -/
theorem lookup_complete (L : Layout μ κ N) (𝒯 : Finset (ZMod q)) (α₀ : ZMod q)
    (z : Fin N → ZMod q) (r : (Fin κ → Bool) → ZMod q) {J : ℕ} (φ : Fin J → Fin N → ZMod q → 𝔽)
    (H : Fin J → 𝔽) (hα₀ : α₀ ∈ 𝒯) (hz : ∀ j, z j ∈ 𝒯) (hH : ∀ i, ∑ j, φ i j (z j) = H i)
    (lam : Fin J → 𝔽) (ξ : Fin μ → 𝔽) (ε g₀ : 𝔽) (gs : Fin μ → Fin (𝒯.card + 2) → 𝔽)
    (ζ : Fin μ → 𝔽) :
    RoundsOK (𝒯.card + 2) (batchH lam H + ε * hsum (libra g₀ gs))
        (honest (lookQ L 𝒯 α₀ z r (batchφ lam φ) ξ + C ε * libra g₀ gs)) ζ ∧
      qVal L 𝒯 (batchφ lam φ) ξ ζ (eval ζ (L.ztil z r α₀)) + ε * eval ζ (libra g₀ gs) =
        finalClaim (batchH lam H + ε * hsum (libra g₀ gs))
          (honest (lookQ L 𝒯 α₀ z r (batchφ lam φ) ξ + C ε * libra g₀ gs)) ζ := by
  have hQ := hsum_lookQ_eq L 𝒯 α₀ z r φ H hα₀ hz hH lam ξ
  have hg : hsum (lookQ L 𝒯 α₀ z r (batchφ lam φ) ξ + C ε * libra g₀ gs) =
      batchH lam H + ε * hsum (libra g₀ gs) := by
    rw [hsum_add, hsum_C_mul, hQ]
  obtain ⟨h1, h2⟩ := sumcheck_complete _ (degreeOf_lookQ_le L 𝒯 α₀ z r (batchφ lam φ) ξ ε g₀ gs) ζ
  rw [hg] at h1 h2
  refine ⟨h1, ?_⟩
  rw [h2, map_add, map_mul, eval_C, eval_lookQ]

end CALLA.Hyper
