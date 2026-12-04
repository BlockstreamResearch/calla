import CALLA.Hyper.Lookup
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Masked evaluation (`lemma:masked-eval`)

`ẑ` holds uniform independent masks `r(b')` at the mask points `b = (1, …, 1, b')` and fixed values
elsewhere. At a point `ζ`:
- **Mask weights.** The weight of mask `b'` in `z̃(ζ)` is `c · eq(ζ', b')`, where
  `c = ζ_0 ⋯ ζ_{μ−κ−1}` and `ζ' = (ζ_{μ−κ}, …, ζ_{μ−1})` (`tailPt`).
- **Uniformity** (`masked_uniform`). At a good point (`Good`: `c ≠ 0`, and `1, ζ'` span `𝔽` over
  `ℤ_q`), the masks enter `z̃(ζ)` through a `ℤ_q`-linear map onto `𝔽`, so `z̃(ζ)` is uniform.
- **The bound** (`prob_not_good_le`). A point is bad with probability at most
  `(μ − κ)/#𝔽 + 2q^{k−2}/q^κ`, where `k = dim_{ℤ_q} 𝔽`. The second term is a union over the
  hyperplanes of `𝔽` through `1`, of which there are `(q^{k−1} − 1)/(q − 1) ≤ 2q^{k−2}`.

Neither the paper's `3 ≤ κ` nor `κ < μ` is a hypothesis. The lemma is informative only for
`κ ≥ k − 1` (the paper's `κ ≥ 3` at `k = 4`): `1, ζ'` span at most `κ + 1` dimensions, so for a
smaller `κ` no point is good and the bound exceeds `1`. -/

open MvPolynomial ENNReal Finset

namespace CALLA.Hyper

/-! ## A surjective additive map sends uniform to uniform -/

/-- **Uniform through a surjective hom**: if `f` is onto, `f v + c` is uniform for uniform `v`. -/
theorem uniform_map_addHom_add {V W : Type} [AddCommGroup V] [Fintype V] [AddCommGroup W]
    [Fintype W] [DecidableEq W] (f : V →+ W) (hf : Function.Surjective f) (c : W) :
    (PMF.uniformOfFintype V).map (fun v => f v + c) = PMF.uniformOfFintype W := by
  classical
  have hfib : ∀ w', (univ.filter fun v => f v = w').card = (univ.filter fun v => f v = 0).card :=
    fun w' => AddMonoidHom.card_fiber_eq_of_mem_range f (hf w') (hf 0)
  have hV : Fintype.card V = Fintype.card W * (univ.filter fun v => f v = 0).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := univ)
      (fun _ _ => mem_univ _)]
    simp [hfib, Finset.card_univ]
  have hk0 : (univ.filter fun v => f v = 0).card ≠ 0 :=
    Finset.card_ne_zero.mpr ⟨0, by simp⟩
  ext w
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (univ.filter fun v => w = f v + c).card = (univ.filter fun v => f v = 0).card := by
    rw [← hfib (w - c)]
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h; rw [h, add_sub_cancel_right]
    · intro h; rw [h, sub_add_cancel]
  rw [hc, hV, Nat.cast_mul, ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by exact_mod_cast hk0)),
    mul_comm, mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hk0) (by simp), mul_one]

/-- `f v` is uniform for uniform `v`, when `f` is onto. -/
theorem uniform_map_addHom {V W : Type} [AddCommGroup V] [Fintype V] [AddCommGroup W]
    [Fintype W] [DecidableEq W] (f : V →+ W) (hf : Function.Surjective f) :
    (PMF.uniformOfFintype V).map f = PMF.uniformOfFintype W := by
  simpa using uniform_map_addHom_add f hf 0

/-! ## Sums of `eq` over a subcube -/

section Cube

variable {𝔽 : Type} [Field 𝔽] {μ : ℕ}

/-- **`eq` over a subcube**: summing `eq(b, ζ)` over the points with `b_j = 1` for every `j ∈ P`
gives `∏_{j ∈ P} ζ_j` (the free coordinates sum to `1`). -/
theorem sum_eqF_fixed (P : Fin μ → Prop) [DecidablePred P] (ζ : Fin μ → 𝔽) :
    ∑ b : Fin μ → Bool, (if ∀ j, P j → b j = true then eqF (pt b) ζ else 0) =
      ∏ j ∈ univ.filter P, ζ j := by
  have hrow : ∀ b : Fin μ → Bool, (if ∀ j, P j → b j = true then eqF (pt b) ζ else 0) =
      ∏ j, (if P j → b j = true then
        (bitF (b j) * ζ j + (1 - bitF (b j)) * (1 - ζ j) : 𝔽) else 0) := fun b => by
    rw [Finset.prod_ite_zero]
    simp only [eqF, pt, mem_univ, true_implies]
  simp only [hrow]
  rw [← Fintype.prod_sum (fun j (x : Bool) => if P j → x = true then
    (bitF x * ζ j + (1 - bitF x) * (1 - ζ j) : 𝔽) else 0), Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : P j <;> simp [hj, bitF]

end Cube

/-! ## The masks inside `z̃(ζ)` -/

namespace Layout

variable {q : ℕ} [Fact q.Prime] {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] {μ κ N : ℕ}
  (L : Layout μ κ N)

/-- `ζ' = (ζ_{μ−κ}, …, ζ_{μ−1})`, the variables a mask index reads. -/
def tailPt (ζ : Fin μ → 𝔽) : Fin κ → 𝔽 :=
  fun i => ζ ⟨μ - κ + i, by have := i.2; have := L.hκ; omega⟩

variable (q) in
/-- **A good point**: `ζ_j ≠ 0` for every `j < μ − κ`, and `1, ζ'` span `𝔽` over `ℤ_q`. -/
def Good (ζ : Fin μ → 𝔽) : Prop :=
  (∀ i : Fin μ, (i : ℕ) < μ - κ → ζ i ≠ 0) ∧
    Submodule.span (ZMod q) (insert (1 : 𝔽) (Set.range (L.tailPt ζ))) = ⊤

omit [Fact q.Prime] in
include L in
/-- A sum over the mask points is a sum over the mask indices. -/
theorem sum_mask {M : Type} [AddCommMonoid M] (F : (Fin μ → Bool) → M) :
    ∑ b' : Fin κ → Bool, F (maskPt μ b') =
      ∑ b : Fin μ → Bool, (if IsMask κ b then F b else 0) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun b' => maskPt μ b') (fun b => L.maskIdx b) (fun b' _ => ?_)
    (fun _ _ => mem_univ _) (fun _ _ => L.maskIdx_maskPt _) (fun b hb => ?_) (fun _ _ => rfl)
  · simpa using isMask_maskPt b'
  · simp only [mem_filter, mem_univ, true_and] at hb
    exact L.maskPt_maskIdx hb

omit [Fact q.Prime] in
theorem maskPt_tail (b' : Fin κ → Bool) (i : Fin κ) :
    maskPt μ b' ⟨μ - κ + i, by have := i.2; have := L.hκ; omega⟩ = b' i := by
  have h := congrFun (L.maskIdx_maskPt b') i
  simpa [Layout.maskIdx] using h

omit [Fact q.Prime] [Algebra (ZMod q) 𝔽] in
include L in
/-- The mask weights sum to `c = ζ_0 ⋯ ζ_{μ−κ−1}`. -/
theorem sum_maskW (ζ : Fin μ → 𝔽) :
    ∑ b' : Fin κ → Bool, eqF (pt (maskPt μ b')) ζ =
      ∏ j ∈ univ.filter (fun j : Fin μ => (j : ℕ) < μ - κ), ζ j := by
  rw [L.sum_mask (fun b => eqF (pt b) ζ), ← sum_eqF_fixed]
  rfl

omit [Fact q.Prime] [Algebra (ZMod q) 𝔽] in
/-- The weights of the masks with bit `i` set sum to `c · ζ'_i`. -/
theorem sum_maskW_bit (ζ : Fin μ → 𝔽) (i : Fin κ) :
    ∑ b' : Fin κ → Bool, (if b' i then eqF (pt (maskPt μ b')) ζ else 0) =
      (∏ j ∈ univ.filter (fun j : Fin μ => (j : ℕ) < μ - κ), ζ j) * L.tailPt ζ i := by
  have hi : μ - κ + (i : ℕ) < μ := by have := i.2; have := L.hκ; omega
  set j₀ : Fin μ := ⟨μ - κ + i, hi⟩
  have hF : ∀ b' : Fin κ → Bool, (if b' i then eqF (pt (maskPt μ b')) ζ else 0) =
      (fun b : Fin μ → Bool => if b j₀ then eqF (pt b) ζ else 0) (maskPt μ b') := fun b' => by
    simp only [j₀, L.maskPt_tail]
  rw [Finset.sum_congr rfl fun b' _ => hF b',
    L.sum_mask (fun b : Fin μ → Bool => if b j₀ = true then eqF (pt b) ζ else 0)]
  have hP := sum_eqF_fixed (fun j : Fin μ => (j : ℕ) < μ - κ ∨ j = j₀) ζ
  have hfilt : univ.filter (fun j : Fin μ => (j : ℕ) < μ - κ ∨ j = j₀) =
      insert j₀ (univ.filter fun j : Fin μ => (j : ℕ) < μ - κ) := by
    ext j; simp [or_comm]
  have hj₀ : j₀ ∉ univ.filter fun j : Fin μ => (j : ℕ) < μ - κ := by simp [j₀]
  rw [hfilt, Finset.prod_insert hj₀, mul_comm] at hP
  rw [show L.tailPt ζ i = ζ j₀ from rfl, ← hP]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hm : IsMask κ b
  · by_cases hb : b j₀ = true
    · rw [if_pos hm, if_pos hb, if_pos]
      rintro j (hj | rfl)
      · exact hm j hj
      · exact hb
    · rw [if_pos hm, if_neg hb, if_neg]
      exact fun h => hb (h j₀ (Or.inr rfl))
  · rw [if_neg hm, if_neg]
    exact fun h => hm fun j hj => h j (Or.inl hj)

/-- **The masks enter `z̃(ζ)` linearly**: `z̃(ζ) = Σ_{b'} r(b') · eq(ζ, (1, …, 1, b')) + c₀`. -/
theorem eval_ztil_masks (z : Fin N → ZMod q) (r : (Fin κ → Bool) → ZMod q) (α₀ : ZMod q)
    (ζ : Fin μ → 𝔽) :
    eval ζ (L.ztil z r α₀ : MvPolynomial (Fin μ) 𝔽) =
      ∑ b' : Fin κ → Bool, algebraMap (ZMod q) 𝔽 (r b') * eqF (pt (maskPt μ b')) ζ +
        ∑ b : Fin μ → Bool, (if IsMask κ b then 0 else
          algebraMap (ZMod q) 𝔽 (L.zhat z 0 α₀ b) * eqF (pt b) ζ) := by
  rw [ztil, eval_mle]
  have hsplit : ∀ b : Fin μ → Bool, algebraMap (ZMod q) 𝔽 (L.zhat z r α₀ b) * eqF (pt b) ζ =
      (if IsMask κ b then algebraMap (ZMod q) 𝔽 (r (L.maskIdx b)) * eqF (pt b) ζ else 0) +
        (if IsMask κ b then 0 else algebraMap (ZMod q) 𝔽 (L.zhat z 0 α₀ b) * eqF (pt b) ζ) :=
    fun b => by
      by_cases hb : IsMask κ b
      · simp [hb, L.zhat_mask]
      · simp [hb, zhat]
  rw [Finset.sum_congr rfl fun b _ => hsplit b, Finset.sum_add_distrib]
  congr 1
  rw [← L.sum_mask (fun b => algebraMap (ZMod q) 𝔽 (r (L.maskIdx b)) * eqF (pt b) ζ)]
  simp only [L.maskIdx_maskPt]

/-! ## Uniformity at a good point -/

variable [Fintype 𝔽] [DecidableEq 𝔽]

variable (q κ) in
/-- The masks' part of `z̃(ζ)`: `r ↦ Σ_{b'} r(b') · eq(ζ, (1, …, 1, b'))`, a `ℤ_q`-linear map. -/
noncomputable def maskLin (ζ : Fin μ → 𝔽) : ((Fin κ → Bool) → ZMod q) →ₗ[ZMod q] 𝔽 where
  toFun r := ∑ b', algebraMap (ZMod q) 𝔽 (r b') * eqF (pt (maskPt μ b')) ζ
  map_add' r r' := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a r := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def, mul_assoc]
    rw [Finset.mul_sum]

omit [Fintype 𝔽] [DecidableEq 𝔽] in
/-- **At a good point the masks' map is onto `𝔽`**: its range contains `c · 1` and `c · ζ'_i`,
hence `c · span{1, ζ'} = 𝔽`. -/
theorem maskLin_surjective {ζ : Fin μ → 𝔽} (hζ : L.Good q ζ) :
    Function.Surjective (maskLin q κ ζ) := by
  set c := ∏ j ∈ univ.filter (fun j : Fin μ => (j : ℕ) < μ - κ), ζ j with hcdef
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj => hζ.1 j (by simpa using hj)
  have hmem : ∀ t ∈ Submodule.span (ZMod q) (insert (1 : 𝔽) (Set.range (L.tailPt ζ))),
      c * t ∈ LinearMap.range (maskLin q κ ζ) := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨i, rfl⟩
      · refine ⟨fun _ => 1, ?_⟩
        simp only [maskLin, LinearMap.coe_mk, AddHom.coe_mk, map_one, one_mul, mul_one]
        exact L.sum_maskW ζ
      · refine ⟨fun b' => if b' i then 1 else 0, ?_⟩
        simp only [maskLin, LinearMap.coe_mk, AddHom.coe_mk, apply_ite (algebraMap (ZMod q) 𝔽),
          map_one, map_zero, ite_mul, one_mul, zero_mul]
        exact L.sum_maskW_bit ζ i
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx
  intro y
  have h := hmem (c⁻¹ * y) (by rw [hζ.2]; trivial)
  rw [mul_inv_cancel_left₀ hc] at h
  exact h

/-- **`lemma:masked-eval`, uniformity**: at a good point `ζ`, with uniform masks, `z̃(ζ)` is
uniform on `𝔽`, whatever the real entries `z` and the padding `α₀`. -/
theorem masked_uniform {ζ : Fin μ → 𝔽} (hζ : L.Good q ζ) (z : Fin N → ZMod q) (α₀ : ZMod q) :
    (PMF.uniformOfFintype ((Fin κ → Bool) → ZMod q)).map
        (fun r => eval ζ (L.ztil z r α₀ : MvPolynomial (Fin μ) 𝔽)) =
      PMF.uniformOfFintype 𝔽 := by
  rw [← uniform_map_addHom_add (maskLin q κ ζ).toAddMonoidHom (L.maskLin_surjective hζ)
    (∑ b : Fin μ → Bool, (if IsMask κ b then 0 else
      algebraMap (ZMod q) 𝔽 (L.zhat z 0 α₀ b) * eqF (pt b) ζ))]
  congr 1
  funext r
  rw [L.eval_ztil_masks]
  rfl

end Layout

/-! ## The bad points -/

section Bound

variable {q : ℕ} [Fact q.Prime] {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
  [Algebra (ZMod q) 𝔽]

omit [Fact q.Prime] [Algebra (ZMod q) 𝔽] in
/-- A coordinate of a uniform point is zero with probability `1/#𝔽`. -/
theorem prob_coord_zero {μ : ℕ} (i : Fin μ) :
    (PMF.uniformOfFintype (Fin μ → 𝔽)).toOuterMeasure {ζ | ζ i = 0} = 1 / Fintype.card 𝔽 := by
  classical
  have hsurj : Function.Surjective (Pi.evalAddMonoidHom (fun _ : Fin μ => 𝔽) i) :=
    fun x => ⟨fun _ => x, rfl⟩
  have hmap := uniform_map_addHom (Pi.evalAddMonoidHom (fun _ : Fin μ => 𝔽) i) hsurj
  have hset : {ζ : Fin μ → 𝔽 | ζ i = 0} = (Pi.evalAddMonoidHom (fun _ : Fin μ => 𝔽) i) ⁻¹' {0} := rfl
  rw [hset, ← PMF.toOuterMeasure_map_apply, hmap, PMF.toOuterMeasure_uniformOfFintype_apply]
  simp

omit [DecidableEq 𝔽] in
/-- A nonzero functional `ℓ : 𝔽 → ℤ_q` vanishes on the `κ` tail coordinates of a uniform point
with probability `q^{−κ}`. -/
theorem prob_functional_tail_zero {μ κ N : ℕ} (L : Layout μ κ N) (ℓ : Module.Dual (ZMod q) 𝔽)
    (hℓ : ℓ ≠ 0) :
    (PMF.uniformOfFintype (Fin μ → 𝔽)).toOuterMeasure {ζ | ∀ i, ℓ (L.tailPt ζ i) = 0} =
      1 / (q : ℝ≥0∞) ^ κ := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, ℓ x ≠ 0 := by
    by_contra h
    simp only [not_exists, ne_eq, not_not] at h
    exact hℓ (LinearMap.ext h)
  let g : (Fin μ → 𝔽) →+ (Fin κ → ZMod q) :=
    { toFun := fun ζ i => ℓ (L.tailPt ζ i)
      map_zero' := by funext i; simp [Layout.tailPt]
      map_add' := fun a b => by funext i; simp [Layout.tailPt] }
  have hsurj : Function.Surjective g := by
    intro t
    refine ⟨fun j => if h : μ - κ ≤ (j : ℕ) then
      (t ⟨j - (μ - κ), by have := j.2; have := L.hκ; omega⟩ / ℓ x) • x else 0, ?_⟩
    funext i
    simp only [g, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Layout.tailPt]
    rw [dif_pos (by simp), map_smul, smul_eq_mul, div_mul_cancel₀ _ hx]
    congr 1
    ext
    simp
  have hset : {ζ : Fin μ → 𝔽 | ∀ i, ℓ (L.tailPt ζ i) = 0} = g ⁻¹' {0} := by
    ext ζ
    simp [g, funext_iff]
  rw [hset, ← PMF.toOuterMeasure_map_apply, uniform_map_addHom g hsurj,
    PMF.toOuterMeasure_uniformOfFintype_apply]
  simp [ZMod.card]

/-- The functionals on `𝔽` vanishing at `1`. -/
abbrev Ann1 (q : ℕ) (𝔽 : Type) [Field 𝔽] [Algebra (ZMod q) 𝔽] :=
  (Submodule.span (ZMod q) {(1 : 𝔽)}).dualAnnihilator

omit [Fintype 𝔽] [DecidableEq 𝔽] in
/-- **A proper span through `1` lies in a hyperplane through `1`**: some projective point of
`Ann1` vanishes at every `ζ'_i`. -/
theorem exists_proj_of_span_ne_top {κ : ℕ} (ζ' : Fin κ → 𝔽)
    (h : Submodule.span (ZMod q) (insert (1 : 𝔽) (Set.range ζ')) ≠ ⊤) :
    ∃ p : Projectivization (ZMod q) (Ann1 q 𝔽), ∀ i, (p.rep : Module.Dual (ZMod q) 𝔽) (ζ' i) = 0 := by
  obtain ⟨ℓ, hℓ0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  have hker : ∀ y ∈ insert (1 : 𝔽) (Set.range ζ'), ℓ y = 0 := fun y hy =>
    LinearMap.mem_ker.mp (hle (Submodule.subset_span hy))
  have hmemW : ℓ ∈ Ann1 q 𝔽 := by
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul, hker 1 (Set.mem_insert _ _), smul_zero]
  have hw0 : (⟨ℓ, hmemW⟩ : Ann1 q 𝔽) ≠ 0 := fun h0 => hℓ0 (congrArg Subtype.val h0)
  refine ⟨Projectivization.mk (ZMod q) (⟨ℓ, hmemW⟩ : Ann1 q 𝔽) hw0, fun i => ?_⟩
  set p := Projectivization.mk (ZMod q) (⟨ℓ, hmemW⟩ : Ann1 q 𝔽) hw0
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff (ZMod q) p.rep (⟨ℓ, hmemW⟩ : Ann1 q 𝔽)
      p.rep_nonzero hw0).mp
    (by rw [Projectivization.mk_rep])
  rw [← ha]
  simp only [Submodule.coe_smul_of_tower, LinearMap.smul_apply]
  rw [hker (ζ' i) (Set.mem_insert_of_mem _ ⟨i, rfl⟩), smul_zero]

omit [DecidableEq 𝔽] in
/-- **The hyperplanes through `1`**: there are `(q^{k−1} − 1)/(q − 1) ≤ 2q^{k−2}` of them. -/
theorem card_proj_ann1_le {kF : ℕ} (hk : Module.finrank (ZMod q) 𝔽 = kF) :
    Nat.card (Projectivization (ZMod q) (Ann1 q 𝔽)) ≤ 2 * q ^ (kF - 2) := by
  have hdim : Module.finrank (ZMod q) (Ann1 q 𝔽) = kF - 1 := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (Submodule.span (ZMod q) {(1 : 𝔽)})
    rw [finrank_span_singleton one_ne_zero, hk] at h
    show Module.finrank (ZMod q) ((Submodule.span (ZMod q) {(1 : 𝔽)}).dualAnnihilator) = kF - 1
    omega
  haveI : FiniteDimensional (ZMod q) ((Submodule.span (ZMod q) {(1 : 𝔽)}).dualAnnihilator) :=
    inferInstance
  have hW : Nat.card (Ann1 q 𝔽) = q ^ (kF - 1) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod q), hdim, Nat.card_zmod]
  rw [Projectivization.card'', hW, Nat.card_zmod]
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  rcases Nat.lt_or_ge kF 2 with h | h
  · have h0 : kF - 1 = 0 := by omega
    simp [h0]
  · obtain ⟨n, rfl⟩ : ∃ n, kF = n + 2 := ⟨kF - 2, by omega⟩
    rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega]
    apply Nat.div_le_of_le_mul
    have hpos : 1 ≤ q ^ n := Nat.one_le_pow _ _ (by omega)
    have key : q ^ (n + 1) ≤ (q - 1) * (2 * q ^ n) := by
      obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
      rw [show m + 2 - 1 = m + 1 by omega, pow_succ]
      nlinarith
    omega

/-- **`lemma:masked-eval`, the bound**: a uniform point is bad with probability at most
`(μ − κ)/#𝔽 + 2q^{k−2}/q^κ`, where `k = dim_{ℤ_q} 𝔽`. The second term is the paper's `2q^{k−2−κ}`
for `k ≥ 2`. At `k = 1` (`𝔽 = ℤ_q`) the subtraction `k − 2` truncates and the term is `2/q^κ`:
weaker than the paper's, and still sound. -/
theorem Layout.prob_not_good_le {μ κ N : ℕ} (L : Layout μ κ N) {kF : ℕ}
    (hk : Module.finrank (ZMod q) 𝔽 = kF) :
    (PMF.uniformOfFintype (Fin μ → 𝔽)).toOuterMeasure {ζ | ¬ L.Good q ζ} ≤
      ((μ - κ : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 + ((2 * q ^ (kF - 2) : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ κ := by
  classical
  haveI : Finite (Ann1 q 𝔽) := Module.finite_of_finite (ZMod q)
  haveI : Finite (Projectivization (ZMod q) (Ann1 q 𝔽)) :=
    (Projectivization.finite_iff_of_finite (ZMod q) (Ann1 q 𝔽)).mpr inferInstance
  letI : Fintype (Projectivization (ZMod q) (Ann1 q 𝔽)) := Fintype.ofFinite _
  have hsub : {ζ | ¬ L.Good q ζ} ⊆
      (⋃ i ∈ univ.filter (fun i : Fin μ => (i : ℕ) < μ - κ), {ζ : Fin μ → 𝔽 | ζ i = 0}) ∪
        ⋃ p : Projectivization (ZMod q) (Ann1 q 𝔽),
          {ζ | ∀ i, (p.rep : Module.Dual (ZMod q) 𝔽) (L.tailPt ζ i) = 0} := by
    intro ζ hζ
    simp only [Layout.Good, not_and_or, not_forall, Set.mem_setOf_eq] at hζ
    rcases hζ with ⟨i, hi, h0⟩ | h
    · left
      simp only [Set.mem_iUnion]
      exact ⟨i, by simpa using hi, by simpa using h0⟩
    · right
      obtain ⟨p, hp⟩ := exists_proj_of_span_ne_top (L.tailPt ζ) h
      exact Set.mem_iUnion.mpr ⟨p, hp⟩
  refine (MeasureTheory.measure_mono hsub).trans
    ((MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ ?_))
  · refine (MeasureTheory.measure_biUnion_finset_le _ _).trans ?_
    simp only [prob_coord_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : (univ.filter fun i : Fin μ => (i : ℕ) < μ - κ).card ≤ μ - κ := by
      calc (univ.filter fun i : Fin μ => (i : ℕ) < μ - κ).card ≤ (Finset.range (μ - κ)).card :=
            Finset.card_le_card_of_injOn (fun i => (i : ℕ))
              (fun i hi => by simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi
                              simpa using hi)
              (fun a _ b _ h => Fin.ext h)
        _ = μ - κ := Finset.card_range _
    rw [mul_one_div]
    gcongr
  · refine (MeasureTheory.measure_iUnion_fintype_le _ _).trans ?_
    have hrep : ∀ p : Projectivization (ZMod q) (Ann1 q 𝔽),
        (p.rep : Module.Dual (ZMod q) 𝔽) ≠ 0 := fun p h =>
      p.rep_nonzero (Subtype.ext h)
    simp only [fun p => prob_functional_tail_zero L _ (hrep p), Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ]
    rw [mul_one_div, ← Nat.card_eq_fintype_card]
    gcongr
    exact_mod_cast card_proj_ann1_le hk

end Bound

end CALLA.Hyper
