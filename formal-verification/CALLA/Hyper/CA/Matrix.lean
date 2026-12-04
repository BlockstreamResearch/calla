import CALLA.Hyper.CA.Terms
import CALLA.Hyper.CA.Weights

/-! # The CA digit matrix (`subsec:ca-protocol`, "The digit matrix")

* `bitsEquiv μ`: a number below `2^μ` as `μ` bits, most significant first (variable `0` is the
  paper's `T_1`); a matrix position `(row, column)` is the point `Fin.append (bits row) (bits col)`,
  so a point is the binary expansion of its row followed by that of its column.
* `CADig`: the digits of `n` entries: amount (`L'`), quotient (`L' − 1`), identifier (`L_id`) and
  blinder (`m` blocks of `dℓ`) digits. `digRC`: entry row `i` holds the amount at columns
  `0 … L'−1`, the quotient at `L' … 2L'−2`, the identifier at `2L'−1 …`; the blinder digits fill the
  rows after the entries, in order; no digit sits in the last row.
* `caLayout`: these positions as a piece-2 `Layout` (injective, off the mask points, which lie in
  the last row when `κ ≤ μ''`). -/

namespace CALLA.Hyper

open Finset

/-! ## Bits, most significant first -/

/-- `t < 2^μ` as `μ` bits, bit `i` the `(μ − 1 − i)`-th binary digit. -/
def bitsEquiv (μ : ℕ) : Fin (2 ^ μ) ≃ (Fin μ → Bool) :=
  finFunctionFinEquiv.symm.trans (Equiv.arrowCongr Fin.revPerm finTwoEquiv)

theorem bitsEquiv_apply (μ : ℕ) (t : Fin (2 ^ μ)) (i : Fin μ) :
    bitsEquiv μ t i = decide ((t : ℕ) / 2 ^ (μ - 1 - i) % 2 = 1) := by
  have hd : ∀ x : Fin 2, finTwoEquiv x = decide ((x : ℕ) = 1) := by decide
  simp only [bitsEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply, Function.comp_apply, hd,
    Fin.revPerm_symm, Fin.revPerm_apply]
  have hv : ((finFunctionFinEquiv.symm t i.rev : Fin 2) : ℕ) = (t : ℕ) / 2 ^ (i.rev : ℕ) % 2 := rfl
  rw [hv, Fin.val_rev, show μ - (i + 1) = μ - 1 - (i : ℕ) by omega]

theorem bitsEquiv_eq_true_iff (μ : ℕ) (t : Fin (2 ^ μ)) :
    (∀ i, bitsEquiv μ t i = true) ↔ (t : ℕ) = 2 ^ μ - 1 := by
  have htop : ∀ i, bitsEquiv μ ⟨2 ^ μ - 1, Nat.sub_lt (Nat.two_pow_pos μ) one_pos⟩ i = true := by
    intro i
    rw [bitsEquiv_apply, decide_eq_true_iff]
    have := Nat.testBit_two_pow_sub_one μ (μ - 1 - i)
    rw [Nat.testBit_eq_decide_div_mod_eq] at this
    simpa [show μ - 1 - (i : ℕ) < μ by have := i.2; omega] using this
  constructor
  · intro h
    have := (bitsEquiv μ).injective (funext fun i => (h i).trans (htop i).symm)
    exact congrArg Fin.val this
  · intro h i
    have : t = ⟨2 ^ μ - 1, Nat.sub_lt (Nat.two_pow_pos μ) one_pos⟩ := Fin.ext h
    rw [this]; exact htop i

/-- A mask point (`κ ≤ μ''`) lies in the last row: its row bits are all ones. -/
theorem isMask_append_row {μ' μ'' κ : ℕ} (hκ : κ ≤ μ'') {r : Fin μ' → Bool} {c : Fin μ'' → Bool}
    (h : IsMask κ (Fin.append r c)) : ∀ i, r i = true := fun i => by
  have := h (Fin.castAdd μ'' i) (by simp only [Fin.val_castAdd]; have := i.2; omega)
  simpa using this

/-! ## The digits and their positions -/

/-- The digits of `n` entries: amount, quotient, identifier and blinder digits of entry `i`. -/
abbrev CADig (n m L' Lid dℓ : ℕ) := Fin n × (Fin L' ⊕ Fin (L' - 1) ⊕ Fin Lid ⊕ (Fin m × Fin dℓ))

/-- The `(row, column)` of a digit, with `C` columns. -/
def digRC (n m L' dℓ C : ℕ) {Lid : ℕ} : CADig n m L' Lid dℓ → ℕ × ℕ
  | (i, Sum.inl k) => ((i : ℕ), (k : ℕ))
  | (i, Sum.inr (Sum.inl k)) => ((i : ℕ), L' + k)
  | (i, Sum.inr (Sum.inr (Sum.inl k))) => ((i : ℕ), 2 * L' - 1 + k)
  | (i, Sum.inr (Sum.inr (Sum.inr (j, c)))) =>
      (n + (((i : ℕ) * m + j) * dℓ + c) / C, (((i : ℕ) * m + j) * dℓ + c) % C)

/-- The sizes: an entry row fits in a row, all digits fit before the last row, `κ ≤ μ''`. -/
structure CAShape (n m L' Lid dℓ μ' μ'' κ : ℕ) : Prop where
  hcol : 2 * L' - 1 + Lid ≤ 2 ^ μ''
  hrow : n * 2 ^ μ'' + n * m * dℓ ≤ (2 ^ μ' - 1) * 2 ^ μ''
  hκ : κ ≤ μ''

variable {n m L' Lid dℓ μ' μ'' κ : ℕ}

theorem blinder_idx_lt {i : Fin n} {j : Fin m} {c : Fin dℓ} :
    ((i : ℕ) * m + j) * dℓ + c < n * m * dℓ := by
  have h1 : (i : ℕ) * m + j + 1 ≤ n * m := by
    have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.2)
    rw [Nat.succ_mul] at this; omega
  have h2 := Nat.mul_le_mul_right dℓ h1
  rw [Nat.add_mul, one_mul] at h2
  omega

theorem digRC_col_lt (S : CAShape n m L' Lid dℓ μ' μ'' κ) (g : CADig n m L' Lid dℓ) :
    (digRC n m L' dℓ (2 ^ μ'') g).2 < 2 ^ μ'' := by
  have hc := S.hcol
  rcases g with ⟨i, k | k | k | ⟨j, c⟩⟩ <;> simp only [digRC]
  · have := k.2; omega
  · have := k.2; omega
  · have := k.2; omega
  · exact Nat.mod_lt _ (Nat.two_pow_pos μ'')

theorem digRC_row_lt (S : CAShape n m L' Lid dℓ μ' μ'' κ) (g : CADig n m L' Lid dℓ) :
    (digRC n m L' dℓ (2 ^ μ'') g).1 < 2 ^ μ' - 1 := by
  have hr := S.hrow
  have hC := Nat.two_pow_pos μ''
  have hn : n ≤ 2 ^ μ' - 1 := by
    by_contra h'
    have := Nat.mul_lt_mul_of_pos_right (not_le.mp h') hC
    have := Nat.zero_le (n * m * dℓ)
    omega
  rcases g with ⟨i, k | k | k | ⟨j, c⟩⟩ <;> simp only [digRC]
  · have := i.2; omega
  · have := i.2; omega
  · have := i.2; omega
  · set t := ((i : ℕ) * m + j) * dℓ + c
    have ht : t < n * m * dℓ := blinder_idx_lt
    have h1 : (n + t / 2 ^ μ'') * 2 ^ μ'' < (2 ^ μ' - 1) * 2 ^ μ'' := by
      rw [Nat.add_mul]
      have := Nat.div_mul_le_self t (2 ^ μ'')
      omega
    exact Nat.lt_of_mul_lt_mul_right h1

theorem mul_add_inj {a b a' b' w : ℕ} (hb : b < w) (hb' : b' < w) (h : a * w + b = a' * w + b') :
    a = a' ∧ b = b' := by
  have hw : 0 < w := lt_of_le_of_lt (Nat.zero_le _) hb
  have h1 := congrArg (· / w) h
  have h2 := congrArg (· % w) h
  simp only [add_comm (a * w), add_comm (a' * w), Nat.add_mul_div_right _ _ hw,
    Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hb', Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hb', zero_add] at h1 h2
  exact ⟨h1, h2⟩

theorem digRC_injective (S : CAShape n m L' Lid dℓ μ' μ'' κ) :
    Function.Injective (digRC n m L' dℓ (2 ^ μ'') (Lid := Lid)) := by
  intro g g' hgg
  have hcolg := digRC_col_lt S g
  have hC := Nat.two_pow_pos μ''
  rcases g with ⟨i, k | k | k | ⟨j, c⟩⟩ <;> rcases g' with ⟨i', k' | k' | k' | ⟨j', c'⟩⟩ <;>
    simp only [digRC, Prod.mk.injEq] at hgg <;> obtain ⟨hr, hc⟩ := hgg
  all_goals first
    | (exfalso; have := k.2; have := k'.2; omega)
    | (exfalso; have h1 := i.2; rw [hr] at h1; simp at h1; done)
    | (exfalso; have h1 := i'.2; rw [← hr] at h1; simp at h1; done)
    | (refine Prod.ext (Fin.ext hr) ?_
       simp only [Sum.inl.injEq, Sum.inr.injEq]
       exact Fin.ext (by omega))
    | skip
  -- two blinder digits
  · have ht : ((i : ℕ) * m + j) * dℓ + c = ((i' : ℕ) * m + j') * dℓ + c' := by
      rw [← Nat.div_add_mod (((i : ℕ) * m + j) * dℓ + c) (2 ^ μ''),
        ← Nat.div_add_mod (((i' : ℕ) * m + j') * dℓ + c') (2 ^ μ''), hc, show
          (((i : ℕ) * m + j) * dℓ + c) / 2 ^ μ'' = (((i' : ℕ) * m + j') * dℓ + c') / 2 ^ μ'' by omega]
    obtain ⟨h1, h2⟩ := mul_add_inj c.2 c'.2 ht
    obtain ⟨h3, h4⟩ := mul_add_inj j.2 j'.2 h1
    exact Prod.ext (Fin.ext h3) (by
      simp only [Sum.inr.injEq, Prod.mk.injEq]; exact ⟨Fin.ext h4, Fin.ext h2⟩)

/-- The point of a digit. -/
def digPt (S : CAShape n m L' Lid dℓ μ' μ'' κ) (g : CADig n m L' Lid dℓ) : Fin (μ' + μ'') → Bool :=
  Fin.append (bitsEquiv μ' ⟨_, (digRC_row_lt S g).trans_le (Nat.sub_le _ _)⟩)
    (bitsEquiv μ'' ⟨_, digRC_col_lt S g⟩)

theorem digPt_injective (S : CAShape n m L' Lid dℓ μ' μ'' κ) : Function.Injective (digPt S) := by
  intro g g' h
  have h' := (Fin.appendEquiv μ' μ'').injective (show Fin.appendEquiv μ' μ'' (_, _) =
    Fin.appendEquiv μ' μ'' (_, _) from h)
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at h'
  exact digRC_injective S (Prod.ext h'.1 h'.2)

theorem digPt_not_mask (S : CAShape n m L' Lid dℓ μ' μ'' κ) (g : CADig n m L' Lid dℓ) :
    ¬ IsMask κ (digPt S g) := fun h => by
  have hrow := (bitsEquiv_eq_true_iff μ' _).mp (isMask_append_row S.hκ h)
  have := digRC_row_lt S g
  simp only at hrow
  omega

/-- **The CA layout** as a piece-2 `Layout`. -/
noncomputable def caLayout (S : CAShape n m L' Lid dℓ μ' μ'' κ) :
    Layout (μ' + μ'') κ (Fintype.card (CADig n m L' Lid dℓ)) where
  hκ := S.hκ.trans (Nat.le_add_left _ _)
  pos := ⟨fun j => digPt S ((Fintype.equivFin _).symm j),
    (digPt_injective S).comp (Fintype.equivFin _).symm.injective⟩
  pos_not_mask := fun _ => digPt_not_mask S _

/-! ## The matrix, the CA data and the public vectors -/

/-- The last row is no entry row. -/
theorem n_le_of_shape (S : CAShape n m L' Lid dℓ μ' μ'' κ) : n ≤ 2 ^ μ' - 1 := by
  have h : n * 2 ^ μ'' ≤ (2 ^ μ' - 1) * 2 ^ μ'' := le_trans (Nat.le_add_right _ _) S.hrow
  exact Nat.le_of_mul_le_mul_right h (Nat.two_pow_pos μ'')

section Vectors

variable {q : ℕ} [Fact q.Prime] {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] {N : ℕ}

/-- The matrix of `ẑ`: row `rr`, column `cc`. -/
noncomputable def Zof (L : Layout (μ' + μ'') κ N) (z : Fin N → ZMod q)
    (r : (Fin κ → Bool) → ZMod q) (α₀ : ZMod q) : (Fin μ' → Bool) → (Fin μ'' → Bool) → ZMod q :=
  fun rr cc => L.zhat z r α₀ (Fin.append rr cc)

theorem ztM_Zof (L : Layout (μ' + μ'') κ N) (z : Fin N → ZMod q) (r : (Fin κ → Bool) → ZMod q)
    (α₀ : ZMod q) : ztM (𝔽 := 𝔽) (Zof L z r α₀) = L.ztil z r α₀ := by
  unfold ztM Zof Layout.ztil
  congr 1
  funext b
  rw [show Fin.append (rowPt b) (colPt b) = b from Fin.append_castAdd_natAdd]

/-- The entries' data read from the digits. -/
def caData (σ : Fin n → Bool) (zD : CADig n m L' Lid dℓ → ZMod q) (β : ZMod q) :
    CAData q n L' Lid where
  σ := σ
  u i k := zD (i, Sum.inl k)
  ω i k := zD (i, Sum.inr (Sum.inl k))
  a i k := zD (i, Sum.inr (Sum.inr (Sum.inl k)))
  β := β

theorem entry_lt (S : CAShape n m L' Lid dℓ μ' μ'' κ) (i : Fin n) : (i : ℕ) < 2 ^ μ' := by
  have hr := S.hrow
  have hC := Nat.two_pow_pos μ''
  have hn : n ≤ 2 ^ μ' - 1 := by
    by_contra h'
    have := Nat.mul_lt_mul_of_pos_right (not_le.mp h') hC
    have := Nat.zero_le (n * m * dℓ)
    omega
  have := i.2
  omega

/-- The row of entry `i`. -/
def rowE (S : CAShape n m L' Lid dℓ μ' μ'' κ) (i : Fin n) : Fin μ' → Bool :=
  bitsEquiv μ' ⟨i, entry_lt S i⟩

/-- The number of a row and of a column. -/
def rowNum (rr : Fin μ' → Bool) : ℕ := (bitsEquiv μ').symm rr
def colNum (cc : Fin μ'' → Bool) : ℕ := (bitsEquiv μ'').symm cc

/-- `sgn`: `(−1)^{σ_i}` at entry row `i`, `0` elsewhere. -/
def sgnV (σ : Fin n → Bool) (rr : Fin μ' → Bool) : 𝔽 :=
  if h : rowNum rr < n then sgnR (σ ⟨_, h⟩) else 0

/-- `ent`: `1` at the entry rows, `0` elsewhere. -/
def entV (n : ℕ) (rr : Fin μ' → Bool) : 𝔽 := if rowNum rr < n then 1 else 0

/-- `ev`: `τ^k` at amount column `k`, `(τ − β) τ^k` at quotient column `L' + k`, `0` elsewhere. -/
def evV (L' : ℕ) (β τ : 𝔽) (cc : Fin μ'' → Bool) : 𝔽 :=
  if colNum cc < L' then τ ^ colNum cc
  else if colNum cc < 2 * L' - 1 then (τ - β) * τ ^ (colNum cc - L') else 0

/-- `fp`: `θ_k` at identifier column `2L' − 1 + k`, `0` elsewhere. -/
def fpV (L' : ℕ) (θ : Fin Lid → 𝔽) (cc : Fin μ'' → Bool) : 𝔽 :=
  if h : 2 * L' - 1 ≤ colNum cc ∧ colNum cc - (2 * L' - 1) < Lid then θ ⟨_, h.2⟩ else 0

theorem colNum_bits (c : Fin (2 ^ μ'')) : colNum (bitsEquiv μ'' c) = c := by
  simp [colNum]

omit [Fact q.Prime] in
/-- `ẑ` at the point of a digit is the digit. -/
theorem zhat_digPt (S : CAShape n m L' Lid dℓ μ' μ'' κ) (z : Fin (Fintype.card (CADig n m L' Lid dℓ)) → ZMod q)
    (r : (Fin κ → Bool) → ZMod q) (α₀ : ZMod q) (g : CADig n m L' Lid dℓ) :
    (caLayout S).zhat z r α₀ (digPt S g) = z (Fintype.equivFin _ g) := by
  have := (caLayout S).zhat_pos z r α₀ (Fintype.equivFin _ g)
  simp only [caLayout, Function.Embedding.coeFn_mk, Equiv.symm_apply_apply] at this
  exact this

/-- **Entry row `i` against `ev`**: `Σ_j Z_{i,j} ev_j = u_i(τ) + (τ − β) ω_i(τ)`. -/
theorem rowEv_eq (S : CAShape n m L' Lid dℓ μ' μ'' κ) (σ : Fin n → Bool)
    (z : Fin (Fintype.card (CADig n m L' Lid dℓ)) → ZMod q) (r : (Fin κ → Bool) → ZMod q)
    (α₀ β : ZMod q) (τ : 𝔽) (i : Fin n) :
    ∑ cc, algebraMap (ZMod q) 𝔽 (Zof (caLayout S) z r α₀ (rowE S i) cc) *
        evV L' (algebraMap (ZMod q) 𝔽 β) τ cc =
      Polynomial.aeval τ (termPoly (caData σ (fun g => z (Fintype.equivFin _ g)) β) i) := by
  have hc := S.hcol
  -- the columns of the amount and quotient digits
  let e : Fin L' ⊕ Fin (L' - 1) → Fin μ'' → Bool := Sum.elim
    (fun k => bitsEquiv μ'' ⟨k, by have := k.2; omega⟩)
    (fun k => bitsEquiv μ'' ⟨L' + k, by have := k.2; omega⟩)
  have he : Function.Injective e := by
    intro x y hxy
    rcases x with k | k <;> rcases y with k' | k' <;>
      simp only [e, Sum.elim_inl, Sum.elim_inr, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at hxy
    · rw [Fin.ext hxy]
    · have := k.2; omega
    · have := k.2; omega
    · rw [show k = k' from Fin.ext (by omega)]
  rw [← Fintype.sum_of_injective e he
    (fun x => Sum.elim (fun k => algebraMap (ZMod q) 𝔽 (z (Fintype.equivFin _ (i, Sum.inl k))) * τ ^ (k : ℕ))
      (fun k => algebraMap (ZMod q) 𝔽 (z (Fintype.equivFin _ (i, Sum.inr (Sum.inl k)))) *
        ((τ - algebraMap (ZMod q) 𝔽 β) * τ ^ (k : ℕ))) x)]
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, termPoly, digPoly, caData, map_add, map_mul, map_sub,
      map_sum, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_X_pow, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  · intro cc hcc
    have hcol : ¬ colNum cc < 2 * L' - 1 := fun hlt => hcc (by
      by_cases hk : colNum cc < L'
      · refine ⟨Sum.inl ⟨colNum cc, hk⟩, ?_⟩
        simp [e, colNum]
      · refine ⟨Sum.inr ⟨colNum cc - L', by omega⟩, ?_⟩
        simp only [e, Sum.elim_inr]
        conv_rhs => rw [← (bitsEquiv μ'').apply_symm_apply cc]
        congr 1; ext; simp only [colNum] at hk hlt ⊢; omega)
    simp [evV, hcol, show ¬ colNum cc < L' by omega]
  · rintro (k | k)
    · simp only [e, Sum.elim_inl, Zof, evV, colNum_bits, if_pos k.2]
      rw [show Fin.append (rowE S i) (bitsEquiv μ'' ⟨k, _⟩) = digPt S (i, Sum.inl k) from rfl,
        zhat_digPt]
    · simp only [e, Sum.elim_inr, Zof, evV, colNum_bits]
      rw [if_neg (by omega), if_pos (by have := k.2; omega), Nat.add_sub_cancel_left,
        show Fin.append (rowE S i) (bitsEquiv μ'' ⟨L' + k, _⟩) = digPt S (i, Sum.inr (Sum.inl k))
          from rfl, zhat_digPt]

/-- **Entry row `i` against `fp`**: `Σ_j Z_{i,j} fp_j = f(a_i)`. -/
theorem rowFp_eq (S : CAShape n m L' Lid dℓ μ' μ'' κ) (σ : Fin n → Bool)
    (z : Fin (Fintype.card (CADig n m L' Lid dℓ)) → ZMod q) (r : (Fin κ → Bool) → ZMod q)
    (α₀ β : ZMod q) (θ : Fin Lid → 𝔽) (i : Fin n) :
    ∑ cc, algebraMap (ZMod q) 𝔽 (Zof (caLayout S) z r α₀ (rowE S i) cc) * fpV L' θ cc =
      fpr θ ((caData σ (fun g => z (Fintype.equivFin _ g)) β).a i) := by
  have hc := S.hcol
  let e : Fin Lid → Fin μ'' → Bool := fun k => bitsEquiv μ'' ⟨2 * L' - 1 + k, by have := k.2; omega⟩
  have he : Function.Injective e := fun x y hxy => by
    simp only [e, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at hxy
    exact Fin.ext (by omega)
  rw [← Fintype.sum_of_injective e he
    (fun k => algebraMap (ZMod q) 𝔽 (z (Fintype.equivFin _ (i, Sum.inr (Sum.inr (Sum.inl k))))) * θ k)]
  · simp only [fpr, caData]
    exact Finset.sum_congr rfl fun k _ => by ring
  · intro cc hcc
    have : ¬ (2 * L' - 1 ≤ colNum cc ∧ colNum cc - (2 * L' - 1) < Lid) := fun ⟨h1, h2⟩ => hcc
      ⟨⟨colNum cc - (2 * L' - 1), h2⟩, by
        simp only [e]
        conv_rhs => rw [← (bitsEquiv μ'').apply_symm_apply cc]
        congr 1; ext; simp only [colNum] at h1 ⊢; omega⟩
    rw [fpV, dif_neg this, mul_zero]
  · intro k
    simp only [e, Zof, fpV, colNum_bits]
    rw [dif_pos ⟨Nat.le_add_right _ _, by simp⟩,
      show Fin.append (rowE S i) (bitsEquiv μ'' ⟨2 * L' - 1 + k, _⟩) =
        digPt S (i, Sum.inr (Sum.inr (Sum.inl k))) from rfl, zhat_digPt]
    congr 2; ext; simp

end Vectors

end CALLA.Hyper
