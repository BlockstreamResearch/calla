import CALLA.Hyper.CA.Instance

/-! # The CA link: lookups and weights give `R^LU_CA` (`subsec:ca-protocol`)

With `Z` the matrix of the CA layout (`caLayout`) and `η` any row vector:

* `weights_of_errInv`: the weight constraints at every row but the last give, at every entry row,
  `η_i (ψ − f(a_i)) = 1`, so every weight is defined and `η_i = (ψ − f(a_i))⁻¹`;
* `hsum_Pbal_CA`: with these weights, `Σ_b P_bal(b)` is the scalar balance;
* `balance_iff_Dpoly`: `R^LU_CA`'s per-asset balance in `R_q = ℤ_q[X]/(X^d + 1)` is `D_A = 0` in
  `ℤ_q[X]` for every `A` (`deg D_A < L' ≤ d`);
* `ca_link`: the lookups (`rel_caLU_iff`), the weight constraints and `Σ P_bal = 0` give a witness of
  `R^LU_CA`, or some `D_A ≠ 0` while every weight is defined and the scalar balance holds; for any
  `A₀` with `D_{A₀} ≠ 0` fixed by the digits, `separation_cases` splits the latter into
  `lemma:ca-separation`'s events. -/

namespace CALLA.Hyper

open CALLA.Arith LNP22 Finset Polynomial

variable {q d : ℕ} [NeZero d] [Fact q.Prime] {h : ℕ}

/-! ## The entries' data -/

/-- The entries' data of a statement and a list of entries, `β = 2^ℓ`. -/
def caDataL (n : ℕ) {m ℓ L' : ℕ} (x : CALLA.Stmt (Fin h → ZMod q)) (w : List (EntryCA q d m ℓ L')) :
    CAData q n L' (256 / ℓ) where
  σ i := sgnAt x i
  u i := (w.getD i 0).1
  ω i := (w.getD i 0).2.2.2
  a i := (w.getD i 0).2.1
  β := 2 ^ ℓ

/-- The data read from `z` are the decoded entries' data. -/
theorem caData_zOf {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] {κA r s k : ℕ} (n m L ℓ : ℕ)
    (pp : FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d (HLParams q d κA (mWCA n m d) r s k))
    (x : CALLA.Stmt (Fin h → ZMod q)) (xW : Fin (mWCA n m d) → Rq q d) :
    caData (fun i : Fin n => sgnAt x i)
        (fun g : CADig n m (L / ℓ) (256 / ℓ) (d / ℓ) =>
          zOf (negacyclic q d) (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) xW Fin.elim0 (Fintype.equivFin _ g))
        (2 ^ ℓ) =
      caDataL n x (decodeCA n m ℓ (L / ℓ) xW) := by
  simp only [zOf_caLU]
  rfl

/-! ## The weights and the scalar balance -/

section Weights

variable {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] {n m L' Lid dℓ μ' μ'' κ : ℕ}

theorem rowNum_rowE (S : CAShape n m L' Lid dℓ μ' μ'' κ) (i : Fin n) : rowNum (rowE S i) = i := by
  simp [rowNum, rowE]

/-- No entry row is the last row. -/
theorem not_isMask_rowE (S : CAShape n m L' Lid dℓ μ' μ'' κ) (i : Fin n) : ¬ IsMask 0 (rowE S i) := by
  intro hm
  have h1 : ∀ j, rowE S i j = true := fun j => hm j (by rw [Nat.sub_zero]; exact j.2)
  rw [rowE, bitsEquiv_eq_true_iff] at h1
  have hr := S.hrow
  have hC := Nat.two_pow_pos μ''
  have hn : n ≤ 2 ^ μ' - 1 := by
    by_contra h'
    have := Nat.mul_lt_mul_of_pos_right (not_le.mp h') hC
    have := Nat.zero_le (n * m * dℓ)
    omega
  have := i.2
  simp only at h1
  omega

theorem sgnV_rowE (S : CAShape n m L' Lid dℓ μ' μ'' κ) (σ : Fin n → Bool) (i : Fin n) :
    sgnV (𝔽 := 𝔽) σ (rowE S i) = sgnR (σ i) := by
  simp [sgnV, rowNum_rowE]

/-- **The weights are defined**: the weight constraint of entry row `i` is
`η_i (ψ − f(a_i)) = 1`. -/
theorem weights_of_errInv (S : CAShape n m L' Lid dℓ μ' μ'' κ) (σ : Fin n → Bool)
    (z : Fin (Fintype.card (CADig n m L' Lid dℓ)) → ZMod q) (r : (Fin κ → Bool) → ZMod q)
    (α₀ β : ZMod q) (ψ : 𝔽) (θ : Fin Lid → 𝔽) (η : (Fin μ' → Bool) → 𝔽)
    (hinv : ∀ rr, errInv ψ η (entV n) (fpV L' θ) (Zof (caLayout S) z r α₀) rr = 0) (i : Fin n) :
    η (rowE S i) * (ψ - fpr θ ((caData σ (fun g => z (Fintype.equivFin _ g)) β).a i)) = 1 := by
  have := hinv (rowE S i)
  rw [errInv, if_neg (not_isMask_rowE S i), entV, rowNum_rowE, if_pos i.2, sub_eq_zero,
    rowFp_eq S σ z r α₀ β θ i] at this
  exact this

/-- **`Σ_b P_bal(b)` is the scalar balance** once `η_i = (ψ − f(a_i))⁻¹` at the entry rows; the
other rows have `sgn = 0`. -/
theorem hsum_Pbal_CA (S : CAShape n m L' Lid dℓ μ' μ'' κ) (σ : Fin n → Bool)
    (z : Fin (Fintype.card (CADig n m L' Lid dℓ)) → ZMod q) (r : (Fin κ → Bool) → ZMod q)
    (α₀ β : ZMod q) (ψ τ : 𝔽) (θ : Fin Lid → 𝔽) (η : (Fin μ' → Bool) → 𝔽)
    (hη : ∀ i, η (rowE S i) =
      (ψ - fpr θ ((caData σ (fun g => z (Fintype.equivFin _ g)) β).a i))⁻¹) :
    hsum (Pbal (sgnV σ) η (evV L' (algebraMap (ZMod q) 𝔽 β) τ) (Zof (caLayout S) z r α₀)) =
      ∑ i, sgnR ((caData σ (fun g => z (Fintype.equivFin _ g)) β).σ i) *
        (ψ - fpr θ ((caData σ (fun g => z (Fintype.equivFin _ g)) β).a i))⁻¹ *
          Polynomial.aeval τ (termPoly (caData σ (fun g => z (Fintype.equivFin _ g)) β) i) := by
  have hinj : Function.Injective (rowE S) := fun i j hij => by
    have := congrArg rowNum hij
    rw [rowNum_rowE, rowNum_rowE] at this
    exact Fin.ext this
  rw [hsum_Pbal, ← Fintype.sum_of_injective (rowE S) hinj (fun i => ∑ cc, sgnV σ (rowE S i) *
    η (rowE S i) * algebraMap (ZMod q) 𝔽 (Zof (caLayout S) z r α₀ (rowE S i) cc) *
      evV L' (algebraMap (ZMod q) 𝔽 β) τ cc)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hη i, ← rowEv_eq S σ z r α₀ β τ i, Finset.mul_sum, sgnV_rowE]
    exact Finset.sum_congr rfl fun cc _ => by dsimp only [caData]; ring
  · intro rr hrr
    have : ¬ rowNum rr < n := fun hlt => hrr ⟨⟨rowNum rr, hlt⟩, by simp [rowE, rowNum]⟩
    simp [sgnV, this]
  · intro i
    rfl

end Weights

/-! ## The balance in `R_q` -/

section Balance

variable {m ℓ : ℕ}

/-- A digit vector of length at most `d`, as an element of `R_q`, is its polynomial mod `X^d + 1`. -/
theorem ofDigits_eq_mk {N : ℕ} (hN : N ≤ d) (v : Fin N → ZMod q) :
    (ofDigits v : Rq q d) = AdjoinRoot.mk _ (digPoly v) := by
  simp only [ofDigits, ofCoefs, digPoly, map_sum, map_mul, AdjoinRoot.mk_C, map_pow,
    AdjoinRoot.mk_X]
  change (basisRq q d).equivFun.symm _ = _
  rw [Module.Basis.equivFun_symm_apply]
  simp only [basisRq_apply, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
  refine (Fintype.sum_of_injective (Fin.castLE hN) (Fin.castLE_injective hN) _ _
    (fun j hj => ?_) (fun k => ?_)).symm
  · rw [dif_neg (fun h' => hj ⟨⟨j, h'⟩, rfl⟩), map_zero, zero_mul]
  · simp

/-- `termCA` is the image of `(−1)^σ (u + (X − 2^ℓ) ω)`. -/
theorem termCA_eq_mk {L' : ℕ} (hL' : L' ≤ d) (p : (Bool × (Fin h → ZMod q)) × EntryCA q d m ℓ L') :
    termCA p = AdjoinRoot.mk _
      (C (sgnR p.1.1) * (digPoly p.2.1 + (X - C (2 ^ ℓ)) * digPoly p.2.2.2.2)) := by
  have hβ : (βR ℓ : Rq q d) = AdjoinRoot.mk _ (C (2 ^ ℓ)) := by
    rw [βR, AdjoinRoot.mk_C, map_pow, map_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  obtain ⟨⟨b, c⟩, e⟩ := p
  rw [termCA, ofDigits_eq_mk hL', ofDigits_eq_mk (by omega : L' - 1 ≤ d), hβ]
  cases b <;> simp [sgnR, AdjoinRoot.mk_X]

/-- **`R^LU_CA`'s balance is `D_A = 0`** for every `A`: `deg D_A < L' ≤ d`, and
`X^d + 1 ∣ D_A` forces `D_A = 0`. -/
theorem balance_iff_Dpoly {n L : ℕ} (hL : L / ℓ ≤ d) {x : CALLA.Stmt (Fin h → ZMod q)}
    {w : List (EntryCA q d m ℓ (L / ℓ))} (hx : x.length = n) (hw : w.length = n) :
    (∀ a, (((x.zip w).filter fun p => p.2.2.1 = a).map termCA).sum = 0) ↔
      ∀ A, Dpoly (caDataL n x w) A = 0 := by
  have key : ∀ a, (((x.zip w).filter fun p => p.2.2.1 = a).map termCA).sum =
      AdjoinRoot.mk _ (Dpoly (caDataL n x w) a) := fun a => by
    rw [sum_map_filter, sum_zip_getD (false, 0) 0 hx hw]
    simp only [Dpoly, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [caDataL, termPoly]
    split_ifs with h1 h2 h2
    · exact termCA_eq_mk hL _
    · exact absurd (by simpa using h1) h2
    · exact absurd h2 (by simpa using h1)
    · rfl
  have hdeg : ∀ A, (Dpoly (caDataL n x w) A).natDegree < (X ^ d + C (1 : ZMod q)).natDegree :=
    fun A => by
      rw [natDegree_cyc]
      have := natDegree_Dpoly_le (caDataL n x w) A
      have := NeZero.pos d
      omega
  simp only [key, AdjoinRoot.mk_eq_zero]
  exact forall_congr' fun A =>
    ⟨fun hd => eq_zero_of_dvd_of_natDegree_lt hd (hdeg A), fun h0 => h0 ▸ dvd_zero _⟩

end Balance

/-! ## The link -/

/-- **The CA link** (`subsec:ca-protocol`): the lookups, the weight constraints and `Σ P_bal = 0`
give a witness of `R^LU_CA`, or some `D_A ≠ 0` while every weight is defined and the scalar balance
holds (for any `η`). The latter is `lemma:ca-separation`'s event for every `A₀` with
`D_{A₀} ≠ 0`, so its bounds apply at an `A₀` fixed by the digits (`separation_cases`). -/
theorem ca_link {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] [DecidableEq 𝔽]
    {n m L ℓ ν μ' μ'' κ κA r s k : ℕ} (S : CAShape n m (L / ℓ) (256 / ℓ) (d / ℓ) μ' μ'' κ)
    (hℓd : ℓ ∣ d) (hd : d ∣ 256) (hL : L ≤ d) (hν : n ≤ ν) (γ : ℝ)
    (pp : FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d (HLParams q d κA (mWCA n m d) r s k))
    {x : CALLA.Stmt (Fin h → ZMod q)} (hx : x.length = n) (xW : Fin (mWCA n m d) → Rq q d)
    (rm : (Fin κ → Bool) → ZMod q) (α₀ : ZMod q) (ψ τ : 𝔽) (θ : Fin (256 / ℓ) → 𝔽)
    (η : (Fin μ' → Bool) → 𝔽)
    (hrel : RelLU (negacyclic q d) γ (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) xW Fin.elim0)
    (hinv : ∀ rr, errInv ψ η (entV n) (fpV (L / ℓ) θ) (Zof (caLayout S)
      (zOf (negacyclic q d) (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) xW Fin.elim0) rm α₀) rr = 0)
    (hbal : hsum (Pbal (sgnV fun i : Fin n => sgnAt x i) η
      (evV (L / ℓ) (algebraMap (ZMod q) 𝔽 (2 ^ ℓ)) τ) (Zof (caLayout S)
        (zOf (negacyclic q d) (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) xW Fin.elim0) rm α₀)) = 0) :
    RCALU ν L m ℓ pp x (decodeCA n m ℓ (L / ℓ) xW) ∨
      ((∃ A₀, Dpoly (caDataL n x (decodeCA n m ℓ (L / ℓ) xW)) A₀ ≠ 0) ∧
        WeightsDefined (caDataL n x (decodeCA n m ℓ (L / ℓ) xW)) ψ θ ∧
        ScalarBalance (caDataL n x (decodeCA n m ℓ (L / ℓ) xW)) ψ θ τ) := by
  have hw : (decodeCA n m ℓ (L / ℓ) xW).length = n := by simp [decodeCA]
  have hD := caData_zOf (𝔽 := 𝔽) n m L ℓ pp x xW
  have hform := (rel_caLU_iff hℓd hd hL γ pp x xW).mp hrel
  rcases em (∀ A, Dpoly (caDataL n x (decodeCA n m ℓ (L / ℓ) xW)) A = 0) with h0 | h0
  · exact Or.inl ((rcalu_iff pp hx hw).mpr ⟨hν, hform,
      (balance_iff_Dpoly (le_trans (Nat.div_le_self _ _) hL) hx hw).mpr h0⟩)
  · right
    have hwt := weights_of_errInv S (fun i => sgnAt x i) _ rm α₀ (2 ^ ℓ) ψ θ η hinv
    have hbal' := hsum_Pbal_CA S (fun i => sgnAt x i) _ rm α₀ (2 ^ ℓ) ψ τ θ η
      (fun i => eq_inv_of_mul_eq_one_left (hwt i))
    rw [hbal, hD] at hbal'
    rw [hD] at hwt
    refine ⟨not_forall.mp h0, fun i hi => ?_, hbal'.symm⟩
    have := hwt i
    rw [← hi, sub_self, mul_zero] at this
    exact zero_ne_one this

end CALLA.Hyper
