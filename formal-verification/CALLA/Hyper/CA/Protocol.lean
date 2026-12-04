import CALLA.Hyper.LookupSound
import CALLA.Hyper.CA.Matrix

/-! # The CA protocol: the sum-check on `Q + λ_bal P_bal + λ_inv P_inv` (`subsec:ca-protocol`)

Generic over any layout on `μ' + μ''` variables (rows first), any table sums and any public
vectors `sgn`, `ent` (per row) and `ev`, `fp` (per column), as `Lookup.lean` and `LookupSound.lean`
are for `R_LU`; `Z` is the matrix of `ẑ` (`Zof`), so `z̃` is the layout's `ztil`.

* `Qca`: the sum-check polynomial `Q + λ_bal P_bal + λ_inv P_inv + εG`; `hsum_Qca` splits its sum,
  `degreeOf_Qca_le` bounds its degree by `#𝒯 + 2` when `#𝒯 ≥ 2`;
* `qcaVal`: the verifier's `Q_CA(ζ)` from public data and the claimed `v = z̃(ζ)`, `v_η = η̃(ζ')`;
  `eval_Qca` ties it to the true values. -/

namespace CALLA.Hyper

open MvPolynomial Finset

variable {q : ℕ} [Fact q.Prime] {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] {μ' μ'' κ N J : ℕ}

/-! ## Points of the matrix -/

/-- `ζ'`: the row variables of a point. -/
def rowF (ζ : Fin (μ' + μ'') → 𝔽) : Fin μ' → 𝔽 := fun i => ζ (Fin.castAdd μ'' i)

/-- `ζ''`: the column variables of a point. -/
def colF (ζ : Fin (μ' + μ'') → 𝔽) : Fin μ'' → 𝔽 := fun j => ζ (Fin.natAdd μ' j)

omit [Fact q.Prime] in
theorem eval_liftR (p : MvPolynomial (Fin μ') 𝔽) (ζ : Fin (μ' + μ'') → 𝔽) :
    eval ζ (liftR (μ'' := μ'') p) = eval (rowF ζ) p := by
  rw [liftR, eval_rename]
  rfl

omit [Fact q.Prime] in
theorem eval_liftC (p : MvPolynomial (Fin μ'') 𝔽) (ζ : Fin (μ' + μ'') → 𝔽) :
    eval ζ (liftC (μ' := μ') p) = eval (colF ζ) p := by
  rw [liftC, eval_rename]
  rfl

/-! ## The polynomial and the final check -/

variable (L : Layout (μ' + μ'') κ N) (𝒯 : Finset (ZMod q)) (α₀ : ZMod q) (z : Fin N → ZMod q)
  (r : (Fin κ → Bool) → ZMod q) (φ : Fin J → Fin N → ZMod q → 𝔽) (H : Fin J → 𝔽) (g₀ : 𝔽)
  (gs : Fin (μ' + μ'') → Fin (𝒯.card + 2) → 𝔽) (σG : 𝔽) (sgn ent η : (Fin μ' → Bool) → 𝔽)
  (ev fp : (Fin μ'' → Bool) → 𝔽) (ψ : 𝔽)

/-- **The polynomial of the CA sum-check**, `Q + λ_bal P_bal + λ_inv P_inv + εG`
(`subsec:ca-protocol`), with `Z` the matrix of `ẑ`. -/
noncomputable def Qca (lam : Fin J → 𝔽) (ξ : Fin (μ' + μ'') → 𝔽) (ε : 𝔽) (ξinv : Fin μ' → 𝔽)
    (l : Fin 2 → 𝔽) : MvPolynomial (Fin (μ' + μ'')) 𝔽 :=
  Qε L 𝒯 α₀ z r φ g₀ gs lam ξ ε + C (l 0) * Pbal sgn η ev (Zof L z r α₀) +
    C (l 1) * Pinv ξinv ψ η ent fp (Zof L z r α₀)

/-- `P_bal(ζ) = sgñ(ζ')·v_η·ev~(ζ'')·v`. -/
noncomputable def pbalVal (ζ : Fin (μ' + μ'') → 𝔽) (vη v : 𝔽) : 𝔽 :=
  eval (rowF ζ) (mle sgn) * vη * eval (colF ζ) (mle ev) * v

/-- `P_inv(ζ) = eq(ξ_inv, ζ')·sel'(ζ')·(v_η·(2^{−μ''}ψ − fp~(ζ'')·v) − 2^{−μ''}·ent~(ζ'))`. -/
noncomputable def pinvVal (ξinv : Fin μ' → 𝔽) (ζ : Fin (μ' + μ'') → 𝔽) (vη v : 𝔽) : 𝔽 :=
  eqF ξinv (rowF ζ) * eval (rowF ζ) (sel μ' 0) *
    (vη * (inv2 𝔽 μ'' * ψ - eval (colF ζ) (mle fp) * v) - inv2 𝔽 μ'' * eval (rowF ζ) (mle ent))

/-- **The verifier's `Q_CA(ζ)`**: public data, the claimed `v = z̃(ζ)` and `v_η = η̃(ζ')` only. -/
noncomputable def qcaVal (lam : Fin J → 𝔽) (ξ : Fin (μ' + μ'') → 𝔽) (ξinv : Fin μ' → 𝔽)
    (l : Fin 2 → 𝔽) (ζ : Fin (μ' + μ'') → 𝔽) (v vη : 𝔽) : 𝔽 :=
  qVal L 𝒯 (batchφ lam φ) ξ ζ v + l 0 * pbalVal sgn ev ζ vη v + l 1 * pinvVal ent fp ψ ξinv ζ vη v

/-- **The final check**: with `v = z̃(ζ)`, `v_η = η̃(ζ')`, the verifier's value plus `εG(ζ)` is
`(Q_CA + εG)(ζ)`. -/
theorem eval_Qca (lam : Fin J → 𝔽) (ξ : Fin (μ' + μ'') → 𝔽) (ε : 𝔽) (ξinv : Fin μ' → 𝔽)
    (l : Fin 2 → 𝔽) (ζ : Fin (μ' + μ'') → 𝔽) :
    eval ζ (Qca L 𝒯 α₀ z r φ g₀ gs sgn ent η ev fp ψ lam ξ ε ξinv l) =
      qcaVal L 𝒯 φ sgn ent ev fp ψ lam ξ ξinv l ζ (eval ζ (L.ztil z r α₀)) (eval (rowF ζ) (mle η)) +
        ε * eval ζ (libra g₀ gs) := by
  simp only [Qca, Qε, qcaVal, pbalVal, pinvVal, Pbal, Pinv, map_add, map_mul, map_sub, eval_C,
    eval_lookQ, eval_liftR, eval_liftC, ztM_Zof, eval_eqMv]
  ring

/-- `Σ_b (Q_CA + εG)(b) = Σ_b (Q + εG)(b) + λ_bal Σ_b P_bal(b) + λ_inv Σ_b P_inv(b)`. -/
theorem hsum_Qca (lam : Fin J → 𝔽) (ξ : Fin (μ' + μ'') → 𝔽) (ε : 𝔽) (ξinv : Fin μ' → 𝔽)
    (l : Fin 2 → 𝔽) :
    hsum (Qca L 𝒯 α₀ z r φ g₀ gs sgn ent η ev fp ψ lam ξ ε ξinv l) =
      hsum (Qε L 𝒯 α₀ z r φ g₀ gs lam ξ ε) + l 0 * hsum (Pbal sgn η ev (Zof L z r α₀)) +
        l 1 * hsum (Pinv ξinv ψ η ent fp (Zof L z r α₀)) := by
  simp only [Qca, hsum_add, hsum_C_mul]

/-- **The degree** (`lemma:q-degree`, `prop:ca-reduction` (iii)): `Q_CA + εG` has degree at most
`#𝒯 + 2` in every variable when `#𝒯 ≥ 2`, since `P_bal`, `P_inv` have degree at most `4`. -/
theorem degreeOf_Qca_le (h𝒯 : 2 ≤ 𝒯.card) (lam : Fin J → 𝔽) (ξ : Fin (μ' + μ'') → 𝔽) (ε : 𝔽)
    (ξinv : Fin μ' → 𝔽) (l : Fin 2 → 𝔽) (i : Fin (μ' + μ'')) :
    degreeOf i (Qca L 𝒯 α₀ z r φ g₀ gs sgn ent η ev fp ψ lam ξ ε ξinv l) ≤ 𝒯.card + 2 := by
  have hq : degreeOf i (Qε L 𝒯 α₀ z r φ g₀ gs lam ξ ε) ≤ 𝒯.card + 2 :=
    degreeOf_lookQ_le L 𝒯 α₀ z r (batchφ lam φ) ξ ε g₀ gs i
  have hb : degreeOf i (Pbal sgn η ev (Zof L z r α₀)) ≤ 4 := by
    induction i using Fin.addCases with
    | left j => exact degreeOf_Pbal_row _ _ _ _ j
    | right j => exact (degreeOf_Pbal_col _ _ _ _ j).trans (by norm_num)
  have hi : degreeOf i (Pinv ξinv ψ η ent fp (Zof L z r α₀)) ≤ 4 := by
    induction i using Fin.addCases with
    | left j => exact degreeOf_Pinv_row _ _ _ _ _ _ j
    | right j => exact (degreeOf_Pinv_col _ _ _ _ _ _ j).trans (by norm_num)
  have hb' := (degreeOf_C_mul_le (Pbal sgn η ev (Zof L z r α₀)) i (l 0)).trans hb
  have hi' := (degreeOf_C_mul_le (Pinv ξinv ψ η ent fp (Zof L z r α₀)) i (l 1)).trans hi
  unfold Qca
  exact (degreeOf_add_le _ _ _).trans
    (max_le ((degreeOf_add_le _ _ _).trans (max_le hq (by omega))) (by omega))

/-! ## The run: events and the case split

The order of the paper's messages (`subsec:ca-protocol`): the digits `z` (`t_A`); `(ψ, θ, τ)` (in
the public vectors); `η`, the masks `r` and `G` (`t_B`), and `σ_G`; then `λ`, `ξ`, `ε`, `ξ_inv`,
`(λ_bal, λ_inv)`, derived together and independent; then `ζ`. Each bound conditions on the
challenges in the order `λ`, `ξ`, `ε` (piece 2's `BadLam`, `BadXi`, `BadEps`), `ξ_inv`
(`BadXiInv`), `(λ_bal, λ_inv)` (`BadLin`), `ζ` (`LuckyCA`), with each event's data fixed before its
challenge; with `ε` before the reduction challenges, the reduction runs on `Q + εG` against
`u_0`. -/

/-- The weight constraints at every row but the last. -/
def WeightsOK : Prop := ∀ i, errInv ψ η ent fp (Zof L z r α₀) i = 0

/-- The scalar balance `Σ_b P_bal(b) = 0`. -/
def BalOK : Prop := hsum (Pbal sgn η ev (Zof L z r α₀)) = 0

/-- The `ξ_inv`-event (`prop:ca-reduction` (ii)): a weight constraint fails, yet
`Σ_b P_inv(b) = 0`. -/
def BadXiInv (ξinv : Fin μ' → 𝔽) : Prop :=
  (∃ i, errInv ψ η ent fp (Zof L z r α₀) i ≠ 0) ∧ hsum (Pinv ξinv ψ η ent fp (Zof L z r α₀)) = 0

/-- The `(λ_bal, λ_inv)`-event (`prop:ca-reduction` (ii)): `Σ P_bal`, `Σ P_inv` are not both
zero, yet `λ_bal Σ P_bal + λ_inv Σ P_inv` closes the gap `u_0 − Σ_b (Q + εG)(b)`. -/
def BadLin (lam : Fin J → 𝔽) (ξ : Fin (μ' + μ'') → 𝔽) (ε : 𝔽) (ξinv : Fin μ' → 𝔽)
    (l : Fin 2 → 𝔽) : Prop :=
  (hsum (Pbal sgn η ev (Zof L z r α₀)) ≠ 0 ∨ hsum (Pinv ξinv ψ η ent fp (Zof L z r α₀)) ≠ 0) ∧
    l 0 * hsum (Pbal sgn η ev (Zof L z r α₀)) + l 1 * hsum (Pinv ξinv ψ η ent fp (Zof L z r α₀)) =
      u0 H σG lam ε - hsum (Qε L 𝒯 α₀ z r φ g₀ gs lam ξ ε)

/-- The sum of the CA sum-check is its claim: `Σ_b (Q_CA + εG)(b) = H + εσ_G`. -/
def BadSumCA (lam : Fin J → 𝔽) (ξ : Fin (μ' + μ'') → 𝔽) (ε : 𝔽) (ξinv : Fin μ' → 𝔽)
    (l : Fin 2 → 𝔽) : Prop :=
  hsum (Qca L 𝒯 α₀ z r φ g₀ gs sgn ent η ev fp ψ lam ξ ε ξinv l) = u0 H σG lam ε

/-- Sum-check: the rounds pass and end at the true value `(Q_CA + εG)(ζ)`. -/
def LuckyCA (lam : Fin J → 𝔽) (ξ : Fin (μ' + μ'') → 𝔽) (ε : 𝔽) (ξinv : Fin μ' → 𝔽)
    (l : Fin 2 → 𝔽) (P : Strategy 𝔽 (μ' + μ'')) (ζ : Fin (μ' + μ'') → 𝔽) : Prop :=
  RoundsOK (𝒯.card + 2) (u0 H σG lam ε) P ζ ∧
    finalClaim (u0 H σG lam ε) P ζ = eval ζ (Qca L 𝒯 α₀ z r φ g₀ gs sgn ent η ev fp ψ lam ξ ε ξinv l)

/-- The verifier accepts the sum-check and the final check with the claimed `v`, `v_η`, `g`. -/
def AcceptsCA (lam : Fin J → 𝔽) (ξ : Fin (μ' + μ'') → 𝔽) (ε : 𝔽) (ξinv : Fin μ' → 𝔽)
    (l : Fin 2 → 𝔽) (P : Strategy 𝔽 (μ' + μ'')) (ζ : Fin (μ' + μ'') → 𝔽) (v vη g : 𝔽) : Prop :=
  RoundsOK (𝒯.card + 2) (u0 H σG lam ε) P ζ ∧
    qcaVal L 𝒯 φ sgn ent ev fp ψ lam ξ ξinv l ζ v vη + ε * g = finalClaim (u0 H σG lam ε) P ζ

/-- **The bad events of a CA run**, each with the hypothesis its bound needs: piece 2's batching,
zero-check and Libra events when the lookups fail, the two reduction events, and the sum-check. -/
def BadRunCA (lam : Fin J → 𝔽) (ξ : Fin (μ' + μ'') → 𝔽) (ε : 𝔽) (ξinv : Fin μ' → 𝔽)
    (l : Fin 2 → 𝔽) (P : Strategy 𝔽 (μ' + μ'')) (ζ : Fin (μ' + μ'') → 𝔽) : Prop :=
  (¬ LookupOK 𝒯 z φ H ∧ (BadLam 𝒯 z φ H lam ∨ (¬ BadLam 𝒯 z φ H lam ∧ BadXi L 𝒯 α₀ z r φ H lam ξ) ∨
      (¬ BadXi L 𝒯 α₀ z r φ H lam ξ ∧ BadEps L 𝒯 α₀ z r φ H g₀ gs σG lam ξ ε))) ∨
    BadXiInv L α₀ z r ent η fp ψ ξinv ∨ BadLin L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l ∨
    (¬ BadSumCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l ∧ LuckyCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l P ζ)

/-- **Final check**: with `v = z̃(ζ)`, `v_η = η̃(ζ')` and `g = G(ζ)`, the verifier accepts iff the
sum-check ends at `(Q_CA + εG)(ζ)`. -/
theorem accepts_iff_luckyCA (lam : Fin J → 𝔽) (ξ : Fin (μ' + μ'') → 𝔽) (ε : 𝔽)
    (ξinv : Fin μ' → 𝔽) (l : Fin 2 → 𝔽) (P : Strategy 𝔽 (μ' + μ'')) (ζ : Fin (μ' + μ'') → 𝔽) :
    AcceptsCA L 𝒯 φ H σG sgn ent ev fp ψ lam ξ ε ξinv l P ζ (eval ζ (L.ztil z r α₀))
        (eval (rowF ζ) (mle η)) (eval ζ (libra g₀ gs)) ↔
      LuckyCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l P ζ := by
  unfold AcceptsCA LuckyCA
  rw [eval_Qca]
  exact and_congr_right fun _ => eq_comm

/-- **The case split** (`app:ca-security`): an accepting run satisfies the lookups, the weight
constraints and the scalar balance, or lies in one of the bad events of `BadRunCA`. -/
theorem ca_cases (lam : Fin J → 𝔽) (ξ : Fin (μ' + μ'') → 𝔽) (ε : 𝔽) (ξinv : Fin μ' → 𝔽)
    (l : Fin 2 → 𝔽) (P : Strategy 𝔽 (μ' + μ'')) (ζ : Fin (μ' + μ'') → 𝔽)
    (hacc : AcceptsCA L 𝒯 φ H σG sgn ent ev fp ψ lam ξ ε ξinv l P ζ (eval ζ (L.ztil z r α₀))
      (eval (rowF ζ) (mle η)) (eval ζ (libra g₀ gs))) :
    (LookupOK 𝒯 z φ H ∧ WeightsOK L α₀ z r ent η fp ψ ∧ BalOK L α₀ z r sgn η ev) ∨
      BadRunCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l P ζ := by
  have hl := (accepts_iff_luckyCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l P ζ).mp hacc
  unfold BadRunCA
  rcases em (BadSumCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l) with hs | hs
  swap
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hs, hl⟩)))
  rw [BadSumCA, hsum_Qca] at hs
  rcases em (BadEps L 𝒯 α₀ z r φ H g₀ gs σG lam ξ ε ∧ WeightsOK L α₀ z r ent η fp ψ ∧
      BalOK L α₀ z r sgn η ev) with h | h
  · rcases em (LookupOK 𝒯 z φ H) with hok | hok
    · exact Or.inl ⟨hok, h.2⟩
    refine Or.inr (Or.inl ⟨hok, ?_⟩)
    rcases em (BadLam 𝒯 z φ H lam) with h1 | h1
    · exact Or.inl h1
    rcases em (BadXi L 𝒯 α₀ z r φ H lam ξ) with h2 | h2
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h2, h.1⟩)
  · have hred : hsum (Qε L 𝒯 α₀ z r φ g₀ gs lam ξ ε) ≠ u0 H σG lam ε ∨
        (∃ i, errInv ψ η ent fp (Zof L z r α₀) i ≠ 0) ∨ hsum (Pbal sgn η ev (Zof L z r α₀)) ≠ 0 := by
      rcases not_and_or.mp h with h | h
      · exact Or.inl h
      rcases not_and_or.mp h with h | h
      · exact Or.inr (Or.inl (not_forall.mp h))
      · exact Or.inr (Or.inr h)
    rcases reduction_cases ξinv ψ sgn η ent ev fp (Zof L z r α₀) _ _ l hred hs with h' | h'
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))

/-! ## Completeness of the run -/

/-- **Completeness of the CA run** (`prop:ca-reduction` (i), `app:lookup-zk`): with the lookups,
the weight constraints and the scalar balance, the honest sum-check on `Q_CA + εG` from
`u_0 = H + ε Σ_b G(b)` passes every round and the final check holds with the true `v`, `v_η`, `g`. -/
theorem caProto_complete (h2 : (2 : 𝔽) ≠ 0) (h𝒯 : 2 ≤ 𝒯.card) (hα₀ : α₀ ∈ 𝒯)
    (hok : LookupOK 𝒯 z φ H) (hW : WeightsOK L α₀ z r ent η fp ψ) (hB : BalOK L α₀ z r sgn η ev)
    (lam : Fin J → 𝔽) (ξ : Fin (μ' + μ'') → 𝔽) (ε : 𝔽) (ξinv : Fin μ' → 𝔽) (l : Fin 2 → 𝔽)
    (ζ : Fin (μ' + μ'') → 𝔽) :
    AcceptsCA L 𝒯 φ H (hsum (libra g₀ gs)) sgn ent ev fp ψ lam ξ ε ξinv l
      (honest (Qca L 𝒯 α₀ z r φ g₀ gs sgn ent η ev fp ψ lam ξ ε ξinv l)) ζ (eval ζ (L.ztil z r α₀)) (eval (rowF ζ) (mle η))
      (eval ζ (libra g₀ gs)) := by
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
  have hS : hsum (Qca L 𝒯 α₀ z r φ g₀ gs sgn ent η ev fp ψ lam ξ ε ξinv l) = u0 H (hsum (libra g₀ gs)) lam ε := by
    rw [hsum_Qca, hB', hI, Qε, hsum_add, hsum_C_mul, hQ, u0]
    ring
  obtain ⟨h1, h3⟩ := sumcheck_complete _ (degreeOf_Qca_le L 𝒯 α₀ z r φ g₀ gs sgn ent η ev fp ψ h𝒯 lam ξ ε ξinv l) ζ
  rw [hS] at h1 h3
  exact ⟨h1, by rw [h3, eval_Qca]⟩

/-! ## The bounds -/

section Bounds

variable [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽]

open OracleComp ENNReal

/-- **The `ξ_inv`-bound**: `Pr_{ξ_inv}[BadXiInv] ≤ μ'/#𝔽`, for any `η` (no hypothesis: the event
is empty when every weight constraint holds). -/
theorem prob_badXiInvCA_le (h2 : (2 : 𝔽) ≠ 0) :
    Pr[fun ξinv => BadXiInv L α₀ z r ent η fp ψ ξinv | $ᵗ (Fin μ' → 𝔽)] ≤
      (μ' : ℝ≥0∞) / Fintype.card 𝔽 := by
  rcases em (∃ i, errInv ψ η ent fp (Zof L z r α₀) i ≠ 0) with h | h
  · have hev : ∀ ξinv, BadXiInv L α₀ z r ent η fp ψ ξinv ↔
        hsum (Pinv ξinv ψ η ent fp (Zof L z r α₀)) = 0 := fun _ => ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩
    simp only [hev]
    exact prob_badXiInv_le h2 ψ η ent fp _ h
  · have hev : ∀ ξinv, ¬ BadXiInv L α₀ z r ent η fp ψ ξinv := fun _ h' => h h'.1
    simp [hev]

/-- **The `(λ_bal, λ_inv)`-bound**: `Pr_{λ_bal, λ_inv}[BadLin] ≤ 1/#𝔽`, with every earlier
challenge fixed. -/
theorem prob_badLin_le (lam : Fin J → 𝔽) (ξ : Fin (μ' + μ'') → 𝔽) (ε : 𝔽) (ξinv : Fin μ' → 𝔽) :
    Pr[fun l => BadLin L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l | $ᵗ (Fin 2 → 𝔽)] ≤ 1 / Fintype.card 𝔽 := by
  rcases em (hsum (Pbal sgn η ev (Zof L z r α₀)) ≠ 0 ∨
      hsum (Pinv ξinv ψ η ent fp (Zof L z r α₀)) ≠ 0) with h | h
  · have hev : ∀ l, BadLin L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l ↔
        l 0 * hsum (Pbal sgn η ev (Zof L z r α₀)) + l 1 * hsum (Pinv ξinv ψ η ent fp (Zof L z r α₀)) =
          u0 H σG lam ε - hsum (Qε L 𝒯 α₀ z r φ g₀ gs lam ξ ε) :=
      fun _ => ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩
    simp only [hev]
    exact prob_lin2_le _ _ _ h
  · have hev : ∀ l, ¬ BadLin L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l := fun _ h' => h h'.1
    simp [hev]

/-- **The sum-check bound** on `Q_CA + εG`: outside `BadSumCA`, for every strategy,
`Pr_ζ[LuckyCA] ≤ (μ' + μ'')(#𝒯 + 2)/#𝔽`. -/
theorem prob_luckyCA_le (h𝒯 : 2 ≤ 𝒯.card) (lam : Fin J → 𝔽) (ξ : Fin (μ' + μ'') → 𝔽) (ε : 𝔽)
    (ξinv : Fin μ' → 𝔽) (l : Fin 2 → 𝔽) (he : ¬ BadSumCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l)
    (P : Strategy 𝔽 (μ' + μ'')) :
    Pr[fun ζ => LuckyCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l P ζ | $ᵗ (Fin (μ' + μ'') → 𝔽)] ≤
      (((μ' + μ'') * (𝒯.card + 2) : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 :=
  sumcheck_sound _ _ P (degreeOf_Qca_le L 𝒯 α₀ z r φ g₀ gs sgn ent η ev fp ψ h𝒯 lam ξ ε ξinv l) (fun h => he h.symm)

end Bounds

end CALLA.Hyper
