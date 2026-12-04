import CALLA.LNP22.KS
import CALLA.Core.Commitment

/-! # The Ajtai commitment is binding

The Ajtai commitment is `Com(x; r) = A x + B r`.
- **Inputs.** Messages `x ∈ (S_δ^∞)^n`; honest randomness uniform in `(S_η^∞)^μ`; general
  randomness `χ̄ = (S_η̄^∞)^μ`.
- **Binding** (`def:binding`). Two valid openings `(x, r) ≠ (x', r')` of one commitment, with
  `x ≠ x'`, give the nonzero kernel vector `z = (x − x', r − r')` of `[A ‖ B]`.
- **The norm.** `‖z‖_∞ ≤ 2·max(δ, η̄)`, by the triangle inequality for the centred lift
  (`natAbs_valMinAbs_sub_le`, in `MSIS.lean`), with no condition on `q`.
- **The bound** (`ajtai_binding`). `Adv^Bind_B ≤ Adv^MSIS_{B'}` for
  `MSIS_{q, n+μ, κ, 2max(δ, η̄)}`, with the explicit reduction `B' = ajtaiRed B`. `[A ‖ B]` is
  uniform exactly when `(A, B)` is (`LNP22.colsEquiv`). -/

open OracleComp ENNReal Matrix

namespace CALLA.LNP22

variable {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ n μ : ℕ}

/-- `(S_β^∞)^ι`: every coefficient's centred lift is at most `β`. -/
def InfBox {ι : Type} (β : ℕ) (x : ι → R) : Prop :=
  ∀ i e, |(Rg.coef (x i) e).valMinAbs| ≤ (β : ℤ)

/-- `(S_β^∞)^ι` is closed under differences, at twice the bound. -/
theorem infBox_sub {ι : Type} {β : ℕ} {x x' : ι → R} (hx : InfBox Rg β x) (hx' : InfBox Rg β x')
    (i : ι) (e : Fin d) : |(((Rg.coef ((x - x') i) e).valMinAbs : ℤ) : ℝ)| ≤ ((2 * β : ℕ) : ℝ) := by
  have h := natAbs_valMinAbs_sub_le (Rg.coef (x i) e) (Rg.coef (x' i) e)
  have h1 : (Rg.coef (x i) e).valMinAbs.natAbs ≤ β := by
    have := hx i e; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
  have h2 : (Rg.coef (x' i) e).valMinAbs.natAbs ≤ β := by
    have := hx' i e; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
  have h3 : (Rg.coef (x i) e - Rg.coef (x' i) e).valMinAbs.natAbs ≤ 2 * β := by omega
  rw [Pi.sub_apply, map_sub, Pi.sub_apply, ← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast h3

/-! ## The scheme -/

/-- The ring vector with coefficients `c − η`. -/
def boxOf (η : ℕ) (c : Fin μ → Fin d → Fin (2 * η + 1)) : Fin μ → R :=
  fun i => Rg.coef.symm fun e => ((((c i e : ℕ) : ℤ) - (η : ℤ) : ℤ) : ZMod q)

/-- `χ`: every coefficient `c − η` for `c` uniform in `[0, 2η]`. This is uniform on `(S_η^∞)^μ`
when `2η < q`; binding does not use it. -/
noncomputable def boxSample (η : ℕ) : ProbComp (Fin μ → R) :=
  boxOf Rg η <$> ($ᵗ (Fin μ → Fin d → Fin (2 * η + 1)))

theorem infBox_boxSample [NeZero q] {η ηbar : ℕ} (hη : η ≤ ηbar) {r : Fin μ → R}
    (hr : r ∈ support (boxSample Rg (μ := μ) η)) : InfBox Rg ηbar r := by
  simp only [boxSample, support_map, Set.mem_image] at hr
  obtain ⟨c, -, rfl⟩ := hr
  intro i e
  have hz : (((c i e : ℕ) : ℤ) - (η : ℤ)).natAbs ≤ η := by
    have := (c i e).2; omega
  simp only [boxOf, LinearEquiv.apply_symm_apply]
  have h := ZMod.natAbs_min_of_le_div_two q _ (((c i e : ℕ) : ℤ) - (η : ℤ))
    (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h.trans (hz.trans hη)

/-- **The Ajtai commitment**: `Com(x; r) = A x + B r` on `(S_δ^∞)^n`, honest
randomness `boxSample η` (uniform on `(S_η^∞)^μ` when `2η < q`), general randomness `(S_η̄^∞)^μ`
with `η ≤ η̄`. -/
noncomputable def ajtai [NeZero q] (δ η ηbar : ℕ) (hη : η ≤ ηbar) :
    Commitment (Matrix (Fin κ) (Fin n) R × Matrix (Fin κ) (Fin μ) R) (Fin n → R) (Fin μ → R)
      (Fin κ → R) where
  M := InfBox Rg δ
  com pp x r := pp.1 *ᵥ x + pp.2 *ᵥ r
  χ := boxSample Rg η
  χbar := InfBox Rg ηbar
  supp_sub _ h := infBox_boxSample Rg hη h

variable [Fintype R] [DecidableEq R] [SampleableType R]

/-- `Setup`: `A` and `B` uniform. -/
def ajtaiSetup : ProbComp (Matrix (Fin κ) (Fin n) R × Matrix (Fin κ) (Fin μ) R) := $ᵗ _

/-! ## The reduction to MSIS -/

/-- The kernel vector of two openings: `(x − x', r − r')`. -/
def diffOf (o : Option ((Fin κ → R) × ((Fin n → R) × (Fin μ → R)) × ((Fin n → R) × (Fin μ → R)))) :
    Option (Fin n ⊕ Fin μ → R) :=
  o.map fun t => Sum.elim (t.2.1.1 - t.2.2.1) (t.2.1.2 - t.2.2.2)

/-- The reduction's run: split `[A ‖ B]`, run the binding adversary, and output the difference of
its openings. -/
def ajtaiRun (B : BindAdv (Matrix (Fin κ) (Fin n) R × Matrix (Fin κ) (Fin μ) R) (Fin n → R)
    (Fin μ → R) (Fin κ → R)) (M : Matrix (Fin κ) (Fin n ⊕ Fin μ) R) :
    ProbComp (Option (Fin n ⊕ Fin μ → R)) :=
  diffOf <$> B (colsEquiv M)

/-- **The MSIS reduction** `B'`, as the `PMF` that `msisAdv` takes. -/
noncomputable def ajtaiRed (B : BindAdv (Matrix (Fin κ) (Fin n) R × Matrix (Fin κ) (Fin μ) R)
    (Fin n → R) (Fin μ → R) (Fin κ → R)) (M : Matrix (Fin κ) (Fin n ⊕ Fin μ) R) :
    PMF (Option (Fin n ⊕ Fin μ → R)) :=
  (𝒟[ajtaiRun B M]).toPMF.map Option.join

omit [Fintype R] [DecidableEq R] [SampleableType R] in
/-- **A binding win gives an MSIS solution**: two valid openings of one commitment to `x ≠ x'`
give the nonzero kernel vector `(x − x', r − r')` of `[A ‖ B]`, of norm at most `2·max(δ, η̄)`. -/
theorem isMSIS_of_bindWin [NeZero q] {δ η ηbar : ℕ} (hη : η ≤ ηbar)
    (pp : Matrix (Fin κ) (Fin n) R × Matrix (Fin κ) (Fin μ) R)
    (o : Option ((Fin κ → R) × ((Fin n → R) × (Fin μ → R)) × ((Fin n → R) × (Fin μ → R))))
    (h : bindWin (ajtai Rg δ η ηbar hη) pp o) :
    ∃ u, diffOf o = some u ∧ IsMSIS Rg ((2 * max δ ηbar : ℕ) : ℝ) (colsEquiv.symm pp) u := by
  rcases o with _ | ⟨cm, ⟨x, r⟩, ⟨x', r'⟩⟩
  · exact h.elim
  obtain ⟨⟨hx, hc, hr⟩, ⟨hx', hc', hr'⟩, hne⟩ := h
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · intro h0
    refine hne (funext fun i => ?_)
    have := congrFun h0 (Sum.inl i)
    simpa [sub_eq_zero] using this
  · have hk : pp.1 *ᵥ x + pp.2 *ᵥ r = pp.1 *ᵥ x' + pp.2 *ᵥ r' := hc.symm.trans hc'
    show fromCols pp.1 pp.2 *ᵥ Sum.elim (x - x') (r - r') = 0
    rw [fromCols_mulVec_sumElim, mulVec_sub, mulVec_sub]
    linear_combination hk
  · rintro (i | i) e
    · exact (infBox_sub Rg hx hx' i e).trans
        (by exact_mod_cast Nat.mul_le_mul_left 2 (le_max_left δ ηbar))
    · exact (infBox_sub Rg hr hr' i e).trans
        (by exact_mod_cast Nat.mul_le_mul_left 2 (le_max_right δ ηbar))

omit [Fintype R] [DecidableEq R] [SampleableType R] in
open scoped Classical in
/-- The reduction's success, in `msisAdv`'s form, is the probability of the event on its run. -/
theorem ajtaiRed_succ (B : BindAdv (Matrix (Fin κ) (Fin n) R × Matrix (Fin κ) (Fin μ) R)
    (Fin n → R) (Fin μ → R) (Fin κ → R)) (P : (Fin n ⊕ Fin μ → R) → Prop)
    (M : Matrix (Fin κ) (Fin n ⊕ Fin μ) R) :
    ((ajtaiRed B M).map fun ou => decide (∃ u, ou = some u ∧ P u)) true =
      Pr[fun ou => ∃ u, ou = some u ∧ P u | ajtaiRun B M] := by
  rw [ajtaiRed, PMF.map_comp, PMF.map_apply, probEvent_eq_tsum_ite,
    tsum_option _ ENNReal.summable]
  simp only [Function.comp_apply]
  rw [if_neg (by simp), zero_add]
  refine tsum_congr fun ou => ?_
  rw [probOutput_def, SPMF.apply_eq_toPMF_some]
  by_cases hP : ∃ u, ou = some u ∧ P u <;> simp [hP]

/-- **The binding of the Ajtai commitment**: for every binding adversary `B` against the Ajtai
commitment,
`Adv^Bind_B ≤ Adv^MSIS_{B'}` for `MSIS_{q, n+μ, κ, 2max(δ, η̄)}` and the reduction
`B' = ajtaiRed B`. -/
theorem ajtai_binding [NeZero q] {δ η ηbar : ℕ} (hη : η ≤ ηbar)
    (B : BindAdv (Matrix (Fin κ) (Fin n) R × Matrix (Fin κ) (Fin μ) R) (Fin n → R) (Fin μ → R)
      (Fin κ → R)) :
    bindAdv ajtaiSetup (ajtai Rg δ η ηbar hη) B ≤
      msisAdv Rg ((2 * max δ ηbar : ℕ) : ℝ) (ajtaiRed B) := by
  classical
  set β : ℝ := ((2 * max δ ηbar : ℕ) : ℝ)
  have hwin : ∀ pp, Pr[bindWin (ajtai Rg δ η ηbar hη) pp | B pp] ≤
      Pr[fun ou => ∃ u, ou = some u ∧ IsMSIS Rg β (colsEquiv.symm pp) u |
        ajtaiRun B (colsEquiv.symm pp)] := by
    intro pp
    rw [ajtaiRun, Equiv.apply_symm_apply, probEvent_map]
    exact probEvent_mono fun o _ h => isMSIS_of_bindWin Rg hη pp o h
  have hcard : Fintype.card (Matrix (Fin κ) (Fin n ⊕ Fin μ) R) =
      Fintype.card (Matrix (Fin κ) (Fin n) R × Matrix (Fin κ) (Fin μ) R) :=
    Fintype.card_congr colsEquiv
  unfold bindAdv bindGame ajtaiSetup msisAdv
  rw [probOutput_bind_eq_tsum, PMF.bind_apply, ← colsEquiv.symm.tsum_eq]
  refine ENNReal.tsum_le_tsum fun pp => ?_
  rw [probOutput_uniformSample, PMF.uniformOfFintype_apply, hcard, ajtaiRed_succ]
  refine mul_le_mul' le_rfl ((le_of_eq ?_).trans (hwin pp))
  rw [← probEvent_eq_eq_probOutput, probEvent_bind_eq_tsum, probEvent_eq_tsum_ite]
  refine tsum_congr fun o => ?_
  by_cases h : bindWin (ajtai Rg δ η ηbar hη) pp o <;> simp [h]

end CALLA.LNP22
