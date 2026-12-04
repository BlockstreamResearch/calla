import CALLA.Hyper.Lookup
import CALLA.LNP22.Probability

/-! # HyperLNP22: the bad challenges of knowledge soundness (`app:bad-challenges`)

The opening `z`, `r`, `G = libra g₀ gs` and the prover's `σ_G` (a free value, not `Σ_b G(b)`) are
fixed. Each bound is over one challenge, with every earlier challenge fixed, as in
`CALLA/LNP22/Probability.lean`:

* `prob_badLam_le` (batching): `Pr_λ[BadLam] ≤ 1/#𝔽` when the lookup constraints fail;
* `prob_badXi_le` (zero-check): `Pr_ξ[BadXi] ≤ μ/#𝔽` outside `BadLam`;
* `prob_badEps_le` (Libra mask): `Pr_{ε ∈ 𝔽ˣ}[BadEps] ≤ 1/(#𝔽 − 1)` outside `BadXi`;
* `prob_lucky_le` (sum-check): for every strategy, `Pr_ζ[Lucky] ≤ μD/#𝔽` outside `BadEps`;
* `accepts_iff_lucky` (final check) and `lookup_cases`: an accepting run lies in one of the four
  events; `err_le`: the four bounds add up to at most `(μv + 3μ + 3)/#𝔽` (`thm:lookup`). -/

namespace CALLA.Hyper

open MvPolynomial OracleComp ENNReal Finset

variable {q : ℕ} [Fact q.Prime] {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] {μ κ N J : ℕ}
variable (L : Layout μ κ N) (𝒯 : Finset (ZMod q)) (α₀ : ZMod q) (z : Fin N → ZMod q)
  (r : (Fin κ → Bool) → ZMod q) (φ : Fin J → Fin N → ZMod q → 𝔽) (H : Fin J → 𝔽)
  (g₀ : 𝔽) (gs : Fin μ → Fin (𝒯.card + 2) → 𝔽) (σG : 𝔽)

/-! ## The events -/

/-- The lookup constraints of `R_LU`: `z ∈ 𝒯^N` and every table sum. -/
def LookupOK : Prop := (∀ j, z j ∈ 𝒯) ∧ ∀ i, ∑ j, φ i j (z j) = H i

/-- The polynomial of the sum-check, `Q + εG`. -/
noncomputable def Qε (lam : Fin J → 𝔽) (ξ : Fin μ → 𝔽) (ε : 𝔽) : MvPolynomial (Fin μ) 𝔽 :=
  lookQ L 𝒯 α₀ z r (batchφ lam φ) ξ + C ε * libra g₀ gs

/-- The starting claim `u_0 = H + ε σ_G`. -/
def u0 (lam : Fin J → 𝔽) (ε : 𝔽) : 𝔽 := batchH lam H + ε * σG

/-- Batching: `z ∈ 𝒯^N` and the batched table sum holds. -/
def BadLam (lam : Fin J → 𝔽) : Prop :=
  (∀ j, z j ∈ 𝒯) ∧ ∑ j, batchφ lam φ j (z j) = batchH lam H

/-- Zero-check: `Σ_b Q(b) = H`. -/
def BadXi (lam : Fin J → 𝔽) (ξ : Fin μ → 𝔽) : Prop :=
  hsum (lookQ L 𝒯 α₀ z r (batchφ lam φ) ξ) = batchH lam H

/-- Libra mask: `Σ_b (Q + εG)(b) = H + ε σ_G`. -/
def BadEps (lam : Fin J → 𝔽) (ξ : Fin μ → 𝔽) (ε : 𝔽) : Prop :=
  hsum (Qε L 𝒯 α₀ z r φ g₀ gs lam ξ ε) = u0 H σG lam ε

/-- Sum-check: the rounds pass and end at the true value `(Q + εG)(ζ)`. -/
def Lucky (lam : Fin J → 𝔽) (ξ : Fin μ → 𝔽) (ε : 𝔽) (P : Strategy 𝔽 μ) (ζ : Fin μ → 𝔽) : Prop :=
  RoundsOK (𝒯.card + 2) (u0 H σG lam ε) P ζ ∧
    finalClaim (u0 H σG lam ε) P ζ = eval ζ (Qε L 𝒯 α₀ z r φ g₀ gs lam ξ ε)

/-- The verifier accepts the sum-check and the final check with the claimed `v` and `g`. -/
def Accepts (lam : Fin J → 𝔽) (ξ : Fin μ → 𝔽) (ε : 𝔽) (P : Strategy 𝔽 μ) (ζ : Fin μ → 𝔽)
    (v g : 𝔽) : Prop :=
  RoundsOK (𝒯.card + 2) (u0 H σG lam ε) P ζ ∧
    qVal L 𝒯 (batchφ lam φ) ξ ζ v + ε * g = finalClaim (u0 H σG lam ε) P ζ

/-! ## The final check and the case split -/

/-- **Final check**: with `v = z̃(ζ)` and `g = G(ζ)`, the verifier accepts iff the sum-check ends
at `(Q + εG)(ζ)`. -/
theorem accepts_iff_lucky (lam : Fin J → 𝔽) (ξ : Fin μ → 𝔽) (ε : 𝔽) (P : Strategy 𝔽 μ)
    (ζ : Fin μ → 𝔽) :
    Accepts L 𝒯 φ H σG lam ξ ε P ζ (eval ζ (L.ztil z r α₀)) (eval ζ (libra g₀ gs)) ↔
      Lucky L 𝒯 α₀ z r φ H g₀ gs σG lam ξ ε P ζ := by
  simp only [Accepts, Lucky, Qε, map_add, map_mul, eval_C, eval_lookQ, eq_comm]

/-- An accepting run lies in one of the four events, each the event of one bound. -/
theorem lookup_cases (lam : Fin J → 𝔽) (ξ : Fin μ → 𝔽) (ε : 𝔽) (P : Strategy 𝔽 μ)
    (ζ : Fin μ → 𝔽)
    (hacc : Accepts L 𝒯 φ H σG lam ξ ε P ζ (eval ζ (L.ztil z r α₀)) (eval ζ (libra g₀ gs))) :
    BadLam 𝒯 z φ H lam ∨ (¬ BadLam 𝒯 z φ H lam ∧ BadXi L 𝒯 α₀ z r φ H lam ξ) ∨
      (¬ BadXi L 𝒯 α₀ z r φ H lam ξ ∧ BadEps L 𝒯 α₀ z r φ H g₀ gs σG lam ξ ε) ∨
      (¬ BadEps L 𝒯 α₀ z r φ H g₀ gs σG lam ξ ε ∧ Lucky L 𝒯 α₀ z r φ H g₀ gs σG lam ξ ε P ζ) := by
  have hl := (accepts_iff_lucky L 𝒯 α₀ z r φ H g₀ gs σG lam ξ ε P ζ).mp hacc
  by_cases h1 : BadLam 𝒯 z φ H lam
  · exact Or.inl h1
  by_cases h2 : BadXi L 𝒯 α₀ z r φ H lam ξ
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  by_cases h3 : BadEps L 𝒯 α₀ z r φ H g₀ gs σG lam ξ ε
  · exact Or.inr (Or.inr (Or.inl ⟨h2, h3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h3, hl⟩))

/-! ## The bounds -/

section Bounds

variable [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽]

/-- The uniform sampler on `𝔽ˣ` (the challenge `ε ∈ 𝔽 ∖ {0}`). -/
noncomputable instance instSampleableTypeUnits : SampleableType 𝔽ˣ := SampleableType.ofFintype 𝔽ˣ

omit [Fact q.Prime] [Algebra (ZMod q) 𝔽] in
/-- **Batching**: if the lookup constraints fail, `Pr_λ[BadLam] ≤ 1/#𝔽`. -/
theorem prob_badLam_le (h : ¬ LookupOK 𝒯 z φ H) :
    Pr[fun lam => BadLam 𝒯 z φ H lam | $ᵗ (Fin J → 𝔽)] ≤ 1 / Fintype.card 𝔽 := by
  classical
  by_cases hz : ∀ j, z j ∈ 𝒯
  · set e : Fin J → 𝔽 := fun i => ∑ j, φ i j (z j) - H i
    have he : e ≠ 0 := fun he => h ⟨hz, fun i => sub_eq_zero.mp (congrFun he i)⟩
    have hev : ∀ lam, BadLam 𝒯 z φ H lam ↔ ∑ i, lam i * e i = 0 := fun lam => by
      simp only [BadLam, hz, implies_true, true_and, batchφ, batchH, e, mul_sub,
        Finset.sum_sub_distrib, Finset.mul_sum, sub_eq_zero]
      rw [Finset.sum_comm]
    have hB : ∀ a : 𝔽, a ≠ 0 → ∀ b : 𝔽, (univ.filter fun x : 𝔽 => x * a = b).card ≤ 1 :=
      fun a ha b => Finset.card_le_one.mpr fun x hx y hy => by
        simp only [Finset.mem_filter] at hx hy
        exact mul_right_cancel₀ ha (hx.2.trans hy.2.symm)
    have h1 := LNP22.prob_sum_mul_eq_zero_le (R := 𝔽) (ι := Fin J) 1 hB e he
    rw [probEvent_uniformSample] at h1 ⊢
    simp only [hev]
    convert h1 using 3
    · congr!
    · simp
  · rw [probEvent_uniformSample]
    simp [BadLam, hz]

/-- **Zero-check**: if the lookup constraints fail outside `BadLam`, `Pr_ξ[BadXi] ≤ μ/#𝔽`. -/
theorem prob_badXi_le (lam : Fin J → 𝔽) (hl : ¬ BadLam 𝒯 z φ H lam) :
    Pr[fun ξ => BadXi L 𝒯 α₀ z r φ H lam ξ | $ᵗ (Fin μ → 𝔽)] ≤ (μ : ℝ≥0∞) / Fintype.card 𝔽 := by
  have hc : ∃ b, cB L 𝒯 α₀ z r (batchφ lam φ) (batchH lam H) b ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hl (lookup_of_cB_eq_zero L 𝒯 α₀ z r (batchφ lam φ) (batchH lam H) hc)
  have hev : ∀ ξ, BadXi L 𝒯 α₀ z r φ H lam ξ ↔
      ∑ b, eqF ξ (pt b) * cB L 𝒯 α₀ z r (batchφ lam φ) (batchH lam H) b = 0 := fun ξ => by
    rw [BadXi, ← hsum_lookQ, sub_eq_zero]
  simp only [hev]
  exact zeroCheck_prob _ hc

omit [SampleableType 𝔽] in
/-- **Libra mask**: outside `BadXi`, at most one `ε ∈ 𝔽ˣ` is bad, so `Pr_ε[BadEps] ≤ 1/(#𝔽 − 1)`;
`σ_G` is the prover's value. -/
theorem prob_badEps_le (lam : Fin J → 𝔽) (ξ : Fin μ → 𝔽) (hx : ¬ BadXi L 𝒯 α₀ z r φ H lam ξ) :
    Pr[fun ε : 𝔽ˣ => BadEps L 𝒯 α₀ z r φ H g₀ gs σG lam ξ ε | $ᵗ 𝔽ˣ] ≤
      1 / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞) := by
  classical
  have hev : ∀ ε : 𝔽, BadEps L 𝒯 α₀ z r φ H g₀ gs σG lam ξ ε ↔
      (hsum (lookQ L 𝒯 α₀ z r (batchφ lam φ) ξ) - batchH lam H) +
        ε * (hsum (libra g₀ gs) - σG) = 0 := fun ε => by
    rw [BadEps, Qε, u0, hsum_add, hsum_C_mul]
    constructor <;> intro h <;> linear_combination h
  have hcard : (univ.filter fun ε : 𝔽ˣ => BadEps L 𝒯 α₀ z r φ H g₀ gs σG lam ξ ε).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [Finset.mem_filter, hev] at ha hb
    have hG : hsum (libra g₀ gs) - σG ≠ 0 := fun hG => hx (by
      rw [BadXi]; have := ha.2; rw [hG, mul_zero, add_zero, sub_eq_zero] at this; exact this)
    exact Units.ext (mul_right_cancel₀ hG (by linear_combination ha.2 - hb.2))
  rw [probEvent_uniformSample, Fintype.card_units]
  gcongr
  exact_mod_cast hcard

/-- **Sum-check**: outside `BadEps`, for every strategy, `Pr_ζ[Lucky] ≤ μD/#𝔽`. -/
theorem prob_lucky_le (lam : Fin J → 𝔽) (ξ : Fin μ → 𝔽) (ε : 𝔽)
    (he : ¬ BadEps L 𝒯 α₀ z r φ H g₀ gs σG lam ξ ε) (P : Strategy 𝔽 μ) :
    Pr[fun ζ => Lucky L 𝒯 α₀ z r φ H g₀ gs σG lam ξ ε P ζ | $ᵗ (Fin μ → 𝔽)] ≤
      ((μ * (𝒯.card + 2) : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 :=
  sumcheck_sound _ _ P (degreeOf_lookQ_le L 𝒯 α₀ z r (batchφ lam φ) ξ ε g₀ gs)
    (fun h => he h.symm)

omit [Fact q.Prime] [Algebra (ZMod q) 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽] [Field 𝔽] in
/-- The four bounds add up to at most `(μv + 3μ + 3)/#𝔽` (`app:lookup-ks`), using
`1/(#𝔽 − 1) ≤ 2/#𝔽`. -/
theorem err_le (hF : 2 ≤ Fintype.card 𝔽) :
    1 / (Fintype.card 𝔽 : ℝ≥0∞) + (μ : ℝ≥0∞) / Fintype.card 𝔽 +
        1 / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞) + ((μ * (𝒯.card + 2) : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 ≤
      ((μ * 𝒯.card + 3 * μ + 3 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 := by
  set n := Fintype.card 𝔽
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : ((n - 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
  have h2 : 1 / ((n - 1 : ℕ) : ℝ≥0∞) ≤ 2 / n := by
    have e : 1 / ((n - 1 : ℕ) : ℝ≥0∞) = 2 / ((2 * (n - 1) : ℕ) : ℝ≥0∞) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ← ENNReal.mul_div_mul_left 1 _ two_ne_zero ENNReal.ofNat_ne_top,
        mul_one]
    rw [e]
    exact ENNReal.div_le_div_left (by exact_mod_cast (by omega : n ≤ 2 * (n - 1))) 2
  calc _ ≤ 1 / (n : ℝ≥0∞) + (μ : ℝ≥0∞) / n + 2 / n + ((μ * (𝒯.card + 2) : ℕ) : ℝ≥0∞) / n := by
        gcongr
    _ = ((1 + μ + 2 + μ * (𝒯.card + 2) : ℕ) : ℝ≥0∞) / n := by
        simp only [ENNReal.div_add_div_same]; push_cast; ring_nf
    _ = _ := by congr 2; ring

end Bounds

end CALLA.Hyper
