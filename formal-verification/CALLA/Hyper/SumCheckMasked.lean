import CALLA.Hyper.Lookup
import CALLA.LNP22.Rewind

/-! # Soundness of the masked sum-check (`lemma:sumcheck`)

`fig:sumcheck` masks the sum-check with a polynomial `G`:
- the prover sends `σ_G`, claimed to be `Σ_b G(b)`;
- the verifier sends `ε ∈ 𝔽 ∖ {0}`;
- the `μ` rounds run on `ĝ = g + εG` from the claim `u_0 = H + εσ_G`;
- the verifier checks the final claim with one query to `g` and one to `G`.

From a false claim `Σ_b g(b) ≠ H`, the verifier accepts with probability at most
`1/(#𝔽 − 1) + μD/#𝔽` (`sumcheck_masked_sound`), for any `σ_G` and any strategy chosen after `ε`.
This is at most `2μD/#𝔽` when `μD ≥ 2` (`sumcheck_masked_sound_le`). The proof bounds the two
stages in order:
- `ε` makes the masked claim true for at most one value (`prob_maskedTrue_le`);
- otherwise the masked claim is false, and `sumcheck_sound` bounds the rounds. -/

open MvPolynomial ENNReal Finset OracleComp CALLA.LNP22

namespace CALLA.Hyper

variable {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] {μ D : ℕ}

variable (𝔽 μ) in
/-- The challenges of `fig:sumcheck`, in order: `ε ∈ 𝔽 ∖ {0}`, then `ζ`, each uniform. -/
noncomputable def maskedChal : PMF (𝔽ˣ × (Fin μ → 𝔽)) :=
  (PMF.uniformOfFintype 𝔽ˣ).bind fun ε => (PMF.uniformOfFintype (Fin μ → 𝔽)).map (ε, ·)

/-- The verifier of `fig:sumcheck` accepts: every round passes from `u_0 = H + εσ_G`, and the
final claim is `ĝ(ζ) = g(ζ) + εG(ζ)`, read by one query to `g` and one to `G`. -/
def MaskedAccepts (D : ℕ) (g G : MvPolynomial (Fin μ) 𝔽) (H σG ε : 𝔽) (P : Strategy 𝔽 μ)
    (ζ : Fin μ → 𝔽) : Prop :=
  RoundsOK D (H + ε * σG) P ζ ∧ finalClaim (H + ε * σG) P ζ = eval ζ (g + C ε * G)

/-- **The mask stage**: from a false claim `Σ_b g(b) ≠ H`, at most one `ε ∈ 𝔽ˣ` makes the masked
claim `Σ_b (g + εG)(b) = H + εσ_G` true, whatever `σ_G` the prover sent; so it happens with
probability at most `1/(#𝔽 − 1)`. -/
theorem prob_maskedTrue_le (g G : MvPolynomial (Fin μ) 𝔽) (H σG : 𝔽) (hH : hsum g ≠ H) :
    (PMF.uniformOfFintype 𝔽ˣ).toOuterMeasure {ε | hsum (g + C (ε : 𝔽) * G) = H + ε * σG} ≤
      1 / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞) := by
  classical
  have hev : ∀ ε : 𝔽, hsum (g + C ε * G) = H + ε * σG ↔
      (hsum g - H) + ε * (hsum G - σG) = 0 := fun ε => by
    rw [hsum_add, hsum_C_mul]
    constructor <;> intro h <;> linear_combination h
  have hcard : (univ.filter fun ε : 𝔽ˣ => hsum (g + C (ε : 𝔽) * G) = H + ε * σG).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [Finset.mem_filter, hev] at ha hb
    have hG : hsum G - σG ≠ 0 := fun hG => hH (by
      have := ha.2
      rw [hG, mul_zero, add_zero, sub_eq_zero] at this
      exact this)
    exact Units.ext (mul_right_cancel₀ hG (by linear_combination ha.2 - hb.2))
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_units]
  have hc : Fintype.card {ε : 𝔽ˣ | hsum (g + C (ε : 𝔽) * G) = H + ε * σG} ≤ 1 := by
    refine le_trans (le_of_eq ?_) hcard
    rw [← Fintype.card_subtype]
    rfl
  gcongr
  exact_mod_cast hc

omit [Fintype 𝔽] [DecidableEq 𝔽] in
/-- `ĝ = g + εG` has degree at most `D` in each variable when `g` and `G` do. -/
theorem degreeOf_masked_le {g G : MvPolynomial (Fin μ) 𝔽} (hg : ∀ i, degreeOf i g ≤ D)
    (hG : ∀ i, degreeOf i G ≤ D) (ε : 𝔽) (i : Fin μ) : degreeOf i (g + C ε * G) ≤ D :=
  (degreeOf_add_le _ _ _).trans (max_le (hg i) ((degreeOf_C_mul_le _ _ _).trans (hG i)))

/-- **Soundness of the masked sum-check** (`lemma:sumcheck`). Take `g` and `G` of degree at most
`D` in each variable (the paper's `G = g_0 + Σ g_{i,j} T_i^j` is one: `degreeOf_libra_le`), any `σ_G`
and any strategy chosen after `ε`. From a false claim `Σ_b g(b) ≠ H`, the verifier accepts with
probability at most `1/(#𝔽 − 1) + μD/#𝔽` over `ε ∈ 𝔽 ∖ {0}` and `ζ`. -/
theorem sumcheck_masked_sound [SampleableType 𝔽] (g G : MvPolynomial (Fin μ) 𝔽) (H σG : 𝔽)
    (hg : ∀ i, degreeOf i g ≤ D) (hG : ∀ i, degreeOf i G ≤ D) (hH : hsum g ≠ H)
    (Ps : 𝔽ˣ → Strategy 𝔽 μ) :
    (maskedChal 𝔽 μ).toOuterMeasure {x | MaskedAccepts D g G H σG x.1 (Ps x.1) x.2} ≤
      1 / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞) + ((μ * D : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 := by
  have hsub : {x : 𝔽ˣ × (Fin μ → 𝔽) | MaskedAccepts D g G H σG x.1 (Ps x.1) x.2} ⊆
      {x | hsum (g + C (x.1 : 𝔽) * G) = H + x.1 * σG ∨
        MaskedAccepts D g G H σG x.1 (Ps x.1) x.2} :=
    fun _ h => Or.inr h
  refine (MeasureTheory.measure_mono hsub).trans ?_
  refine seq_union_le (PMF.uniformOfFintype 𝔽ˣ) (fun _ => PMF.uniformOfFintype (Fin μ → 𝔽))
    (fun ε => hsum (g + C (ε : 𝔽) * G) = H + ε * σG)
    (fun ε ζ => MaskedAccepts D g G H σG ε (Ps ε) ζ)
    (1 / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞)) (((μ * D : ℕ) : ℝ≥0∞) / Fintype.card 𝔽)
    (prob_maskedTrue_le g G H σG hH) fun ε hε => ?_
  rw [← probEvent_eq_toOuterMeasure _ _ (evalDist_uniformSample (Fin μ → 𝔽))]
  exact sumcheck_sound (g + C (ε : 𝔽) * G) (H + ε * σG) (Ps ε) (degreeOf_masked_le hg hG _)
    fun h => hε h.symm

/-- **Soundness of the masked sum-check, the paper's bound** (`lemma:sumcheck`): when `μD ≥ 2`,
the error `1/(#𝔽 − 1) + μD/#𝔽` is at most `2μD/#𝔽`. (For `μD ≤ 1` the sum exceeds `2μD/#𝔽`; with
`μ = 0`, the only check is `ĝ = u_0` itself, which `ε` passes with probability up to `1/(#𝔽 − 1)`.) -/
theorem sumcheck_masked_sound_le [SampleableType 𝔽] (g G : MvPolynomial (Fin μ) 𝔽) (H σG : 𝔽)
    (hg : ∀ i, degreeOf i g ≤ D) (hG : ∀ i, degreeOf i G ≤ D) (hH : hsum g ≠ H)
    (Ps : 𝔽ˣ → Strategy 𝔽 μ) (h2 : 2 ≤ μ * D) :
    (maskedChal 𝔽 μ).toOuterMeasure {x | MaskedAccepts D g G H σG x.1 (Ps x.1) x.2} ≤
      ((2 * (μ * D) : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 := by
  refine (sumcheck_masked_sound g G H σG hg hG hH Ps).trans ?_
  set n := Fintype.card 𝔽
  have hn : 2 ≤ n := Fintype.one_lt_card
  have h1 : 1 / ((n - 1 : ℕ) : ℝ≥0∞) ≤ 2 / n := by
    have e : 1 / ((n - 1 : ℕ) : ℝ≥0∞) = 2 / ((2 * (n - 1) : ℕ) : ℝ≥0∞) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ← ENNReal.mul_div_mul_left 1 _ two_ne_zero
        ENNReal.ofNat_ne_top, mul_one]
    rw [e]
    exact ENNReal.div_le_div_left (by exact_mod_cast (by omega : n ≤ 2 * (n - 1))) 2
  have h3 : (2 : ℝ≥0∞) / n ≤ ((μ * D : ℕ) : ℝ≥0∞) / n :=
    ENNReal.div_le_div_right (by exact_mod_cast h2) _
  calc _ ≤ ((μ * D : ℕ) : ℝ≥0∞) / n + ((μ * D : ℕ) : ℝ≥0∞) / n := add_le_add (h1.trans h3) le_rfl
    _ = _ := by rw [ENNReal.div_add_div_same]; push_cast; ring_nf

end CALLA.Hyper
