import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import VCVio.OracleComp.Constructions.SampleableType

/-! # Multilinear extensions and the zero-check (`app:sumcheck`)

The hypercube `{0,1}^μ` is `Fin μ → Bool`, and variable `0` is the paper's `T_1`, the most
significant bit. `eqMv u` is `eq(u, T)` as a polynomial in `T`, `eqF u v` its value at `v`.

* `eval_mle_pt`: the multilinear extension agrees with its vector on the hypercube;
* `sum_eqF`: `Σ_b eq(ξ, b) = 1`;
* `zeroCheck_prob`: if `c` is not zero on the hypercube, `Pr_ξ[Σ_b eq(ξ, b) c_b = 0] ≤ μ/#𝔽`
  (`app:sumcheck`, "Zero-Check"), from Mathlib's Schwartz–Zippel lemma;
* `prob_le_of_card`: a count over `𝔽^μ` as a probability over uniform `ξ`. -/

namespace CALLA.Hyper

open MvPolynomial OracleComp ENNReal Finset

variable {𝔽 : Type} [Field 𝔽] {μ : ℕ}

/-- A bit as a field element. -/
def bitF (x : Bool) : 𝔽 := if x then 1 else 0

/-- The point of `𝔽^μ` of a hypercube vertex. -/
def pt (b : Fin μ → Bool) : Fin μ → 𝔽 := fun i => bitF (b i)

/-- `eq(u, T) = Π_j (u_j T_j + (1 − u_j)(1 − T_j))`, a polynomial in `T`. -/
noncomputable def eqMv (u : Fin μ → 𝔽) : MvPolynomial (Fin μ) 𝔽 :=
  ∏ j, (C (u j) * X j + C (1 - u j) * (1 - X j))

/-- `eq(u, v)` at field points. -/
def eqF (u v : Fin μ → 𝔽) : 𝔽 := ∏ j, (u j * v j + (1 - u j) * (1 - v j))

theorem eval_eqMv (u v : Fin μ → 𝔽) : eval v (eqMv u) = eqF u v := by
  simp [eqMv, eqF, map_prod]

theorem eqF_comm (u v : Fin μ → 𝔽) : eqF u v = eqF v u :=
  Finset.prod_congr rfl fun _ _ => by ring

theorem bitF_eq (x y : Bool) :
    bitF x * bitF y + (1 - bitF x) * (1 - bitF y) = if x = y then (1 : 𝔽) else 0 := by
  cases x <;> cases y <;> simp [bitF]

theorem eqF_pt_pt (b b' : Fin μ → Bool) :
    eqF (pt b : Fin μ → 𝔽) (pt b') = if b = b' then 1 else 0 := by
  unfold eqF pt
  simp_rw [bitF_eq]
  by_cases h : b = b'
  · subst h; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem sum_eqF (ξ : Fin μ → 𝔽) : ∑ b : Fin μ → Bool, eqF ξ (pt b) = 1 := by
  unfold eqF pt
  rw [← Fintype.prod_sum (fun j (x : Bool) => ξ j * bitF x + (1 - ξ j) * (1 - bitF x))]
  simp [bitF]

theorem degreeOf_eqMv_le (u : Fin μ → 𝔽) (i : Fin μ) : degreeOf i (eqMv u) ≤ 1 := by
  have hf : ∀ j, degreeOf i (C (u j) * X j + C (1 - u j) * (1 - X j) : MvPolynomial (Fin μ) 𝔽) ≤
      if j = i then 1 else 0 := by
    intro j
    have hX : degreeOf i (X j : MvPolynomial (Fin μ) 𝔽) = if j = i then 1 else 0 := by
      rw [degreeOf_X]; exact if_congr eq_comm rfl rfl
    refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · exact (degreeOf_C_mul_le _ _ _).trans hX.le
    · refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_sub_le _ _ _).trans (max_le ?_ hX.le))
      rw [degreeOf_one]; exact Nat.zero_le _
  calc degreeOf i (eqMv u) ≤ ∑ j, degreeOf i (C (u j) * X j + C (1 - u j) * (1 - X j)) :=
        degreeOf_prod_le _ _ _
    _ ≤ ∑ j : Fin μ, if j = i then 1 else 0 := Finset.sum_le_sum fun j _ => hf j
    _ = 1 := by simp

/-- The multilinear extension `f̃(T) = Σ_b f(b) eq(b, T)`. -/
noncomputable def mle (f : (Fin μ → Bool) → 𝔽) : MvPolynomial (Fin μ) 𝔽 :=
  ∑ b, C (f b) * eqMv (pt b)

theorem eval_mle (f : (Fin μ → Bool) → 𝔽) (v : Fin μ → 𝔽) :
    eval v (mle f) = ∑ b, f b * eqF (pt b) v := by
  simp [mle, eval_eqMv]

theorem eval_mle_pt (f : (Fin μ → Bool) → 𝔽) (b : Fin μ → Bool) : eval (pt b) (mle f) = f b := by
  rw [eval_mle]; simp [eqF_pt_pt]

theorem degreeOf_mle_le (f : (Fin μ → Bool) → 𝔽) (i : Fin μ) : degreeOf i (mle f) ≤ 1 :=
  (degreeOf_sum_le _ _ _).trans <| Finset.sup_le fun _ _ =>
    (degreeOf_C_mul_le _ _ _).trans (degreeOf_eqMv_le _ _)

variable [Fintype 𝔽] [DecidableEq 𝔽]

omit [Field 𝔽] [DecidableEq 𝔽] in
/-- A count over `𝔽^μ` gives a probability over uniform `ξ`. -/
theorem prob_le_of_card [SampleableType 𝔽] {p : (Fin μ → 𝔽) → Prop} [DecidablePred p] (k : ℕ)
    (h : #{x | p x} * Fintype.card 𝔽 ≤ k * Fintype.card 𝔽 ^ μ) :
    Pr[p | $ᵗ (Fin μ → 𝔽)] ≤ (k : ℝ≥0∞) / Fintype.card 𝔽 := by
  rw [probEvent_uniformSample, Fintype.card_fun, Fintype.card_fin]
  have hF : (Fintype.card 𝔽 : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hFμ : ((Fintype.card 𝔽 ^ μ : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast pow_ne_zero _ Fintype.card_ne_zero
  have h' : ((#{x | p x} : ℕ) : ℝ≥0∞) * Fintype.card 𝔽 ≤ (k : ℝ≥0∞) * ((Fintype.card 𝔽 ^ μ : ℕ) : ℝ≥0∞) := by
    exact_mod_cast h
  calc ((#{x | p x} : ℕ) : ℝ≥0∞) / ((Fintype.card 𝔽 ^ μ : ℕ) : ℝ≥0∞)
      = (#{x | p x} : ℝ≥0∞) * Fintype.card 𝔽 / (((Fintype.card 𝔽 ^ μ : ℕ) : ℝ≥0∞) * Fintype.card 𝔽) :=
        (ENNReal.mul_div_mul_right _ _ hF (ENNReal.natCast_ne_top _)).symm
    _ ≤ (k : ℝ≥0∞) * ((Fintype.card 𝔽 ^ μ : ℕ) : ℝ≥0∞) /
          (((Fintype.card 𝔽 ^ μ : ℕ) : ℝ≥0∞) * Fintype.card 𝔽) := by gcongr
    _ = (k : ℝ≥0∞) / Fintype.card 𝔽 := by
        rw [mul_comm (k : ℝ≥0∞), ENNReal.mul_div_mul_left _ _ hFμ (ENNReal.natCast_ne_top _)]

/-- The zero-check count: `#{ξ | Σ_b eq(ξ, b) c_b = 0} · #𝔽 ≤ μ · #𝔽^μ` for nonzero `c`. -/
theorem card_zeroCheck_le (c : (Fin μ → Bool) → 𝔽) (hc : ∃ b, c b ≠ 0) :
    #{ξ : Fin μ → 𝔽 | ∑ b, eqF ξ (pt b) * c b = 0} * Fintype.card 𝔽 ≤
      μ * Fintype.card 𝔽 ^ μ := by
  obtain ⟨b₀, hb₀⟩ := hc
  have hev : ∀ ξ, eval ξ (mle c) = ∑ b, eqF ξ (pt b) * c b := fun ξ => by
    rw [eval_mle]; exact Finset.sum_congr rfl fun b _ => by rw [eqF_comm, mul_comm]
  have hp : mle c ≠ 0 := fun h => hb₀ (by rw [← eval_mle_pt c b₀, h, map_zero])
  have hsz := schwartz_zippel_sum_degreeOf hp (fun _ => (univ : Finset 𝔽))
  simp only [Fintype.piFinset_univ, card_univ, prod_const] at hsz
  have hsum : ∑ i, ((degreeOf i (mle c) : ℚ≥0) / Fintype.card 𝔽) ≤ μ / Fintype.card 𝔽 := by
    rw [← Finset.sum_div]
    gcongr
    calc ∑ i, (degreeOf i (mle c) : ℚ≥0) ≤ ∑ _i : Fin μ, (1 : ℚ≥0) :=
          Finset.sum_le_sum fun i _ => by exact_mod_cast degreeOf_mle_le c i
      _ = μ := by simp
  have hle := hsz.trans hsum
  have hFpos : (0 : ℚ≥0) < Fintype.card 𝔽 := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ (pow_pos hFpos _) hFpos] at hle
  have hset : (univ.filter fun ξ : Fin μ → 𝔽 => ∑ b, eqF ξ (pt b) * c b = 0) =
      univ.filter fun x => eval x (mle c) = 0 := by
    ext ξ; simp [hev]
  rw [hset]
  rw [Fintype.card_fin] at hle
  exact_mod_cast hle

/-- **Zero-check** (`app:sumcheck`): for `c` not zero on the hypercube,
`Pr_ξ[Σ_b eq(ξ, b) c_b = 0] ≤ μ/#𝔽`. -/
theorem zeroCheck_prob [SampleableType 𝔽] (c : (Fin μ → Bool) → 𝔽) (hc : ∃ b, c b ≠ 0) :
    Pr[fun ξ => ∑ b, eqF ξ (pt b) * c b = 0 | $ᵗ (Fin μ → 𝔽)] ≤
      (μ : ℝ≥0∞) / Fintype.card 𝔽 :=
  prob_le_of_card μ (card_zeroCheck_le c hc)

end CALLA.Hyper
