import CALLA.Hyper.CA.LNP22
import CALLA.Hyper.KS

/-! # Knowledge soundness of one attempt of the CA protocol (`app:ca-security`)

The generic extraction bound (`LNP22.TreeSpec.extract_bound`) for the CA protocol of
`subsec:ca-protocol`, interactive and one attempt: `(ψ, θ, τ)` is a public-coin challenge sent
after `t_A` (the non-interactive protocol, `NIProt.lean`, derives it by a hash).

* **The rounds, in the paper's order** (`subsec:ca-protocol`):
  - `t_A`, which fixes the digits;
  - the challenge `(ψ, θ, τ)` (LNP22's pre-round, typed `(θ, τ, ψ)` in sampling order);
  - `t_B` (the weights `η`, the masks and `G`) and `t_p`;
  - `R` and the `z_i` (`K = 0` here: `R_CA^LU` has no norm constraints);
  - `σ_G`, the lookup challenges `λ, ξ, ε`, the reduction challenges `ξ_inv, (λ_bal, λ_inv)`, the
    sum-check, `ζ`, and `v, v_η, g` (LNP22's mid-rounds);
  - then LNP22's `ψ, p̂, ϑ, …, c` on the statement `x_0''(ζ, v, g, v_η)`.
* **The cheating prover** (`CAProver`) is an LNP22 prover with these pre- and mid-rounds, plus
  `σ_G`, the sum-check strategy and `v, v_η, g`; its LNP22 statement is `x_0''` (`caEff`).
* **The tree interpretation** (`caSpec`) is LNP22's at `caEff`. An opening outside the bad sets
  gives a witness of `R^LU_CA` (`caSpec_sound`): `rel_at` gives an opening of `x_0''`, which
  `ca_extract` turns into a witness, the separation event (`SepBad`), or a bad event of the run
  (`CARunBad`).
* **Notation.** `ψ` alone is the CA challenge; LNP22's batching challenge is "LNP22's `ψ`". The
  weights are `η` in the paper and `etaOf … e_η` here; the Lean variable `η : ℝ` is the shortness
  of the challenge differences (`ShortMul`). `CAProver.v` is the claimed `z̃(ζ)`, not LNP22's `v`.
  The statement has `n = x.length` entries, the paper's `ν`; the Lean `ν ≥ n` is `R^LU_CA`'s bound
  on the number of entries. `γ` plays no role: `R^LU_CA` has no norm constraints. -/

open ENNReal Matrix CALLA.LNP22

namespace CALLA.Hyper

/-! ## The bad events -/

section Events

variable {q : ℕ} [Fact q.Prime] {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] {μ' μ'' κ N J : ℕ}
  (L : Layout (μ' + μ'') κ N) (𝒯 : Finset (ZMod q)) (α₀ : ZMod q) (z : Fin N → ZMod q)
  (r : (Fin κ → Bool) → ZMod q) (φ : Fin J → Fin N → ZMod q → 𝔽) (H : Fin J → 𝔽) (g₀ : 𝔽)
  (gs : Fin (μ' + μ'') → Fin (𝒯.card + 2) → 𝔽) (σG : 𝔽) (sgn ent η : (Fin μ' → Bool) → 𝔽)
  (ev fp : (Fin μ'' → Bool) → 𝔽) (ψ : 𝔽)

/-- **The bad events of a CA run, in the order of their challenges**: the lookup events when the
lookups fail (`λ`, `ξ`, `ε`), the two reduction events (`ξ_inv`, `(λ_bal, λ_inv)`), and the
sum-check (`ζ`). A superset of `BadRunCA` (`caRunBad_of`): the conditions `¬BadLam`, `¬BadXi` come
from the sequential union bound instead. -/
def CARunBad (lam : Fin J → 𝔽) (ξ : Fin (μ' + μ'') → 𝔽) (ε : 𝔽) (ξinv : Fin μ' → 𝔽)
    (l : Fin 2 → 𝔽) (P : Strategy 𝔽 (μ' + μ'')) (ζ : Fin (μ' + μ'') → 𝔽) : Prop :=
  (¬ LookupOK 𝒯 z φ H ∧ BadLam 𝒯 z φ H lam) ∨
    (¬ LookupOK 𝒯 z φ H ∧ BadXi L 𝒯 α₀ z r φ H lam ξ) ∨
    (¬ LookupOK 𝒯 z φ H ∧ BadEps L 𝒯 α₀ z r φ H g₀ gs σG lam ξ ε) ∨
    BadXiInv L α₀ z r ent η fp ψ ξinv ∨
    BadLin L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l ∨
    (¬ BadSumCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l ∧
      LuckyCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l P ζ)

/-- `BadRunCA` (the bad case of `ca_cases`) is contained in `CARunBad`. -/
theorem caRunBad_of {lam : Fin J → 𝔽} {ξ : Fin (μ' + μ'') → 𝔽} {ε : 𝔽} {ξinv : Fin μ' → 𝔽}
    {l : Fin 2 → 𝔽} {P : Strategy 𝔽 (μ' + μ'')} {ζ : Fin (μ' + μ'') → 𝔽}
    (h : BadRunCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l P ζ) :
    CARunBad L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l P ζ := by
  rcases h with ⟨hok, h | ⟨-, h⟩ | ⟨-, h⟩⟩ | h | h | h
  · exact Or.inl ⟨hok, h⟩
  · exact Or.inr (Or.inl ⟨hok, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hok, h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

end Events

/-- **The separation event** (`lemma:ca-separation`): some asset does not balance (`D_A ≠ 0`), yet
every weight is defined and the scalar balance holds for `(ψ, θ, τ)`. -/
def SepBad {q ν L' Lid : ℕ} {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] (D : CAData q ν L' Lid)
    (ψ : 𝔽) (θ : Fin Lid → 𝔽) (τ : 𝔽) : Prop :=
  (∃ A₀, Dpoly D A₀ ≠ 0) ∧ WeightsDefined D ψ θ ∧ ScalarBalance D ψ θ τ

/-! ## The cheating prover -/

/-- The challenge `(ψ, θ, τ)`, typed `(θ, τ, ψ)` in sampling order. -/
abbrev CAPre (𝔽 : Type) (Lid : ℕ) := (Fin Lid → 𝔽) × 𝔽 × 𝔽

/-- The challenges of the CA rounds: `(λ, ξ, ε, ξ_inv, (λ_bal, λ_inv), ζ)`. -/
abbrev CAMid (𝔽 : Type) [Field 𝔽] (J μ' μ'' : ℕ) :=
  (Fin J → 𝔽) × (Fin (μ' + μ'') → 𝔽) × 𝔽ˣ × (Fin μ' → 𝔽) × (Fin 2 → 𝔽) × (Fin (μ' + μ'') → 𝔽)

/-- **A cheating prover of the CA protocol**, deterministic given its coins `ω`:
- `lnp`, an LNP22 prover with the pre-round `(ψ, θ, τ)` and the CA rounds as mid-rounds. Its
  constraints are not used: `caEff` sets them to those of `x_0''(ζ, v, g, v_η)`;
- `σG`, before `λ` (it may depend on `(ψ, θ, τ)` and `R`);
- `strat`, the sum-check strategy, after `(λ, ξ, ε, ξ_inv, (λ_bal, λ_inv))`;
- `v` (the claimed `z̃(ζ)`), `vη` (`η̃(ζ')`) and `g` (`G(ζ)`), after `ζ`. -/
structure CAProver (R 𝔽 : Type) [Field 𝔽] (q d κA m r n' nη s k kF J μ' μ'' Lid : ℕ)
    (mi : Fin 0 → ℕ) (Ω : Type) where
  lnp : KSProver R q d κA m r (0 + n' + nη) s k 0 (0 + (kF + kF) + kF) 0 mi Ω (CAPre 𝔽 Lid)
    (CAMid 𝔽 J μ' μ'')
  σG : Ω → CAPre 𝔽 Lid → RCh d 0 mi → 𝔽
  strat : Ω → CAPre 𝔽 Lid → RCh d 0 mi → (Fin J → 𝔽) → (Fin (μ' + μ'') → 𝔽) → 𝔽ˣ →
    (Fin μ' → 𝔽) → (Fin 2 → 𝔽) → Strategy 𝔽 (μ' + μ'')
  v : Ω → CAPre 𝔽 Lid → RCh d 0 mi → CAMid 𝔽 J μ' μ'' → 𝔽
  vη : Ω → CAPre 𝔽 Lid → RCh d 0 mi → CAMid 𝔽 J μ' μ'' → 𝔽
  g : Ω → CAPre 𝔽 Lid → RCh d 0 mi → CAMid 𝔽 J μ' μ'' → 𝔽

/-! ## The bounds of the separation event and of the run -/

/-- The challenge `(ψ, θ, τ)`: `θ`, then `τ`, then `ψ`, each uniform. -/
noncomputable def preP (𝔽 : Type) [Fintype 𝔽] [DecidableEq 𝔽] [Nonempty 𝔽] (Lid : ℕ) :
    PMF (CAPre 𝔽 Lid) :=
  (PMF.uniformOfFintype (Fin Lid → 𝔽)).bind fun θ =>
    ((PMF.uniformOfFintype 𝔽).bind fun τ => (PMF.uniformOfFintype 𝔽).map (τ, ·)).map (θ, ·)

/-- **The separation bound** (`lemma:ca-separation`): for any digits, the challenge `(ψ, θ, τ)`
makes the separation event happen with probability at most `(2ν + L' − 3)/#𝔽`. -/
theorem prob_sepBad_le {q ν L' Lid : ℕ} [Fact q.Prime] {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽]
    [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽] (D : CAData q ν L' Lid) :
    (preP 𝔽 Lid).toOuterMeasure {pre | SepBad D pre.2.2 pre.1 pre.2.1} ≤
      ((2 * ν + L' - 3 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 := by
  classical
  by_cases hD : ∃ A₀, Dpoly D A₀ ≠ 0
  swap
  · have h0 : {pre : CAPre 𝔽 Lid | SepBad D pre.2.2 pre.1 pre.2.1} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => hD h.1
    rw [h0]
    simp
  obtain ⟨A₀, hA₀⟩ := hD
  have hsub : {pre : CAPre 𝔽 Lid | SepBad D pre.2.2 pre.1 pre.2.1} ⊆
      {pre | BadFp D A₀ pre.1 ∨ (BadEv D A₀ pre.2.1 ∨
        (WeightsDefined D pre.2.2 pre.1 ∧ ScalarBalance D pre.2.2 pre.1 pre.2.1))} :=
    fun _ h => Or.inr (Or.inr h.2)
  refine (MeasureTheory.measure_mono hsub).trans (le_trans ?_ (sep_err_le D A₀ hA₀))
  rw [add_assoc]
  refine seq_union_le (PMF.uniformOfFintype (Fin Lid → 𝔽))
    (fun _ => (PMF.uniformOfFintype 𝔽).bind fun τ => (PMF.uniformOfFintype 𝔽).map (τ, ·))
    (fun θ => BadFp D A₀ θ)
    (fun θ y => BadEv D A₀ y.1 ∨ (WeightsDefined D y.2 θ ∧ ScalarBalance D y.2 θ y.1))
    ((((ids D).card - 1 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽)
    (((L' - 1 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 + (((ids D).card - 1 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽)
    ?_ fun θ hθ => ?_
  · rw [← probEvent_uniform]
    exact prob_badFp_le D A₀ (mem_ids_of_Dpoly_ne_zero hA₀)
  refine seq_union_le (PMF.uniformOfFintype 𝔽) (fun _ => PMF.uniformOfFintype 𝔽)
    (fun τ => BadEv D A₀ τ) (fun τ ψ => WeightsDefined D ψ θ ∧ ScalarBalance D ψ θ τ)
    (((L' - 1 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽) ((((ids D).card - 1 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽)
    ?_ fun τ hτ => ?_
  · rw [← probEvent_uniform]
    exact prob_badEv_le D A₀ hA₀
  · rw [← probEvent_uniform]
    exact prob_badPsi_le D A₀ (mem_ids_of_Dpoly_ne_zero hA₀) θ τ hθ hτ

/-- **The reduction bound** (`prop:ca-reduction` (ii)): fix the digits `Z`, any weights `η` and
the sum `Σ_b Q(b)` (`SQ`, chosen independently of the reduction challenges). If `Σ_b Q(b) ≠ H`, a
weight constraint fails or the scalar balance fails, then `ξ_inv` and `(λ_bal, λ_inv)`, uniform,
make `Σ_b (Q + λ_bal P_bal + λ_inv P_inv)(b) = H` with probability at most `(μ' + 1)/#𝔽`. -/
theorem prob_reduction_le {q : ℕ} {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] [Fintype 𝔽]
    [DecidableEq 𝔽] [SampleableType 𝔽] {μ' μ'' : ℕ} (h2 : (2 : 𝔽) ≠ 0) (ψ : 𝔽)
    (sgn η ent : (Fin μ' → Bool) → 𝔽) (ev fp : (Fin μ'' → Bool) → 𝔽)
    (Z : (Fin μ' → Bool) → (Fin μ'' → Bool) → ZMod q) (SQ H : 𝔽)
    (h : SQ ≠ H ∨ (∃ i, errInv ψ η ent fp Z i ≠ 0) ∨ hsum (Pbal sgn η ev Z) ≠ 0) :
    ((PMF.uniformOfFintype (Fin μ' → 𝔽)).bind fun ξ =>
        (PMF.uniformOfFintype (Fin 2 → 𝔽)).map (ξ, ·)).toOuterMeasure
      {x | SQ + x.2 0 * hsum (Pbal sgn η ev Z) + x.2 1 * hsum (Pinv x.1 ψ η ent fp Z) = H} ≤
      ((μ' + 1 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 := by
  have hsub : {x : (Fin μ' → 𝔽) × (Fin 2 → 𝔽) |
      SQ + x.2 0 * hsum (Pbal sgn η ev Z) + x.2 1 * hsum (Pinv x.1 ψ η ent fp Z) = H} ⊆
      {x | ((∃ i, errInv ψ η ent fp Z i ≠ 0) ∧ hsum (Pinv x.1 ψ η ent fp Z) = 0) ∨
        ((hsum (Pbal sgn η ev Z) ≠ 0 ∨ hsum (Pinv x.1 ψ η ent fp Z) ≠ 0) ∧
          x.2 0 * hsum (Pbal sgn η ev Z) + x.2 1 * hsum (Pinv x.1 ψ η ent fp Z) = H - SQ)} :=
    fun x hx => reduction_cases x.1 ψ sgn η ent ev fp Z SQ H x.2 h hx
  refine (MeasureTheory.measure_mono hsub).trans ?_
  rw [← reduction_err]
  refine seq_union_le (PMF.uniformOfFintype (Fin μ' → 𝔽))
    (fun _ => PMF.uniformOfFintype (Fin 2 → 𝔽))
    (fun ξ => (∃ i, errInv ψ η ent fp Z i ≠ 0) ∧ hsum (Pinv ξ ψ η ent fp Z) = 0)
    (fun ξ l => (hsum (Pbal sgn η ev Z) ≠ 0 ∨ hsum (Pinv ξ ψ η ent fp Z) ≠ 0) ∧
      l 0 * hsum (Pbal sgn η ev Z) + l 1 * hsum (Pinv ξ ψ η ent fp Z) = H - SQ)
    ((μ' : ℝ≥0∞) / Fintype.card 𝔽) (1 / Fintype.card 𝔽) ?_ fun ξ _ => ?_
  · by_cases he : ∃ i, errInv ψ η ent fp Z i ≠ 0
    · simp only [he, true_and]
      rw [← probEvent_uniform]
      exact prob_badXiInv_le h2 ψ η ent fp Z he
    · have h0 : {ξ : Fin μ' → 𝔽 |
          (∃ i, errInv ψ η ent fp Z i ≠ 0) ∧ hsum (Pinv ξ ψ η ent fp Z) = 0} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ hξ => he hξ.1
      rw [h0]
      simp
  · by_cases hn : hsum (Pbal sgn η ev Z) ≠ 0 ∨ hsum (Pinv ξ ψ η ent fp Z) ≠ 0
    · simp only [hn, true_and]
      rw [← probEvent_uniform]
      exact prob_lin2_le _ _ _ hn
    · have h0 : {l : Fin 2 → 𝔽 | (hsum (Pbal sgn η ev Z) ≠ 0 ∨ hsum (Pinv ξ ψ η ent fp Z) ≠ 0) ∧
          l 0 * hsum (Pbal sgn η ev Z) + l 1 * hsum (Pinv ξ ψ η ent fp Z) = H - SQ} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ hl => hn hl.1
      rw [h0]
      simp

/-- The challenges of the CA rounds, in order: `λ`, `ξ`, `ε ∈ 𝔽ˣ`, `ξ_inv`, `(λ_bal, λ_inv)`, `ζ`,
each uniform. -/
noncomputable def caMidP (𝔽 : Type) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] (J μ' μ'' : ℕ) :
    PMF (CAMid 𝔽 J μ' μ'') :=
  (PMF.uniformOfFintype (Fin J → 𝔽)).bind fun lam =>
    ((PMF.uniformOfFintype (Fin (μ' + μ'') → 𝔽)).bind fun ξ =>
      ((PMF.uniformOfFintype 𝔽ˣ).bind fun ε =>
        ((PMF.uniformOfFintype (Fin μ' → 𝔽)).bind fun ξinv =>
          ((PMF.uniformOfFintype (Fin 2 → 𝔽)).bind fun l =>
            (PMF.uniformOfFintype (Fin (μ' + μ'') → 𝔽)).map (l, ·)).map (ξinv, ·)).map
              (ε, ·)).map (ξ, ·)).map (lam, ·)

section RunBound

variable {q : ℕ} [Fact q.Prime] {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] [Fintype 𝔽]
  [DecidableEq 𝔽] [SampleableType 𝔽] {μ' μ'' κ N J : ℕ}
  (L : Layout (μ' + μ'') κ N) (𝒯 : Finset (ZMod q)) (α₀ : ZMod q) (z : Fin N → ZMod q)
  (r : (Fin κ → Bool) → ZMod q) (φ : Fin J → Fin N → ZMod q → 𝔽) (H : Fin J → 𝔽) (g₀ : 𝔽)
  (gs : Fin (μ' + μ'') → Fin (𝒯.card + 2) → 𝔽) (σG : 𝔽) (sgn ent η : (Fin μ' → Bool) → 𝔽)
  (ev fp : (Fin μ'' → Bool) → 𝔽) (ψ : 𝔽)

omit [Fact q.Prime] [Algebra (ZMod q) 𝔽] in
theorem prob_lookLam_le :
    (PMF.uniformOfFintype (Fin J → 𝔽)).toOuterMeasure
      {lam | ¬ LookupOK 𝒯 z φ H ∧ BadLam 𝒯 z φ H lam} ≤ 1 / Fintype.card 𝔽 := by
  by_cases hok : LookupOK 𝒯 z φ H
  · have h0 : {lam : Fin J → 𝔽 | ¬ LookupOK 𝒯 z φ H ∧ BadLam 𝒯 z φ H lam} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => h.1 hok
    rw [h0]
    simp
  · simp only [hok, not_false_eq_true, true_and]
    rw [← probEvent_uniform]
    exact prob_badLam_le 𝒯 z φ H hok

theorem prob_lookXi_le (lam : Fin J → 𝔽) (hl : ¬ (¬ LookupOK 𝒯 z φ H ∧ BadLam 𝒯 z φ H lam)) :
    (PMF.uniformOfFintype (Fin (μ' + μ'') → 𝔽)).toOuterMeasure
      {ξ | ¬ LookupOK 𝒯 z φ H ∧ BadXi L 𝒯 α₀ z r φ H lam ξ} ≤
      ((μ' + μ'' : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 := by
  by_cases hok : LookupOK 𝒯 z φ H
  · have h0 : {ξ : Fin (μ' + μ'') → 𝔽 | ¬ LookupOK 𝒯 z φ H ∧ BadXi L 𝒯 α₀ z r φ H lam ξ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => h.1 hok
    rw [h0]
    simp
  · simp only [hok, not_false_eq_true, true_and]
    rw [← probEvent_uniform]
    exact prob_badXi_le L 𝒯 α₀ z r φ H lam fun h => hl ⟨hok, h⟩

omit [SampleableType 𝔽] in
theorem prob_lookEps_le (lam : Fin J → 𝔽) (ξ : Fin (μ' + μ'') → 𝔽)
    (hx : ¬ (¬ LookupOK 𝒯 z φ H ∧ BadXi L 𝒯 α₀ z r φ H lam ξ)) :
    (PMF.uniformOfFintype 𝔽ˣ).toOuterMeasure
      {ε : 𝔽ˣ | ¬ LookupOK 𝒯 z φ H ∧ BadEps L 𝒯 α₀ z r φ H g₀ gs σG lam ξ ε} ≤
      1 / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞) := by
  by_cases hok : LookupOK 𝒯 z φ H
  · have h0 : {ε : 𝔽ˣ | ¬ LookupOK 𝒯 z φ H ∧ BadEps L 𝒯 α₀ z r φ H g₀ gs σG lam ξ ε} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => h.1 hok
    rw [h0]
    simp
  · simp only [hok, not_false_eq_true, true_and]
    rw [← probEvent_uniform]
    exact prob_badEps_le L 𝒯 α₀ z r φ H g₀ gs σG lam ξ fun h => hx ⟨hok, h⟩

theorem prob_sumLucky_le (h𝒯 : 2 ≤ 𝒯.card) (lam : Fin J → 𝔽) (ξ : Fin (μ' + μ'') → 𝔽) (ε : 𝔽)
    (ξinv : Fin μ' → 𝔽) (l : Fin 2 → 𝔽) (P : Strategy 𝔽 (μ' + μ'')) :
    (PMF.uniformOfFintype (Fin (μ' + μ'') → 𝔽)).toOuterMeasure
      {ζ | ¬ BadSumCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l ∧
        LuckyCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l P ζ} ≤
      (((μ' + μ'') * (𝒯.card + 2) : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 := by
  by_cases hs : BadSumCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l
  · have h0 : {ζ : Fin (μ' + μ'') → 𝔽 |
        ¬ BadSumCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l ∧
          LuckyCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l P ζ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => h.1 hs
    rw [h0]
    simp
  · simp only [hs, not_false_eq_true, true_and]
    rw [← probEvent_uniform]
    exact prob_luckyCA_le L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ h𝒯 lam ξ ε ξinv l hs P

/-- **The bad events of a CA run are unlikely**, for any sum-check strategy chosen after
`(λ, ξ, ε, ξ_inv, (λ_bal, λ_inv))`: the lookup error, and `(μ' + 1)/#𝔽` for the reduction
(`prop:ca-reduction` (ii)); one round at a time. -/
theorem prob_caRunBad_le (h2 : (2 : 𝔽) ≠ 0) (h𝒯 : 2 ≤ 𝒯.card)
    (Ps : (Fin J → 𝔽) → (Fin (μ' + μ'') → 𝔽) → 𝔽ˣ → (Fin μ' → 𝔽) → (Fin 2 → 𝔽) →
      Strategy 𝔽 (μ' + μ'')) :
    (caMidP 𝔽 J μ' μ'').toOuterMeasure {x | CARunBad L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ
        x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
        (Ps x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1) x.2.2.2.2.2} ≤
      lookErr 𝔽 (μ' + μ'') 𝒯.card + ((μ' + 1 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 := by
  set n𝔽 := Fintype.card 𝔽
  refine (seq_union_le (PMF.uniformOfFintype (Fin J → 𝔽))
    (fun _ => (PMF.uniformOfFintype (Fin (μ' + μ'') → 𝔽)).bind fun ξ =>
      ((PMF.uniformOfFintype 𝔽ˣ).bind fun ε =>
        ((PMF.uniformOfFintype (Fin μ' → 𝔽)).bind fun ξinv =>
          ((PMF.uniformOfFintype (Fin 2 → 𝔽)).bind fun l =>
            (PMF.uniformOfFintype (Fin (μ' + μ'') → 𝔽)).map (l, ·)).map (ξinv, ·)).map
              (ε, ·)).map (ξ, ·))
    (fun lam => ¬ LookupOK 𝒯 z φ H ∧ BadLam 𝒯 z φ H lam)
    (fun lam y => (¬ LookupOK 𝒯 z φ H ∧ BadXi L 𝒯 α₀ z r φ H lam y.1) ∨
      ((¬ LookupOK 𝒯 z φ H ∧ BadEps L 𝒯 α₀ z r φ H g₀ gs σG lam y.1 y.2.1) ∨
      (BadXiInv L α₀ z r ent η fp ψ y.2.2.1 ∨
      (BadLin L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam y.1 y.2.1 y.2.2.1 y.2.2.2.1 ∨
      (¬ BadSumCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam y.1 y.2.1 y.2.2.1 y.2.2.2.1 ∧
        LuckyCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam y.1 y.2.1 y.2.2.1 y.2.2.2.1
          (Ps lam y.1 y.2.1 y.2.2.1 y.2.2.2.1) y.2.2.2.2)))))
    (1 / n𝔽) (((μ' + μ'' : ℕ) : ℝ≥0∞) / n𝔽 + (1 / ((n𝔽 - 1 : ℕ) : ℝ≥0∞) + ((μ' : ℝ≥0∞) / n𝔽 +
      (1 / n𝔽 + (((μ' + μ'') * (𝒯.card + 2) : ℕ) : ℝ≥0∞) / n𝔽)))) ?_ fun lam hl => ?_).trans
    (le_of_eq (by rw [lookErr, ← reduction_err]; push_cast; ring))
  · exact prob_lookLam_le 𝒯 z φ H
  refine seq_union_le (PMF.uniformOfFintype (Fin (μ' + μ'') → 𝔽))
    (fun _ => (PMF.uniformOfFintype 𝔽ˣ).bind fun ε =>
      ((PMF.uniformOfFintype (Fin μ' → 𝔽)).bind fun ξinv =>
        ((PMF.uniformOfFintype (Fin 2 → 𝔽)).bind fun l =>
          (PMF.uniformOfFintype (Fin (μ' + μ'') → 𝔽)).map (l, ·)).map (ξinv, ·)).map (ε, ·))
    (fun ξ => ¬ LookupOK 𝒯 z φ H ∧ BadXi L 𝒯 α₀ z r φ H lam ξ)
    (fun ξ y => (¬ LookupOK 𝒯 z φ H ∧ BadEps L 𝒯 α₀ z r φ H g₀ gs σG lam ξ y.1) ∨
      (BadXiInv L α₀ z r ent η fp ψ y.2.1 ∨
      (BadLin L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ y.1 y.2.1 y.2.2.1 ∨
      (¬ BadSumCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ y.1 y.2.1 y.2.2.1 ∧
        LuckyCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ y.1 y.2.1 y.2.2.1
          (Ps lam ξ y.1 y.2.1 y.2.2.1) y.2.2.2))))
    (((μ' + μ'' : ℕ) : ℝ≥0∞) / n𝔽) (1 / ((n𝔽 - 1 : ℕ) : ℝ≥0∞) + ((μ' : ℝ≥0∞) / n𝔽 +
      (1 / n𝔽 + (((μ' + μ'') * (𝒯.card + 2) : ℕ) : ℝ≥0∞) / n𝔽))) ?_ fun ξ hx => ?_
  · exact prob_lookXi_le L 𝒯 α₀ z r φ H lam hl
  refine seq_union_le (PMF.uniformOfFintype 𝔽ˣ)
    (fun _ => (PMF.uniformOfFintype (Fin μ' → 𝔽)).bind fun ξinv =>
      ((PMF.uniformOfFintype (Fin 2 → 𝔽)).bind fun l =>
        (PMF.uniformOfFintype (Fin (μ' + μ'') → 𝔽)).map (l, ·)).map (ξinv, ·))
    (fun ε => ¬ LookupOK 𝒯 z φ H ∧ BadEps L 𝒯 α₀ z r φ H g₀ gs σG lam ξ ε)
    (fun ε y => BadXiInv L α₀ z r ent η fp ψ y.1 ∨
      (BadLin L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε y.1 y.2.1 ∨
      (¬ BadSumCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε y.1 y.2.1 ∧
        LuckyCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε y.1 y.2.1
          (Ps lam ξ ε y.1 y.2.1) y.2.2)))
    (1 / ((n𝔽 - 1 : ℕ) : ℝ≥0∞)) ((μ' : ℝ≥0∞) / n𝔽 +
      (1 / n𝔽 + (((μ' + μ'') * (𝒯.card + 2) : ℕ) : ℝ≥0∞) / n𝔽)) ?_ fun ε _ => ?_
  · exact prob_lookEps_le L 𝒯 α₀ z r φ H g₀ gs σG lam ξ hx
  refine seq_union_le (PMF.uniformOfFintype (Fin μ' → 𝔽))
    (fun _ => (PMF.uniformOfFintype (Fin 2 → 𝔽)).bind fun l =>
      (PMF.uniformOfFintype (Fin (μ' + μ'') → 𝔽)).map (l, ·))
    (fun ξinv => BadXiInv L α₀ z r ent η fp ψ ξinv)
    (fun ξinv y => BadLin L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv y.1 ∨
      (¬ BadSumCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv y.1 ∧
        LuckyCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv y.1
          (Ps lam ξ ε ξinv y.1) y.2))
    ((μ' : ℝ≥0∞) / n𝔽) (1 / n𝔽 + (((μ' + μ'') * (𝒯.card + 2) : ℕ) : ℝ≥0∞) / n𝔽) ?_
    fun ξinv _ => ?_
  · rw [← probEvent_uniform]
    exact prob_badXiInvCA_le L α₀ z r ent η fp ψ h2
  refine seq_union_le (PMF.uniformOfFintype (Fin 2 → 𝔽))
    (fun _ => PMF.uniformOfFintype (Fin (μ' + μ'') → 𝔽))
    (fun l => BadLin L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l)
    (fun l ζ => ¬ BadSumCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l ∧
      LuckyCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l (Ps lam ξ ε ξinv l) ζ)
    (1 / n𝔽) ((((μ' + μ'') * (𝒯.card + 2) : ℕ) : ℝ≥0∞) / n𝔽) ?_ fun l _ => ?_
  · rw [← probEvent_uniform]
    exact prob_badLin_le L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv
  · exact prob_sumLucky_le L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ h𝒯 lam ξ ε ξinv l
      (Ps lam ξ ε ξinv l)

end RunBound

section Spec

open CALLA.Arith

variable {q d : ℕ} [NeZero d] [Fact q.Prime] {h : ℕ} {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽]
  [DecidableEq 𝔽] {kF : ℕ} (bF : Module.Basis (Fin kF) (ZMod q) 𝔽)
  {n m L ℓ μ' μ'' κ κA r s k n' nη : ℕ}
  (pp : FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d (HLParams q d κA (mWCA n m d) r s k))
  (x : CALLA.Stmt (Fin h → ZMod q))
  (hp : HParams q d (μ' + μ'') κ (Fintype.card (CADig n m (L / ℓ) (256 / ℓ) (d / ℓ))) n' kF
    ((caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).tab.card + 2))
  (ηp : (Fin μ' → Bool) × Fin kF ↪ Fin nη × Fin d) (pp₀ : PP (Rq q d) κA (mWCA n m d) r (0 + n' + nη) s k)

/-- The LNP22 statement of the CA protocol with the public parameters `pp₀`, before `A`, `A_ρ` and
`(ζ, v, g, v_η)` are set. -/
noncomputable abbrev cst₀ :
    LNP22.Stmt (Rq q d) d κA (mWCA n m d) r (0 + n' + nη) s k 0 (0 + (kF + kF) + kF) 0 :=
  x0'' (negacyclic q d) bF ηp (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) hp pp₀ 0 0 0 0

variable {Ω : Type}
  (P : CAProver (Rq q d) 𝔽 q d κA (mWCA n m d) r n' nη s k kF (n * h) μ' μ'' (256 / ℓ)
    (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).x0.mi Ω)
  (AAof : Ω → Matrix (Fin κA) (Fin (mWCA n m d)) (Rq q d) × Matrix (Fin κA) (Fin r) (Rq q d))

/-- **The LNP22 prover of the run**: its constraints are those of `x_0''(ζ, v, g, v_η)`, with the
prover's `v`, `g`, `v_η`. -/
noncomputable def caEff :
    KSProver (Rq q d) q d κA (mWCA n m d) r (0 + n' + nη) s k 0 (0 + (kF + kF) + kF) 0
      (cst₀ bF pp x hp ηp pp₀).mi Ω (CAPre 𝔽 (256 / ℓ)) (CAMid 𝔽 (n * h) μ' μ'') :=
  { P.lnp with
    fF := fun ω pre Rc mid => (x0'' (negacyclic q d) bF ηp (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) hp pp₀
      mid.2.2.2.2.2 (P.v ω pre Rc mid) (P.g ω pre Rc mid) (P.vη ω pre Rc mid)).f
    FF := fun ω pre Rc mid => (x0'' (negacyclic q d) bF ηp (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) hp pp₀
      mid.2.2.2.2.2 (P.v ω pre Rc mid) (P.g ω pre Rc mid) (P.vη ω pre Rc mid)).F }

omit [DecidableEq 𝔽] in
/-- The statement of the run is `x_0''(ζ, v, g, v_η)`, with `A`, `A_ρ` from the coins. -/
theorem caStP_eff (ω : Ω) (pre : CAPre 𝔽 (256 / ℓ)) (Rc : RCh d 0 (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).x0.mi)
    (mid : CAMid 𝔽 (n * h) μ' μ'') :
    stP (cst₀ bF pp x hp ηp pp₀) (caEff bF pp x hp ηp pp₀ P) AAof ω pre Rc mid =
      x0'' (negacyclic q d) bF ηp (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) hp
        { pp₀ with A := (AAof ω).1, Aρ := (AAof ω).2 } mid.2.2.2.2.2 (P.v ω pre Rc mid)
        (P.g ω pre Rc mid) (P.vη ω pre Rc mid) :=
  rfl

/-- The long message of an opening `(x̄, ρ̄)`: `t_B − B ρ̄` at the message coordinates. It depends
on `(ψ, θ, τ)` through `t_B`, and on no later challenge. -/
noncomputable def calong (ω : Ω) (pre : CAPre 𝔽 (256 / ℓ))
    (o : (Fin (mWCA n m d) → Rq q d) × (Fin r → Rq q d)) : Fin (0 + n' + nη) → Rq q d :=
  fun i => (P.lnp.tB ω pre - pp₀.B *ᵥ o.2) (Sum.inl i)

/-- `e`: the masks and `G`. -/
noncomputable def cae (ω : Ω) (pre : CAPre 𝔽 (256 / ℓ)) (o : (Fin (mWCA n m d) → Rq q d) × (Fin r → Rq q d)) :
    Fin n' → Rq q d :=
  fun j => calong pp x pp₀ P ω pre o (Fin.castAdd nη (Fin.natAdd 0 j))

/-- `e_η`: the weights. -/
noncomputable def caeη (ω : Ω) (pre : CAPre 𝔽 (256 / ℓ)) (o : (Fin (mWCA n m d) → Rq q d) × (Fin r → Rq q d)) :
    Fin nη → Rq q d :=
  fun j => calong pp x pp₀ P ω pre o (Fin.natAdd (0 + n') j)

omit [NeZero d] [DecidableEq 𝔽] in
/-- The empty `m_u`, `e` and `e_η` make up the long message. -/
theorem append_cae (ω : Ω) (pre : CAPre 𝔽 (256 / ℓ))
    (o : (Fin (mWCA n m d) → Rq q d) × (Fin r → Rq q d)) :
    Fin.append (Fin.append Fin.elim0 (cae pp x pp₀ P ω pre o)) (caeη pp x pp₀ P ω pre o) =
      calong pp x pp₀ P ω pre o := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    refine Fin.addCases (fun i0 => i0.elim0) (fun j => ?_) i
    rw [Fin.append_right]
    rfl
  · rw [Fin.append_right]
    rfl

omit [DecidableEq 𝔽] in
/-- The witness read from an opening is `(x̄, t_B − B ρ̄)`. -/
theorem witAt_caEff (ω : Ω)
    (π : KPx (Rq q d) q d k 0 (0 + (kF + kF) + kF) 0 (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).x0.mi
      (CAPre 𝔽 (256 / ℓ)) (CAMid 𝔽 (n * h) μ' μ''))
    (o : (Fin (mWCA n m d) → Rq q d) × (Fin r → Rq q d)) :
    witAt (cst₀ bF pp x hp ηp pp₀) (caEff bF pp x hp ηp pp₀ P) AAof ω π o =
      (o.1, calong pp x pp₀ P ω π.1 o) :=
  rfl

/-- The verifier accepts the CA rounds: every round of the sum-check, and the final check with the
prover's `v`, `v_η`, `g`. -/
def caAccAt (ω : Ω) (pre : CAPre 𝔽 (256 / ℓ)) (Rc : RCh d 0 (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).x0.mi)
    (mid : CAMid 𝔽 (n * h) μ' μ'') : Prop :=
  AcceptsCA hp.L (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).tab (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).φ
    (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).H (P.σG ω pre Rc) (sgnV fun i : Fin n => sgnAt x i) (entV n)
    (evV (L / ℓ) (algebraMap (ZMod q) 𝔽 (2 ^ ℓ)) pre.2.1) (fpV (L / ℓ) pre.1) pre.2.2 mid.1 mid.2.1
    mid.2.2.1 mid.2.2.2.1 mid.2.2.2.2.1
    (P.strat ω pre Rc mid.1 mid.2.1 mid.2.2.1 mid.2.2.2.1 mid.2.2.2.2.1) mid.2.2.2.2.2
    (P.v ω pre Rc mid) (P.vη ω pre Rc mid) (P.g ω pre Rc mid)

variable (n m L ℓ) in
/-- The separation event at an opening: it reads only the digits `x̄` and `(ψ, θ, τ)`. -/
def sepBadAt (o : (Fin (mWCA n m d) → Rq q d) × (Fin r → Rq q d)) (pre : CAPre 𝔽 (256 / ℓ)) : Prop :=
  SepBad (caDataL n x (decodeCA n m ℓ (L / ℓ) o.1)) pre.2.2 pre.1 pre.2.1

/-- The bad events of the run at an opening: `CARunBad` for the opening's `z`, masks, `G` and
weights, and the prover's `σ_G` and strategy. -/
def caRunBadAt (ω : Ω) (o : (Fin (mWCA n m d) → Rq q d) × (Fin r → Rq q d))
    (pre : CAPre 𝔽 (256 / ℓ)) (Rc : RCh d 0 (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).x0.mi)
    (mid : CAMid 𝔽 (n * h) μ' μ'') : Prop :=
  CARunBad hp.L (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).tab hp.α₀
    (zOf (negacyclic q d) (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) o.1 Fin.elim0)
    (maskOf (negacyclic q d) hp (cae pp x pp₀ P ω pre o)) (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).φ
    (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).H (gOf (negacyclic q d) bF hp (cae pp x pp₀ P ω pre o) none)
    (fun i j => gOf (negacyclic q d) bF hp (cae pp x pp₀ P ω pre o) (some (i, j))) (P.σG ω pre Rc)
    (sgnV fun i : Fin n => sgnAt x i) (entV n)
    (etaOf (negacyclic q d) bF ηp (caeη pp x pp₀ P ω pre o))
    (evV (L / ℓ) (algebraMap (ZMod q) 𝔽 (2 ^ ℓ)) pre.2.1) (fpV (L / ℓ) pre.1) pre.2.2 mid.1 mid.2.1
    mid.2.2.1 mid.2.2.2.1 mid.2.2.2.2.1
    (P.strat ω pre Rc mid.1 mid.2.1 mid.2.2.1 mid.2.2.2.1 mid.2.2.2.2.1) mid.2.2.2.2.2

/-- **The bad sets of the CA protocol**, in the order of their challenges: `(ψ, θ, τ)`, `R`, the CA
rounds, `ψ` (LNP22's), `ϑ`. -/
def caBad (γ : ℝ) (ω : Ω) (o : (Fin (mWCA n m d) → Rq q d) × (Fin r → Rq q d))
    (π : KPx (Rq q d) q d k 0 (0 + (kF + kF) + kF) 0 (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).x0.mi
      (CAPre 𝔽 (256 / ℓ)) (CAMid 𝔽 (n * h) μ' μ'')) : Prop :=
  sepBadAt n m L ℓ x o π.1 ∨
    RBad (negacyclic q d) (cst₀ bF pp x hp ηp pp₀) ⟨o.1, o.2⟩ (P.lnp.tB ω π.1) γ π.2.1 ∨
    caRunBadAt bF pp x hp ηp pp₀ P ω o π.1 π.2.1 π.2.2.1 ∨
    ψBad (negacyclic q d)
      (stP (cst₀ bF pp x hp ηp pp₀) (caEff bF pp x hp ηp pp₀ P) AAof ω π.1 π.2.1 π.2.2.1)
      ⟨o.1, o.2⟩ (P.lnp.tB ω π.1) (P.lnp.tp ω π.1) π.2.1 (P.lnp.zs ω π.1 π.2.1) π.2.2.2.1 ∨
    ϑBad (negacyclic q d)
      (stP (cst₀ bF pp x hp ηp pp₀) (caEff bF pp x hp ηp pp₀ P) AAof ω π.1 π.2.1 π.2.2.1)
      ⟨o.1, o.2⟩ (P.lnp.tB ω π.1) (P.lnp.tp ω π.1) π.2.1 (P.lnp.zs ω π.1 π.2.1) π.2.2.2.1
      (P.lnp.phat ω π.1 π.2.1 π.2.2.1 π.2.2.2.1) π.2.2.2.2

variable (C : Finset (Rq q d))

/-- **The CA protocol's tree interpretation**: the verifier accepts the CA rounds and LNP22 on
`x_0''`; the trees are LNP22's; a witness is the opening's digits, checked by `R^LU_CA`, and a
solution an MSIS solution for `[A ‖ A_ρ]`. -/
noncomputable def caSpec (ν : ℕ) (γ η : ℝ) :
    TreeSpec Ω (KPx (Rq q d) q d k 0 (0 + (kF + kF) + kF) 0 (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).x0.mi
        (CAPre 𝔽 (256 / ℓ)) (CAMid 𝔽 (n * h) μ' μ'')) C
      ((Fin (mWCA n m d) → Rq q d) × (Fin r → Rq q d)) (Fin (mWCA n m d) ⊕ Fin r → Rq q d)
      (List (EntryCA q d m ℓ (L / ℓ))) where
  Acc ω π c := caAccAt pp x hp P ω π.1 π.2.1 π.2.2.1 ∧
    accAt (negacyclic q d) (cst₀ bF pp x hp ηp pp₀) (caEff bF pp x hp ηp pp₀ P) AAof ω π c.1
  interp ω π cs := interpAt (cst₀ bF pp x hp ηp pp₀) (caEff bF pp x hp ηp pp₀ P) ω π
    fun i => (cs i).1
  two ω π cs π' cs' := twoAt (cst₀ bF pp x hp ηp pp₀) (caEff bF pp x hp ηp pp₀ P) ω π
    (fun i => (cs i).1) π' fun i => (cs' i).1
  wit _ _ o := decodeCA n m ℓ (L / ℓ) o.1
  Bad := caBad bF pp x hp ηp pp₀ P AAof γ
  IsSol ω u := IsMSIS (negacyclic q d) (βks (cst₀ bF pp x hp ηp pp₀) η)
    (fromCols (AAof ω).1 (AAof ω).2) u
  IsWit _ w := RCALU ν L m ℓ pp x w

/-- **The CA protocol is extractable**: the three conditions of the generic bound hold, for a
challenge set of self-conjugate elements with invertible and short differences, and the shape of
`ca_extract`. -/
theorem caSpec_sound [NeZero q] {ν : ℕ} (S : CAShape n m (L / ℓ) (256 / ℓ) (d / ℓ) μ' μ'' κ)
    (hℓd : ℓ ∣ d) (hd : d ∣ 256) (hL : L ≤ d) (hν : n ≤ ν) (hx : x.length = n)
    (hL' : hp.L = caLayout S) (γ : ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hstar : ∀ c ∈ C, (negacyclic q d).star c = c)
    (hunit : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → IsUnit (c - c'))
    (hshort : ∀ c ∈ C, ∀ c' ∈ C, ShortMul (negacyclic q d) η (c - c')) :
    (caSpec bF pp x hp ηp pp₀ P AAof C ν γ η).Sound where
  h_in _ _ cs _ hv h :=
    interpAt_inl (negacyclic q d) (cst₀ bF pp x hp ηp pp₀) (caEff bF pp x hp ηp pp₀ P) AAof hη
      hshort (fun i => (cs i).2) (fun i => (hv.2 i).2) h
  h_two _ _ cs _ cs' _ _ hv hv' hi hi' hne :=
    twoAt_isMSIS (negacyclic q d) (cst₀ bF pp x hp ηp pp₀) (caEff bF pp x hp ηp pp₀ P) AAof hη hunit
      hshort (fun i => (cs i).2) (fun i => (cs' i).2) (Subtype.val_injective.comp hv.1)
      (Subtype.val_injective.comp hv'.1) (fun i => (hv.2 i).2) (fun i => (hv'.2 i).2) hi hi' hne
  h_wit ω π cs o hv hi hb := by
    obtain ⟨hsep, hR, hrun, hψ, hϑ⟩ : ¬ sepBadAt n m L ℓ x o π.1 ∧
        ¬ RBad (negacyclic q d) (cst₀ bF pp x hp ηp pp₀) ⟨o.1, o.2⟩ (P.lnp.tB ω π.1) γ π.2.1 ∧
        ¬ caRunBadAt bF pp x hp ηp pp₀ P ω o π.1 π.2.1 π.2.2.1 ∧ _ ∧ _ := by
      simpa only [TreeSpec.Bad, caSpec, caBad, not_or] using hb
    have hbad : ¬ badAt (negacyclic q d) (cst₀ bF pp x hp ηp pp₀) (caEff bF pp x hp ηp pp₀ P) AAof
        γ ω o π := by
      rintro (h | h | h)
      · exact hR ((RBad_stAt (negacyclic q d) _ _ _ _ _ _ _ _).mp h)
      · exact hψ h
      · exact hϑ h
    have h := rel_at (negacyclic q d) (cst₀ bF pp x hp ηp pp₀) (caEff bF pp x hp ηp pp₀ P) AAof γ
      hstar hunit (fun i => (cs i).2) (Subtype.val_injective.comp hv.1) (fun i => (hv.2 i).2) hi
      hbad
    rw [caStP_eff, witAt_caEff, ← append_cae] at h
    rcases ca_extract bF S hℓd hd hL hν γ pp hx hp hL' ηp _ o.1 _ _ (P.σG ω π.1 π.2.1) _ _ _ _ _ _
      _ _ _ _ _ _ _ h (hv.2 0).1 with h' | h' | h'
    · exact h'
    · exact (hsep h').elim
    · exact (hrun (caRunBad_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h')).elim

end Spec

/-! ## Knowledge soundness of one attempt -/

section CAKS

open CALLA.Arith

variable {q d : ℕ} [NeZero d] [Fact q.Prime] [NeZero q] {h : ℕ} {𝔽 : Type} [Field 𝔽]
  [Algebra (ZMod q) 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] {kF : ℕ} (bF : Module.Basis (Fin kF) (ZMod q) 𝔽)
  {n m L ℓ μ' μ'' κ κA r s k n' nη : ℕ}
  (pp : FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d (HLParams q d κA (mWCA n m d) r s k))
  (x : CALLA.Stmt (Fin h → ZMod q))
  (hp : HParams q d (μ' + μ'') κ (Fintype.card (CADig n m (L / ℓ) (256 / ℓ) (d / ℓ))) n' kF
    ((caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).tab.card + 2))
  (ηp : (Fin μ' → Bool) × Fin kF ↪ Fin nη × Fin d) (pp₀ : PP (Rq q d) κA (mWCA n m d) r (0 + n' + nη) s k)
  {Ω' : Type}
  (μΩ' : Matrix (Fin κA) (Fin (mWCA n m d)) (Rq q d) × Matrix (Fin κA) (Fin r) (Rq q d) → PMF Ω')
  (P : CAProver (Rq q d) 𝔽 q d κA (mWCA n m d) r n' nη s k kF (n * h) μ' μ'' (256 / ℓ)
    (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).x0.mi
    ((Matrix (Fin κA) (Fin (mWCA n m d)) (Rq q d) × Matrix (Fin κA) (Fin r) (Rq q d)) × Ω'))
  (C : Finset (Rq q d)) [Nonempty C]
  (sampRP : PMF (RCh d 0 (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).x0.mi))

/-- The challenges before `c`, in order: `(ψ, θ, τ)` (`preP`), `R` (any sampler: `K = 0`, so `R`
ranges over a one-point type), the CA rounds (`caMidP`), then LNP22's `ψ` and `ϑ`, uniform. -/
noncomputable def caPx :
    PMF (KPx (Rq q d) q d k 0 (0 + (kF + kF) + kF) 0 (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).x0.mi
      (CAPre 𝔽 (256 / ℓ)) (CAMid 𝔽 (n * h) μ' μ'')) :=
  (preP 𝔽 (256 / ℓ)).bind fun pre => (sampRP.bind fun Rc =>
    ((caMidP 𝔽 (n * h) μ' μ'').bind fun mid =>
      ((PMF.uniformOfFintype (PsiCh q k (0 + (kF + kF) + kF) 0)).bind fun ψ =>
        (PMF.uniformOfFintype (ThetaCh (Rq q d) 0 k)).map (ψ, ·)).map (mid, ·)).map (Rc, ·)).map
      (pre, ·)

/-- **The bad sets of the CA protocol** (`joint`): for every coins and every opening, the earlier
challenges are bad with probability at most `q^{−k} + B/#R_q` (LNP22's; `K = 0`), plus
`ε_CA = (2n + L' − 3)/#𝔽` (`lemma:ca-separation`), plus the lookup error and `(μ' + 1)/#𝔽`
(`prop:ca-reduction` (ii)). `(ψ, θ, τ)`, `R`, the CA rounds, LNP22's `ψ` and `ϑ` are bounded in
this order, by the sequential union bound. -/
theorem caBad_le [SampleableType (Rq q d)] [SampleableType 𝔽] (h2 : (2 : 𝔽) ≠ 0) (hℓd : ℓ ∣ d)
    (γ : ℝ) (B : ℕ)
    (hB : ∀ a : Rq q d, a ≠ 0 → ∀ b : Rq q d,
      (Finset.univ.filter fun y : Rq q d => y * a = b).card ≤ B)
    (ω : (Matrix (Fin κA) (Fin (mWCA n m d)) (Rq q d) × Matrix (Fin κA) (Fin r) (Rq q d)) × Ω')
    (o : (Fin (mWCA n m d) → Rq q d) × (Fin r → Rq q d)) :
    (caPx pp x sampRP).toOuterMeasure {π | caBad bF pp x hp ηp pp₀ P Prod.fst γ ω o π} ≤
      ((q : ℝ≥0∞) ^ k)⁻¹ + B / Fintype.card (Rq q d) +
        ((2 * n + L / ℓ - 3 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 +
        lookErr 𝔽 (μ' + μ'') (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).tab.card +
        ((μ' + 1 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 := by
  refine (seq_union_le (preP 𝔽 (256 / ℓ))
    (fun _ => sampRP.bind fun Rc =>
      ((caMidP 𝔽 (n * h) μ' μ'').bind fun mid =>
        ((PMF.uniformOfFintype (PsiCh q k (0 + (kF + kF) + kF) 0)).bind fun ψ =>
          (PMF.uniformOfFintype (ThetaCh (Rq q d) 0 k)).map (ψ, ·)).map (mid, ·)).map (Rc, ·))
    (fun pre => sepBadAt n m L ℓ x o pre)
    (fun pre y => RBad (negacyclic q d) (cst₀ bF pp x hp ηp pp₀) ⟨o.1, o.2⟩ (P.lnp.tB ω pre) γ y.1 ∨
      (caRunBadAt bF pp x hp ηp pp₀ P ω o pre y.1 y.2.1 ∨
      (ψBad (negacyclic q d)
          (stP (cst₀ bF pp x hp ηp pp₀) (caEff bF pp x hp ηp pp₀ P) Prod.fst ω pre y.1 y.2.1)
          ⟨o.1, o.2⟩ (P.lnp.tB ω pre) (P.lnp.tp ω pre) y.1 (P.lnp.zs ω pre y.1) y.2.2.1 ∨
        ϑBad (negacyclic q d)
          (stP (cst₀ bF pp x hp ηp pp₀) (caEff bF pp x hp ηp pp₀ P) Prod.fst ω pre y.1 y.2.1)
          ⟨o.1, o.2⟩ (P.lnp.tB ω pre) (P.lnp.tp ω pre) y.1 (P.lnp.zs ω pre y.1) y.2.2.1
          (P.lnp.phat ω pre y.1 y.2.1 y.2.2.1) y.2.2.2)))
    (((2 * n + L / ℓ - 3 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽)
    (0 + ((lookErr 𝔽 (μ' + μ'') (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).tab.card +
      ((μ' + 1 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽) + (((q : ℝ≥0∞) ^ k)⁻¹ + B / Fintype.card (Rq q d))))
    ?_ fun pre _ => ?_).trans (le_of_eq (by ring))
  · exact prob_sepBad_le (caDataL n x (decodeCA n m ℓ (L / ℓ) o.1))
  refine seq_union_le sampRP
    (fun _ => (caMidP 𝔽 (n * h) μ' μ'').bind fun mid =>
      ((PMF.uniformOfFintype (PsiCh q k (0 + (kF + kF) + kF) 0)).bind fun ψ =>
        (PMF.uniformOfFintype (ThetaCh (Rq q d) 0 k)).map (ψ, ·)).map (mid, ·))
    (fun Rc => RBad (negacyclic q d) (cst₀ bF pp x hp ηp pp₀) ⟨o.1, o.2⟩ (P.lnp.tB ω pre) γ Rc)
    (fun Rc y => caRunBadAt bF pp x hp ηp pp₀ P ω o pre Rc y.1 ∨
      (ψBad (negacyclic q d)
          (stP (cst₀ bF pp x hp ηp pp₀) (caEff bF pp x hp ηp pp₀ P) Prod.fst ω pre Rc y.1)
          ⟨o.1, o.2⟩ (P.lnp.tB ω pre) (P.lnp.tp ω pre) Rc (P.lnp.zs ω pre Rc) y.2.1 ∨
        ϑBad (negacyclic q d)
          (stP (cst₀ bF pp x hp ηp pp₀) (caEff bF pp x hp ηp pp₀ P) Prod.fst ω pre Rc y.1)
          ⟨o.1, o.2⟩ (P.lnp.tB ω pre) (P.lnp.tp ω pre) Rc (P.lnp.zs ω pre Rc) y.2.1
          (P.lnp.phat ω pre Rc y.1 y.2.1) y.2.2))
    0 ((lookErr 𝔽 (μ' + μ'') (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).tab.card +
      ((μ' + 1 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽) + (((q : ℝ≥0∞) ^ k)⁻¹ + B / Fintype.card (Rq q d)))
    ?_ fun Rc _ => ?_
  · have h0 : {Rc : RCh d 0 (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).x0.mi |
        RBad (negacyclic q d) (cst₀ bF pp x hp ηp pp₀) ⟨o.1, o.2⟩ (P.lnp.tB ω pre) γ Rc} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0
    rw [h0]
    simp
  refine seq_union_le (caMidP 𝔽 (n * h) μ' μ'')
    (fun _ => (PMF.uniformOfFintype (PsiCh q k (0 + (kF + kF) + kF) 0)).bind fun ψ =>
      (PMF.uniformOfFintype (ThetaCh (Rq q d) 0 k)).map (ψ, ·))
    (fun mid => caRunBadAt bF pp x hp ηp pp₀ P ω o pre Rc mid)
    (fun mid y => ψBad (negacyclic q d)
          (stP (cst₀ bF pp x hp ηp pp₀) (caEff bF pp x hp ηp pp₀ P) Prod.fst ω pre Rc mid)
          ⟨o.1, o.2⟩ (P.lnp.tB ω pre) (P.lnp.tp ω pre) Rc (P.lnp.zs ω pre Rc) y.1 ∨
        ϑBad (negacyclic q d)
          (stP (cst₀ bF pp x hp ηp pp₀) (caEff bF pp x hp ηp pp₀ P) Prod.fst ω pre Rc mid)
          ⟨o.1, o.2⟩ (P.lnp.tB ω pre) (P.lnp.tp ω pre) Rc (P.lnp.zs ω pre Rc) y.1
          (P.lnp.phat ω pre Rc mid y.1) y.2)
    (lookErr 𝔽 (μ' + μ'') (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).tab.card +
      ((μ' + 1 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽) (((q : ℝ≥0∞) ^ k)⁻¹ + B / Fintype.card (Rq q d))
    ?_ fun mid _ => ?_
  · exact prob_caRunBad_le hp.L (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).tab hp.α₀ _ _ _ _ _ _
      (P.σG ω pre Rc) _ _ _ _ _ _ h2 (two_le_card_tab_caLU hℓd pp x) (P.strat ω pre Rc)
  refine seq_union_le (PMF.uniformOfFintype (PsiCh q k (0 + (kF + kF) + kF) 0))
    (fun _ => PMF.uniformOfFintype (ThetaCh (Rq q d) 0 k))
    (fun ψ => ψBad (negacyclic q d)
      (stP (cst₀ bF pp x hp ηp pp₀) (caEff bF pp x hp ηp pp₀ P) Prod.fst ω pre Rc mid)
      ⟨o.1, o.2⟩ (P.lnp.tB ω pre) (P.lnp.tp ω pre) Rc (P.lnp.zs ω pre Rc) ψ)
    (fun ψ ϑ => ϑBad (negacyclic q d)
      (stP (cst₀ bF pp x hp ηp pp₀) (caEff bF pp x hp ηp pp₀ P) Prod.fst ω pre Rc mid)
      ⟨o.1, o.2⟩ (P.lnp.tB ω pre) (P.lnp.tp ω pre) Rc (P.lnp.zs ω pre Rc) ψ
      (P.lnp.phat ω pre Rc mid ψ) ϑ)
    (((q : ℝ≥0∞) ^ k)⁻¹) (B / Fintype.card (Rq q d)) ?_ fun ψ _ => ?_
  · rw [← probEvent_uniform]
    exact prob_ψBad_le (negacyclic q d) _ _ _ _ _ _
  · rw [← probEvent_uniform]
    exact prob_ϑBad_le (negacyclic q d) B hB _ _ _ _ _ _ _ _

variable (ν : ℕ) (γ η : ℝ)

/-- **The MSIS adversary from the first reduction**: split the matrix into `(A, A_ρ)`, sample the
rest of the coins, find one tree, and output its kernel vector. -/
noncomputable def caRed₁ (Mt : Matrix (Fin κA) (Fin (mWCA n m d) ⊕ Fin r) (Rq q d)) :
    PMF (Option (Fin (mWCA n m d) ⊕ Fin r → Rq q d)) :=
  (μΩ' (colsEquiv Mt)).bind fun ω' =>
    (caSpec bF pp x hp ηp pp₀ P Prod.fst C ν γ η).red₁ (caPx pp x sampRP) (colsEquiv Mt, ω')

/-- **The MSIS adversary from the second reduction**: the same, with two trees. -/
noncomputable def caRed₂ (Mt : Matrix (Fin κA) (Fin (mWCA n m d) ⊕ Fin r) (Rq q d)) :
    PMF (Option (Fin (mWCA n m d) ⊕ Fin r → Rq q d)) :=
  (μΩ' (colsEquiv Mt)).bind fun ω' =>
    (caSpec bF pp x hp ηp pp₀ P Prod.fst C ν γ η).red₂ (caPx pp x sampRP) (colsEquiv Mt, ω')

theorem caRed₁Game_eq :
    (caSpec bF pp x hp ηp pp₀ P Prod.fst C ν γ η).red₁Game (ksΩ μΩ') (caPx pp x sampRP) true =
      msisAdv (negacyclic q d) (βks (cst₀ bF pp x hp ηp pp₀) η)
        (caRed₁ bF pp x hp ηp pp₀ μΩ' P C sampRP ν γ η) :=
  game_eq_msis (negacyclic q d) (cst₀ bF pp x hp ηp pp₀) μΩ' η _

theorem caRed₂Game_eq :
    (caSpec bF pp x hp ηp pp₀ P Prod.fst C ν γ η).red₂Game (ksΩ μΩ') (caPx pp x sampRP) true =
      msisAdv (negacyclic q d) (βks (cst₀ bF pp x hp ηp pp₀) η)
        (caRed₂ bF pp x hp ηp pp₀ μΩ' P C sampRP ν γ η) :=
  game_eq_msis (negacyclic q d) (cst₀ bF pp x hp ηp pp₀) μΩ' η _

/-- **Knowledge soundness of one attempt of the CA protocol** (`app:ca-security`, interactive,
one attempt, with `(ψ, θ, τ)` a public-coin challenge after `t_A`). Suppose:
- the matrices `(A, A_ρ)` are uniform;
- the last challenge is uniform on a set `C` of self-conjugate elements with invertible and
  `η`-short differences;
- `(ψ, θ, τ)`, the CA rounds' challenges (`ε ∈ 𝔽 ∖ {0}`) and LNP22's `ψ`, `ϑ` are uniform;
- `2 ≠ 0` in `𝔽`, and the shape of `ca_extract`.

Then a prover accepted with probability `ε_acc` yields, through the explicit extractor, a witness
of `R^LU_CA` with probability at least `ε_acc − 2/#C − (q^{−k} + B/#R_q + ε_CA + lookErr +
(μ' + 1)/#𝔽) − Adv^MSIS(caRed₁) − t − Adv^MSIS(caRed₂)/t`, for every trade-off `t > 0`, with
`ε_CA = (2n + L' − 3)/#𝔽` and `L' = L/ℓ` (`n = x.length` is the paper's `ν`). -/
theorem ca_ks (S : CAShape n m (L / ℓ) (256 / ℓ) (d / ℓ) μ' μ'' κ) (hℓd : ℓ ∣ d) (hd : d ∣ 256)
    (hL : L ≤ d) (hν : n ≤ ν) (hx : x.length = n) (hL' : hp.L = caLayout S) (h2 : (2 : 𝔽) ≠ 0)
    (hη : 0 ≤ η) (hstar : ∀ c ∈ C, (negacyclic q d).star c = c)
    (hunit : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → IsUnit (c - c'))
    (hshort : ∀ c ∈ C, ∀ c' ∈ C, ShortMul (negacyclic q d) η (c - c')) (B : ℕ)
    (hB : ∀ a : Rq q d, a ≠ 0 → ∀ b : Rq q d,
      (Finset.univ.filter fun y : Rq q d => y * a = b).card ≤ B)
    (t : ℝ≥0∞) (ht : t ≠ 0) (htt : t ≠ ⊤) :
    (caSpec bF pp x hp ηp pp₀ P Prod.fst C ν γ η).accGame (ksΩ μΩ') (caPx pp x sampRP) true ≤
      (caSpec bF pp x hp ηp pp₀ P Prod.fst C ν γ η).extGame (ksΩ μΩ') (caPx pp x sampRP) true +
        2 / Fintype.card C +
        (((q : ℝ≥0∞) ^ k)⁻¹ + B / Fintype.card (Rq q d) +
          ((2 * n + L / ℓ - 3 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 +
          lookErr 𝔽 (μ' + μ'') (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).tab.card +
          ((μ' + 1 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽) +
        msisAdv (negacyclic q d) (βks (cst₀ bF pp x hp ηp pp₀) η)
          (caRed₁ bF pp x hp ηp pp₀ μΩ' P C sampRP ν γ η) + t +
        msisAdv (negacyclic q d) (βks (cst₀ bF pp x hp ηp pp₀) η)
          (caRed₂ bF pp x hp ηp pp₀ μΩ' P C sampRP ν γ η) / t := by
  letI : SampleableType (Rq q d) := SampleableType.ofFintype _
  letI : SampleableType 𝔽 := SampleableType.ofFintype _
  rw [← caRed₁Game_eq, ← caRed₂Game_eq]
  exact (caSpec bF pp x hp ηp pp₀ P Prod.fst C ν γ η).extract_bound
    (caSpec_sound bF pp x hp ηp pp₀ P Prod.fst C S hℓd hd hL hν hx hL' γ hη hstar hunit hshort)
    (ksΩ μΩ') (caPx pp x sampRP) _
    (fun ω o => caBad_le bF pp x hp ηp pp₀ P sampRP h2 hℓd γ B hB ω o) t ht htt

/-- **Knowledge soundness of one attempt of the CA protocol, over the reals**, at the best
trade-off: `ε_acc ≤ Pr[E outputs a witness of R^LU_CA] + 2/#C + (q^{−k} + B/#R_q + (2n + L' − 3)/#𝔽 +
(μ#𝒯 + 3μ + 3)/#𝔽 + (μ' + 1)/#𝔽) + Adv^MSIS(caRed₁) + 2 √Adv^MSIS(caRed₂)`, with `μ = μ' + μ''`
and `n = x.length` the paper's `ν`. These are the terms of `thm:ca-protocol` for one hash query:
`ε_CA`, `ε_LU`, `(μ' + 1)/#𝔽` and LNP22's `2/#C + q^{−k} + B/#R_q` (`B/#R_q` stands for the paper's
`q^{−d/2}`, under the hypothesis on `B`). The binding of `t_A` enters as
`Adv^MSIS(caRed₁) + 2 √Adv^MSIS(caRed₂)`, where the paper has `2 ε_bind`. -/
theorem ca_ks_real (S : CAShape n m (L / ℓ) (256 / ℓ) (d / ℓ) μ' μ'' κ) (hℓd : ℓ ∣ d)
    (hd : d ∣ 256) (hL : L ≤ d) (hν : n ≤ ν) (hx : x.length = n) (hL' : hp.L = caLayout S)
    (h2 : (2 : 𝔽) ≠ 0) (hη : 0 ≤ η) (hstar : ∀ c ∈ C, (negacyclic q d).star c = c)
    (hunit : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → IsUnit (c - c'))
    (hshort : ∀ c ∈ C, ∀ c' ∈ C, ShortMul (negacyclic q d) η (c - c')) (B : ℕ)
    (hB : ∀ a : Rq q d, a ≠ 0 → ∀ b : Rq q d,
      (Finset.univ.filter fun y : Rq q d => y * a = b).card ≤ B) :
    ((caSpec bF pp x hp ηp pp₀ P Prod.fst C ν γ η).accGame (ksΩ μΩ') (caPx pp x sampRP)
        true).toReal ≤
      ((caSpec bF pp x hp ηp pp₀ P Prod.fst C ν γ η).extGame (ksΩ μΩ') (caPx pp x sampRP)
          true).toReal + 2 / Fintype.card C +
        (((q : ℝ) ^ k)⁻¹ + B / Fintype.card (Rq q d) +
          ((2 * n + L / ℓ - 3 : ℕ) : ℝ) / Fintype.card 𝔽 +
          (((μ' + μ'') * (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).tab.card + 3 * (μ' + μ'') + 3 : ℕ) : ℝ) /
            Fintype.card 𝔽 +
          ((μ' + 1 : ℕ) : ℝ) / Fintype.card 𝔽) +
        (msisAdv (negacyclic q d) (βks (cst₀ bF pp x hp ηp pp₀) η)
          (caRed₁ bF pp x hp ηp pp₀ μΩ' P C sampRP ν γ η)).toReal +
        2 * Real.sqrt (msisAdv (negacyclic q d) (βks (cst₀ bF pp x hp ηp pp₀) η)
          (caRed₂ bF pp x hp ηp pp₀ μΩ' P C sampRP ν γ η)).toReal := by
  letI : SampleableType (Rq q d) := SampleableType.ofFintype _
  letI : SampleableType 𝔽 := SampleableType.ofFintype _
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hR0 : (0 : ℝ) < Fintype.card (Rq q d) := by exact_mod_cast Fintype.card_pos
  have hF0 : (0 : ℝ) < Fintype.card 𝔽 := by exact_mod_cast Fintype.card_pos
  have hβ0 : 0 ≤ ((q : ℝ) ^ k)⁻¹ + B / Fintype.card (Rq q d) +
      ((2 * n + L / ℓ - 3 : ℕ) : ℝ) / Fintype.card 𝔽 +
      (((μ' + μ'') * (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).tab.card + 3 * (μ' + μ'') + 3 : ℕ) : ℝ) /
        Fintype.card 𝔽 + ((μ' + 1 : ℕ) : ℝ) / Fintype.card 𝔽 := by positivity
  have heq : ((q : ℝ≥0∞) ^ k)⁻¹ + B / Fintype.card (Rq q d) +
      ((2 * n + L / ℓ - 3 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 +
      (((μ' + μ'') * (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).tab.card + 3 * (μ' + μ'') + 3 : ℕ) : ℝ≥0∞) /
        Fintype.card 𝔽 + ((μ' + 1 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 =
      ENNReal.ofReal (((q : ℝ) ^ k)⁻¹ + B / Fintype.card (Rq q d) +
        ((2 * n + L / ℓ - 3 : ℕ) : ℝ) / Fintype.card 𝔽 +
        (((μ' + μ'') * (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).tab.card + 3 * (μ' + μ'') + 3 : ℕ) : ℝ) /
          Fintype.card 𝔽 + ((μ' + 1 : ℕ) : ℝ) / Fintype.card 𝔽) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
      (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_inv_of_pos (pow_pos hq0 k),
      ENNReal.ofReal_pow hq0.le, ENNReal.ofReal_div_of_pos hR0, ENNReal.ofReal_div_of_pos hF0,
      ENNReal.ofReal_div_of_pos hF0, ENNReal.ofReal_div_of_pos hF0]
    simp only [ENNReal.ofReal_natCast]
  have h := (caSpec bF pp x hp ηp pp₀ P Prod.fst C ν γ η).extract_bound_real
    (caSpec_sound bF pp x hp ηp pp₀ P Prod.fst C S hℓd hd hL hν hx hL' γ hη hstar hunit hshort)
    (ksΩ μΩ') (caPx pp x sampRP) _ hβ0 fun ω o =>
      (caBad_le bF pp x hp ηp pp₀ P sampRP h2 hℓd γ B hB ω o).trans
        ((add_le_add (add_le_add le_rfl (err_le _ Fintype.one_lt_card)) le_rfl).trans
          (le_of_eq heq))
  rwa [caRed₁Game_eq, caRed₂Game_eq] at h

end CAKS

/-! ## Undefined weights -/

section UndefWeights

variable {q n L' Lid : ℕ} {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [Algebra (ZMod q) 𝔽]

/-- **A weight is undefined with probability at most `n/#𝔽`** over a uniform `ψ`, for any `θ`:
`ψ` is one of the `n` fingerprints `f(a_i)`. -/
theorem prob_not_weightsDefined_le (D : CAData q n L' Lid) (θ : Fin Lid → 𝔽) :
    (PMF.uniformOfFintype 𝔽).toOuterMeasure {ψ | ¬ WeightsDefined D ψ θ} ≤
      (n : ℝ≥0∞) / Fintype.card 𝔽 := by
  letI : DecidableEq 𝔽 := Classical.decEq 𝔽
  calc _ ≤ (PMF.uniformOfFintype 𝔽).toOuterMeasure
        ↑(Finset.univ.image fun i => fpr θ (D.a i)) :=
        MeasureTheory.measure_mono fun ψ hψ => by
          simp only [Set.mem_setOf_eq, WeightsDefined, not_forall, not_not] at hψ
          obtain ⟨i, rfl⟩ := hψ
          exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    _ = ((Finset.univ.image fun i => fpr θ (D.a i)).card : ℝ≥0∞) / Fintype.card 𝔽 := by
        rw [PMF.toOuterMeasure_uniformOfFintype_apply]
        congr 2
        exact Fintype.card_coe _
    _ ≤ (n : ℝ≥0∞) / Fintype.card 𝔽 := by
        gcongr
        exact_mod_cast Finset.card_image_le.trans (by simp)

/-- **The same over `(ψ, θ, τ)`** drawn uniformly. -/
theorem prob_preP_not_weightsDefined_le [DecidableEq 𝔽] (D : CAData q n L' Lid) :
    (preP 𝔽 Lid).toOuterMeasure {pr | ¬ WeightsDefined D pr.2.2 pr.1} ≤
      (n : ℝ≥0∞) / Fintype.card 𝔽 := by
  unfold preP
  refine toOuterMeasure_bind_le_of_le _ _ _ _ fun θ _ => ?_
  rw [PMF.toOuterMeasure_map_apply]
  refine toOuterMeasure_bind_le_of_le _ _ _ _ fun τ _ => ?_
  rw [PMF.toOuterMeasure_map_apply]
  exact prob_not_weightsDefined_le D θ

end UndefWeights

end CALLA.Hyper
