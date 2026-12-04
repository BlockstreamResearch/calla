import CALLA.Hyper.LookupSound

/-! # Asset weights and `lemma:ca-separation` (`subsec:ca-weights`, `app:ca-proofs`)

`ν` entries carry a sign `σ_i`, amount digits `u_i` (`L'` of them), quotient digits `ω_i`
(`L' − 1`) and identifier digits `a_i` (`L_id`), all in `ℤ_q` (`CAData`).

* `Dpoly D A = Σ_{i : a_i = A} (−1)^{σ_i} (u_i(X) + (X − β) ω_i(X)) ∈ ℤ_q[X]`, of degree `≤ L' − 1`;
* `fpr θ A = ⟨θ, A⟩`, the fingerprint; the weight of `A` is `(ψ − fpr θ A)⁻¹`;
* for an asset `A₀` with `D_{A₀} ≠ 0`, the three bad events of the proof of `lemma:ca-separation`,
  each bounded over its own challenge: two fingerprints coincide (`prob_badFp_le`, over `θ`),
  `D_{A₀}(τ) = 0` (`prob_badEv_le`, over `τ`), and the ψ-event below. -/

namespace CALLA.Hyper

open Polynomial Finset OracleComp ENNReal

variable {q : ℕ} {ν L' Lid : ℕ}

/-- The entries of a CA transaction, as digits in `ℤ_q`. -/
structure CAData (q ν L' Lid : ℕ) where
  σ : Fin ν → Bool
  u : Fin ν → Fin L' → ZMod q
  ω : Fin ν → Fin (L' - 1) → ZMod q
  a : Fin ν → Fin Lid → ZMod q
  β : ZMod q

/-- `(−1)^σ`, with `σ = true` an output. -/
def sgnR {R : Type} [Ring R] (b : Bool) : R := if b then -1 else 1

/-- The polynomial `Σ_k v_k X^k` of a digit vector. -/
noncomputable def digPoly {n : ℕ} (v : Fin n → ZMod q) : Polynomial (ZMod q) :=
  ∑ k, C (v k) * X ^ (k : ℕ)

theorem natDegree_digPoly_le {n : ℕ} (v : Fin n → ZMod q) : (digPoly v).natDegree ≤ n - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by have := k.2; omega)

/-- `u_i(X) + (X − β) ω_i(X)`. -/
noncomputable def termPoly (D : CAData q ν L' Lid) (i : Fin ν) : Polynomial (ZMod q) :=
  digPoly (D.u i) + (X - C D.β) * digPoly (D.ω i)

/-- `D_A = Σ_{i : a_i = A} (−1)^{σ_i} (u_i + (X − β) ω_i)`. -/
noncomputable def Dpoly (D : CAData q ν L' Lid) (A : Fin Lid → ZMod q) : Polynomial (ZMod q) :=
  ∑ i ∈ univ.filter (fun i => D.a i = A), C (sgnR (D.σ i)) * termPoly D i

theorem natDegree_termPoly_le (D : CAData q ν L' Lid) (i : Fin ν) :
    (termPoly D i).natDegree ≤ L' - 1 := by
  refine (natDegree_add_le _ _).trans (max_le (natDegree_digPoly_le _) ?_)
  by_cases hL : L' - 1 = 0
  · have h0 : digPoly (D.ω i) = 0 :=
      Finset.sum_eq_zero fun k _ => absurd k.2 (by omega)
    simp [h0]
  · refine (natDegree_mul_le).trans ?_
    have h1 := natDegree_X_sub_C_le (R := ZMod q) D.β
    have h2 := natDegree_digPoly_le (D.ω i)
    omega

theorem natDegree_Dpoly_le (D : CAData q ν L' Lid) (A : Fin Lid → ZMod q) :
    (Dpoly D A).natDegree ≤ L' - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le _ _).trans (natDegree_termPoly_le D i)

/-- The identifiers of the entries. -/
def ids (D : CAData q ν L' Lid) : Finset (Fin Lid → ZMod q) := univ.image D.a

theorem card_ids_le (D : CAData q ν L' Lid) : (ids D).card ≤ ν :=
  (card_image_le).trans (by simp)

theorem mem_ids_of_Dpoly_ne_zero {D : CAData q ν L' Lid} {A : Fin Lid → ZMod q}
    (hD : Dpoly D A ≠ 0) : A ∈ ids D := by
  by_contra hA
  refine hD (Finset.sum_eq_zero fun i hi => ?_)
  exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩) hA

/-- A nonzero `D_A` needs amount digits: `1 ≤ L'`. -/
theorem one_le_of_Dpoly_ne_zero {D : CAData q ν L' Lid} {A : Fin Lid → ZMod q}
    (hD : Dpoly D A ≠ 0) : 1 ≤ L' := by
  by_contra hL
  refine hD (Finset.sum_eq_zero fun i _ => ?_)
  have h1 : digPoly (D.u i) = 0 := Finset.sum_eq_zero fun k _ => absurd k.2 (by omega)
  have h2 : digPoly (D.ω i) = 0 := Finset.sum_eq_zero fun k _ => absurd k.2 (by omega)
  simp [termPoly, h1, h2]

variable {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽]

/-- The fingerprint `⟨θ, A⟩`, with the digits of `A` in `ℤ_q ⊆ 𝔽`. -/
def fpr (θ : Fin Lid → 𝔽) (A : Fin Lid → ZMod q) : 𝔽 := ∑ k, θ k * algebraMap (ZMod q) 𝔽 (A k)

/-- The θ-event: another identifier has the fingerprint of `A₀`. -/
def BadFp (D : CAData q ν L' Lid) (A₀ : Fin Lid → ZMod q) (θ : Fin Lid → 𝔽) : Prop :=
  ∃ i, D.a i ≠ A₀ ∧ fpr θ (D.a i) = fpr θ A₀

/-- The τ-event: `D_{A₀}(τ) = 0`. -/
def BadEv (D : CAData q ν L' Lid) (A₀ : Fin Lid → ZMod q) (τ : 𝔽) : Prop :=
  Polynomial.aeval τ (Dpoly D A₀) = 0

section Bounds

variable [Fact q.Prime] [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽]

omit [Fact q.Prime] [Algebra (ZMod q) 𝔽] [SampleableType 𝔽] in
/-- A nonzero linear form in a uniform `θ ∈ 𝔽^n` vanishes on at most `#𝔽^{n−1}` points. -/
theorem card_linear_zero_le {n : ℕ} (e : Fin n → 𝔽) (he : e ≠ 0) :
    #{θ : Fin n → 𝔽 | ∑ k, θ k * e k = 0} * Fintype.card 𝔽 ≤ Fintype.card 𝔽 ^ n := by
  classical
  set p : MvPolynomial (Fin n) 𝔽 := ∑ k, MvPolynomial.C (e k) * MvPolynomial.X k
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp he
  have hev : ∀ θ, MvPolynomial.eval θ p = ∑ k, θ k * e k := fun θ => by
    simp [p, mul_comm]
  have hp : p ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.coeff (Finsupp.single k₀ 1)) h0
    simp [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      Finsupp.single_eq_single_iff] at this
    exact hk₀ this
  have hdeg : p.totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ =>
      (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]))
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hp (univ : Finset 𝔽)
  simp only [Fintype.piFinset_univ, card_univ] at hsz
  have hle : (#{x : Fin n → 𝔽 | MvPolynomial.eval x p = 0} : ℚ≥0) / Fintype.card 𝔽 ^ n ≤
      1 / Fintype.card 𝔽 :=
    hsz.trans (by gcongr; exact_mod_cast hdeg)
  have hFpos : (0 : ℚ≥0) < Fintype.card 𝔽 := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ (pow_pos hFpos _) hFpos, one_mul] at hle
  have hset : (univ.filter fun θ : Fin n → 𝔽 => ∑ k, θ k * e k = 0) =
      univ.filter fun θ => MvPolynomial.eval θ p = 0 := by
    ext θ; simp [hev]
  rw [hset]
  exact_mod_cast hle

/-- **The θ-bound** of `lemma:ca-separation`: the probability that another identifier has the
fingerprint of `A₀` is at most `(#I − 1)/#𝔽`. -/
theorem prob_badFp_le (D : CAData q ν L' Lid) (A₀ : Fin Lid → ZMod q) (hA : A₀ ∈ ids D) :
    Pr[BadFp (𝔽 := 𝔽) D A₀ | $ᵗ (Fin Lid → 𝔽)] ≤
      (((ids D).card - 1 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 := by
  classical
  refine prob_le_of_card _ ?_
  -- the event is a union over the other identifiers
  have hsub : (univ.filter fun θ : Fin Lid → 𝔽 => BadFp D A₀ θ) ⊆
      ((ids D).erase A₀).biUnion fun A' =>
        univ.filter fun θ : Fin Lid → 𝔽 => ∑ k, θ k * algebraMap (ZMod q) 𝔽 (A' k - A₀ k) = 0 := by
    intro θ hθ
    obtain ⟨i, hi, hfp⟩ := (Finset.mem_filter.mp hθ).2
    refine Finset.mem_biUnion.mpr ⟨D.a i, Finset.mem_erase.mpr ⟨hi, Finset.mem_image_of_mem _
      (Finset.mem_univ _)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hfp
  have hone : ∀ A' ∈ (ids D).erase A₀,
      #{θ : Fin Lid → 𝔽 | ∑ k, θ k * algebraMap (ZMod q) 𝔽 (A' k - A₀ k) = 0} *
        Fintype.card 𝔽 ≤ Fintype.card 𝔽 ^ Lid := fun A' hA' => by
    refine card_linear_zero_le _ fun h0 => (Finset.mem_erase.mp hA').1 (funext fun k => ?_)
    have := congrFun h0 k
    rw [Pi.zero_apply, map_eq_zero_iff _ algebraMap_injective, sub_eq_zero] at this
    exact this
  calc #{θ : Fin Lid → 𝔽 | BadFp D A₀ θ} * Fintype.card 𝔽
      ≤ (∑ A' ∈ (ids D).erase A₀,
          #{θ : Fin Lid → 𝔽 | ∑ k, θ k * algebraMap (ZMod q) 𝔽 (A' k - A₀ k) = 0}) *
            Fintype.card 𝔽 :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    _ = ∑ A' ∈ (ids D).erase A₀,
          #{θ : Fin Lid → 𝔽 | ∑ k, θ k * algebraMap (ZMod q) 𝔽 (A' k - A₀ k) = 0} *
            Fintype.card 𝔽 := Finset.sum_mul _ _ _
    _ ≤ ∑ _A' ∈ (ids D).erase A₀, Fintype.card 𝔽 ^ Lid := Finset.sum_le_sum hone
    _ = ((ids D).card - 1) * Fintype.card 𝔽 ^ Lid := by
        rw [Finset.sum_const, Finset.card_erase_of_mem hA, smul_eq_mul]

/-- **The τ-bound** of `lemma:ca-separation`: `D_{A₀}(τ) = 0` with probability at most
`(L' − 1)/#𝔽`. -/
theorem prob_badEv_le (D : CAData q ν L' Lid) (A₀ : Fin Lid → ZMod q) (hD : Dpoly D A₀ ≠ 0) :
    Pr[BadEv (𝔽 := 𝔽) D A₀ | $ᵗ 𝔽] ≤ ((L' - 1 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 := by
  classical
  set p : Polynomial 𝔽 := (Dpoly D A₀).map (algebraMap (ZMod q) 𝔽)
  have hp : p ≠ 0 := (Polynomial.map_ne_zero_iff algebraMap_injective).mpr hD
  have hsub : (univ.filter fun τ : 𝔽 => BadEv D A₀ τ) ⊆ p.roots.toFinset := fun τ hτ => by
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot, Polynomial.eval_map_algebraMap]
    exact (Finset.mem_filter.mp hτ).2
  have hcard : #{τ : 𝔽 | BadEv D A₀ τ} ≤ L' - 1 :=
    ((Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)).trans
      ((card_roots' p).trans ((natDegree_map_le).trans (natDegree_Dpoly_le D A₀)))
  rw [probEvent_uniformSample]
  gcongr

end Bounds

/-! ## The ψ-bound -/

section Psi

variable [DecidableEq 𝔽]

/-- Every weight is defined: `ψ` is no fingerprint of an entry. -/
def WeightsDefined (D : CAData q ν L' Lid) (ψ : 𝔽) (θ : Fin Lid → 𝔽) : Prop :=
  ∀ i, ψ ≠ fpr θ (D.a i)

/-- **The scalar balance** `Σ_i (−1)^{σ_i} η_i (u_i(τ) + (τ − β) ω_i(τ)) = 0`, with
`η_i = (ψ − f_i)⁻¹`. -/
def ScalarBalance (D : CAData q ν L' Lid) (ψ : 𝔽) (θ : Fin Lid → 𝔽) (τ : 𝔽) : Prop :=
  ∑ i, sgnR (D.σ i) * (ψ - fpr θ (D.a i))⁻¹ * Polynomial.aeval τ (termPoly D i) = 0

/-- The fingerprints of the identifiers. -/
noncomputable def fpSet (D : CAData q ν L' Lid) (θ : Fin Lid → 𝔽) : Finset 𝔽 :=
  (ids D).image (fpr θ)

/-- `N_p = Σ_{A : f(A) = p} D_A(τ)`. -/
noncomputable def Np (D : CAData q ν L' Lid) (θ : Fin Lid → 𝔽) (τ p : 𝔽) : 𝔽 :=
  ∑ A ∈ (ids D).filter (fun A => fpr θ A = p), Polynomial.aeval τ (Dpoly D A)

/-- `Φ(Y) = Σ_p N_p Π_{p' ≠ p} (Y − p')`. -/
noncomputable def Phi (D : CAData q ν L' Lid) (θ : Fin Lid → 𝔽) (τ : 𝔽) :
    Polynomial 𝔽 :=
  ∑ p ∈ fpSet D θ, C (Np D θ τ p) * ∏ p' ∈ (fpSet D θ).erase p, (X - C p')

theorem algebraMap_sgnR (b : Bool) : algebraMap (ZMod q) 𝔽 (sgnR b) = sgnR b := by
  cases b <;> simp [sgnR]

theorem aeval_Dpoly (D : CAData q ν L' Lid) (A : Fin Lid → ZMod q) (τ : 𝔽) :
    Polynomial.aeval τ (Dpoly D A) =
      ∑ i ∈ univ.filter (fun i => D.a i = A), sgnR (D.σ i) * Polynomial.aeval τ (termPoly D i) := by
  simp [Dpoly, map_sum, algebraMap_sgnR]

/-- The scalar balance, collected by fingerprint: `Σ_p N_p / (ψ − p)`. -/
theorem scalar_eq_poles (D : CAData q ν L' Lid) (ψ : 𝔽) (θ : Fin Lid → 𝔽)
    (τ : 𝔽) :
    ∑ i, sgnR (D.σ i) * (ψ - fpr θ (D.a i))⁻¹ * Polynomial.aeval τ (termPoly D i) =
      ∑ p ∈ fpSet D θ, (ψ - p)⁻¹ * Np D θ τ p := by
  classical
  -- by identifier
  rw [← Finset.sum_fiberwise_of_maps_to (t := ids D) (g := D.a)
    (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))]
  have h1 : ∀ A ∈ ids D, ∑ i ∈ univ.filter (fun i => D.a i = A),
      sgnR (D.σ i) * (ψ - fpr θ (D.a i))⁻¹ * Polynomial.aeval τ (termPoly D i) =
        (ψ - fpr θ A)⁻¹ * Polynomial.aeval τ (Dpoly D A) := fun A _ => by
    rw [aeval_Dpoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]; ring
  rw [Finset.sum_congr rfl h1]
  -- by fingerprint
  rw [← Finset.sum_fiberwise_of_maps_to (t := fpSet D θ) (g := fpr θ)
    (fun A hA => Finset.mem_image_of_mem _ hA)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Np, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [(Finset.mem_filter.mp hA).2]

theorem eval_Phi (D : CAData q ν L' Lid) (θ : Fin Lid → 𝔽) (τ ψ : 𝔽)
    (hψ : ψ ∉ fpSet D θ) :
    (Phi D θ τ).eval ψ = (∏ p ∈ fpSet D θ, (ψ - p)) * ∑ p ∈ fpSet D θ, (ψ - p)⁻¹ * Np D θ τ p := by
  rw [Phi, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hne : ψ - p ≠ 0 := sub_ne_zero.mpr fun h' => hψ (h' ▸ hp)
  rw [eval_mul, eval_C, eval_prod, ← Finset.mul_prod_erase _ _ hp]
  simp only [eval_sub, eval_X, eval_C]
  field_simp

theorem Phi_ne_zero (D : CAData q ν L' Lid) (A₀ : Fin Lid → ZMod q)
    (θ : Fin Lid → 𝔽) (τ : 𝔽) (hA : A₀ ∈ ids D) (hθ : ¬ BadFp D A₀ θ) (hτ : ¬ BadEv D A₀ τ) :
    Phi D θ τ ≠ 0 := by
  intro h0
  set p₀ := fpr θ A₀
  have hp₀ : p₀ ∈ fpSet D θ := Finset.mem_image_of_mem _ hA
  have hN : Np D θ τ p₀ = Polynomial.aeval τ (Dpoly D A₀) := by
    rw [Np, Finset.sum_eq_single A₀]
    · intro A hA' hne
      obtain ⟨hAi, hfp⟩ := Finset.mem_filter.mp hA'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hAi
      exact absurd ⟨i, hne, hfp⟩ hθ
    · intro h'; exact (h' (Finset.mem_filter.mpr ⟨hA, rfl⟩)).elim
  have hev := congrArg (Polynomial.eval p₀) h0
  rw [Phi, eval_finsetSum, Finset.sum_eq_single p₀, eval_zero] at hev
  · rw [eval_mul, eval_C, eval_prod, hN] at hev
    refine mul_ne_zero hτ (Finset.prod_ne_zero_iff.mpr fun p' hp' => ?_) hev
    simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hp').symm
  · intro p _ hp
    rw [eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h' => hp h'.symm, hp₀⟩)
      (by simp), mul_zero]
  · intro h'; exact absurd hp₀ h'

theorem natDegree_Phi_le (D : CAData q ν L' Lid) (θ : Fin Lid → 𝔽) (τ : 𝔽) :
    (Phi D θ τ).natDegree ≤ (ids D).card - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun p hp => ?_
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  calc ∑ p' ∈ (fpSet D θ).erase p, (X - C p').natDegree
      = ∑ _p' ∈ (fpSet D θ).erase p, 1 := Finset.sum_congr rfl fun _ _ => natDegree_X_sub_C _
    _ = (fpSet D θ).card - 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem hp]
    _ ≤ (ids D).card - 1 := Nat.sub_le_sub_right Finset.card_image_le _

variable [Fact q.Prime] [Fintype 𝔽] [SampleableType 𝔽]

omit [Fact q.Prime] in
/-- **The ψ-bound** of `lemma:ca-separation`: for `θ`, `τ` outside the θ- and τ-events, every
weight is defined and the scalar balance holds with probability at most `(#I − 1)/#𝔽`. -/
theorem prob_badPsi_le (D : CAData q ν L' Lid) (A₀ : Fin Lid → ZMod q) (hA : A₀ ∈ ids D)
    (θ : Fin Lid → 𝔽) (τ : 𝔽) (hθ : ¬ BadFp D A₀ θ) (hτ : ¬ BadEv D A₀ τ) :
    Pr[fun ψ => WeightsDefined D ψ θ ∧ ScalarBalance D ψ θ τ | $ᵗ 𝔽] ≤
      (((ids D).card - 1 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 := by
  classical
  have hΦ := Phi_ne_zero D A₀ θ τ hA hθ hτ
  have hsub : (univ.filter fun ψ : 𝔽 => WeightsDefined D ψ θ ∧ ScalarBalance D ψ θ τ) ⊆
      (Phi D θ τ).roots.toFinset := fun ψ hψ => by
    obtain ⟨hw, hs⟩ := (Finset.mem_filter.mp hψ).2
    have hψP : ψ ∉ fpSet D θ := fun h' => by
      obtain ⟨A, hA', rfl⟩ := Finset.mem_image.mp h'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hA'
      exact hw i rfl
    rw [Multiset.mem_toFinset, mem_roots hΦ, IsRoot, eval_Phi D θ τ ψ hψP,
      ← scalar_eq_poles, show (∑ i, sgnR (D.σ i) * (ψ - fpr θ (D.a i))⁻¹ *
        Polynomial.aeval τ (termPoly D i)) = 0 from hs, mul_zero]
  have hcard : #{ψ : 𝔽 | WeightsDefined D ψ θ ∧ ScalarBalance D ψ θ τ} ≤ (ids D).card - 1 :=
    ((Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)).trans
      ((card_roots' _).trans (natDegree_Phi_le D θ τ))
  rw [probEvent_uniformSample]
  gcongr

omit [Fact q.Prime] [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽] in
/-- An accepting run lies in one of the three events, each the event of one bound. -/
theorem separation_cases (D : CAData q ν L' Lid) (A₀ : Fin Lid → ZMod q) (ψ : 𝔽)
    (θ : Fin Lid → 𝔽) (τ : 𝔽) (h : WeightsDefined D ψ θ ∧ ScalarBalance D ψ θ τ) :
    BadFp D A₀ θ ∨ (¬ BadFp D A₀ θ ∧ BadEv D A₀ τ) ∨
      (¬ BadFp D A₀ θ ∧ ¬ BadEv D A₀ τ ∧ WeightsDefined D ψ θ ∧ ScalarBalance D ψ θ τ) := by
  by_cases h1 : BadFp D A₀ θ
  · exact Or.inl h1
  by_cases h2 : BadEv D A₀ τ
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, h⟩)

omit [Fact q.Prime] [DecidableEq 𝔽] [SampleableType 𝔽] [Algebra (ZMod q) 𝔽] [Field 𝔽] in
/-- **`lemma:ca-separation`**: for `D_{A₀} ≠ 0`, the three bounds add up to at most
`(2ν + L' − 3)/#𝔽`. -/
theorem sep_err_le (D : CAData q ν L' Lid) (A₀ : Fin Lid → ZMod q) (hD : Dpoly D A₀ ≠ 0) :
    (((ids D).card - 1 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 + ((L' - 1 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 +
        (((ids D).card - 1 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 ≤
      ((2 * ν + L' - 3 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 := by
  have h1 : 1 ≤ (ids D).card := Finset.card_pos.mpr ⟨A₀, mem_ids_of_Dpoly_ne_zero hD⟩
  have h2 := card_ids_le D
  have hL' := one_le_of_Dpoly_ne_zero hD
  rw [ENNReal.div_add_div_same, ENNReal.div_add_div_same]
  gcongr
  exact_mod_cast (by omega : (ids D).card - 1 + (L' - 1) + ((ids D).card - 1) ≤ 2 * ν + L' - 3)

end Psi

end CALLA.Hyper
