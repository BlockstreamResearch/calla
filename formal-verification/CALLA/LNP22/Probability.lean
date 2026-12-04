import CALLA.LNP22.Soundness
import VCVio.OracleComp.Constructions.SampleableType
import Mathlib.Algebra.Field.ZMod

/-! # LNP22: the probabilities of the bad sets (`thm:lnp22`)

Each bound is over the challenge alone, with the data of the bad set fixed.

* `prob_ψBad_le`: over uniform `ψ ∈ ℤ_q^{k × (M + 256K)}`, `q` prime, `Pr[ψBad] ≤ q^{-k}`: for a
  nonzero `a = (ct(F_j(w°)))_j`, the `k` rows `ct(p°_i) + ⟨ψ_i, a⟩ = 0` hold together for a
  `q^{-k}` fraction of the `ψ` (`prob_rows_le`).
* `prob_ϑBad_le`: over uniform `ϑ ∈ R^{N+k}`, `Pr[ϑBad] ≤ B / |R|` if `x a = b` has at most `B`
  solutions for every `a ≠ 0` (an assumption; for `ℤ_q[X]/(X^d+1)` with `q ≡ 5 (mod 8)`, a
  product of two fields of size `q^{d/2}`, `B = q^{d/2}` and the bound is `q^{-d/2}`).
* `prob_RBad_le`: `Pr[RBad] ≤ K ε` if each marginal `R_i` of the verifier's sampler satisfies
  the projection lemma with error `ε` (`Projection`, an assumption: it is LNP22's
  Lemma 2.9, whose proof rests on the heuristic of LNP22's Lemma 2.8; `ε = 2^{-128}`), with the
  paper's `γ = 2 σ_i √(512/26) / B_i` and `γ B_i < q / (41 m_i d)`, by a union bound. -/

open Matrix OracleComp ENNReal

namespace CALLA.LNP22

/-! ## A uniform matrix times a vector with a unit entry -/

section Uniform

variable {q : ℕ} [NeZero q] {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]

omit [NeZero q] [Fintype ι] [DecidableEq ι] in
theorem mulVec_surjective_of_unit (a : J → ZMod q) (ha : ∃ j, IsUnit (a j)) :
    Function.Surjective (fun V : Matrix ι J (ZMod q) => V *ᵥ a) := by
  obtain ⟨j, u, hu⟩ := ha
  intro t
  refine ⟨Matrix.of fun i l => if l = j then t i * ↑u⁻¹ else 0, ?_⟩
  ext i
  simp [Matrix.mulVec, dotProduct, ite_mul, ← hu]

/-- The number of `V` with `V a = t` is `#V / q^{|ι|}` when `a` has a unit entry. -/
theorem card_mulVec_eq (a : J → ZMod q) (ha : ∃ j, IsUnit (a j)) (t : ι → ZMod q) :
    Fintype.card (Matrix ι J (ZMod q)) =
      q ^ Fintype.card ι * (Finset.univ.filter fun V : Matrix ι J (ZMod q) => V *ᵥ a = t).card := by
  classical
  have hsurj := mulVec_surjective_of_unit (ι := ι) a ha
  have hfib : ∀ t', (Finset.univ.filter fun V : Matrix ι J (ZMod q) => V *ᵥ a = t').card =
      (Finset.univ.filter fun V : Matrix ι J (ZMod q) => V *ᵥ a = t).card := fun t' =>
    AddMonoidHom.card_fiber_eq_of_mem_range (Matrix.mulVec.addMonoidHomLeft a) (hsurj t') (hsurj t)
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun V => V *ᵥ a)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  simp only [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, smul_eq_mul]

end Uniform

/-! ## The `ψ`-batch -/

section Psi

variable {q : ℕ} [Fact q.Prime] {k : ℕ} {J : Type} [FinEnum J] [DecidableEq J]

theorem prob_rows_le (a : J → ZMod q) (ha : a ≠ 0) (b : Fin k → ZMod q) :
    Pr[fun ψ : Fin k → J → ZMod q => ∀ i, b i + ∑ j, ψ i j * a j = 0 |
      $ᵗ (Fin k → J → ZMod q)] ≤ ((q : ℝ≥0∞) ^ k)⁻¹ := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
  have hj' : a j ≠ 0 := hj
  have hunit : ∃ j, IsUnit (a j) := ⟨j, hj'.isUnit⟩
  have hev : ∀ ψ : Fin k → J → ZMod q,
      (∀ i, b i + ∑ j, ψ i j * a j = 0) ↔ (ψ : Matrix (Fin k) J (ZMod q)) *ᵥ a = -b := by
    intro ψ
    simp only [funext_iff, Matrix.mulVec, dotProduct, Pi.neg_apply]
    exact forall_congr' fun i => by rw [add_comm, add_eq_zero_iff_eq_neg]
  simp only [hev]
  rw [probEvent_uniformSample]
  have hcard := card_mulVec_eq (ι := Fin k) a hunit (-b)
  have hpos : (Finset.univ.filter fun V : Matrix (Fin k) J (ZMod q) => V *ᵥ a = -b).card ≠ 0 := by
    obtain ⟨V, hV⟩ := mulVec_surjective_of_unit (ι := Fin k) a hunit (-b)
    exact Finset.card_ne_zero.mpr ⟨V, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV⟩⟩
  change ((Finset.univ.filter fun V : Matrix (Fin k) J (ZMod q) => V *ᵥ a = -b).card : ℝ≥0∞) /
      (Fintype.card (Matrix (Fin k) J (ZMod q)) : ℝ≥0∞) ≤ _
  rw [hcard, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inr (by exact_mod_cast hpos)),
    mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hpos) (by simp), mul_one]

/-- An event that never holds has probability at most anything. -/
theorem probEvent_le_of_forall_not {α : Type} (mx : ProbComp α) (p : α → Prop) (h : ∀ x, ¬ p x)
    (ε : ℝ≥0∞) : Pr[p | mx] ≤ ε := by
  rw [probEvent_eq_zero fun x _ => h x]; exact zero_le

variable {R : Type} [CommRing R] {d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M K : ℕ}

/-- **The `ψ` bad set**: over uniform `ψ`, with everything before `ψ` fixed,
`Pr[ψBad] ≤ q^{-k}` (`q` prime). -/
theorem prob_ψBad_le (st : Stmt R d κ m r n s k N M K) (O : Opening R m r)
    (tB : L n s → R) (tp : Fin k → R)
    (Ri : (i : Fin K) → Matrix (Fin 256) (Fin (st.mi i) × Fin d) ℤ) (zs : Fin K → Fin 256 → ℤ) :
    Pr[fun ψ => ψBad Rg st O tB tp Ri zs ψ | $ᵗ (Fin k → Fin M ⊕ Fin K × Fin 256 → ZMod q)] ≤
      ((q : ℝ≥0∞) ^ k)⁻¹ := by
  classical
  by_cases ha : (fun j => Rg.ct (qeval (Fall Rg st Ri zs j) (wOf Rg st O tB))) = 0
  · exact probEvent_le_of_forall_not _ _ (fun ψ h => by
      obtain ⟨j, hj⟩ := h.1; exact hj (congrFun ha j)) _
  · exact (probEvent_mono'' fun ψ h => by convert h.2).trans
      (prob_rows_le _ ha fun i => Rg.ct (pOf st O tp i))

end Psi

/-! ## The `ϑ`-batch -/

section Theta

variable {R : Type} [CommRing R] [Fintype R] [DecidableEq R] [SampleableType R]

/-- With at most `B` solutions `x` of `x a = b` for every `a ≠ 0` and `b`, a uniform `ϑ ∈ R^ι`
has `Σ_ι ϑ_ι e_ι = 0` with probability at most `B / |R|`, for every `e ≠ 0`. -/
theorem prob_sum_mul_eq_zero_le {ι : Type} [FinEnum ι] (B : ℕ)
    (hB : ∀ a : R, a ≠ 0 → ∀ b : R, (Finset.univ.filter fun x : R => x * a = b).card ≤ B)
    (e : ι → R) (he : e ≠ 0) :
    Pr[fun ϑ : ι → R => ∑ i, ϑ i * e i = 0 | $ᵗ (ι → R)] ≤ (B : ℝ≥0∞) / Fintype.card R := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp he
  have hi₀' : e i₀ ≠ 0 := hi₀
  rw [probEvent_uniformSample]
  set S := Finset.univ.filter fun ϑ : ι → R => ∑ i, ϑ i * e i = 0 with hS
  let f : (ι → R) → ({i // i ≠ i₀} → R) := fun ϑ j => ϑ j
  have hfib : ∀ ρ ∈ S.image f, (S.filter fun ϑ => f ϑ = ρ).card ≤ B := by
    intro ρ _
    refine (Finset.card_le_card_of_injOn (fun ϑ => ϑ i₀) ?_ ?_).trans
      (hB (e i₀) hi₀' (-∑ j : {i // i ≠ i₀}, ρ j * e j))
    · intro ϑ hϑ
      simp only [Finset.mem_coe, Finset.mem_filter, hS, Finset.mem_univ, true_and] at hϑ ⊢
      obtain ⟨h0, hρ⟩ := hϑ
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀] at h0
      rw [← hρ]
      exact eq_neg_of_add_eq_zero_left h0
    · intro ϑ hϑ ϑ' hϑ' h
      simp only [Finset.mem_coe, Finset.mem_filter] at hϑ hϑ'
      funext i
      by_cases hi : i = i₀
      · subst hi; exact h
      · exact congrFun (hϑ.2.trans hϑ'.2.symm) ⟨i, hi⟩
  have hs : S.card ≤ B * Fintype.card ({i // i ≠ i₀} → R) :=
    (Finset.card_le_mul_card_image S B hfib).trans (Nat.mul_le_mul_left B (Finset.card_le_univ _))
  have hcard : Fintype.card (ι → R) = Fintype.card R * Fintype.card ({i // i ≠ i₀} → R) := by
    rw [Fintype.card_congr (Equiv.funSplitAt i₀ R), Fintype.card_prod]
  have hC : (Fintype.card ({i // i ≠ i₀} → R) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  calc ((S.card : ℕ) : ℝ≥0∞) / ((Fintype.card (ι → R) : ℕ) : ℝ≥0∞)
      ≤ ((B * Fintype.card ({i // i ≠ i₀} → R) : ℕ) : ℝ≥0∞) / ((Fintype.card (ι → R) : ℕ) : ℝ≥0∞) :=
        ENNReal.div_le_div_right (by exact_mod_cast hs) _
    _ = (B : ℝ≥0∞) / Fintype.card R := by
        rw [hcard, Nat.cast_mul, Nat.cast_mul,
          ENNReal.mul_div_mul_right _ _ hC (ENNReal.natCast_ne_top _)]

variable {q d : ℕ} [Algebra (ZMod q) R] [NeZero d] (Rg : CTRing q d R) {κ m r n s k N M K : ℕ}

/-- **The `ϑ` bad set**: over uniform `ϑ`, with everything before `ϑ` fixed,
`Pr[ϑBad] ≤ B / |R|` when `x a = b` has at most `B` solutions for `a ≠ 0` (for `R_q`, `q ≡ 5
(mod 8)`: `B = q^{d/2}`, `|R| = q^d`). -/
theorem prob_ϑBad_le (B : ℕ)
    (hB : ∀ a : R, a ≠ 0 → ∀ b : R, (Finset.univ.filter fun x : R => x * a = b).card ≤ B)
    (st : Stmt R d κ m r n s k N M K) (O : Opening R m r) (tB : L n s → R) (tp : Fin k → R)
    (Ri : (i : Fin K) → Matrix (Fin 256) (Fin (st.mi i) × Fin d) ℤ) (zs : Fin K → Fin 256 → ℤ)
    (ψ : Fin k → Fin M ⊕ Fin K × Fin 256 → ZMod q) (phat : Fin k → R) :
    Pr[fun ϑ => ϑBad Rg st O tB tp Ri zs ψ phat ϑ | $ᵗ (Fin N ⊕ Fin k → R)] ≤
      (B : ℝ≥0∞) / Fintype.card R := by
  by_cases he : batchE Rg st O tB tp Ri zs ψ phat = 0
  · exact probEvent_le_of_forall_not _ _ (fun ϑ h => h.1 he) _
  · exact (probEvent_mono'' fun ϑ h => by convert h.2).trans (prob_sum_mul_eq_zero_le B hB _ he)

end Theta

/-! ## The projections `R_i` -/

/-- The projection lemma (LNP22, Lemma 2.9, whose proof rests on the
heuristic of LNP22, Lemma 2.8) as a property of a sampler of `256 × ι` integer matrices: for
`b ≤ q/(41 |ι|)`, `‖w‖ ≥ b` and every `y`, `Pr[‖R w + y mod q‖ < b √26 / 2] ≤ ε`. -/
def Projection (q : ℕ) {ι : Type} [Fintype ι] (sampR : ProbComp (Matrix (Fin 256) ι ℤ))
    (ε : ℝ≥0∞) : Prop :=
  ∀ b : ℝ, b ≤ q / (41 * Fintype.card ι) → ∀ w : ι → ZMod q, b ≤ qnorm w →
    ∀ y : Fin 256 → ZMod q,
      Pr[fun R => qnorm (fun j => (∑ l, (R j l : ZMod q) * w l) + y j) < b * Real.sqrt 26 / 2 |
        sampR] ≤ ε

section Proj

variable {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M K : ℕ}

theorem cnorm_eq_qnorm_coefPi (st : Stmt R d κ m r n s k N M K) (x : Fin m → R) (i : Fin K) :
    cnorm Rg (st.Pm i *ᵥ x) = qnorm (coefPi Rg st x i) := by
  simp only [cnorm, qnorm, coefPi, Fintype.sum_prod_type]

/-- **The `R` bad set**: if every marginal `R_i` of the sampler satisfies the projection lemma
with error `ε`, `2 σ_i √(512/26) ≤ γ B_i` and
`γ B_i < q / (41 m_i d)` for every `i`, then `Pr[RBad] ≤ K ε`, with the opening and `t_B` fixed.
The lemma is applied at `b = min(‖Π_i x°‖, q / (41 m_i d)) > γ B_i`; the strict parameter
condition covers the verifier's `≤` against the lemma's `<`. -/
theorem prob_RBad_le (st : Stmt R d κ m r n s k N M K) (O : Opening R m r) (tB : L n s → R)
    (γ : ℝ) (ε : ℝ≥0∞)
    (sampR : ProbComp ((i : Fin K) → Matrix (Fin 256) (Fin (st.mi i) × Fin d) ℤ))
    (hproj : ∀ i, Projection q ((fun R => R i) <$> sampR) ε)
    (hγ : ∀ i, 2 * st.σi i * Real.sqrt (512 / 26) ≤ γ * st.bound i)
    (hq : ∀ i, γ * st.bound i < q / (41 * (st.mi i * d))) :
    Pr[RBad Rg st O tB γ | sampR] ≤ K * ε := by
  classical
  have hσ : ∀ i, st.σi i * Real.sqrt 512 ≤ γ * st.bound i * Real.sqrt 26 / 2 := by
    intro i
    have h512 : Real.sqrt 512 = Real.sqrt (512 / 26) * Real.sqrt 26 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have := mul_le_mul_of_nonneg_right (hγ i) (Real.sqrt_nonneg 26)
    rw [h512]
    linarith
  let E : Fin K → ((i : Fin K) → Matrix (Fin 256) (Fin (st.mi i) × Fin d) ℤ) → Prop :=
    fun i Ri => γ * st.bound i < cnorm Rg (st.Pm i *ᵥ O.x) ∧
      qnorm (projq Rg st Ri O.x (mOf st O tB) i) ≤ st.σi i * Real.sqrt 512
  have hE : ∀ i, Pr[E i | sampR] ≤ ε := by
    intro i
    by_cases hx : γ * st.bound i < cnorm Rg (st.Pm i *ᵥ O.x)
    · let b : ℝ := min (cnorm Rg (st.Pm i *ᵥ O.x)) ((q : ℝ) / (41 * ((st.mi i : ℝ) * d)))
      have hb : b ≤ q / (41 * Fintype.card (Fin (st.mi i) × Fin d)) := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
        exact min_le_right _ _
      have hw : b ≤ qnorm (coefPi Rg st O.x i) := by
        rw [← cnorm_eq_qnorm_coefPi]; exact min_le_left _ _
      have hlt : st.σi i * Real.sqrt 512 < b * Real.sqrt 26 / 2 := by
        have := mul_lt_mul_of_pos_right (lt_min hx (hq i))
          (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 26))
        linarith [hσ i]
      calc Pr[E i | sampR]
          ≤ Pr[(fun R' : Matrix (Fin 256) (Fin (st.mi i) × Fin d) ℤ =>
              qnorm (fun j => (∑ l, (R' j l : ZMod q) * coefPi Rg st O.x i l) +
                yOf Rg st (mOf st O tB) i j) < b * Real.sqrt 26 / 2) ∘
              (fun Ri => Ri i) | sampR] :=
            probEvent_mono'' fun Ri h => by
              show qnorm (projq Rg st Ri O.x (mOf st O tB) i) < b * Real.sqrt 26 / 2
              exact h.2.trans_lt hlt
        _ = _ := (probEvent_map _ _ _).symm
        _ ≤ ε := hproj i b hb _ hw _
    · exact probEvent_le_of_forall_not _ _ (fun Ri h => hx h.1) _
  calc Pr[RBad Rg st O tB γ | sampR]
      ≤ ∑ i ∈ Finset.univ, Pr[E i | sampR] :=
        (probEvent_mono'' fun Ri h => by
          obtain ⟨i, hi⟩ := h; exact ⟨i, Finset.mem_univ _, hi⟩).trans
          (probEvent_exists_finset_le_sum Finset.univ sampR E)
    _ ≤ ∑ _i : Fin K, ε := Finset.sum_le_sum fun i _ => hE i
    _ = K * ε := by simp

end Proj

end CALLA.LNP22
