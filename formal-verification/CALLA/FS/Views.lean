import CALLA.FS.Rounds

/-! # Views of attempts, the first accepted view, and hybrids

Generic `PMF` facts for the zero-knowledge of the Fiat–Shamir transform (`FS/ZK.lean`).

- **Views.** One attempt's view is `none` on abort, and otherwise the transcript with the answers
  (`FSProt.realView`). `FSProt.attD` also returns the attempt's first message.
- **The first accepted view** of `k` independent attempts (`firstD`), in order. The same law
  arises by adding the last attempt at the end (`firstD_succ_snoc`).
- **Hybrids** (`hybrid_le`). Replacing real views by simulated ones, one attempt at a time, moves
  the probability of any continuation by at most the sum of the one-attempt distances.
  - The `k`-th distance uses the continuation `hybK`: `k` simulated attempts before, and
    `T − 1 − k` real ones after.
- **Aborted first messages** (`aborted_roots_le`).
  - The ideal loop (`idealLoop`) returns the first accepted view and the first messages of the
    aborted attempts before it.
  - Suppose a continuation reads only the view, and in each outcome hits at most `Q` first messages.
    Then it hits an aborted attempt's first message with probability at most `k·Q·γ`, where `γ`
    bounds the guessing probability of a first message.
  - The proof drops the abort indicator rather than conditioning on it: after an abort, the rest
    of the loop never reads that attempt's coins. -/

open ENNReal

namespace CALLA.FS

/-! ## The first accepted view -/

section First

variable {V : Type}

/-- The first accepted view of `k` independent views drawn from `vD`, in order. -/
noncomputable def firstD (vD : PMF (Option V)) : ℕ → PMF (Option V)
  | 0 => PMF.pure none
  | k + 1 => vD.bind fun v => (firstD vD k).map v.or

/-- The first accepted view of `k + 1` views, with the last view added at the end. -/
theorem firstD_succ_snoc (vD : PMF (Option V)) :
    ∀ k, firstD vD (k + 1) = (firstD vD k).bind fun s => vD.map s.or
  | 0 => by
    simp only [firstD, PMF.pure_map, Option.or_none, PMF.pure_bind]
    rw [PMF.bind_pure, show (Option.or none : Option V → Option V) = id from
      funext fun _ => Option.none_or, PMF.map_id]
  | k + 1 => by
    have ih := firstD_succ_snoc vD k
    show (vD.bind fun v => (firstD vD (k + 1)).map v.or) =
      (firstD vD (k + 1)).bind fun s => vD.map s.or
    conv_lhs => rw [ih]
    conv_rhs => rw [show firstD vD (k + 1) = vD.bind fun v => (firstD vD k).map v.or from rfl]
    simp only [PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp]
    congr 1; funext v
    congr 1; funext s
    simp only [Function.comp_def]
    congr 1; funext x
    exact Option.or_assoc.symm

/-! ## Hybrids -/

/-- The continuation of the `k`-th hybrid step: `k` simulated views before the view `v`, and
`T − 1 − k` real ones after it, then `K` of the first accepted one. -/
noncomputable def hybK (simD realD : PMF (Option V)) (K : Option V → PMF Bool) (T k : ℕ)
    (v : Option V) : PMF Bool :=
  (firstD simD k).bind fun s => (firstD realD (T - 1 - k)).bind fun r => K (s.or (v.or r))

/-- The `j`-th hybrid: `j` simulated views, then `T − j` real ones. -/
noncomputable def hyb (simD realD : PMF (Option V)) (K : Option V → PMF Bool) (T j : ℕ) :
    PMF Bool :=
  (firstD simD j).bind fun s => (firstD realD (T - j)).bind fun r => K (s.or r)

theorem hyb_zero (simD realD : PMF (Option V)) (K : Option V → PMF Bool) (T : ℕ) :
    hyb simD realD K T 0 = (firstD realD T).bind K := by
  simp [hyb, firstD]

theorem hyb_last (simD realD : PMF (Option V)) (K : Option V → PMF Bool) (T : ℕ) :
    hyb simD realD K T T = (firstD simD T).bind K := by
  simp [hyb, firstD]

theorem hyb_real (simD realD : PMF (Option V)) (K : Option V → PMF Bool) (T j : ℕ) (hj : j < T) :
    hyb simD realD K T j = realD.bind (hybK simD realD K T j) := by
  rw [hyb, show T - j = (T - 1 - j) + 1 by omega]
  show ((firstD simD j).bind fun s =>
      (realD.bind fun v => (firstD realD (T - 1 - j)).map v.or).bind fun r => K (s.or r)) = _
  simp only [PMF.bind_bind, PMF.bind_map]
  rw [PMF.bind_comm]
  rfl

theorem hyb_sim (simD realD : PMF (Option V)) (K : Option V → PMF Bool) (T j : ℕ) (hj : j < T) :
    hyb simD realD K T (j + 1) = simD.bind (hybK simD realD K T j) := by
  rw [hyb, firstD_succ_snoc, show T - (j + 1) = T - 1 - j by omega]
  simp only [PMF.bind_bind, PMF.bind_map]
  rw [PMF.bind_comm]
  unfold hybK
  congr 1; funext v
  congr 1; funext s
  simp only [Function.comp_apply, Option.or_assoc]

/-- **The hybrid bound under a mixture.** The same as `hybrid_le`, after a prior `μ` whose `inl`
branch runs `D₀` in every hybrid. Its terms are the HVZK games of the hybrid steps. -/
theorem hybrid_mix_le {E Z : Type} (μ : PMF (E ⊕ Z)) (D₀ : E → PMF Bool)
    (simD realD : Z → PMF (Option V)) (K : Z → Option V → PMF Bool) (T : ℕ) :
    |((μ.bind (Sum.elim D₀ fun z => (firstD (realD z) T).bind (K z))) true).toReal -
        ((μ.bind (Sum.elim D₀ fun z => (firstD (simD z) T).bind (K z))) true).toReal| ≤
      ∑ k ∈ Finset.range T,
        |((μ.bind (Sum.elim D₀ fun z =>
            (realD z).bind (hybK (simD z) (realD z) (K z) T k))) true).toReal -
          ((μ.bind (Sum.elim D₀ fun z =>
            (simD z).bind (hybK (simD z) (realD z) (K z) T k))) true).toReal| := by
  set a : ℕ → ℝ := fun j =>
    ((μ.bind (Sum.elim D₀ fun z => hyb (simD z) (realD z) (K z) T j)) true).toReal
  have h0 : a 0 =
      ((μ.bind (Sum.elim D₀ fun z => (firstD (realD z) T).bind (K z))) true).toReal := by
    simp only [a, hyb_zero]
  have hT : a T = ((μ.bind (Sum.elim D₀ fun z => (firstD (simD z) T).bind (K z))) true).toReal := by
    simp only [a, hyb_last]
  rw [← h0, ← hT]
  calc |a 0 - a T| = |∑ j ∈ Finset.range T, (a (j + 1) - a j)| := by
        rw [Finset.sum_range_sub, abs_sub_comm]
    _ ≤ ∑ j ∈ Finset.range T, |a (j + 1) - a j| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := Finset.sum_congr rfl fun j hj => by
        have hj' : j < T := Finset.mem_range.mp hj
        have e1 : (Sum.elim D₀ fun z => hyb (simD z) (realD z) (K z) T j) =
            Sum.elim D₀ fun z => (realD z).bind (hybK (simD z) (realD z) (K z) T j) := by
          funext o; rcases o with e | z
          · rfl
          · exact hyb_real _ _ _ T j hj'
        have e2 : (Sum.elim D₀ fun z => hyb (simD z) (realD z) (K z) T (j + 1)) =
            Sum.elim D₀ fun z => (simD z).bind (hybK (simD z) (realD z) (K z) T j) := by
          funext o; rcases o with e | z
          · rfl
          · exact hyb_sim _ _ _ T j hj'
        simp only [a, e1, e2]
        rw [abs_sub_comm]

/-- **The hybrid bound.** Replacing the `T` real views by simulated ones moves the probability of
`true` by at most the sum over `k < T` of the one-view distances for the continuation
`hybK … k`. The case of `hybrid_mix_le` without a mixture. -/
theorem hybrid_le (simD realD : PMF (Option V)) (K : Option V → PMF Bool) (T : ℕ) :
    |(((firstD realD T).bind K) true).toReal - (((firstD simD T).bind K) true).toReal| ≤
      ∑ k ∈ Finset.range T, |((realD.bind (hybK simD realD K T k)) true).toReal -
        ((simD.bind (hybK simD realD K T k)) true).toReal| := by
  simpa [PMF.pure_bind] using hybrid_mix_le (PMF.pure (Sum.inr () : Empty ⊕ Unit))
    (fun e => e.elim) (fun _ => simD) (fun _ => realD) (fun _ => K) T

end First

/-! ## The ideal loop and the aborted first messages -/

section Aborted

variable {V W X₀ : Type}

/-- The ideal loop over `k` attempts, each drawn from `atD` (its view and first message): the first
accepted view, and the first messages of the aborted attempts before it. -/
noncomputable def idealLoop (atD : PMF (Option V × X₀)) : ℕ → PMF (Option V × List X₀)
  | 0 => PMF.pure (none, [])
  | k + 1 => atD.bind fun a => match a.1 with
      | some v => PMF.pure (some v, [])
      | none => (idealLoop atD k).map fun p => (p.1, a.2 :: p.2)

/-- The ideal loop's view is the first accepted view. -/
theorem idealLoop_fst (atD : PMF (Option V × X₀)) :
    ∀ k, (idealLoop atD k).map Prod.fst = firstD (atD.map Prod.fst) k
  | 0 => by simp only [idealLoop, firstD, PMF.pure_map]
  | k + 1 => by
    simp only [idealLoop, firstD, PMF.map_bind, PMF.bind_map]
    congr 1; funext a
    rcases a with ⟨_ | v, z⟩
    · simp only [Function.comp_apply, PMF.map_comp]
      rw [show (Option.or none : Option V → Option V) = id from funext fun _ => Option.none_or,
        ← idealLoop_fst atD k, PMF.map_id]
      rfl
    · simp only [Function.comp_apply, PMF.pure_map]
      exact (map_fun_const _ _).symm

open Classical in
/-- **The aborted first messages are hit with probability at most `k·Q·γ`.** A continuation `G`
reads only the first accepted view, and each of its outcomes `w` hits at most `Q` first messages.
`γ` bounds the probability of each first message. -/
theorem aborted_roots_le (atD : PMF (Option V × X₀)) (G : Option V → PMF W) (hit : W → X₀ → Prop)
    (Q : ℕ) (γ : ℝ≥0∞) (hγ : ∀ z, (atD.map Prod.snd) z ≤ γ)
    (hS : ∀ o, ∀ w ∈ (G o).support, ∃ S : Finset X₀, S.card ≤ Q ∧ ∀ z, hit w z → z ∈ S) :
    ∀ k, ∑' p, idealLoop atD k p * ∑' w, G p.1 w * (if ∃ z ∈ p.2, hit w z then 1 else 0) ≤
      k * Q * γ
  | 0 => by simp [idealLoop]
  | k + 1 => by
    -- One attempt's first message is hit with probability at most `Q·γ`, whatever the view.
    have hone : ∀ o, ∑' w, G o w * ∑' a, atD a * (if hit w a.2 then 1 else 0) ≤ Q * γ := by
      intro o
      calc ∑' w, G o w * ∑' a, atD a * (if hit w a.2 then 1 else 0)
          ≤ ∑' w, G o w * (Q * γ) := ENNReal.tsum_le_tsum fun w => by
            rcases eq_or_ne (G o w) 0 with h0 | h0
            · rw [h0, zero_mul, zero_mul]
            obtain ⟨S, hS, hz⟩ := hS o w ((PMF.mem_support_iff _ _).mpr h0)
            refine mul_le_mul_right ?_ _
            rw [← tsum_map_mul atD Prod.snd fun z => if hit w z then 1 else 0]
            calc ∑' z, (atD.map Prod.snd) z * (if hit w z then 1 else 0)
                ≤ ∑' z, (if z ∈ S then γ else 0) := ENNReal.tsum_le_tsum fun z => by
                  by_cases hzw : hit w z
                  · rw [if_pos hzw, mul_one, if_pos (hz z hzw)]; exact hγ z
                  · rw [if_neg hzw, mul_zero]; exact zero_le
              _ = ∑ z ∈ S, γ := by
                  rw [tsum_eq_sum (s := S) fun z hz => if_neg hz]
                  exact Finset.sum_congr rfl fun z hz => if_pos hz
              _ ≤ Q * γ := by rw [Finset.sum_const, nsmul_eq_mul]; gcongr
        _ = Q * γ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have ih := aborted_roots_le atD G hit Q γ hγ hS k
    set L := idealLoop atD k
    set B := ∑' p, L p * ∑' w, G p.1 w * (if ∃ z ∈ p.2, hit w z then 1 else 0)
    have hswap : ∑' a, atD a * ∑' p, L p * ∑' w, G p.1 w * (if hit w a.2 then 1 else 0) =
        ∑' p, L p * ∑' w, G p.1 w * ∑' a, atD a * (if hit w a.2 then 1 else 0) := by
      simp_rw [← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun p => ?_
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun w => tsum_congr fun a => ?_
      ring
    rw [idealLoop, tsum_bind_mul]
    calc _ ≤ ∑' a, atD a * (∑' p, L p * ∑' w, G p.1 w * (if hit w a.2 then 1 else 0) + B) := by
          refine ENNReal.tsum_le_tsum fun a => mul_le_mul_right ?_ _
          rcases a with ⟨_ | v, z⟩
          · show ∑' p, (L.map fun p => (p.1, z :: p.2)) p *
                ∑' w, G p.1 w * (if ∃ z' ∈ p.2, hit w z' then 1 else 0) ≤ _
            rw [tsum_map_mul, ← ENNReal.tsum_add]
            refine ENNReal.tsum_le_tsum fun p => ?_
            rw [← mul_add, ← ENNReal.tsum_add]
            refine mul_le_mul_right (ENNReal.tsum_le_tsum fun w => ?_) _
            rw [← mul_add]
            refine mul_le_mul_right ?_ _
            by_cases h1 : hit w z
            · rw [if_pos h1]; exact le_self_add.trans' (by split_ifs <;> simp)
            · rw [if_neg h1, zero_add]
              split_ifs with h2 h3 h3
              · exact le_rfl
              · obtain ⟨z', hz', hw⟩ := h2
                rcases List.mem_cons.mp hz' with rfl | hz'
                · exact absurd hw h1
                · exact absurd ⟨z', hz', hw⟩ h3
              · exact zero_le
              · exact le_rfl
          · show ∑' p, (PMF.pure (some v, ([] : List X₀))) p *
                ∑' w, G p.1 w * (if ∃ z' ∈ p.2, hit w z' then 1 else 0) ≤ _
            rw [tsum_eq_single (some v, [])]
            · simp
            · intro p hp; rw [PMF.pure_apply, if_neg hp, zero_mul]
      _ = ∑' p, L p * ∑' w, G p.1 w * ∑' a, atD a * (if hit w a.2 then 1 else 0) + B := by
          simp_rw [mul_add]
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, hswap]
      _ ≤ Q * γ + k * Q * γ := by
          refine add_le_add ?_ ih
          calc _ ≤ ∑' p, L p * (Q * γ) :=
                ENNReal.tsum_le_tsum fun p => mul_le_mul_right (hone p.1) _
            _ = Q * γ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ = (k + 1 : ℕ) * Q * γ := by push_cast; ring

end Aborted

/-! ## The views of a staged protocol's attempts -/

section Views

variable {PP Stmt Wit Coin Tr X X₀ Y : Type} {r : ℕ} [Fintype Y] [Nonempty Y]
  (P : FSProt PP Stmt Wit Coin Tr X X₀ Y r)

/-- One attempt with fresh answers: its view (`none` on abort, else the transcript with the
answers) and its first message. -/
noncomputable def FSProt.attD (pp : PP) (x : Stmt) (w : Wit) :
    PMF (Option (Tr × (Fin r → Y)) × X₀) :=
  P.coinD.bind fun c => ansD.map fun ys => ((P.attempt pp x w c ys).map (·, ys), P.first pp x w c)

/-- **The real view of one attempt** with fresh answers. -/
noncomputable def FSProt.realView (pp : PP) (x : Stmt) (w : Wit) :
    PMF (Option (Tr × (Fin r → Y))) :=
  (P.attD pp x w).map Prod.fst

/-- The real view, directly. -/
theorem FSProt.realView_eq (pp : PP) (x : Stmt) (w : Wit) :
    P.realView pp x w =
      P.coinD.bind fun c => ansD.map fun ys => (P.attempt pp x w c ys).map (·, ys) := by
  simp only [FSProt.realView, FSProt.attD, PMF.map_bind, PMF.map_comp]
  rfl

/-- The first message of an attempt has the law of the coins' first message. -/
theorem FSProt.attD_map_snd (pp : PP) (x : Stmt) (w : Wit) :
    (P.attD pp x w).map Prod.snd = P.coinD.map (P.first pp x w) := by
  simp only [FSProt.attD, PMF.map_bind, PMF.map_comp]
  simp only [Function.comp_def, map_fun_const]
  exact PMF.bind_pure_comp _ _

end Views

end CALLA.FS
