import CALLA.Arith.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt

/-! # Arithmetization of `R_CT` without lookups: the propositions

* `quot δ b n`: the quotient of `δ = Σ_{i<n} δ_i T^i` by `T − b` when `δ(b) = 0`, by an explicit
  formula, `ω_j = Σ_{j<i<n} δ_i b^{i−j−1}`: `quot_succ` is `ω_j = δ_{j+1} + b ω_{j+1}`,
  `quot_zero` is `δ_0 = −b ω_0`, `abs_quot_le` is `|ω_j| ≤ B` if `|δ_i| ≤ B` and `b ≥ 2`, and
  `quot_eq_zero` is `ω_j = 0` for `j ≥ n − 1` (the quotient lemma; also the base-`β` quotient of
  `subsec:ct-circuits`).
* `encZ k f = Σ_j f_j(f_j − [j < k])` over `ℤ`: `ct_enc` is `ct(f*(f − g_k)) ≡ encZ k f`, and
  `encZ_eq_zero_iff` is the bit encoding (i); `ct_Gad`, `evalZ_lt_of_isBin` are (ii).
* `isBin_of_range` is the bit range check, for any finite family of polynomials.
* `balance` is the bit balance check. -/

open Polynomial CALLA.LNP22

namespace CALLA.Arith

/-! ## The quotient by `T − b` -/

/-- `ω_j = Σ_{j<i<n} δ_i b^{i−j−1}`: the quotient of `Σ_{i<n} δ_i T^i` by `T − b`. -/
def quot (δ : ℕ → ℤ) (b : ℤ) (n j : ℕ) : ℤ :=
  ∑ i ∈ Finset.Ico (j + 1) n, δ i * b ^ (i - (j + 1))

theorem quot_eq_zero {δ : ℕ → ℤ} {b : ℤ} {n j : ℕ} (h : n ≤ j + 1) : quot δ b n j = 0 := by
  simp [quot, Finset.Ico_eq_empty_of_le h]

/-- `b^{j+1} ω_j = Σ_{j<i<n} δ_i b^i`. -/
theorem pow_mul_quot (δ : ℕ → ℤ) (b : ℤ) (n j : ℕ) :
    b ^ (j + 1) * quot δ b n j = ∑ i ∈ Finset.Ico (j + 1) n, δ i * b ^ i := by
  rw [quot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_Ico] at hi
  rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hi.1]

/-- `ω_j = δ_{j+1} + b ω_{j+1}` when `δ` vanishes from `n` on. -/
theorem quot_succ {δ : ℕ → ℤ} {b : ℤ} {n : ℕ} (hδ : ∀ i, n ≤ i → δ i = 0) (j : ℕ) :
    quot δ b n j = δ (j + 1) + b * quot δ b n (j + 1) := by
  rcases Nat.lt_or_ge (j + 1) n with h | h
  · rw [quot, Finset.sum_eq_sum_Ico_succ_bot h, quot, Finset.mul_sum, Nat.sub_self, pow_zero,
      mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    rw [mul_left_comm, ← pow_succ']
    congr 2; omega
  · rw [quot_eq_zero (by omega), quot_eq_zero (by omega), hδ _ h, mul_zero, add_zero]

/-- **`ω` is unique** (the quotient lemma): a sequence `c` with `δ_{k+1} = c_k − b c_{k+1}` for
every `k` and `c_j = 0` from some `N` on is `quot δ b n`, when `δ` vanishes from `n` on. As
polynomials: `δ = (T − b)·c` has the single solution `ω`. -/
theorem quot_unique {δ : ℕ → ℤ} {b : ℤ} {n N : ℕ} (hδ : ∀ i, n ≤ i → δ i = 0) (c : ℕ → ℤ)
    (hc : ∀ k, δ (k + 1) = c k - b * c (k + 1)) (hN : ∀ j, N ≤ j → c j = 0) (j : ℕ) :
    c j = quot δ b n j := by
  obtain ⟨m, hm⟩ : ∃ m, m = N + n - j := ⟨_, rfl⟩
  induction m generalizing j with
  | zero => rw [hN j (by omega), quot_eq_zero (by omega)]
  | succ m ih =>
    rw [quot_succ hδ j, ← ih (j + 1) (by omega)]
    linarith [hc j]

/-- `δ_0 = −b ω_0` when `δ(b) = 0`. -/
theorem quot_zero {δ : ℕ → ℤ} {b : ℤ} {n : ℕ} (hδ : ∀ i, n ≤ i → δ i = 0)
    (h : ∑ i ∈ Finset.range n, δ i * b ^ i = 0) : δ 0 = -(b * quot δ b n 0) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [quot, hδ 0 le_rfl]
  · have e := pow_mul_quot δ b n 0
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn] at h
    rw [pow_one] at e
    rw [e]; simp only [pow_zero, mul_one] at h; linarith

/-- `b^{j+1} ω_j = −Σ_{i≤j} δ_i b^i` when `δ(b) = 0` and `δ` vanishes from `n` on. -/
theorem pow_mul_quot_eq_neg {δ : ℕ → ℤ} {b : ℤ} {n : ℕ} (hδ : ∀ i, n ≤ i → δ i = 0)
    (h : ∑ i ∈ Finset.range n, δ i * b ^ i = 0) (j : ℕ) :
    b ^ (j + 1) * quot δ b n j = -∑ i ∈ Finset.range (j + 1), δ i * b ^ i := by
  rw [pow_mul_quot]
  rcases Nat.lt_or_ge (j + 1) n with hj | hj
  · rw [← Finset.sum_range_add_sum_Ico _ hj.le] at h
    linarith
  · rw [Finset.Ico_eq_empty_of_le hj, Finset.sum_empty, eq_comm, neg_eq_zero,
      ← Finset.sum_range_add_sum_Ico _ hj, h, zero_add]
    exact Finset.sum_eq_zero fun i hi => by rw [hδ i (Finset.mem_Ico.mp hi).1, zero_mul]

theorem sum_pow_le {b : ℤ} (hb : 2 ≤ b) (m : ℕ) : ∑ i ∈ Finset.range m, b ^ i ≤ b ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : 0 < b ^ m := pow_pos (by omega) m
    nlinarith

/-- **The quotient lemma, the bound**: `|ω_j| ≤ B` if `|δ_i| ≤ B` and `b ≥ 2`. -/
theorem abs_quot_le {δ : ℕ → ℤ} {b B : ℤ} {n : ℕ} (hb : 2 ≤ b) (hB : ∀ i, |δ i| ≤ B)
    (hδ : ∀ i, n ≤ i → δ i = 0) (h : ∑ i ∈ Finset.range n, δ i * b ^ i = 0) (j : ℕ) :
    |quot δ b n j| ≤ B := by
  have e := pow_mul_quot_eq_neg (b := b) hδ h j
  have hpos : 0 < b ^ (j + 1) := pow_pos (by omega) _
  have hS : |∑ i ∈ Finset.range (j + 1), δ i * b ^ i| ≤ B * (b ^ (j + 1) - 1) := by
    calc _ ≤ ∑ i ∈ Finset.range (j + 1), |δ i * b ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (j + 1), B * b ^ i := Finset.sum_le_sum fun i _ => by
          have hbi : (0 : ℤ) < b ^ i := pow_pos (by omega) i
          rw [abs_mul, abs_of_pos hbi]
          exact mul_le_mul_of_nonneg_right (hB i) hbi.le
      _ = B * ∑ i ∈ Finset.range (j + 1), b ^ i := by rw [Finset.mul_sum]
      _ ≤ B * (b ^ (j + 1) - 1) :=
          mul_le_mul_of_nonneg_left (sum_pow_le hb _) ((abs_nonneg _).trans (hB 0))
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have : b ^ (j + 1) * |quot δ b n j| ≤ b ^ (j + 1) * B := by
    rw [← abs_of_pos hpos, ← abs_mul, e, abs_neg, abs_of_pos hpos]
    nlinarith
  exact le_of_mul_le_mul_left this hpos

/-! ## Digits are unique -/

theorem sum_digit_lt {b : ℕ} (c : ℕ → ℕ) (hc : ∀ j, c j < b) (n : ℕ) :
    ∑ j ∈ Finset.range n, c j * b ^ j < b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have := hc n
    calc _ < b ^ n + c n * b ^ n := by omega
      _ = (c n + 1) * b ^ n := by ring
      _ ≤ b * b ^ n := Nat.mul_le_mul_right _ this
      _ = b ^ n * b := by ring

/-- Digit `i` of `Σ_{j<n} c_j b^j`, for digits `c_j < b`, is `c_i` (and `0` from `n` on). -/
theorem digit_sum {b : ℕ} (hb : 0 < b) (c : ℕ → ℕ) (hc : ∀ j, c j < b) (n i : ℕ) :
    (∑ j ∈ Finset.range n, c j * b ^ j) / b ^ i % b = if i < n then c i else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hS := sum_digit_lt c hc n
    rcases Nat.lt_trichotomy i n with hi | hi | hi
    · have e : b ^ n = b ^ i * b ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' hi.le]
      rw [e, show c n * (b ^ i * b ^ (n - i)) = c n * b ^ (n - i) * b ^ i by ring,
        Nat.add_mul_div_right _ _ (pow_pos hb i), Nat.add_mod, ih, if_pos hi, if_pos (by omega)]
      have : c n * b ^ (n - i) % b = 0 := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hi
        rw [show n - i = k + 1 by omega, pow_succ]; simp [← mul_assoc]
      rw [this, add_zero, Nat.mod_eq_of_lt (hc i)]
    · subst hi
      rw [Nat.add_mul_div_right _ _ (pow_pos hb i), Nat.div_eq_of_lt hS, zero_add,
        Nat.mod_eq_of_lt (hc i), if_pos (by omega)]
    · have hlt : ∑ j ∈ Finset.range n, c j * b ^ j + c n * b ^ n < b ^ i := by
        calc _ < b ^ (n + 1) := by
              have := sum_digit_lt c hc (n + 1); rwa [Finset.sum_range_succ] at this
          _ ≤ b ^ i := Nat.pow_le_pow_right hb hi
      rw [Nat.div_eq_of_lt hlt, Nat.zero_mod, if_neg (by omega)]

variable {q d : ℕ} [NeZero d] [Fact (1 < q)]

/-! ## The bit encoding -/

/-- `Σ_j f_j(f_j − [j < k])` over `ℤ`. -/
noncomputable def encZ (k : ℕ) (f : Rq q d) : ℤ :=
  ∑ j, lift f j * (lift f j - if (j : ℕ) < k then 1 else 0)

theorem ct_enc (k : ℕ) (f : Rq q d) : ct (star f * (f - gad k)) = (encZ k f : ZMod q) := by
  rw [ct_star_mul_eq, encZ]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [lift, ZMod.coe_valMinAbs, coefs_sub, Pi.sub_apply, gad, coefs_ofCoefs]

theorem term_nonneg (x : ℤ) (c : Prop) [Decidable c] : 0 ≤ x * (x - if c then 1 else 0) := by
  split_ifs
  · rcases le_or_gt x 0 with h | h <;> nlinarith
  · nlinarith [sq_nonneg x]

theorem encZ_nonneg (k : ℕ) (f : Rq q d) : 0 ≤ encZ k f :=
  Finset.sum_nonneg fun _ _ => term_nonneg _ _

theorem lift_eq_zero_iff (f : Rq q d) (j : Fin d) : lift f j = 0 ↔ coefs f j = 0 :=
  ZMod.valMinAbs_eq_zero _

theorem lift_eq_one_iff (f : Rq q d) (j : Fin d) : lift f j = 1 ↔ coefs f j = 1 := by
  constructor
  · intro h
    have := ZMod.coe_valMinAbs (coefs f j)
    rw [← this]; change ((lift f j : ℤ) : ZMod q) = 1; rw [h]; simp
  · intro h
    rw [lift, h, valMinAbs_eq_val (by rw [ZMod.val_one]; exact two_le_q), ZMod.val_one]
    rfl

/-- **The bit encoding (i)**: `Σ_j f_j(f_j − [j < k]) = 0` over `ℤ` iff `f ∈ ℤ_2[T]^{<k}`. -/
theorem encZ_eq_zero_iff (k : ℕ) (f : Rq q d) : encZ k f = 0 ↔ IsBin k f := by
  rw [encZ, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => term_nonneg _ _)]
  constructor
  · intro h j
    have hj := h j (Finset.mem_univ _)
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · rw [if_pos hlt] at hj
      rcases mul_eq_zero.mp hj with h0 | h1
      · exact Or.inl ((lift_eq_zero_iff f j).mp h0)
      · exact Or.inr ((lift_eq_one_iff f j).mp (by linarith))
    · rw [if_neg (by omega), sub_zero, mul_self_eq_zero] at hj
      exact (lift_eq_zero_iff f j).mp hj
  · intro h j _
    by_cases hlt : (j : ℕ) < k
    · rw [if_pos hlt]
      rcases (h j).1 hlt with h0 | h1
      · rw [(lift_eq_zero_iff f j).mpr h0, zero_mul]
      · rw [(lift_eq_one_iff f j).mpr h1, sub_self, mul_zero]
    · rw [if_neg hlt, (lift_eq_zero_iff f j).mpr ((h j).2 (by omega)), zero_mul]

/-- The lift of a binary polynomial, as natural digits. -/
theorem lift_of_isBin {k : ℕ} {f : Rq q d} (hf : IsBin k f) (j : Fin d) :
    lift f j = if coefs f j = 1 then 1 else 0 := by
  by_cases h1 : coefs f j = 1
  · rw [if_pos h1, (lift_eq_one_iff f j).mpr h1]
  · rw [if_neg h1, lift_eq_zero_iff]
    by_cases hlt : (j : ℕ) < k
    · exact ((hf j).1 hlt).resolve_right h1
    · exact (hf j).2 (by omega)

/-- **The bit encoding (ii)**, modulo `q`: `ct(G_L* f) = f(2)`. -/
theorem ct_Gad {L : ℕ} {f : Rq q d} (hf : IsBin L f) :
    ct (star (Gad L) * f) = (evalZ f 2 : ZMod q) := by
  rw [ct_star_mul_eq, evalZ]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Gad, coefs_ofCoefs, lift, ZMod.coe_valMinAbs]
  split_ifs with hj
  · ring
  · simp [(hf j).2 (by omega)]

/-- The value of a binary polynomial as a natural number: `Σ_{j<L} f_j 2^j`. -/
theorem evalZ_of_isBin {L : ℕ} (hL : L ≤ d) {f : Rq q d} (hf : IsBin L f) :
    evalZ f 2 = ((∑ j ∈ Finset.range L,
      (if h : j < d then (if coefs f ⟨j, h⟩ = 1 then 1 else 0) else 0) * 2 ^ j : ℕ) : ℤ) := by
  let G : ℕ → ℤ := fun j =>
    (((if h : j < d then (if coefs f ⟨j, h⟩ = 1 then 1 else 0) else 0) * 2 ^ j : ℕ) : ℤ)
  have h1 : evalZ f 2 = ∑ j : Fin d, G j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [G, dif_pos j.2, Fin.eta, lift_of_isBin hf j]
    split_ifs <;> simp
  have hG : ∀ j, L ≤ j → G j = 0 := by
    intro j hj
    simp only [G]
    split_ifs with hjd h1
    · exact absurd ((hf ⟨j, hjd⟩).2 hj ▸ h1) (by simp)
    · simp
    · simp
  rw [h1, sum_fin_eq_sum_range hL G hG, Nat.cast_sum]

/-- **The bit encoding (ii), the range**: `0 ≤ f(2) < 2^L` for `f ∈ ℤ_2[T]^{<L}`. -/
theorem evalZ_lt_of_isBin {L : ℕ} (hL : L ≤ d) {f : Rq q d} (hf : IsBin L f) :
    0 ≤ evalZ f 2 ∧ evalZ f 2 < 2 ^ L := by
  rw [evalZ_of_isBin hL hf]
  refine ⟨Nat.cast_nonneg _, ?_⟩
  exact_mod_cast sum_digit_lt _ (fun j => by split_ifs <;> omega) L

/-- A binary polynomial is the bit polynomial of its value at `2`. -/
theorem bitPoly_evalZ {L : ℕ} (hL : L ≤ d) {f : Rq q d} (hf : IsBin L f) :
    bitPoly L (evalZ f 2).toNat = f := by
  rw [evalZ_of_isBin hL hf, Int.toNat_natCast]
  refine ext_coefs fun j => ?_
  simp only [bitPoly, coefs_ofCoefs]
  rw [Nat.testBit_eq_decide_div_mod_eq, ← pow_one 2, digit_sum (by norm_num) _ (fun i => by
    split_ifs <;> omega)]
  simp only [dif_pos j.2, Fin.eta]
  by_cases hj : (j : ℕ) < L
  · rcases (hf j).1 hj with h0 | h1
    · rw [h0]; simp [hj]
    · rw [h1]; simp [hj]
  · rw [(hf j).2 (by omega)]; simp [hj]

/-! ## The bit range check -/

omit [NeZero d] [Fact (1 < q)] in
theorem sum_ite_lt_fin {k : ℕ} (hk : k ≤ d) :
    ∑ j : Fin d, (if (j : ℕ) < k then (1 : ℝ) else 0) = k := by
  rw [sum_fin_eq_sum_range hk (fun j => if j < k then (1 : ℝ) else 0) (fun j hj => by
    simp [show ¬ j < k by omega])]
  rw [Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.mp hj)]
  simp

/-- **The bit range check**: if `ct(Σ_i u_i*(u_i − g_k)) ≡ 0 (mod q)`, `‖(u_i)_i‖₂ ≤ γ√(νk)` and
`q > γ²νk + γνk`, then every `u_i ∈ ℤ_2[T]^{<k}`; for any family of at most `ν` polynomials. -/
theorem isBin_of_range {ι : Type} [Fintype ι] {ν k : ℕ} {γ : ℝ} (us : ι → Rq q d)
    (hn : Fintype.card ι ≤ ν) (hγ : 0 ≤ γ) (hk : k ≤ d)
    (h1 : ct (∑ i, star (us i) * (us i - gad k)) = 0)
    (h2 : Real.sqrt (∑ i, ∑ j, (lift (us i) j : ℝ) ^ 2) ≤ γ * Real.sqrt (ν * k))
    (h3 : γ ^ 2 * ν * k + γ * ν * k < q) : ∀ i, IsBin k (us i) := by
  set S : ℤ := ∑ i, encZ k (us i) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => encZ_nonneg k (us i)
  have hSq : ((S : ℤ) : ZMod q) = 0 := by
    rw [← h1, show ct (∑ i, star (us i) * (us i - gad k)) =
      ∑ i, ct (star (us i) * (us i - gad k)) from (negacyclic q d).ct_sum _ _, hS]
    push_cast
    exact Finset.sum_congr rfl fun i _ => (ct_enc k (us i)).symm
  -- the norm and the linear term
  set N2 : ℝ := ∑ i, ∑ j, (lift (us i) j : ℝ) ^ 2 with hN2
  have hN2_0 : 0 ≤ N2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hνk : (0 : ℝ) ≤ ν * k := by positivity
  have hN2le : N2 ≤ γ ^ 2 * (ν * k) := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rwa [Real.sq_sqrt hN2_0, mul_pow, Real.sq_sqrt hνk] at this
  set T : ℝ := ∑ p : ι × Fin d, (if (p.2 : ℕ) < k then (1 : ℝ) else 0) * |(lift (us p.1) p.2 : ℝ)|
    with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun p _ => by positivity
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : ι × Fin d => if (p.2 : ℕ) < k then (1 : ℝ) else 0)
    (fun p : ι × Fin d => |(lift (us p.1) p.2 : ℝ)|)
  have hf2 : ∑ p : ι × Fin d, (if (p.2 : ℕ) < k then (1 : ℝ) else 0) ^ 2 =
      Fintype.card ι * k := by
    rw [Fintype.sum_prod_type]
    simp only [ite_pow, one_pow, zero_pow two_ne_zero, sum_ite_lt_fin hk, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  have hg2 : ∑ p : ι × Fin d, |(lift (us p.1) p.2 : ℝ)| ^ 2 = N2 := by
    rw [Fintype.sum_prod_type, hN2]; simp only [sq_abs]
  rw [hf2, hg2] at hCS
  have hTle : T ≤ γ * (ν * k) := by
    have hc : (Fintype.card ι : ℝ) * k ≤ ν * k :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    have : T ^ 2 ≤ (γ * (ν * k)) ^ 2 := by
      calc T ^ 2 ≤ Fintype.card ι * k * N2 := hCS
        _ ≤ ν * k * (γ ^ 2 * (ν * k)) := mul_le_mul hc hN2le hN2_0 hνk
        _ = (γ * (ν * k)) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ hT0 (by positivity) two_ne_zero).mp this
  have hSle : (S : ℝ) ≤ N2 + T := by
    rw [hS, hN2, hT, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    push_cast
    refine Finset.sum_le_sum fun i _ => ?_
    rw [encZ, ← Finset.sum_add_distrib]
    push_cast
    refine Finset.sum_le_sum fun j _ => ?_
    have := neg_abs_le ((lift (us i) j : ℝ))
    split_ifs <;> nlinarith [abs_nonneg ((lift (us i) j : ℝ))]
  have hSq' : (S : ℝ) < q := by nlinarith
  have hS_eq : S = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt hS0 (by exact_mod_cast hSq')
    ((ZMod.intCast_zmod_eq_zero_iff_dvd S q).mp hSq)
  intro i
  rw [← encZ_eq_zero_iff]
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => encZ_nonneg k (us i))).mp hS_eq i
    (Finset.mem_univ _)
  exact this

/-! ## The bit balance check -/

/-- `(−1)^σ z`: sign `−` for `σ = true` (an output). -/
def sgn (σ : Bool) (z : ℤ) : ℤ := if σ then -z else z

/-- `Σ_i (−1)^{σ_i} u_i` in `R_q`. -/
noncomputable def signedSum {n : ℕ} (σ : Fin n → Bool) (us : Fin n → Rq q d) : Rq q d :=
  ∑ i, if σ i then -us i else us i

/-- The signed coefficient sums `δ_j = Σ_i (−1)^{σ_i} u_{i,j}`, zero from `d` on. -/
noncomputable def δN {n : ℕ} (σ : Fin n → Bool) (us : Fin n → Rq q d) (j : ℕ) : ℤ :=
  if h : j < d then ∑ i, sgn (σ i) (lift (us i) ⟨j, h⟩) else 0

theorem coefs_signedSum {n : ℕ} (σ : Fin n → Bool) (us : Fin n → Rq q d) (j : Fin d) :
    coefs (signedSum σ us) j = (δN σ us j : ZMod q) := by
  rw [signedSum, coefs_sum, δN, dif_pos j.2, Finset.sum_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sgn, lift, Fin.eta]
  split_ifs <;> simp [ZMod.coe_valMinAbs]

theorem coefs_ζ_sub_two_mul (ω : Rq q d) (j : Fin d) :
    coefs ((ζ - 2) * ω) j = shift (coefs ω) j - 2 * coefs ω j := by
  rw [sub_mul, coefs_sub, Pi.sub_apply, coefs_ζ_mul, two_mul, two_mul, coefs_add, Pi.add_apply]

theorem sgn_sum {ι : Type} (σ : Bool) (s : Finset ι) (f : ι → ℤ) :
    sgn σ (∑ i ∈ s, f i) = ∑ i ∈ s, sgn σ (f i) := by
  cases σ <;> simp [sgn, Finset.sum_neg_distrib]

theorem sgn_mul (σ : Bool) (a b : ℤ) : sgn σ (a * b) = sgn σ a * b := by
  cases σ <;> simp [sgn]

theorem abs_sgn (σ : Bool) (z : ℤ) : |sgn σ z| = |z| := by cases σ <;> simp [sgn]

/-- `Σ_i (−1)^{σ_i} u_i(2) = Σ_j δ_j 2^j`. -/
theorem sum_sgn_evalZ {n : ℕ} (σ : Fin n → Bool) (us : Fin n → Rq q d) :
    ∑ i, sgn (σ i) (evalZ (us i) 2) = ∑ j ∈ Finset.range d, δN σ us j * 2 ^ j := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => δN σ us j * 2 ^ j)]
  simp only [evalZ, sgn_sum, sgn_mul, δN, Fin.is_lt, dif_pos, Fin.eta, Finset.sum_mul]
  exact Finset.sum_comm

theorem abs_δN_le {n L : ℕ} {σ : Fin n → Bool} {us : Fin n → Rq q d}
    (hbin : ∀ i, IsBin L (us i)) (j : ℕ) : |δN σ us j| ≤ n := by
  unfold δN
  split_ifs with h
  · calc _ ≤ ∑ i, |sgn (σ i) (lift (us i) ⟨j, h⟩)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (1 : ℤ) := Finset.sum_le_sum fun i _ => by
          rw [abs_sgn, lift_of_isBin (hbin i)]; split_ifs <;> simp
      _ = n := by simp
  · simp

theorem tele (W : ℕ → ℤ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), ((if j = 0 then 0 else W (j - 1)) - 2 * W j) * 2 ^ j =
      -(W m * 2 ^ (m + 1)) := by
  induction m with
  | zero => simp [mul_comm]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, if_neg (by omega), Nat.add_sub_cancel]
    ring

theorem abs_lift_le_norm (ω : Rq q d) (j : Fin d) :
    |(lift ω j : ℝ)| ≤ Real.sqrt (∑ j, (lift ω j : ℝ) ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => (lift ω j : ℝ) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

/-- **The bit balance check**: from `Σ_i (−1)^{σ_i} u_i = (T − 2) ω` in `R_q`, `ω_{d−1} = 0`,
`‖ω‖₂ ≤ γν√L` and `q > 3γν√L + ν`, for at most `ν` binary `u_i`, the amounts balance over `ℤ`. -/
theorem balance {n ν L : ℕ} {γ : ℝ} (σ : Fin n → Bool) (us : Fin n → Rq q d) (ω : Rq q d)
    (hn : n ≤ ν) (hbin : ∀ i, IsBin L (us i))
    (h1 : signedSum σ us = (ζ - 2) * ω) (h2 : coefs ω top = 0)
    (h3 : Real.sqrt (∑ j, (lift ω j : ℝ) ^ 2) ≤ γ * ν * Real.sqrt L)
    (h4 : 3 * (γ * ν * Real.sqrt L) + ν < q) :
    ∑ i, sgn (σ i) (evalZ (us i) 2) = 0 := by
  let W : ℕ → ℤ := fun m => if h : m < d then lift ω ⟨m, h⟩ else 0
  have hW : ∀ m, |(W m : ℝ)| ≤ γ * ν * Real.sqrt L := fun m => by
    simp only [W]; split_ifs with h
    · exact (abs_lift_le_norm ω ⟨m, h⟩).trans h3
    · simp only [Int.cast_zero, abs_zero]; exact (abs_nonneg _).trans ((abs_lift_le_norm ω 0).trans h3)
  -- `δ_j = ω_{j−1} − 2ω_j` over `ℤ`
  have hδ : ∀ j : ℕ, j < d → δN σ us j = (if j = 0 then 0 else W (j - 1)) - 2 * W j := by
    intro j hj
    have hmod : ((δN σ us j - ((if j = 0 then 0 else W (j - 1)) - 2 * W j) : ℤ) : ZMod q) = 0 := by
      have e := congrArg (fun f => coefs f ⟨j, hj⟩) h1
      simp only [coefs_signedSum, coefs_ζ_sub_two_mul] at e
      push_cast
      rw [e]
      have hWj : ((W j : ℤ) : ZMod q) = coefs ω ⟨j, hj⟩ := by
        simp only [W, dif_pos hj, lift, ZMod.coe_valMinAbs]
      rw [hWj]
      by_cases h0 : j = 0
      · subst h0
        simp only [shift, if_true, h2]
        ring
      · have hj1 : j - 1 < d := by omega
        have hW1 : ((W (j - 1) : ℤ) : ZMod q) = coefs ω ⟨j - 1, hj1⟩ := by
          simp only [W, dif_pos hj1, lift, ZMod.coe_valMinAbs]
        simp only [shift, h0, if_false, hW1, pred]
        ring
    have hlt : |δN σ us j - ((if j = 0 then 0 else W (j - 1)) - 2 * W j)| < q := by
      have hδb := abs_δN_le (σ := σ) (us := us) hbin j
      have hW1 : |((if j = 0 then 0 else W (j - 1)) : ℝ)| ≤ γ * ν * Real.sqrt L := by
        split_ifs
        · simp only [abs_zero]; exact (abs_nonneg _).trans (hW 0)
        · exact hW _
      have : (|δN σ us j - ((if j = 0 then 0 else W (j - 1)) - 2 * W j)| : ℝ) < q := by
        push_cast
        calc |(δN σ us j : ℝ) - ((if j = 0 then (0 : ℝ) else (W (j - 1) : ℝ)) - 2 * W j)|
            ≤ |(δN σ us j : ℝ)| + |((if j = 0 then (0 : ℝ) else (W (j - 1) : ℝ)))| +
                2 * |(W j : ℝ)| := by
              have := abs_sub (δN σ us j : ℝ) ((if j = 0 then (0 : ℝ) else (W (j - 1) : ℝ)) - 2 * W j)
              have := abs_sub ((if j = 0 then (0 : ℝ) else (W (j - 1) : ℝ))) (2 * W j)
              rw [abs_mul, abs_two] at this
              linarith
          _ ≤ ν + γ * ν * Real.sqrt L + 2 * (γ * ν * Real.sqrt L) := by
              have : (|δN σ us j| : ℝ) ≤ ν := by exact_mod_cast hδb.trans (by exact_mod_cast hn)
              linarith [hW j]
          _ < q := by linarith
      exact_mod_cast this
    exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hmod) hlt)
  rw [sum_sgn_evalZ]
  have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel (NeZero.pos d)
  have key := tele W (d - 1)
  rw [hd1] at key
  rw [Finset.sum_congr rfl fun j hj => by rw [hδ j (Finset.mem_range.mp hj)], key]
  have : W (d - 1) = 0 := by
    simp only [W, dif_pos (Nat.sub_lt (NeZero.pos d) one_pos)]
    rw [lift, show (⟨d - 1, _⟩ : Fin d) = top from rfl, h2, ZMod.valMinAbs_zero]
  rw [this]; ring

/-- The quotient `ω` for the signed sum, coefficients `quot δ 2 d`. -/
noncomputable def quotPoly {n : ℕ} (σ : Fin n → Bool) (us : Fin n → Rq q d) : Rq q d :=
  ofCoefs fun j => ((quot (δN σ us) 2 d j : ℤ) : ZMod q)

theorem lift_intCast {z : ℤ} {n : ℕ} (hz : |z| ≤ n) (hq : 2 * n < q) :
    ZMod.valMinAbs ((z : ℤ) : ZMod q) = z := by
  haveI : NeZero q := ⟨by have := two_le_q (q := q); omega⟩
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_, ?_⟩ <;> · have := abs_le.mp hz; omega

/-- **The bit balance check, the converse** (with the quotient lemma): if `u_i ∈ ℤ_2[T]^{<L}`
balance over
`ℤ`, then `Σ_i (−1)^{σ_i} u_i = (T − 2) ω` for `ω = quotPoly σ us`, with `ω_{d−1} = 0` and
`‖ω‖₂ ≤ n√L` (`‖ω‖∞ ≤ n`, fewer than `L` coefficients). -/
theorem balance_complete {n L : ℕ} (σ : Fin n → Bool) (us : Fin n → Rq q d) (hL : L ≤ d)
    (hbin : ∀ i, IsBin L (us i)) (hq : 2 * n < q)
    (hbal : ∑ i, sgn (σ i) (evalZ (us i) 2) = 0) :
    signedSum σ us = (ζ - 2) * quotPoly σ us ∧ coefs (quotPoly σ us) top = 0 ∧
      Real.sqrt (∑ j, (lift (quotPoly σ us) j : ℝ) ^ 2) ≤ n * Real.sqrt L := by
  have hδ0 : ∀ i, d ≤ i → δN σ us i = 0 := fun i hi => by simp [δN, show ¬ i < d by omega]
  have hδL : ∀ i, L ≤ i → δN σ us i = 0 := fun i hi => by
    unfold δN; split_ifs with h
    · exact Finset.sum_eq_zero fun k _ => by
        rw [(lift_eq_zero_iff _ _).mpr ((hbin k ⟨i, h⟩).2 hi)]; simp [sgn]
    · rfl
  have hsum : ∑ i ∈ Finset.range d, δN σ us i * 2 ^ i = 0 := (sum_sgn_evalZ σ us).symm.trans hbal
  have hB : ∀ i, |δN σ us i| ≤ n := abs_δN_le hbin
  have hqb : ∀ j, |quot (δN σ us) 2 d j| ≤ n := abs_quot_le (by norm_num) hB hδ0 hsum
  have hqL : ∀ j, L ≤ j + 1 → quot (δN σ us) 2 d j = 0 := fun j hj =>
    Finset.sum_eq_zero fun i hi => by rw [hδL i (by have := (Finset.mem_Ico.mp hi).1; omega),
      zero_mul]
  have hlift : ∀ j : Fin d, lift (quotPoly σ us) j = quot (δN σ us) 2 d j := fun j => by
    rw [lift, quotPoly, coefs_ofCoefs]; exact lift_intCast (hqb j) hq
  have htop : quot (δN σ us) 2 d (d - 1) = 0 := quot_eq_zero (by omega)
  refine ⟨ext_coefs fun j => ?_, ?_, ?_⟩
  · rw [coefs_signedSum, coefs_ζ_sub_two_mul]
    simp only [shift, quotPoly, coefs_ofCoefs, top, pred]
    by_cases h0 : (j : ℕ) = 0
    · rw [if_pos h0, htop, h0, quot_zero hδ0 hsum]; push_cast; ring
    · rw [if_neg h0]
      have e := quot_succ (b := 2) hδ0 ((j : ℕ) - 1)
      rw [Nat.sub_add_cancel (by omega)] at e
      rw [e]; push_cast; ring
  · simp [quotPoly, top, htop]
  · have hsq : ∑ j : Fin d, (lift (quotPoly σ us) j : ℝ) ^ 2 ≤ L * (n : ℝ) ^ 2 := by
      simp only [hlift]
      rw [sum_fin_eq_sum_range hL (fun j => (quot (δN σ us) 2 d j : ℝ) ^ 2)
        (fun j hj => by simp [hqL j (by omega)])]
      calc _ ≤ ∑ _j ∈ Finset.range L, (n : ℝ) ^ 2 := Finset.sum_le_sum fun j _ => by
            have := hqb j
            have h' : |(quot (δN σ us) 2 d j : ℝ)| ≤ n := by exact_mod_cast this
            exact sq_le_sq' (abs_le.mp h').1 (abs_le.mp h').2
        _ = L * (n : ℝ) ^ 2 := by simp
    calc _ ≤ Real.sqrt (L * (n : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = n * Real.sqrt L := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_comm]

end CALLA.Arith
