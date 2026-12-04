import CALLA.Arith.CT.Relation

/-! # Balance with digit quotients (`subsec:ct-circuits`, `app:ct-proofs`)

Base `β = 2^ℓ`; `βR ℓ` is `β` in `R_q`. Entry `i` has a digit polynomial `u_i` (digits `< β`,
degree `< L'`) and an entry quotient `ω_i` (digits `< β`, degree `< L' − 1`).

* `digit_balance_sound` is `prop:limb-balance` (i): if `Σ_i (−1)^{σ_i}(u_i + (T − β) ω_i) = 0` in
  `R_q` and `q > 2νβ²` (for at most `ν` entries), then `Σ_i (−1)^{σ_i} u_i(β) = 0` over `ℤ`.
* `digit_balance_complete` is `prop:limb-balance` (ii): if the amounts balance over `ℤ`, binary
  entry quotients `digitQuot` of degree `< L' − 1` satisfy the equation. They follow the appendix:
  `c_j` is coefficient `j` of `δ / (T − β)` (`quot`), and digit `j` of the quotient is `1` for the
  first `c_j` outputs (`c_j ≥ 0`) or the first `−c_j` inputs (`c_j < 0`). `cq_range` (the
  bound of `lemma:quotient-range`, in the weak form `−n⁺ ≤ c_j ≤ n⁻` that the construction needs)
  says there are enough of them. -/

open CALLA.LNP22

namespace CALLA.Arith

variable {q d : ℕ} [NeZero d] [Fact (1 < q)]

/-- `β = 2^ℓ` in `R_q`. -/
noncomputable def βR (ℓ : ℕ) : Rq q d := ((2 ^ ℓ : ℕ) : Rq q d)

theorem coefs_natCast_mul (k : ℕ) (ω : Rq q d) : coefs ((k : Rq q d) * ω) = (k : ZMod q) • coefs ω := by
  rw [← nsmul_eq_mul, coefs, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod q)]
  rfl

theorem coefs_ζ_sub_β_mul (ℓ : ℕ) (ω : Rq q d) (j : Fin d) :
    coefs ((ζ - βR ℓ) * ω) j = shift (coefs ω) j - ((2 ^ ℓ : ℕ) : ZMod q) * coefs ω j := by
  rw [sub_mul, coefs_sub, Pi.sub_apply, coefs_ζ_mul, βR, coefs_natCast_mul, Pi.smul_apply,
    smul_eq_mul]

/-- `Σ_{j ≤ m} (W(j−1) − b W(j)) b^j = −W(m) b^{m+1}`, with `W(−1) = 0`. -/
theorem teleB (b : ℤ) (W : ℕ → ℤ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), ((if j = 0 then 0 else W (j - 1)) - b * W j) * b ^ j =
      -(W m * b ^ (m + 1)) := by
  induction m with
  | zero => simp [mul_comm]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, if_neg (by omega), Nat.add_sub_cancel]
    ring

/-- The digits of an entry: values `< β`, zero from `k` on. -/
def Digits (ℓ k : ℕ) (f : Rq q d) : Prop :=
  ∀ j : Fin d, ZMod.val (coefs f j) < 2 ^ ℓ ∧ (k ≤ (j : ℕ) → coefs f j = 0)

theorem lift_of_digits {ℓ k : ℕ} {f : Rq q d} (hf : Digits ℓ k f) (hq : 2 * 2 ^ ℓ ≤ q + 1)
    (j : Fin d) : lift f j = ZMod.val (coefs f j) :=
  lift_lt_of_val_lt (hf j).1 hq

/-- The digit-sum polynomial `u + (T − β) ω` of an entry, coefficient `j`, over `ℤ`. -/
noncomputable def entryCoef (ℓ : ℕ) (u ω : Rq q d) (j : ℕ) : ℤ :=
  if h : j < d then
    lift u ⟨j, h⟩ + (if j = 0 then 0 else (if h' : j - 1 < d then lift ω ⟨j - 1, h'⟩ else 0)) -
      2 ^ ℓ * lift ω ⟨j, h⟩
  else 0

/-- **`prop:limb-balance` (i)**: digit polynomials with digit quotients that balance in `R_q`
balance over `ℤ`, if `q > 2νβ²` for at most `ν` entries. -/
theorem digit_balance_sound {n ν ℓ L' : ℕ} (σ : Fin n → Bool) (us ωs : Fin n → Rq q d)
    (hn : n ≤ ν) (hLd : L' ≤ d) (hq : 2 * ν * (2 ^ ℓ) ^ 2 < q)
    (hu : ∀ i, Digits ℓ L' (us i)) (hω : ∀ i, Digits ℓ (L' - 1) (ωs i))
    (h : signedSum σ (fun i => us i + (ζ - βR ℓ) * ωs i) = 0) :
    ∑ i, sgn (σ i) (evalZ (us i) (2 ^ ℓ)) = 0 := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  have hν : 1 ≤ ν := by omega
  have hβ : (1 : ℤ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
  have hq2 : 2 * 2 ^ ℓ ≤ q + 1 := by
    have : 2 ^ ℓ ≤ (2 ^ ℓ) ^ 2 := by nlinarith [Nat.one_le_two_pow (n := ℓ)]
    nlinarith
  let W : Fin n → ℕ → ℤ := fun i m => if hm : m < d then lift (ωs i) ⟨m, hm⟩ else 0
  have hWtop : ∀ i, W i (d - 1) = 0 := fun i => by
    simp only [W, dif_pos (Nat.sub_lt (NeZero.pos d) one_pos)]
    rw [(lift_eq_zero_iff (ωs i) _).mpr ((hω i ⟨d - 1, _⟩).2 (by simp; omega))]
  -- the coefficients of entry `i` over `ℤ`
  let T : Fin n → ℕ → ℤ := fun i j =>
    (if h : j < d then lift (us i) ⟨j, h⟩ else 0) + (if j = 0 then 0 else W i (j - 1)) -
      2 ^ ℓ * W i j
  -- every coefficient of the signed sum vanishes over `ℤ`
  have hcoef : ∀ j : ℕ, j < d → ∑ i, sgn (σ i) (T i j) = 0 := by
    intro j hj
    have hmod : ((∑ i, sgn (σ i) (T i j) : ℤ) : ZMod q) = 0 := by
      have e := congrArg (fun f => coefs f ⟨j, hj⟩) h
      simp only [signedSum, coefs_sum, Finset.sum_apply, coefs_zero, Pi.zero_apply] at e
      rw [← e]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      have hWj : ((W i j : ℤ) : ZMod q) = coefs (ωs i) ⟨j, hj⟩ := by
        simp only [W, dif_pos hj, lift, ZMod.coe_valMinAbs]
      have hshift : shift (coefs (ωs i)) ⟨j, hj⟩ =
          (((if j = 0 then 0 else W i (j - 1)) : ℤ) : ZMod q) := by
        by_cases h0 : j = 0
        · subst h0
          simp only [shift, if_true, Int.cast_zero, top]
          rw [(hω i ⟨d - 1, _⟩).2 (by simp; omega), neg_zero]
        · have hj1 : j - 1 < d := by omega
          simp only [shift, h0, if_false, pred, W, dif_pos hj1, lift, ZMod.coe_valMinAbs]
      have hT : ((T i j : ℤ) : ZMod q) = coefs (us i + (ζ - βR ℓ) * ωs i) ⟨j, hj⟩ := by
        simp only [T, dif_pos hj]
        push_cast
        rw [coefs_add, Pi.add_apply, coefs_ζ_sub_β_mul, hshift, hWj, lift, ZMod.coe_valMinAbs]
        push_cast; ring
      cases hσ : σ i <;> simp [sgn, hT, coefs_neg]
    have hlt : |∑ i, sgn (σ i) (T i j)| < q := by
      have hb : ∀ i, |sgn (σ i) (T i j)| ≤ (2 ^ ℓ) ^ 2 := fun i => by
        rw [abs_sgn]
        have hu0 : 0 ≤ lift (us i) ⟨j, hj⟩ ∧ lift (us i) ⟨j, hj⟩ ≤ 2 ^ ℓ - 1 := by
          rw [lift_of_digits (hu i) hq2]
          have h' : (ZMod.val (coefs (us i) ⟨j, hj⟩) : ℤ) < 2 ^ ℓ := by
            exact_mod_cast (hu i ⟨j, hj⟩).1
          exact ⟨Nat.cast_nonneg _, by omega⟩
        have hW : ∀ m, 0 ≤ W i m ∧ W i m ≤ 2 ^ ℓ - 1 := fun m => by
          simp only [W]; split_ifs with hm
          · rw [lift_of_digits (hω i) hq2]
            have h' : (ZMod.val (coefs (ωs i) ⟨m, hm⟩) : ℤ) < 2 ^ ℓ := by
              exact_mod_cast (hω i ⟨m, hm⟩).1
            exact ⟨Nat.cast_nonneg _, by omega⟩
          · constructor <;> omega
        have hW1 : 0 ≤ (if j = 0 then 0 else W i (j - 1)) ∧
            (if j = 0 then 0 else W i (j - 1)) ≤ 2 ^ ℓ - 1 := by
          split_ifs
          · constructor <;> omega
          · exact hW _
        simp only [T, dif_pos hj]
        obtain ⟨a0, a1⟩ := hu0
        obtain ⟨b0, b1⟩ := hW1
        obtain ⟨c0, c1⟩ := hW j
        rw [abs_le]
        constructor <;> nlinarith
      calc _ ≤ ∑ i, |sgn (σ i) (T i j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, ((2 : ℤ) ^ ℓ) ^ 2 := Finset.sum_le_sum fun i _ => hb i
        _ = n * ((2 : ℤ) ^ ℓ) ^ 2 := by simp
        _ < q := by
            have : (n : ℤ) * (2 ^ ℓ) ^ 2 ≤ ν * (2 ^ ℓ) ^ 2 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
            have hq' : (2 * ν * (2 ^ ℓ) ^ 2 : ℤ) < q := by exact_mod_cast hq
            nlinarith
    exact Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hmod) hlt
  -- each entry: `Σ_j T_{ij} β^j = u_i(β)`, the quotient terms telescope to `−ω_{i,d−1} β^d = 0`
  have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel (NeZero.pos d)
  have hent : ∀ i, evalZ (us i) (2 ^ ℓ) = ∑ j ∈ Finset.range d, T i j * (2 ^ ℓ) ^ j := by
    intro i
    have ht := teleB (2 ^ ℓ) (W i) (d - 1)
    rw [hd1, hWtop i, zero_mul, neg_zero] at ht
    simp only [T, add_sub_assoc, add_mul, Finset.sum_add_distrib, ht, add_zero]
    rw [evalZ, ← Fin.sum_univ_eq_sum_range
      (fun j => (if h : j < d then lift (us i) ⟨j, h⟩ else 0) * (2 ^ ℓ) ^ j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dif_pos j.2]
  calc ∑ i, sgn (σ i) (evalZ (us i) (2 ^ ℓ))
      = ∑ j ∈ Finset.range d, (∑ i, sgn (σ i) (T i j)) * (2 ^ ℓ) ^ j := by
        simp only [hent, sgn_sum, sgn_mul, Finset.sum_mul]
        exact Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero fun j hj => by
        rw [hcoef j (Finset.mem_range.mp hj), zero_mul]

/-! ## `prop:limb-balance` (ii): binary entry quotients

The construction works on any set `S` of entries (all entries for `R^LU_CT`, the entries of one
asset for `R^LU_CA`). -/

/-- Digit `j < L'` of `a` in base `2^ℓ`. -/
def digit (ℓ L' a j : ℕ) : ℕ := if j < L' then a / 2 ^ (ℓ * j) % 2 ^ ℓ else 0

/-- `δ_j = Σ_{i ∈ S} (−1)^{σ_i} digit_j(a_i)`. -/
def δD {n : ℕ} (ℓ L' : ℕ) (S : Finset (Fin n)) (σ : Fin n → Bool) (a : Fin n → ℕ) (j : ℕ) : ℤ :=
  ∑ i ∈ S, sgn (σ i) (digit ℓ L' (a i) j)

/-- `c_j`: coefficient `j` of `δ / (T − β)`. -/
def cq {n : ℕ} (ℓ L' : ℕ) (S : Finset (Fin n)) (σ : Fin n → Bool) (a : Fin n → ℕ) (j : ℕ) : ℤ :=
  quot (δD ℓ L' S σ a) (2 ^ ℓ) L' j

/-- The first `c` elements of `F`. -/
def firstOf {n : ℕ} (F : Finset (Fin n)) (c : ℕ) : Finset (Fin n) :=
  ((F.sort).take c).toFinset

theorem firstOf_subset {n : ℕ} (F : Finset (Fin n)) (c : ℕ) : firstOf F c ⊆ F := fun x hx => by
  rw [firstOf, List.mem_toFinset] at hx
  exact (Finset.mem_sort _).mp (List.mem_of_mem_take hx)

theorem card_firstOf {n : ℕ} (F : Finset (Fin n)) {c : ℕ} (hc : c ≤ F.card) :
    (firstOf F c).card = c := by
  rw [firstOf, List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).sublist (List.take_sublist _ _)),
    List.length_take, Finset.length_sort, Nat.min_eq_left hc]

/-- The outputs (`σ_i = 1`) and the inputs in `S`. -/
def outs {n : ℕ} (S : Finset (Fin n)) (σ : Fin n → Bool) : Finset (Fin n) :=
  S.filter fun i => σ i = true
def ins {n : ℕ} (S : Finset (Fin n)) (σ : Fin n → Bool) : Finset (Fin n) :=
  S.filter fun i => σ i = false

/-- Digit `j` of the quotient of entry `i`: `1` for the first `c_j` outputs of `S` (`c_j ≥ 0`) or
the first `−c_j` inputs of `S` (`c_j < 0`). -/
def qdigit {n : ℕ} (ℓ L' : ℕ) (S : Finset (Fin n)) (σ : Fin n → Bool) (a : Fin n → ℕ) (i : Fin n)
    (j : ℕ) : Prop :=
  if 0 ≤ cq ℓ L' S σ a j then i ∈ firstOf (outs S σ) (cq ℓ L' S σ a j).toNat
  else i ∈ firstOf (ins S σ) (-cq ℓ L' S σ a j).toNat

instance {n : ℕ} (ℓ L' : ℕ) (S : Finset (Fin n)) (σ : Fin n → Bool) (a : Fin n → ℕ) (i : Fin n)
    (j : ℕ) : Decidable (qdigit ℓ L' S σ a i j) := by unfold qdigit; infer_instance

/-- The binary entry quotient `ω_i` of the entries `S`. -/
noncomputable def digitQuot {n : ℕ} (ℓ L' : ℕ) (S : Finset (Fin n)) (σ : Fin n → Bool)
    (a : Fin n → ℕ) (i : Fin n) : Rq q d :=
  ofCoefs fun j => if qdigit ℓ L' S σ a i j then 1 else 0

theorem sum_sgn_le {n : ℕ} (S : Finset (Fin n)) (σ : Fin n → Bool) (x : Fin n → ℤ) {M : ℤ}
    (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ M) :
    -((outs S σ).card * M) ≤ ∑ i ∈ S, sgn (σ i) (x i) ∧
      ∑ i ∈ S, sgn (σ i) (x i) ≤ (ins S σ).card * M := by
  have e : ∑ i ∈ S, sgn (σ i) (x i) = ∑ i ∈ ins S σ, x i - ∑ i ∈ outs S σ, x i := by
    rw [ins, outs, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases σ i <;> simp [sgn]
  have h1 : ∑ i ∈ ins S σ, x i ≤ (ins S σ).card * M := by
    have := Finset.sum_le_card_nsmul (ins S σ) x M fun i hi =>
      (hx i (Finset.mem_filter.mp hi).1).2
    simpa using this
  have h2 : ∑ i ∈ outs S σ, x i ≤ (outs S σ).card * M := by
    have := Finset.sum_le_card_nsmul (outs S σ) x M fun i hi =>
      (hx i (Finset.mem_filter.mp hi).1).2
    simpa using this
  have h3 : 0 ≤ ∑ i ∈ ins S σ, x i := Finset.sum_nonneg fun i hi =>
    (hx i (Finset.mem_filter.mp hi).1).1
  have h4 : 0 ≤ ∑ i ∈ outs S σ, x i := Finset.sum_nonneg fun i hi =>
    (hx i (Finset.mem_filter.mp hi).1).1
  rw [e]; constructor <;> linarith

theorem sum_digit_eq (ℓ L' a : ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range m, (digit ℓ L' a k : ℤ) * (2 ^ ℓ) ^ k =
      ((∑ k ∈ Finset.range m, digit ℓ L' a k * (2 ^ ℓ) ^ k : ℕ) : ℤ) := by
  push_cast; rfl

theorem sum_digit_range (ℓ L' a : ℕ) (ha : a < 2 ^ (ℓ * L')) :
    ∑ k ∈ Finset.range L', digit ℓ L' a k * (2 ^ ℓ) ^ k = a := by
  rw [Finset.sum_congr rfl fun k hk => by rw [digit, if_pos (Finset.mem_range.mp hk), pow_mul]]
  rw [sum_digits, ← pow_mul, Nat.mod_eq_of_lt ha]

theorem δD_eq_zero {n ℓ L' : ℕ} (S : Finset (Fin n)) (σ : Fin n → Bool) (a : Fin n → ℕ) :
    ∀ k, L' ≤ k → δD ℓ L' S σ a k = 0 := fun k hk => by
  simp [δD, digit, show ¬ k < L' by omega, sgn]

theorem sum_δD {n ℓ L' : ℕ} (S : Finset (Fin n)) (σ : Fin n → Bool) (a : Fin n → ℕ)
    (ha : ∀ i ∈ S, a i < 2 ^ (ℓ * L')) (hbal : ∑ i ∈ S, sgn (σ i) (a i) = 0) :
    ∑ k ∈ Finset.range L', δD ℓ L' S σ a k * (2 ^ ℓ) ^ k = 0 := by
  simp only [δD, Finset.sum_mul, ← sgn_mul]
  rw [Finset.sum_comm, ← hbal]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← sgn_sum]
  congr 1
  have := sum_digit_range ℓ L' (a i) (ha i hi)
  exact_mod_cast this

/-- **`lemma:quotient-range`**, weak form: `−n⁺ ≤ c_j ≤ n⁻` for the inputs and outputs of `S`. -/
theorem cq_range {n ℓ L' : ℕ} (S : Finset (Fin n)) (σ : Fin n → Bool) (a : Fin n → ℕ)
    (ha : ∀ i ∈ S, a i < 2 ^ (ℓ * L')) (hbal : ∑ i ∈ S, sgn (σ i) (a i) = 0) (j : ℕ) :
    -((ins S σ).card : ℤ) ≤ cq ℓ L' S σ a j ∧ cq ℓ L' S σ a j ≤ (outs S σ).card := by
  have e := pow_mul_quot_eq_neg (b := (2 : ℤ) ^ ℓ) (δD_eq_zero S σ a) (sum_δD S σ a ha hbal) j
  have hpos : (0 : ℤ) < (2 ^ ℓ) ^ (j + 1) := by positivity
  have hS : ∑ k ∈ Finset.range (j + 1), δD ℓ L' S σ a k * (2 ^ ℓ) ^ k =
      ∑ i ∈ S, sgn (σ i) (∑ k ∈ Finset.range (j + 1), (digit ℓ L' (a i) k : ℤ) * (2 ^ ℓ) ^ k) := by
    simp only [δD, Finset.sum_mul, ← sgn_mul, sgn_sum]
    exact Finset.sum_comm
  have hx : ∀ i ∈ S, 0 ≤ ∑ k ∈ Finset.range (j + 1), (digit ℓ L' (a i) k : ℤ) * (2 ^ ℓ) ^ k ∧
      ∑ k ∈ Finset.range (j + 1), (digit ℓ L' (a i) k : ℤ) * (2 ^ ℓ) ^ k ≤ (2 ^ ℓ) ^ (j + 1) := by
    intro i _
    rw [sum_digit_eq]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have := sum_digit_lt (b := 2 ^ ℓ) (fun k => digit ℓ L' (a i) k)
      (fun k => by unfold digit; split_ifs
                   · exact Nat.mod_lt _ (Nat.two_pow_pos ℓ)
                   · exact Nat.two_pow_pos ℓ) (j + 1)
    exact_mod_cast this.le
  obtain ⟨l, u⟩ := sum_sgn_le S σ _ hx
  rw [← hS] at l u
  unfold cq
  constructor <;> nlinarith

/-- **`lemma:quotient-range`**: `−(n⁺ − 1) ≤ c_j ≤ n⁻ − 1` when `S` has at least one input
and one output. Each amount reduced modulo `β^{j+1}` is at most `β^{j+1} − 1`, so the bounds of
`cq_range` are strict. -/
theorem cq_range_strict {n ℓ L' : ℕ} (S : Finset (Fin n)) (σ : Fin n → Bool) (a : Fin n → ℕ)
    (ha : ∀ i ∈ S, a i < 2 ^ (ℓ * L')) (hbal : ∑ i ∈ S, sgn (σ i) (a i) = 0)
    (hin : 1 ≤ (ins S σ).card) (hout : 1 ≤ (outs S σ).card) (j : ℕ) :
    -(((ins S σ).card : ℤ) - 1) ≤ cq ℓ L' S σ a j ∧ cq ℓ L' S σ a j ≤ (outs S σ).card - 1 := by
  have e := pow_mul_quot_eq_neg (b := (2 : ℤ) ^ ℓ) (δD_eq_zero S σ a) (sum_δD S σ a ha hbal) j
  have hpos : (0 : ℤ) < (2 ^ ℓ) ^ (j + 1) := by positivity
  have hS : ∑ k ∈ Finset.range (j + 1), δD ℓ L' S σ a k * (2 ^ ℓ) ^ k =
      ∑ i ∈ S, sgn (σ i) (∑ k ∈ Finset.range (j + 1), (digit ℓ L' (a i) k : ℤ) * (2 ^ ℓ) ^ k) := by
    simp only [δD, Finset.sum_mul, ← sgn_mul, sgn_sum]
    exact Finset.sum_comm
  have hx : ∀ i ∈ S, 0 ≤ ∑ k ∈ Finset.range (j + 1), (digit ℓ L' (a i) k : ℤ) * (2 ^ ℓ) ^ k ∧
      ∑ k ∈ Finset.range (j + 1), (digit ℓ L' (a i) k : ℤ) * (2 ^ ℓ) ^ k ≤
        (2 ^ ℓ) ^ (j + 1) - 1 := by
    intro i _
    rw [sum_digit_eq]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hlt := sum_digit_lt (b := 2 ^ ℓ) (fun k => digit ℓ L' (a i) k)
      (fun k => by unfold digit; split_ifs
                   · exact Nat.mod_lt _ (Nat.two_pow_pos ℓ)
                   · exact Nat.two_pow_pos ℓ) (j + 1)
    have hlt' : ((∑ k ∈ Finset.range (j + 1), digit ℓ L' (a i) k * (2 ^ ℓ) ^ k : ℕ) : ℤ) <
        (2 ^ ℓ) ^ (j + 1) := by exact_mod_cast hlt
    exact Int.le_sub_one_of_lt hlt'
  obtain ⟨l, u⟩ := sum_sgn_le S σ _ hx
  rw [← hS] at l u
  unfold cq
  set B : ℤ := (2 ^ ℓ) ^ (j + 1)
  set c := quot (δD ℓ L' S σ a) (2 ^ ℓ) L' j
  have hi : (1 : ℤ) ≤ (ins S σ).card := by exact_mod_cast hin
  have ho : (1 : ℤ) ≤ (outs S σ).card := by exact_mod_cast hout
  have h1 : B * c ≤ (outs S σ).card * (B - 1) := by linarith
  have h2 : -((ins S σ).card * (B - 1)) ≤ B * c := by linarith
  constructor
  · by_contra hcon
    have hc' : c + (ins S σ).card ≤ 0 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hc' hpos.le]
  · by_contra hcon
    have hc' : ((outs S σ).card : ℤ) ≤ c := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hc' hpos.le]

theorem sgn_firstOf {n : ℕ} (S : Finset (Fin n)) (σ : Fin n → Bool) (F : Finset (Fin n))
    (s : Bool) (hFS : F ⊆ S) (hF : ∀ i ∈ F, σ i = s) :
    ∑ i ∈ S, sgn (σ i) (if i ∈ F then 1 else 0) = sgn s F.card := by
  rw [Finset.sum_congr rfl fun i _ => (show sgn (σ i) (if i ∈ F then 1 else 0) =
    if i ∈ F then sgn s 1 else 0 by split_ifs with h <;> simp [sgn, hF i, h]),
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hFS,
    Finset.sum_const, nsmul_eq_mul]
  cases s <;> simp [sgn]

/-- `Σ_{i ∈ S} (−1)^{σ_i} ω_{i,j} = −c_j`. -/
theorem sum_sgn_qdigit {n ℓ L' : ℕ} (S : Finset (Fin n)) (σ : Fin n → Bool) (a : Fin n → ℕ)
    (ha : ∀ i ∈ S, a i < 2 ^ (ℓ * L')) (hbal : ∑ i ∈ S, sgn (σ i) (a i) = 0) (j : ℕ) :
    ∑ i ∈ S, sgn (σ i) (if qdigit ℓ L' S σ a i j then 1 else 0) = -cq ℓ L' S σ a j := by
  obtain ⟨hl, hu⟩ := cq_range S σ a ha hbal j
  unfold qdigit
  split_ifs with h0
  · rw [sgn_firstOf S σ (firstOf (outs S σ) (cq ℓ L' S σ a j).toNat) true
      ((firstOf_subset _ _).trans (show outs S σ ⊆ S from Finset.filter_subset _ _))
      fun i hi => (Finset.mem_filter.mp (firstOf_subset _ _ hi)).2]
    rw [card_firstOf _ (by omega), sgn]; simp; omega
  · rw [sgn_firstOf S σ (firstOf (ins S σ) (-cq ℓ L' S σ a j).toNat) false
      ((firstOf_subset _ _).trans (show ins S σ ⊆ S from Finset.filter_subset _ _))
      fun i hi => (Finset.mem_filter.mp (firstOf_subset _ _ hi)).2]
    rw [card_firstOf _ (by omega), sgn]; simp; omega

theorem isBin_digitQuot {n ℓ L' : ℕ} (S : Finset (Fin n)) (σ : Fin n → Bool) (a : Fin n → ℕ)
    (i : Fin n) : IsBin (L' - 1) (digitQuot (q := q) (d := d) ℓ L' S σ a i) := by
  intro j
  simp only [digitQuot, coefs_ofCoefs]
  refine ⟨fun _ => by split_ifs <;> simp, fun hj => ?_⟩
  rw [if_neg]
  have hc : cq ℓ L' S σ a j = 0 := quot_eq_zero (by omega)
  simp [qdigit, hc, firstOf]

/-- **`prop:limb-balance` (ii)**: balanced amounts `a_i < β^{L'}` of the entries `S` give binary
entry quotients `ω_i ∈ ℤ_2[T]^{<(L'−1)}` with `Σ_{i ∈ S} (−1)^{σ_i}(u_i + (T − β) ω_i) = 0`, `u_i`
the digit polynomials. -/
theorem digit_balance_complete {n ℓ L' : ℕ} (hLd : L' ≤ d) (S : Finset (Fin n))
    (σ : Fin n → Bool) (a : Fin n → ℕ) (ha : ∀ i ∈ S, a i < 2 ^ (ℓ * L'))
    (hbal : ∑ i ∈ S, sgn (σ i) (a i) = 0) :
    ∑ i ∈ S, (if σ i then -(digitPoly ℓ L' (a i) + (ζ - βR ℓ) * digitQuot (q := q) (d := d) ℓ L' S σ a i)
      else digitPoly ℓ L' (a i) + (ζ - βR ℓ) * digitQuot (q := q) (d := d) ℓ L' S σ a i) = 0 := by
  have hδ0 := δD_eq_zero (ℓ := ℓ) (L' := L') S σ a
  have hsum := sum_δD S σ a ha hbal
  have hq_top : ∀ i, ¬ qdigit ℓ L' S σ a i (d - 1) := fun i => by
    have hc : cq ℓ L' S σ a (d - 1) = 0 := quot_eq_zero (by omega)
    simp [qdigit, hc, firstOf]
  refine ext_coefs fun j => ?_
  simp only [coefs_sum, Finset.sum_apply, coefs_zero, Pi.zero_apply]
  -- the integer coefficient of entry `i`
  have hT : ∀ i, coefs (digitPoly ℓ L' (a i) + (ζ - βR ℓ) * digitQuot (q := q) (d := d) ℓ L' S σ a i) j =
      (((digit ℓ L' (a i) j : ℤ) +
        (if (j : ℕ) = 0 then 0 else (if qdigit ℓ L' S σ a i (j - 1) then 1 else 0)) -
        2 ^ ℓ * (if qdigit ℓ L' S σ a i j then 1 else 0) : ℤ) : ZMod q) := fun i => by
    rw [coefs_add, Pi.add_apply, coefs_ζ_sub_β_mul]
    simp only [digitPoly, digitQuot, coefs_ofCoefs, shift, top, pred, digit, Int.cast_add,
      Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, Int.cast_one,
      Int.cast_zero, Int.cast_ite, Nat.cast_ite, Nat.cast_zero, Nat.cast_pow, Nat.cast_ofNat]
    by_cases h0 : (j : ℕ) = 0
    · simp only [h0, if_true, hq_top i, if_false, neg_zero]
      split_ifs <;> ring
    · simp only [h0, if_false]
      split_ifs <;> ring
  have hint : ∑ i ∈ S, sgn (σ i) ((digit ℓ L' (a i) j : ℤ) +
      (if (j : ℕ) = 0 then 0 else (if qdigit ℓ L' S σ a i (j - 1) then 1 else 0)) -
      2 ^ ℓ * (if qdigit ℓ L' S σ a i j then 1 else 0)) = 0 := by
    have hs : ∀ i, sgn (σ i) ((digit ℓ L' (a i) j : ℤ) +
        (if (j : ℕ) = 0 then 0 else (if qdigit ℓ L' S σ a i (j - 1) then 1 else 0)) -
        2 ^ ℓ * (if qdigit ℓ L' S σ a i j then 1 else 0)) =
        sgn (σ i) (digit ℓ L' (a i) j) +
          (if (j : ℕ) = 0 then 0 else sgn (σ i) (if qdigit ℓ L' S σ a i (j - 1) then 1 else 0)) -
          2 ^ ℓ * sgn (σ i) (if qdigit ℓ L' S σ a i j then 1 else 0) := fun i => by
      cases σ i <;> split_ifs <;> simp [sgn] <;> ring
    simp only [hs, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_sgn_qdigit S σ a ha hbal j]
    have hδj : ∑ i ∈ S, sgn (σ i) (digit ℓ L' (a i) j : ℤ) = δD ℓ L' S σ a j := rfl
    rw [hδj]
    by_cases h0 : (j : ℕ) = 0
    · simp only [h0, if_true, Finset.sum_const_zero]
      rw [quot_zero hδ0 hsum]; simp [cq]
    · simp only [h0, if_false]
      rw [sum_sgn_qdigit S σ a ha hbal ((j : ℕ) - 1)]
      have e := quot_succ (b := (2 : ℤ) ^ ℓ) hδ0 ((j : ℕ) - 1)
      rw [Nat.sub_add_cancel (by omega)] at e
      simp only [cq]; rw [e]; ring
  have hmod := congrArg (fun z : ℤ => (z : ZMod q)) hint
  simp only [Int.cast_sum, Int.cast_zero] at hmod
  rw [← hmod]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hσ : σ i
  · simp only [Bool.false_eq_true, if_false, sgn, hT i]
  · simp only [if_true, sgn, coefs_neg, Pi.neg_apply, hT i, Int.cast_neg]

end CALLA.Arith
