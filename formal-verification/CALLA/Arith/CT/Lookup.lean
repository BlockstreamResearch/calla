import CALLA.Arith.Digits

/-! # `thm:ct-lookup-arithmetization`: `R_CT` into `R^LU_CT` (`subsec:ct-circuits`)

`β = 2^ℓ` with `ℓ ∣ L`, `ℓ ∣ d`, `L' = L/ℓ`. A witness of `R^LU_CT` lists, per entry, the digit
polynomial `u_i`, the blinder digits `ρ_i` and the entry quotient `ω_i`; its constraints are the
opening check through `bits`, the range check (every digit in `(β)`), the degree check and the
balance check (`RCTLU`, stated over the entries `x.zip w`).

* `digitPoly_evalZ`, `evalZ_lt_of_digits`: a polynomial of digits is the digit polynomial of its
  value at `β`, which lies in `[0, β^{L'})`.
* `toDigits ℓ ρ`: the base-`β` digits of a binary blinder polynomial; `bits` gives `ρ` back.
* `ctLUArith`: the arithmetization, for `L ≤ d` and `q > 2νβ²` (with `ℓ ≥ 1`). -/

open CALLA.LNP22

namespace CALLA.Arith

variable {q d : ℕ} [NeZero d] [Fact (1 < q)] {h : ℕ} {P' : Type}

/-! ## Digits -/

omit [NeZero d] [Fact (1 < q)] in
theorem two_pow_le_q {ℓ ν : ℕ} (hν : 1 ≤ ν) (hq : 2 * ν * (2 ^ ℓ) ^ 2 < q) : 2 * 2 ^ ℓ ≤ q := by
  have : 2 ^ ℓ ≤ (2 ^ ℓ) ^ 2 := by nlinarith [Nat.one_le_two_pow (n := ℓ)]
  nlinarith

theorem digits_digitPoly {ℓ L' a : ℕ} (hq : 2 ^ ℓ < q) :
    Digits ℓ L' (digitPoly (q := q) (d := d) ℓ L' a) := by
  intro j
  simp only [digitPoly, coefs_ofCoefs]
  split_ifs with hj
  · rw [ZMod.val_natCast_of_lt (lt_trans (Nat.mod_lt _ (Nat.two_pow_pos ℓ)) hq)]
    exact ⟨Nat.mod_lt _ (Nat.two_pow_pos ℓ), fun h' => absurd hj (by omega)⟩
  · simp only [ZMod.val_zero]; exact ⟨Nat.two_pow_pos ℓ, by simp⟩

/-- The value at `β` of a polynomial of digits, as a natural number. -/
theorem evalZ_of_digits {ℓ L' : ℕ} (hLd : L' ≤ d) {u : Rq q d} (hu : Digits ℓ L' u)
    (hq : 2 * 2 ^ ℓ ≤ q + 1) :
    evalZ u (2 ^ ℓ) = ((∑ j ∈ Finset.range L',
      (if hj : j < d then ZMod.val (coefs u ⟨j, hj⟩) else 0) * (2 ^ ℓ) ^ j : ℕ) : ℤ) := by
  let G : ℕ → ℤ := fun j =>
    (((if hj : j < d then ZMod.val (coefs u ⟨j, hj⟩) else 0) * (2 ^ ℓ) ^ j : ℕ) : ℤ)
  have h1 : evalZ u (2 ^ ℓ) = ∑ j : Fin d, G j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [G, dif_pos j.2, Fin.eta, lift_of_digits hu hq j]
    push_cast; ring
  have hG : ∀ j, L' ≤ j → G j = 0 := by
    intro j hj
    simp only [G]
    split_ifs with hjd
    · rw [(hu ⟨j, hjd⟩).2 hj]; simp
    · simp
  rw [h1, sum_fin_eq_sum_range hLd G hG, Nat.cast_sum]

theorem evalZ_lt_of_digits {ℓ L' : ℕ} (hLd : L' ≤ d) {u : Rq q d} (hu : Digits ℓ L' u)
    (hq : 2 * 2 ^ ℓ ≤ q + 1) : 0 ≤ evalZ u (2 ^ ℓ) ∧ evalZ u (2 ^ ℓ) < 2 ^ (ℓ * L') := by
  rw [evalZ_of_digits hLd hu hq]
  refine ⟨Nat.cast_nonneg _, ?_⟩
  have := sum_digit_lt (b := 2 ^ ℓ) (fun j => if hj : j < d then ZMod.val (coefs u ⟨j, hj⟩) else 0)
    (fun j => by
      split_ifs with hj
      · exact (hu ⟨j, hj⟩).1
      · exact Nat.two_pow_pos ℓ) L'
  rw [← pow_mul] at this
  exact_mod_cast this

/-- A polynomial of digits is the digit polynomial of its value at `β`. -/
theorem digitPoly_evalZ {ℓ L' : ℕ} (hLd : L' ≤ d) {u : Rq q d} (hu : Digits ℓ L' u)
    (hq : 2 * 2 ^ ℓ ≤ q + 1) : digitPoly ℓ L' (evalZ u (2 ^ ℓ)).toNat = u := by
  rw [evalZ_of_digits hLd hu hq, Int.toNat_natCast]
  refine ext_coefs fun j => ?_
  simp only [digitPoly, coefs_ofCoefs]
  split_ifs with hj
  · rw [pow_mul, digit_sum (Nat.two_pow_pos ℓ) _ (fun i => by
      split_ifs with hi
      · exact (hu ⟨i, hi⟩).1
      · exact Nat.two_pow_pos ℓ), if_pos hj, dif_pos j.2, Fin.eta, ZMod.natCast_zmod_val]
  · rw [(hu j).2 (by omega)]

theorem isBin_bits (ℓ : ℕ) (x : Rq q d) : IsBin d (bits ℓ x) := by
  intro j
  simp only [bits, coefs_ofCoefs]
  exact ⟨fun _ => by split_ifs <;> simp, fun h' => absurd j.2 (by omega)⟩

/-- The base-`β` digits of a binary blinder polynomial. -/
noncomputable def toDigits (ℓ : ℕ) (ρ : Rq q d) : Rq q d := digitPoly ℓ (d / ℓ) (evalZ ρ 2).toNat

theorem bits_toDigits {ℓ : ℕ} (hℓ : 0 < ℓ) (hℓd : ℓ ∣ d) (hq : 2 ^ ℓ < q) {ρ : Rq q d}
    (hρ : IsBin d ρ) : bits ℓ (toDigits ℓ ρ) = ρ := by
  rw [toDigits, bits_digitPoly hℓ hq, Nat.mul_div_cancel' hℓd, bitPoly_evalZ le_rfl hρ]

/-! ## The relation -/

/-- Witnesses of `R^LU_CT`: per entry `(u_i, ρ_i, ω_i)`. -/
abbrev WitLU (q d m : ℕ) := List (Rq q d × (Fin m → Rq q d) × Rq q d)

/-- `R^LU_CT` (`subsec:ct-circuits`), over the entries `x.zip w = ((σ_i, cm_i), (u_i, ρ_i, ω_i))`,
`β = 2^ℓ`, `L' = L/ℓ`. -/
def RCTLU (ν L m ℓ : ℕ) (pp : FPP q h (Option (Fin m)) d P') (x : Stmt (Fin h → ZMod q))
    (w : WitLU q d m) : Prop :=
  x.length = w.length ∧ x.length ≤ ν ∧
  -- #1 opening check
  (∀ p ∈ x.zip w, p.1.2 = tcom pp.1 fun o => o.elim (bits ℓ p.2.1) fun k => bits ℓ (p.2.2.1 k)) ∧
  -- #2 range check: every digit lies in `(β)`
  (∀ p ∈ x.zip w, ∀ j, ZMod.val (coefs p.2.1 j) < 2 ^ ℓ ∧
    (∀ k, ZMod.val (coefs (p.2.2.1 k) j) < 2 ^ ℓ) ∧ ZMod.val (coefs p.2.2.2 j) < 2 ^ ℓ) ∧
  -- #3 degree check
  (∀ p ∈ x.zip w, ∀ j : Fin d, (L / ℓ ≤ (j : ℕ) → coefs p.2.1 j = 0) ∧
    (L / ℓ - 1 ≤ (j : ℕ) → coefs p.2.2.2 j = 0) ∧ (d / ℓ ≤ (j : ℕ) → ∀ k, coefs (p.2.2.1 k) j = 0)) ∧
  -- #4 balance check
  ((x.zip w).map fun p =>
    if p.1.1 then -(p.2.1 + (ζ - βR ℓ) * p.2.2.2) else p.2.1 + (ζ - βR ℓ) * p.2.2.2).sum = 0

/-! ## Zipping with a family indexed by the entries -/

section ZipOfFn

variable {α β γ : Type} (x : List α) (w : List β) (G : Fin (x.zip w).length → γ)

theorem length_zip_ofFn : (x.zip (List.ofFn G)).length = (x.zip w).length := by
  simp only [List.length_zip, List.length_ofFn]; omega

theorem getElem_zip_ofFn (i : ℕ) (hi : i < (x.zip (List.ofFn G)).length) :
    (x.zip (List.ofFn G))[i] =
      (((x.zip w)[i]'(by rwa [length_zip_ofFn] at hi)).1, G ⟨i, by rwa [length_zip_ofFn] at hi⟩) := by
  simp [List.getElem_zip, List.getElem_ofFn]

theorem forall_mem_zip_ofFn {P : α × γ → Prop}
    (hP : ∀ i : Fin (x.zip w).length, P ((x.zip w)[i.1].1, G i)) :
    ∀ p ∈ x.zip (List.ofFn G), P p := by
  rw [forall_mem_iff_getElem]
  intro i
  rw [getElem_zip_ofFn x w G]
  exact hP ⟨i, lt_of_lt_of_eq i.2 (length_zip_ofFn x w G)⟩

theorem sum_map_zip_ofFn {M : Type} [AddCommMonoid M] (f : α × γ → M) :
    ((x.zip (List.ofFn G)).map f).sum = ∑ i : Fin (x.zip w).length, f ((x.zip w)[i.1].1, G i) := by
  rw [sum_map_eq_sum_fin]
  exact Fintype.sum_equiv (finCongr (length_zip_ofFn x w G)) _ _ fun i => by
    rw [getElem_zip_ofFn x w G]; rfl

end ZipOfFn

/-! ## Balance of a one-asset relation as a sum over the entries -/

theorem entries_eq {Cm Rand : Type} (x : Stmt Cm) (w : Wit Unit Rand) :
    entries x w = (x.zip w).map fun p => (p.1.1, p.2.1) := by
  rw [List.zip_eq_zipWith, List.map_zipWith]; rfl

theorem sum_sgn_of_balanced {Cm Rand : Type} {x : Stmt Cm} {w : Wit Unit Rand}
    (hb : Balanced (entries x w)) :
    ∑ i : Fin (x.zip w).length, sgn (x.zip w)[i.1].1.1 ((x.zip w)[i.1].2.1.1 : ℤ) = 0 := by
  have := hb ()
  rw [List.filter_eq_self.mpr (fun _ _ => by simp), entries_eq, List.map_map,
    sum_map_eq_sum_fin] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [signed, sgn]

/-! ## `wit` and `lift` -/

/-- `wit`: per entry of `x.zip w`, the digit polynomial of the amount, the digits of the blinders
and the entry quotient of `prop:limb-balance` (ii). -/
noncomputable def witLU {m : ℕ} (ℓ L' : ℕ) (x : Stmt (Fin h → ZMod q))
    (w : Wit Unit (Fin m → Rq q d)) : WitLU q d m :=
  List.ofFn fun i : Fin (x.zip w).length =>
    (digitPoly ℓ L' (x.zip w)[i.1].2.1.1, fun k => toDigits ℓ ((x.zip w)[i.1].2.2 k),
      digitQuot ℓ L' Finset.univ (fun i : Fin (x.zip w).length => (x.zip w)[i.1].1.1)
        (fun i => (x.zip w)[i.1].2.1.1) i)

/-- `lift`: the amounts `u_i(β)` and the binary blinders `bits(ρ_i)`. -/
noncomputable def liftLU {m : ℕ} (ℓ : ℕ) (w : WitLU q d m) : Wit Unit (Fin m → Rq q d) :=
  w.map fun p => (((evalZ p.1 (2 ^ ℓ)).toNat, ()), fun k => bits ℓ (p.2.1 k))

/-! ## Completeness -/

theorem ctLU_complete {ν L m ℓ : ℕ} (hℓ : 0 < ℓ) (hℓL : ℓ ∣ L) (hℓd : ℓ ∣ d) (hL : L ≤ d)
    (hq : 2 * ν * (2 ^ ℓ) ^ 2 < q) (pp : FPP q h (Option (Fin m)) d P')
    (x : Stmt (Fin h → ZMod q)) (w : Wit Unit (Fin m → Rq q d)) (hw : RCTh ν L m pp x w) :
    RCTLU ν L m ℓ pp x (witLU ℓ (L / ℓ) x w) := by
  obtain ⟨hν, hF, hbal⟩ := hw
  have hLL : ℓ * (L / ℓ) = L := Nat.mul_div_cancel' hℓL
  have hLd : L / ℓ ≤ d := (Nat.div_le_self _ _).trans hL
  have hlenE : (x.zip w).length = x.length := by
    rw [List.length_zip, ← hF.length_eq, Nat.min_self]
  have hq2 : ∀ i : Fin (x.zip w).length, 2 ^ ℓ < q := fun i => by
    have := two_pow_le_q (ℓ := ℓ) (ν := ν) (by have := i.2; omega) hq
    have : 0 < 2 ^ ℓ := Nat.two_pow_pos ℓ
    omega
  have hE : ∀ i : Fin (x.zip w).length, Valid L (x.zip w)[i.1].2.1 ∧
      (x.zip w)[i.1].1.2 = tcom pp.1 (fun o => o.elim (bitPoly L (x.zip w)[i.1].2.1.1)
        (x.zip w)[i.1].2.2) ∧ ∀ k, IsBin d ((x.zip w)[i.1].2.2 k) := fun i => by
    obtain ⟨hv, _, hcm, hsupp⟩ := List.forall₂_zip hF (List.getElem_mem (l := x.zip w) i.2)
    exact ⟨hv, hcm, mem_support_χR hsupp⟩
  have hbal' := sum_sgn_of_balanced hbal
  have hdc := digit_balance_complete (q := q) (d := d) (ℓ := ℓ) hLd Finset.univ
    (fun i : Fin (x.zip w).length => (x.zip w)[i.1].1.1) (fun i => (x.zip w)[i.1].2.1.1)
    (fun i _ => by rw [hLL]; exact (hE i).1) hbal'
  refine ⟨?_, hν, ?_, ?_, ?_, ?_⟩
  · rw [witLU, List.length_ofFn, hlenE]
  · refine forall_mem_zip_ofFn x w _ fun i => ?_
    simp only
    rw [bits_digitPoly hℓ (hq2 i), hLL]
    simp only [bits_toDigits hℓ hℓd (hq2 i) ((hE i).2.2 _)]
    exact (hE i).2.1
  · refine forall_mem_zip_ofFn x w _ fun i j => ?_
    have h1 : ZMod.val (1 : ZMod q) < 2 ^ ℓ := by
      rw [ZMod.val_one]; exact Nat.one_lt_two_pow (by omega)
    refine ⟨(digits_digitPoly (hq2 i) j).1, fun k => (digits_digitPoly (hq2 i) j).1, ?_⟩
    simp only [digitQuot, coefs_ofCoefs]
    split_ifs
    · exact h1
    · simp
  · refine forall_mem_zip_ofFn x w _ fun i j => ?_
    refine ⟨(digits_digitPoly (hq2 i) j).2, fun hj => ?_, fun hj k => (digits_digitPoly (hq2 i) j).2 hj⟩
    exact (isBin_digitQuot _ _ _ i j).2 hj
  · rw [witLU, sum_map_zip_ofFn]
    exact hdc

/-! ## Soundness -/

theorem ctLU_sound {ν L m ℓ : ℕ} (hℓ : 0 < ℓ) (hℓL : ℓ ∣ L) (hL : L ≤ d) (hq : 2 * ν * (2 ^ ℓ) ^ 2 < q)
    (pp : FPP q h (Option (Fin m)) d P') (x : Stmt (Fin h → ZMod q)) (w : WitLU q d m)
    (hw : RCTLU ν L m ℓ pp x w) : RCT ν L m pp x (liftLU ℓ w) := by
  obtain ⟨hlen, hν, h1, h2, h3, h4⟩ := hw
  have hLL : ℓ * (L / ℓ) = L := Nat.mul_div_cancel' hℓL
  have hLd : L / ℓ ≤ d := (Nat.div_le_self _ _).trans hL
  have hn : (x.zip w).length ≤ ν := by rw [List.length_zip, ← hlen, Nat.min_self]; exact hν
  have hdig : ∀ p ∈ x.zip w, Digits ℓ (L / ℓ) p.2.1 := fun p hp j =>
    ⟨(h2 p hp j).1, (h3 p hp j).1⟩
  have hdigω : ∀ p ∈ x.zip w, Digits ℓ (L / ℓ - 1) p.2.2.2 := fun p hp j =>
    ⟨(h2 p hp j).2.2, (h3 p hp j).2.1⟩
  have hq2 : ∀ p ∈ x.zip w, 2 * 2 ^ ℓ ≤ q + 1 := fun p hp => by
    have : 1 ≤ (x.zip w).length := List.length_pos_of_mem hp
    have := two_pow_le_q (ℓ := ℓ) (ν := ν) (by omega) hq
    omega
  rw [sum_map_eq_sum_fin] at h4
  have hbal := digit_balance_sound (ℓ := ℓ) (L' := L / ℓ)
    (fun i : Fin (x.zip w).length => (x.zip w)[i.1].1.1) (fun i => (x.zip w)[i.1].2.1)
    (fun i => (x.zip w)[i.1].2.2.2) hn hLd hq
    (fun i => hdig _ (List.getElem_mem _)) (fun i => hdigω _ (List.getElem_mem _))
    (by rw [signedSum]; exact h4)
  refine ⟨hν, ?_, ?_⟩
  · unfold liftLU
    rw [List.forall₂_map_right_iff, List.forall₂_iff_zip]
    refine ⟨hlen, fun {e p} hp => ?_⟩
    have hd := hdig (e, p) hp
    have hev := evalZ_lt_of_digits hLd hd (hq2 _ hp)
    have hv : Valid L ((evalZ p.1 (2 ^ ℓ)).toNat, ()) := by
      have : ((evalZ p.1 (2 ^ ℓ)).toNat : ℤ) < ((2 ^ L : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hev.1, ← hLL]; exact_mod_cast hev.2
      exact_mod_cast this
    refine ⟨hv, hv, ?_, fun k => isBin_bits ℓ _⟩
    simp only [ctCom]
    have hq' : 2 ^ ℓ < q := by
      have := hq2 _ hp; have := Nat.one_lt_two_pow (n := ℓ) (by omega); omega
    rw [← hLL, ← bits_digitPoly hℓ hq', digitPoly_evalZ hLd hd (hq2 _ hp)]
    exact h1 (e, p) hp
  · intro id
    rw [List.filter_eq_self.mpr (fun _ _ => by simp), entries, liftLU, List.map_zipWith,
      List.zipWith_map_right]
    rw [← sum_map_eq_sum_fin (x.zip w) fun p => sgn p.1.1 (evalZ p.2.1 (2 ^ ℓ)),
      List.zip_eq_zipWith, List.map_zipWith] at hbal
    rw [← hbal]
    have hF2 : List.Forall₂ (fun (_ : Bool × (Fin h → ZMod q))
        (p : Rq q d × (Fin m → Rq q d) × Rq q d) => Digits ℓ (L / ℓ) p.1 ∧ 2 * 2 ^ ℓ ≤ q + 1) x w :=
      List.forall₂_iff_zip.mpr ⟨hlen, fun {a b} hp => ⟨hdig (a, b) hp, hq2 (a, b) hp⟩⟩
    exact sum_zipWith_congr hF2 fun e p hp => by
      have := (evalZ_lt_of_digits hLd hp.1 hp.2).1
      simp only [signed, sgn, Int.toNat_of_nonneg this]

/-! ## `thm:ct-lookup-arithmetization` -/

/-- **`thm:ct-lookup-arithmetization`**: `(map, wit, lift)` is an arithmetization of `R_CT` (with
`TCom`, at most `ν` entries) into `R^LU_CT`, for `β = 2^ℓ`, `ℓ ≥ 1`, `ℓ ∣ L`, `ℓ ∣ d`, `L ≤ d` and
`q > 2νβ²`. -/
noncomputable def ctLUArith {ν L m ℓ : ℕ} (hℓ : 0 < ℓ) (hℓL : ℓ ∣ L) (hℓd : ℓ ∣ d) (hL : L ≤ d)
    (hq : 2 * ν * (2 ^ ℓ) ^ 2 < q) :
    Arithmetization (RCT (q := q) (d := d) (h := h) (P' := P') ν L m) (RCTh ν L m)
      (RCTLU ν L m ℓ) (RCTLU ν L m ℓ) where
  map _ x := x
  wit _ x w := witLU ℓ (L / ℓ) x w
  lift _ _ w := liftLU ℓ w
  complete pp x w hw := ctLU_complete hℓ hℓL hℓd hL hq pp x w hw
  sound pp x w hw := ctLU_sound hℓ hℓL hL hq pp x w hw

end CALLA.Arith
