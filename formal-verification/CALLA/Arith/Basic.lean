import CALLA.LNP22.Negacyclic
import Mathlib.Data.ZMod.ValMinAbs

/-! # Arithmetization: encodings in `R_q = ℤ_q[X]/(X^d+1)` (`sec:arithmetization`)

Coefficients `coefs f` of `f ∈ R_q` are its coordinates in the basis `1, T, …, T^{d−1}` (`T` is
`LNP22.ζ`); "coefficients viewed as integers in `(−q/2, q/2]`" is `lift`, through
`ZMod.valMinAbs`, while "a digit in `(β)`" is a coefficient with `ZMod.val < β`.

* `bitPoly L u` is the bit polynomial of `u`, `gad k`, `Gad k` the gadgets
  `g_k = Σ_{i<k} T^i`, `G_k = Σ_{i<k} 2^i T^i`, `IsBin k f` is `f ∈ ℤ_2[T]^{<k}`, and
  `evalZ f b = Σ_j lift(f)_j b^j` evaluates the integer lift.
* `digitPoly ℓ L' u` is the digit polynomial of `u` in base `β = 2^ℓ`, and `bits ℓ x` replaces
  every digit by its `ℓ` bits, little-endian: digit `j` gives bits `ℓj, …, ℓj + ℓ − 1`
  (`subsec:ct-circuits`).
* `idPoly id k` is block `k` of a `256`-bit identifier: bits `kd, …, kd + d − 1`.
* `coefs_ζ_mul`: multiplication by `T` shifts the coefficients, with a sign at the wrap
  (`T^d = −1`). -/

open Polynomial CALLA.LNP22

namespace CALLA.Arith

variable {q d : ℕ} [NeZero d] [Fact (1 < q)]

/-! ## Coefficients -/

/-- The coefficients of `f ∈ R_q`. -/
noncomputable def coefs (f : Rq q d) : Fin d → ZMod q := (negacyclic q d).coef f

/-- The element of `R_q` with coefficients `c`. -/
noncomputable def ofCoefs (c : Fin d → ZMod q) : Rq q d := (negacyclic q d).coef.symm c

@[simp] theorem coefs_ofCoefs (c : Fin d → ZMod q) : coefs (ofCoefs c) = c :=
  (negacyclic q d).coef.apply_symm_apply c

@[simp] theorem ofCoefs_coefs (f : Rq q d) : ofCoefs (coefs f) = f :=
  (negacyclic q d).coef.symm_apply_apply f

theorem coefs_injective : Function.Injective (coefs : Rq q d → Fin d → ZMod q) :=
  (negacyclic q d).coef.injective

theorem ext_coefs {f g : Rq q d} (h : ∀ j, coefs f j = coefs g j) : f = g :=
  coefs_injective (funext h)

@[simp] theorem coefs_add (f g : Rq q d) : coefs (f + g) = coefs f + coefs g := map_add _ _ _
@[simp] theorem coefs_sub (f g : Rq q d) : coefs (f - g) = coefs f - coefs g := map_sub _ _ _
@[simp] theorem coefs_neg (f : Rq q d) : coefs (-f) = -coefs f := map_neg _ _
@[simp] theorem coefs_zero : coefs (0 : Rq q d) = 0 := map_zero _
@[simp] theorem coefs_smul (a : ZMod q) (f : Rq q d) : coefs (a • f) = a • coefs f :=
  map_smul _ _ _
theorem coefs_sum {ι : Type} (s : Finset ι) (f : ι → Rq q d) :
    coefs (∑ i ∈ s, f i) = ∑ i ∈ s, coefs (f i) := map_sum _ _ _
theorem coefs_list_sum (l : List (Rq q d)) : coefs l.sum = (l.map coefs).sum :=
  map_list_sum (negacyclic q d).coef l

theorem coefs_basis (i : Fin d) : coefs (basisRq q d i) = Pi.single i 1 := by
  funext j
  simp [coefs, negacyclic, Module.Basis.equivFun_self, Pi.single_apply, eq_comm]

/-- The coefficient of `T^{d-1}`. -/
def top : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩

/-- The coefficient below `j`. -/
def pred (j : Fin d) : Fin d := ⟨j - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩

/-- The negacyclic shift: `(T f)_j = f_{j−1}`, `(T f)_0 = −f_{d−1}`. -/
def shift (c : Fin d → ZMod q) (j : Fin d) : ZMod q :=
  if (j : ℕ) = 0 then -c top else c (pred j)

/-- **Multiplication by `T`** shifts the coefficients negacyclically. -/
theorem coefs_ζ_mul (f : Rq q d) : coefs (ζ * f) = shift (coefs f) := by
  let F : Rq q d →ₗ[ZMod q] (Fin d → ZMod q) :=
    (negacyclic q d).coef.toLinearMap ∘ₗ LinearMap.mulLeft (ZMod q) ζ
  let S : (Fin d → ZMod q) →ₗ[ZMod q] (Fin d → ZMod q) :=
    { toFun := shift
      map_add' := fun a b => by funext j; simp only [shift, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun a b => by
        funext j; simp only [shift, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  have hFG : F = S ∘ₗ (negacyclic q d).coef.toLinearMap := by
    refine (basisRq q d).ext fun i => ?_
    change coefs (ζ * basisRq q d i) = shift (coefs (basisRq q d i))
    rw [coefs_basis]
    funext j
    have hi2 := i.isLt
    have hj2 := j.isLt
    rcases Nat.lt_or_ge ((i : ℕ) + 1) d with hi | hi
    · have e : ζ * basisRq q d i = basisRq q d ⟨i + 1, hi⟩ := by
        rw [basisRq_apply, basisRq_apply, pow_succ']
      rw [e, coefs_basis]
      simp only [shift, Pi.single_apply, top, pred, Fin.ext_iff]
      split_ifs <;> first | rfl | omega | simp
    · have hid : (i : ℕ) = d - 1 := by omega
      have e : ζ * basisRq q d i = -basisRq q d 0 := by
        rw [basisRq_apply, basisRq_apply, ← pow_succ', hid, Nat.sub_add_cancel (NeZero.pos d),
          ζ_pow_d, Fin.val_zero, pow_zero]
      rw [e, coefs_neg, coefs_basis]
      simp only [shift, Pi.neg_apply, Pi.single_apply, top, pred, Fin.ext_iff, Fin.val_zero]
      split_ifs <;> first | rfl | omega | simp
  exact congrArg (fun G : Rq q d →ₗ[ZMod q] (Fin d → ZMod q) => G f) hFG

/-! ## Integer lifts -/

/-- The coefficient `j` of `f` as an integer in `(−q/2, q/2]`. -/
noncomputable def lift (f : Rq q d) (j : Fin d) : ℤ := ZMod.valMinAbs (coefs f j)

/-- The integer lift evaluated at `b`: `Σ_j lift(f)_j b^j`. -/
noncomputable def evalZ (f : Rq q d) (b : ℤ) : ℤ := ∑ j, lift f j * b ^ (j : ℕ)

/-- A coefficient with a small representative lifts to it. -/
theorem valMinAbs_eq_val {x : ZMod q} (hx : 2 * ZMod.val x ≤ q) :
    ZMod.valMinAbs x = ZMod.val x := by
  rw [ZMod.valMinAbs_def_pos]
  rw [if_pos (by omega)]

theorem lift_lt_of_val_lt {x : ZMod q} {b : ℕ} (h : ZMod.val x < b) (hb : 2 * b ≤ q + 1) :
    ZMod.valMinAbs x = ZMod.val x :=
  valMinAbs_eq_val (by omega)

/-! ## Bits, gadgets and bit polynomials -/

/-- `f ∈ ℤ_2[T]^{<k}`: coefficients below `k` are `0` or `1`, the others `0`. -/
def IsBin (k : ℕ) (f : Rq q d) : Prop :=
  ∀ j : Fin d, ((j : ℕ) < k → coefs f j = 0 ∨ coefs f j = 1) ∧ (k ≤ j → coefs f j = 0)

/-- `g_k = Σ_{i<k} T^i`. -/
noncomputable def gad (k : ℕ) : Rq q d := ofCoefs fun j => if (j : ℕ) < k then 1 else 0

/-- `G_k = Σ_{i<k} 2^i T^i`. -/
noncomputable def Gad (k : ℕ) : Rq q d := ofCoefs fun j => if (j : ℕ) < k then 2 ^ (j : ℕ) else 0

/-- The bit polynomial of `u`: bit `j < L` of `u` at `T^j`. -/
noncomputable def bitPoly (L u : ℕ) : Rq q d :=
  ofCoefs fun j => if (j : ℕ) < L ∧ u.testBit j then 1 else 0

/-! ## Digits -/

/-- The digit polynomial of `u` in base `2^ℓ`: digit `j < L'` of `u` at `T^j`. -/
noncomputable def digitPoly (ℓ L' u : ℕ) : Rq q d :=
  ofCoefs fun j => if (j : ℕ) < L' then ((u / 2 ^ (ℓ * j) % 2 ^ ℓ : ℕ) : ZMod q) else 0

/-- `bits(x)`: bit `t` of digit `j` of `x` at `T^{ℓj+t}`. -/
noncomputable def bits (ℓ : ℕ) (x : Rq q d) : Rq q d :=
  ofCoefs fun k =>
    if (ZMod.val (coefs x ⟨(k : ℕ) / ℓ, lt_of_le_of_lt (Nat.div_le_self _ _) k.2⟩)).testBit (k % ℓ)
    then 1 else 0

/-- A vector of `n` digits as the polynomial with these coefficients (zero above `n`). -/
noncomputable def ofDigits {n : ℕ} (v : Fin n → ZMod q) : Rq q d :=
  ofCoefs fun j => if h : (j : ℕ) < n then v ⟨j, h⟩ else 0

/-- Block `k` of a `256`-bit identifier: bit `kd + j` at `T^j`. -/
noncomputable def idPoly (id : Fin 256 → Bool) (k : ℕ) : Rq q d :=
  ofCoefs fun j => if h : k * d + j < 256 then (if id ⟨k * d + j, h⟩ then 1 else 0) else 0

/-! ## Facts about the encodings -/

/-- `ct`, the conjugation `*` and the shift, written for `R_q`. -/
noncomputable abbrev ct (f : Rq q d) : ZMod q := (negacyclic q d).ct f
noncomputable abbrev star (f : Rq q d) : Rq q d := (negacyclic q d).star f

/-- `eq:ct-inner-product`: `ct(f* g) = Σ_j f_j g_j`. -/
theorem ct_star_mul_eq (f g : Rq q d) : ct (star f * g) = ∑ j, coefs f j * coefs g j :=
  (negacyclic q d).ct_star_mul' f g

theorem ct_eq (f : Rq q d) : ct f = coefs f 0 := rfl

theorem val_natCast_of_two_mul_le {c : ℕ} (hc : 2 * c ≤ q) : ZMod.val (c : ZMod q) = c := by
  have : c < q := by have := (Fact.out : 1 < q); omega
  exact ZMod.val_natCast_of_lt this

/-- `evalZ` of a polynomial with small natural coefficients. -/
theorem evalZ_ofCoefs_natCast (c : Fin d → ℕ) (hc : ∀ j, 2 * c j ≤ q) (b : ℤ) :
    evalZ (ofCoefs fun j => (c j : ZMod q)) b = ∑ j, (c j : ℤ) * b ^ (j : ℕ) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lift, coefs_ofCoefs, valMinAbs_eq_val (by rw [val_natCast_of_two_mul_le (hc j)]; exact hc j),
    val_natCast_of_two_mul_le (hc j)]

/-- `u mod b^n = Σ_{j<n} ((u / b^j) mod b) b^j`. -/
theorem sum_digits (b u : ℕ) : ∀ n, ∑ j ∈ Finset.range n, (u / b ^ j % b) * b ^ j = u % b ^ n
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_digits b u n, Nat.mod_pow_succ, mul_comm (b ^ n)]

omit [NeZero d] in
/-- A sum over `Fin d` of terms that vanish from `n ≤ d` on is a sum over `range n`. -/
theorem sum_fin_eq_sum_range {M : Type} [AddCommMonoid M] {n : ℕ} (hn : n ≤ d) (g : ℕ → M)
    (hg : ∀ j, n ≤ j → g j = 0) : ∑ j : Fin d, g j = ∑ j ∈ Finset.range n, g j := by
  rw [Fin.sum_univ_eq_sum_range g d]
  exact (Finset.sum_subset (Finset.range_subset_range.mpr hn) fun j _ hj => hg j (by
    simpa using hj)).symm

theorem isBin_bitPoly {L u : ℕ} : IsBin L (bitPoly (q := q) (d := d) L u) := by
  intro j
  simp only [bitPoly, coefs_ofCoefs]
  constructor
  · intro _; split_ifs <;> simp
  · intro hj; rw [if_neg (by omega)]

theorem two_le_q : 2 ≤ q := (Fact.out : 1 < q)

/-- The integer lift of the bit polynomial of `u < 2^L` evaluates to `u` at `2`. -/
theorem evalZ_bitPoly {L u : ℕ} (hL : L ≤ d) (hu : u < 2 ^ L) :
    evalZ (bitPoly (q := q) (d := d) L u) 2 = u := by
  have hc : ∀ j : Fin d, 2 * (if (j : ℕ) < L ∧ u.testBit j then 1 else 0) ≤ q := fun j => by
    have := two_le_q (q := q); split_ifs <;> omega
  have e : bitPoly (q := q) (d := d) L u =
      ofCoefs fun j => ((if (j : ℕ) < L ∧ u.testBit j then 1 else 0 : ℕ) : ZMod q) := by
    simp only [bitPoly]; congr 1; funext j; split_ifs <;> simp
  rw [e, evalZ_ofCoefs_natCast _ hc]
  rw [sum_fin_eq_sum_range hL (fun j => ((if j < L ∧ u.testBit j then 1 else 0 : ℕ) : ℤ) * 2 ^ j)
    (fun j hj => by simp [show ¬ j < L by omega])]
  have h2 : ∀ j ∈ Finset.range L, ((if j < L ∧ u.testBit j then 1 else 0 : ℕ) : ℤ) * 2 ^ j =
      ((u / 2 ^ j % 2 * 2 ^ j : ℕ) : ℤ) := fun j hj => by
    rw [Finset.mem_range] at hj
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (u / 2 ^ j) with h | h <;> simp [h, hj]
  rw [Finset.sum_congr rfl h2, ← Nat.cast_sum, sum_digits, Nat.mod_eq_of_lt hu]

/-- The integer lift of the digit polynomial of `u < 2^{ℓL'}` evaluates to `u` at `2^ℓ`. -/
theorem evalZ_digitPoly {ℓ L' u : ℕ} (hLd : L' ≤ d) (hu : u < 2 ^ (ℓ * L'))
    (hq : 2 ^ (ℓ + 1) ≤ q) : evalZ (digitPoly (q := q) (d := d) ℓ L' u) (2 ^ ℓ) = u := by
  have hc : ∀ j : Fin d, 2 * (if (j : ℕ) < L' then u / 2 ^ (ℓ * j) % 2 ^ ℓ else 0) ≤ q :=
    fun j => by
      split_ifs
      · have := Nat.mod_lt (u / 2 ^ (ℓ * j)) (Nat.two_pow_pos ℓ)
        rw [pow_succ] at hq; omega
      · omega
  have e : digitPoly (q := q) (d := d) ℓ L' u =
      ofCoefs fun j => ((if (j : ℕ) < L' then u / 2 ^ (ℓ * j) % 2 ^ ℓ else 0 : ℕ) : ZMod q) := by
    simp only [digitPoly]; congr 1; funext j; split_ifs <;> simp
  rw [e, evalZ_ofCoefs_natCast _ hc]
  rw [sum_fin_eq_sum_range hLd
    (fun j => ((if j < L' then u / 2 ^ (ℓ * j) % 2 ^ ℓ else 0 : ℕ) : ℤ) * (2 ^ ℓ : ℤ) ^ j)
    (fun j hj => by simp [show ¬ j < L' by omega])]
  have h2 : ∀ j ∈ Finset.range L',
      ((if j < L' then u / 2 ^ (ℓ * j) % 2 ^ ℓ else 0 : ℕ) : ℤ) * (2 ^ ℓ : ℤ) ^ j =
        ((u / (2 ^ ℓ) ^ j % 2 ^ ℓ * (2 ^ ℓ) ^ j : ℕ) : ℤ) := fun j hj => by
    rw [Finset.mem_range] at hj
    rw [if_pos hj, show (2 : ℕ) ^ (ℓ * j) = (2 ^ ℓ) ^ j from pow_mul 2 ℓ j]; push_cast; ring
  rw [Finset.sum_congr rfl h2, ← Nat.cast_sum, sum_digits, ← pow_mul,
    Nat.mod_eq_of_lt hu]

theorem div_lt_of_lt_mul' {k ℓ L' : ℕ} (hℓ : 0 < ℓ) : k / ℓ < L' ↔ k < ℓ * L' := by
  rw [Nat.div_lt_iff_lt_mul hℓ, mul_comm]

/-- `bits` turns the digit polynomial of `u` into its bit polynomial. -/
theorem bits_digitPoly {ℓ L' u : ℕ} (hℓ : 0 < ℓ) (hq : 2 ^ ℓ < q) :
    bits ℓ (digitPoly (q := q) (d := d) ℓ L' u) = bitPoly (ℓ * L') u := by
  refine ext_coefs fun k => ?_
  simp only [bits, bitPoly, digitPoly, coefs_ofCoefs]
  by_cases hk : (k : ℕ) / ℓ < L'
  · rw [if_pos hk, ZMod.val_natCast_of_lt (lt_trans (Nat.mod_lt _ (Nat.two_pow_pos ℓ)) hq),
      Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    have hk' : (k : ℕ) < ℓ * L' := (div_lt_of_lt_mul' hℓ).mp hk
    have e : k % ℓ + ℓ * (k / ℓ) = k := Nat.mod_add_div _ _
    simp [Nat.mod_lt _ hℓ, e, hk']
  · rw [if_neg hk]
    have hk' : ¬ (k : ℕ) < ℓ * L' := fun h => hk ((div_lt_of_lt_mul' hℓ).mpr h)
    simp [hk']

/-- `bits` is injective on polynomials with digits in `(2^ℓ)` and degree below `d/ℓ`. -/
theorem bits_injOn {ℓ : ℕ} (hℓ : 0 < ℓ) (hℓd : ℓ ∣ d) {x y : Rq q d}
    (hx : ∀ j, ZMod.val (coefs x j) < 2 ^ ℓ ∧ (d / ℓ ≤ j → coefs x j = 0))
    (hy : ∀ j, ZMod.val (coefs y j) < 2 ^ ℓ ∧ (d / ℓ ≤ j → coefs y j = 0))
    (h : bits ℓ x = bits ℓ y) : x = y := by
  refine ext_coefs fun j => ?_
  by_cases hj : (j : ℕ) < d / ℓ
  · refine ZMod.val_injective _ (Nat.eq_of_testBit_eq fun t => ?_)
    by_cases ht : t < ℓ
    · have hk : ℓ * j + t < d := by
        obtain ⟨c, hc⟩ := hℓd
        have hdc : d / ℓ = c := Nat.div_eq_of_eq_mul_left hℓ (by rw [hc, mul_comm])
        rw [hdc] at hj
        calc ℓ * j + t < ℓ * j + ℓ := by omega
          _ = ℓ * (j + 1) := by ring
          _ ≤ ℓ * c := Nat.mul_le_mul_left _ hj
          _ = d := hc.symm
      have e := congrFun (congrArg coefs h) ⟨ℓ * j + t, hk⟩
      simp only [bits, coefs_ofCoefs] at e
      have hdiv : (ℓ * j + t) / ℓ = j := by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ hℓ, Nat.div_eq_of_lt ht, zero_add]
      have hmod : (ℓ * j + t) % ℓ = t := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
      simp only [hdiv, hmod, Fin.eta] at e
      have h10 : (1 : ZMod q) ≠ 0 := by
        have : ZMod.val (1 : ZMod q) = 1 := ZMod.val_one q
        intro h0; rw [h0, ZMod.val_zero] at this; exact zero_ne_one this
      by_cases hxt : (ZMod.val (coefs x j)).testBit t <;>
        by_cases hyt : (ZMod.val (coefs y j)).testBit t <;> simp_all
    · rw [Nat.testBit_lt_two_pow ((hx j).1.trans_le (Nat.pow_le_pow_right two_pos (by omega))),
        Nat.testBit_lt_two_pow ((hy j).1.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]
  · rw [(hx j).2 (by omega), (hy j).2 (by omega)]

theorem idPoly_coef (id : Fin 256 → Bool) (k : ℕ) (j : Fin d) (h : k * d + j < 256) :
    coefs (idPoly (q := q) id k) j = if id ⟨k * d + j, h⟩ then 1 else 0 := by
  simp [idPoly, h]

end CALLA.Arith
