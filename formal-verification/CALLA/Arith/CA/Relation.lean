import CALLA.Arith.CT.Lookup

/-! # `thm:ca-arithmetization`: `R_CA` into `R^LU_CA` (`thm:ca-arithmetization`)

Identifiers are `256`-bit strings (`Fin 256 → Bool`), committed as `256/d` binary polynomials
(`caCom`). A witness of `R^LU_CA` lists, per entry, fixed-length digit vectors in base `β = 2^ℓ`:
the amount (`L'` digits), the identifier (`256/ℓ` digits), the blinders (`m` blocks of `d/ℓ`
digits) and the entry quotient (`L' − 1` digits), so no degree check is needed (`EntryCA`).

* `idBits ℓ a`: the `256` bits of identifier digits `a` (bit `b` is bit `b mod ℓ` of digit
  `⌊b/ℓ⌋`); `idDigits ℓ id` the digits of a `256`-bit string; `idBits_idDigits`, `idBits_inj`.
* `RCALU`: the opening check through `bits`, the range check, and the balance check of every
  asset `a`, `Σ_{i : a_i = a} (−1)^{σ_i}(u_i + (T − β) ω_i) = 0`.
* `caArith`: the arithmetization, for `ℓ ≥ 1`, `ℓ ∣ L`, `ℓ ∣ d`, `L ≤ d`, `d ∣ 256` and
  `q > 2νβ²`; the entry quotients of `wit` are those of `prop:limb-balance` (ii) for the entries of
  each asset separately. -/

open CALLA.LNP22

namespace CALLA.Arith

variable {q d : ℕ} [NeZero d] [Fact (1 < q)] {h : ℕ} {P' : Type}

/-! ## Identifier digits -/

/-- The `256` bits of identifier digits `a`: bit `b` is bit `b mod ℓ` of digit `⌊b/ℓ⌋`. -/
def idBits (ℓ : ℕ) (a : Fin (256 / ℓ) → ZMod q) : Fin 256 → Bool := fun b =>
  if hb : (b : ℕ) / ℓ < 256 / ℓ then (ZMod.val (a ⟨(b : ℕ) / ℓ, hb⟩)).testBit ((b : ℕ) % ℓ) else false

/-- The bits `ℓj, …, ℓj + ℓ − 1` of `id` as a natural number. -/
def idDigitNat (ℓ : ℕ) (id : Fin 256 → Bool) (j : ℕ) : ℕ :=
  ∑ t ∈ Finset.range ℓ, (if hb : ℓ * j + t < 256 then (if id ⟨ℓ * j + t, hb⟩ then 1 else 0) else 0) * 2 ^ t

/-- The digits in base `2^ℓ` of a `256`-bit identifier. -/
def idDigits (ℓ : ℕ) (id : Fin 256 → Bool) : Fin (256 / ℓ) → ZMod q :=
  fun j => (idDigitNat ℓ id j : ZMod q)

theorem idDigitNat_lt (ℓ : ℕ) (id : Fin 256 → Bool) (j : ℕ) : idDigitNat ℓ id j < 2 ^ ℓ :=
  sum_digit_lt _ (fun t => by split_ifs <;> omega) ℓ

omit [Fact (1 < q)] in
theorem val_idDigits {ℓ : ℕ} (hq : 2 ^ ℓ < q) (id : Fin 256 → Bool) (j : Fin (256 / ℓ)) :
    ZMod.val (idDigits (q := q) ℓ id j) = idDigitNat ℓ id j :=
  ZMod.val_natCast_of_lt ((idDigitNat_lt ℓ id j).trans hq)

theorem testBit_idDigitNat {ℓ : ℕ} (id : Fin 256 → Bool) (j t : ℕ) (ht : t < ℓ)
    (hb : ℓ * j + t < 256) : (idDigitNat ℓ id j).testBit t = id ⟨ℓ * j + t, hb⟩ := by
  rw [Nat.testBit_eq_decide_div_mod_eq, idDigitNat, digit_sum (by norm_num) _
    (fun s => by split_ifs <;> omega), if_pos ht, dif_pos hb]
  cases id ⟨ℓ * j + t, hb⟩ <;> simp

omit [Fact (1 < q)] in
theorem idBits_idDigits {ℓ : ℕ} (hℓ : 0 < ℓ) (hℓ256 : ℓ ∣ 256) (hq : 2 ^ ℓ < q)
    (id : Fin 256 → Bool) : idBits ℓ (idDigits (q := q) ℓ id) = id := by
  funext b
  have hb : (b : ℕ) / ℓ < 256 / ℓ := Nat.div_lt_div_of_lt_of_dvd hℓ256 b.2
  rw [idBits, dif_pos hb, val_idDigits hq]
  have e : ℓ * ((b : ℕ) / ℓ) + (b : ℕ) % ℓ = b := Nat.div_add_mod _ _
  rw [testBit_idDigitNat id _ _ (Nat.mod_lt _ hℓ) (by rw [e]; exact b.2)]
  congr 1; ext; exact e

theorem idBits_inj {ℓ : ℕ} (hℓ : 0 < ℓ) (hℓ256 : ℓ ∣ 256) {a a' : Fin (256 / ℓ) → ZMod q}
    (ha : ∀ j, ZMod.val (a j) < 2 ^ ℓ) (ha' : ∀ j, ZMod.val (a' j) < 2 ^ ℓ)
    (h : idBits ℓ a = idBits ℓ a') : a = a' := by
  funext j
  refine ZMod.val_injective _ (Nat.eq_of_testBit_eq fun t => ?_)
  by_cases ht : t < ℓ
  · have hb : ℓ * j + t < 256 := by
      obtain ⟨c, hc⟩ := hℓ256
      have e : 256 / ℓ = c := by rw [hc, Nat.mul_div_cancel_left _ hℓ]
      have hj : (j : ℕ) < c := lt_of_lt_of_eq j.2 e
      calc ℓ * j + t < ℓ * j + ℓ := by omega
        _ = ℓ * (j + 1) := by ring
        _ ≤ ℓ * c := Nat.mul_le_mul_left _ hj
        _ = 256 := hc.symm
    have e := congrFun h ⟨ℓ * j + t, hb⟩
    have hdiv : (ℓ * j + t) / ℓ = j := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hℓ, Nat.div_eq_of_lt ht, zero_add]
    have hmod : (ℓ * j + t) % ℓ = t := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
    have hlt : (ℓ * j + t) / ℓ < 256 / ℓ := by rw [hdiv]; exact j.2
    simp only [idBits, dif_pos hlt] at e
    simp only [hdiv, hmod, Fin.eta] at e
    exact e
  · rw [Nat.testBit_lt_two_pow ((ha j).trans_le (Nat.pow_le_pow_right two_pos (by omega))),
      Nat.testBit_lt_two_pow ((ha' j).trans_le (Nat.pow_le_pow_right two_pos (by omega)))]

/-! ## Digit vectors -/

/-- Coefficient `j` of `f`, `0` from `d` on. -/
noncomputable def coefAt (f : Rq q d) (j : ℕ) : ZMod q := if hj : j < d then coefs f ⟨j, hj⟩ else 0

theorem ofDigits_coefAt {n : ℕ} {f : Rq q d} (hf : ∀ j : Fin d, n ≤ (j : ℕ) → coefs f j = 0) :
    ofDigits (fun j : Fin n => coefAt f j) = f := by
  refine ext_coefs fun j => ?_
  simp only [ofDigits, coefs_ofCoefs, coefAt]
  split_ifs with h1 h2
  · rfl
  · exact absurd j.2 h2
  · exact (hf j (by omega)).symm

theorem digits_ofDigits {ℓ n : ℕ} (v : Fin n → ZMod q) (hv : ∀ j, ZMod.val (v j) < 2 ^ ℓ) :
    Digits ℓ n (ofDigits (q := q) (d := d) v) := by
  intro j
  simp only [ofDigits, coefs_ofCoefs]
  split_ifs with hj
  · exact ⟨hv _, fun h' => absurd hj (by omega)⟩
  · simp only [ZMod.val_zero]; exact ⟨Nat.two_pow_pos ℓ, by simp⟩

theorem val_coefAt_lt {ℓ k : ℕ} {f : Rq q d} (hf : Digits ℓ k f) (j : ℕ) :
    ZMod.val (coefAt f j) < 2 ^ ℓ := by
  unfold coefAt; split_ifs with hj
  · exact (hf ⟨j, hj⟩).1
  · simp only [ZMod.val_zero]; exact Nat.two_pow_pos ℓ

/-! ## Sums over the entries of one asset -/

theorem sum_map_filter {α M : Type} [AddCommMonoid M] (l : List α) (P : α → Bool)
    (f : α → M) : ((l.filter P).map f).sum = (l.map fun p => if P p then f p else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases ha : P a <;> simp [ha, ih]

theorem digits_of_isBin {ℓ k : ℕ} (hℓ : 0 < ℓ) {f : Rq q d} (hf : IsBin k f) : Digits ℓ k f := by
  intro j
  refine ⟨?_, fun hj => (hf j).2 hj⟩
  by_cases hj : (j : ℕ) < k
  · rcases (hf j).1 hj with h0 | h1
    · rw [h0, ZMod.val_zero]; exact Nat.two_pow_pos ℓ
    · rw [h1, ZMod.val_one]; exact Nat.one_lt_two_pow (by omega)
  · rw [(hf j).2 (by omega), ZMod.val_zero]; exact Nat.two_pow_pos ℓ

/-! ## The relation -/

/-- An entry of `R^LU_CA`: digits of the amount, of the identifier, of the `m` blinders and of
the entry quotient. -/
abbrev EntryCA (q d m ℓ L' : ℕ) :=
  (Fin L' → ZMod q) × (Fin (256 / ℓ) → ZMod q) × (Fin m → Fin (d / ℓ) → ZMod q) ×
    (Fin (L' - 1) → ZMod q)

/-- `u_i + (T − β) ω_i` with its sign. -/
noncomputable def termCA {m ℓ L' : ℕ} (p : (Bool × (Fin h → ZMod q)) × EntryCA q d m ℓ L') :
    Rq q d :=
  if p.1.1 then -(ofDigits p.2.1 + (ζ - βR ℓ) * ofDigits p.2.2.2.2)
  else ofDigits p.2.1 + (ζ - βR ℓ) * ofDigits p.2.2.2.2

/-- `R^LU_CA` (`thm:ca-arithmetization`), over the entries `x.zip w`, `L' = L/ℓ`. -/
def RCALU (ν L m ℓ : ℕ) (pp : FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d P')
    (x : Stmt (Fin h → ZMod q)) (w : List (EntryCA q d m ℓ (L / ℓ))) : Prop :=
  x.length = w.length ∧ x.length ≤ ν ∧
  -- #1 opening check
  (∀ p ∈ x.zip w, p.1.2 = tcom pp.1 fun o => o.elim (bits ℓ (ofDigits p.2.1))
    (Sum.elim (fun k => idPoly (idBits ℓ p.2.2.1) k) fun k => bits ℓ (ofDigits (p.2.2.2.1 k)))) ∧
  -- #2 range check: every digit lies in `(β)`
  (∀ p ∈ x.zip w, (∀ j, ZMod.val (p.2.1 j) < 2 ^ ℓ) ∧ (∀ j, ZMod.val (p.2.2.1 j) < 2 ^ ℓ) ∧
    (∀ k j, ZMod.val (p.2.2.2.1 k j) < 2 ^ ℓ) ∧ ∀ j, ZMod.val (p.2.2.2.2 j) < 2 ^ ℓ) ∧
  -- #3 balance check of every asset
  ∀ a : Fin (256 / ℓ) → ZMod q, (((x.zip w).filter fun p => p.2.2.1 = a).map termCA).sum = 0

/-! ## The source relation and `lift` -/

/-- `R_CA` (`sec:definitions`) with `Com := TCom` (`caCom`), for at most `ν` entries. -/
def RCAν (ν L m : ℕ) (pp : FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d P')
    (x : Stmt (Fin h → ZMod q)) (w : Wit (Fin 256 → Bool) (Fin m → Rq q d)) : Prop :=
  x.length ≤ ν ∧ RCA (caCom h L m P') L pp x w

/-- Its honest pairs. -/
def RCAhν (ν L m : ℕ) (pp : FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d P')
    (x : Stmt (Fin h → ZMod q)) (w : Wit (Fin 256 → Bool) (Fin m → Rq q d)) : Prop :=
  x.length ≤ ν ∧ RCAh (caCom h L m P') L pp x w

theorem entries_eq' {Id Cm Rand : Type} (x : Stmt Cm) (w : Wit Id Rand) :
    entries x w = (x.zip w).map fun p => (p.1.1, p.2.1) := by
  rw [List.zip_eq_zipWith, List.map_zipWith]; rfl

/-- `lift`: the amounts `u_i(β)`, the identifiers `bits(a_i)` and the blinders `bits(ρ_i)`. -/
noncomputable def liftCA {m ℓ L' : ℕ} (w : List (EntryCA q d m ℓ L')) :
    Wit (Fin 256 → Bool) (Fin m → Rq q d) :=
  w.map fun p => (((evalZ (ofDigits (q := q) (d := d) p.1) (2 ^ ℓ)).toNat, idBits ℓ p.2.1),
    fun k => bits ℓ (ofDigits (p.2.2.1 k)))

/-! ## Soundness -/

theorem ca_sound {ν L m ℓ : ℕ} (hℓ : 0 < ℓ) (hℓL : ℓ ∣ L) (hℓd : ℓ ∣ d) (hL : L ≤ d)
    (hd : d ∣ 256) (hq : 2 * ν * (2 ^ ℓ) ^ 2 < q)
    (pp : FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d P') (x : Stmt (Fin h → ZMod q))
    (w : List (EntryCA q d m ℓ (L / ℓ))) (hw : RCALU ν L m ℓ pp x w) :
    RCAν ν L m pp x (liftCA w) := by
  obtain ⟨hlen, hν, h1, h2, h3⟩ := hw
  have hLL : ℓ * (L / ℓ) = L := Nat.mul_div_cancel' hℓL
  have hLd : L / ℓ ≤ d := (Nat.div_le_self _ _).trans hL
  have hℓ256 : ℓ ∣ 256 := hℓd.trans hd
  have hn : (x.zip w).length ≤ ν := by rw [List.length_zip, ← hlen, Nat.min_self]; exact hν
  have hq2 : ∀ p ∈ x.zip w, 2 * 2 ^ ℓ ≤ q + 1 := fun p hp => by
    have : 1 ≤ (x.zip w).length := List.length_pos_of_mem hp
    have := two_pow_le_q (ℓ := ℓ) (ν := ν) (by omega) hq
    omega
  have hdig : ∀ p ∈ x.zip w, Digits ℓ (L / ℓ) (ofDigits (q := q) (d := d) p.2.1) := fun p hp =>
    digits_ofDigits _ (h2 p hp).1
  refine ⟨hν, ?_, ?_⟩
  · unfold liftCA
    rw [List.forall₂_map_right_iff, List.forall₂_iff_zip]
    refine ⟨hlen, fun {e p} hp => ?_⟩
    have hd' := hdig (e, p) hp
    have hev := evalZ_lt_of_digits hLd hd' (hq2 _ hp)
    have h2L : ((2 ^ L : ℕ) : ℤ) = 2 ^ (ℓ * (L / ℓ)) := by rw [hLL]; norm_num
    have hv : Valid L ((evalZ (ofDigits (q := q) (d := d) p.1) (2 ^ ℓ)).toNat, idBits ℓ p.2.1) := by
      have : ((evalZ (ofDigits (q := q) (d := d) p.1) (2 ^ ℓ)).toNat : ℤ) < ((2 ^ L : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hev.1, h2L]; exact hev.2
      exact_mod_cast this
    refine ⟨hv, hv, ?_, fun k => isBin_bits ℓ _⟩
    simp only [caCom]
    have hq' : 2 ^ ℓ < q := by
      have := hq2 _ hp; have := Nat.one_lt_two_pow (n := ℓ) (by omega); omega
    have hb : bitPoly (q := q) (d := d) L (evalZ (ofDigits (q := q) (d := d) p.1) (2 ^ ℓ)).toNat =
        bits ℓ (ofDigits p.1) := by
      conv_rhs => rw [← digitPoly_evalZ hLd hd' (hq2 _ hp)]
      rw [bits_digitPoly hℓ hq', hLL]
    rw [hb]
    exact h1 (e, p) hp
  · intro ident
    rw [entries_eq', liftCA, List.zip_map_right, List.map_map, List.filter_map, List.map_map]
    by_cases hex : ∃ p ∈ x.zip w, idBits ℓ p.2.2.1 = ident
    · obtain ⟨p0, hp0, hid⟩ := hex
      -- the entries of asset `a`
      have hcongr : ∀ p ∈ x.zip w, idBits ℓ p.2.2.1 = ident ↔ p.2.2.1 = p0.2.2.1 := by
        intro p hp
        constructor
        · intro hpid
          exact idBits_inj hℓ hℓ256 (h2 p hp).2.1 (h2 p0 hp0).2.1 (hpid.trans hid.symm)
        · intro hpa; rw [hpa]; exact hid
      rw [List.filter_congr (q := fun p => decide (p.2.2.1 = p0.2.2.1)) fun p hp => by
        simp only [Function.comp_apply, Prod.map_snd, decide_eq_decide]; exact hcongr p hp]
      set F := (x.zip w).filter fun p => p.2.2.1 = p0.2.2.1 with hFdef
      have hmemF : ∀ i : Fin F.length, F[i.1] ∈ x.zip w := fun i =>
        List.mem_of_mem_filter (List.getElem_mem _)
      have h3F : ∑ i : Fin F.length, termCA F[i.1] = 0 := by
        rw [← sum_map_eq_sum_fin]; exact h3 p0.2.2.1
      have hbal := digit_balance_sound (ℓ := ℓ) (L' := L / ℓ) (fun i : Fin F.length => F[i.1].1.1)
        (fun i => ofDigits (q := q) (d := d) F[i.1].2.1)
        (fun i => ofDigits (q := q) (d := d) F[i.1].2.2.2.2)
        ((List.length_filter_le _ _).trans hn) hLd hq (fun i => hdig _ (hmemF i))
        (fun i => digits_ofDigits _ (h2 _ (hmemF i)).2.2.2) (by rw [signedSum]; exact h3F)
      rw [sum_map_eq_sum_fin, ← hbal]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := (evalZ_lt_of_digits hLd (hdig _ (hmemF i)) (hq2 _ (hmemF i))).1
      simp only [Function.comp_apply, Prod.map, _root_.id, signed, sgn, Int.toNat_of_nonneg this]
    · rw [List.filter_eq_nil_iff.mpr fun p hp hpid => hex ⟨p, hp, by simpa using hpid⟩]
      rfl

/-! ## `wit` -/

/-- The entries with the identifier of entry `i`. -/
def assetOf {m : ℕ} (E : List ((Bool × (Fin h → ZMod q)) × (Val (Fin 256 → Bool) × (Fin m → Rq q d))))
    (i : Fin E.length) : Finset (Fin E.length) :=
  Finset.univ.filter fun k => E[k.1].2.1.2 = E[i.1].2.1.2

/-- `wit`: per entry of `x.zip w`, the digits of the amount, of the identifier, of the blinders,
and of the entry quotient of `prop:limb-balance` (ii) for the entries of its asset. -/
noncomputable def witCA {m : ℕ} (ℓ L' : ℕ) (x : Stmt (Fin h → ZMod q))
    (w : Wit (Fin 256 → Bool) (Fin m → Rq q d)) : List (EntryCA q d m ℓ L') :=
  List.ofFn fun i : Fin (x.zip w).length =>
    (fun j : Fin L' => coefAt (digitPoly (q := q) (d := d) ℓ L' (x.zip w)[i.1].2.1.1) j,
      idDigits ℓ (x.zip w)[i.1].2.1.2,
      fun k (j : Fin (d / ℓ)) => coefAt (toDigits (q := q) (d := d) ℓ ((x.zip w)[i.1].2.2 k)) j,
      fun j : Fin (L' - 1) => coefAt (digitQuot (q := q) (d := d) ℓ L' (assetOf (x.zip w) i)
        (fun k => (x.zip w)[k.1].1.1) (fun k => (x.zip w)[k.1].2.1.1) i) j)

/-! ## Completeness -/

omit [NeZero d] [Fact (1 < q)] in
theorem sum_sgn_asset {m : ℕ} {x : Stmt (Fin h → ZMod q)} {w : Wit (Fin 256 → Bool) (Fin m → Rq q d)}
    (hb : Balanced (entries x w)) (i0 : Fin (x.zip w).length) :
    ∑ i ∈ assetOf (x.zip w) i0, sgn (x.zip w)[i.1].1.1 ((x.zip w)[i.1].2.1.1 : ℤ) = 0 := by
  have := hb (x.zip w)[i0.1].2.1.2
  rw [entries_eq', List.filter_map, List.map_map, sum_map_filter, sum_map_eq_sum_fin] at this
  rw [assetOf, Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
  simp only [Function.comp_apply, decide_eq_true_eq]
  split_ifs <;> simp [signed, sgn]

theorem ca_complete {ν L m ℓ : ℕ} (hℓ : 0 < ℓ) (hℓL : ℓ ∣ L) (hℓd : ℓ ∣ d) (hL : L ≤ d)
    (hd : d ∣ 256) (hq : 2 * ν * (2 ^ ℓ) ^ 2 < q)
    (pp : FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d P') (x : Stmt (Fin h → ZMod q))
    (w : Wit (Fin 256 → Bool) (Fin m → Rq q d)) (hw : RCAhν ν L m pp x w) :
    RCALU ν L m ℓ pp x (witCA ℓ (L / ℓ) x w) := by
  obtain ⟨hν, hF, hbal⟩ := hw
  have hLL : ℓ * (L / ℓ) = L := Nat.mul_div_cancel' hℓL
  have hLd : L / ℓ ≤ d := (Nat.div_le_self _ _).trans hL
  have hℓ256 : ℓ ∣ 256 := hℓd.trans hd
  have hdℓ : d / ℓ ≤ d := Nat.div_le_self _ _
  have hlenE : (x.zip w).length = x.length := by
    rw [List.length_zip, ← hF.length_eq, Nat.min_self]
  have hq2 : ∀ i : Fin (x.zip w).length, 2 ^ ℓ < q := fun i => by
    have := two_pow_le_q (ℓ := ℓ) (ν := ν) (by have := i.2; omega) hq
    have : 0 < 2 ^ ℓ := Nat.two_pow_pos ℓ
    omega
  have hE : ∀ i : Fin (x.zip w).length, Valid L (x.zip w)[i.1].2.1 ∧
      (x.zip w)[i.1].1.2 = tcom pp.1 (fun o => o.elim (bitPoly L (x.zip w)[i.1].2.1.1)
        (Sum.elim (fun k => idPoly (x.zip w)[i.1].2.1.2 k) (x.zip w)[i.1].2.2)) ∧
      ∀ k, IsBin d ((x.zip w)[i.1].2.2 k) := fun i => by
    obtain ⟨hv, _, hcm, hsupp⟩ := List.forall₂_zip hF (List.getElem_mem (l := x.zip w) i.2)
    exact ⟨hv, hcm, mem_support_χR hsupp⟩
  have hdp : ∀ i : Fin (x.zip w).length, ofDigits (fun j : Fin (L / ℓ) =>
      coefAt (digitPoly (q := q) (d := d) ℓ (L / ℓ) (x.zip w)[i.1].2.1.1) j) =
      digitPoly ℓ (L / ℓ) (x.zip w)[i.1].2.1.1 := fun i =>
    ofDigits_coefAt fun j hj => (digits_digitPoly (hq2 i) j).2 hj
  have hρ : ∀ i : Fin (x.zip w).length, ∀ k, ofDigits (fun j : Fin (d / ℓ) =>
      coefAt (toDigits (q := q) (d := d) ℓ ((x.zip w)[i.1].2.2 k)) j) =
      toDigits ℓ ((x.zip w)[i.1].2.2 k) := fun i k =>
    ofDigits_coefAt fun j hj => (digits_digitPoly (hq2 i) j).2 hj
  have hω : ∀ (S : Finset (Fin (x.zip w).length)) (i : Fin (x.zip w).length),
      ofDigits (fun j : Fin (L / ℓ - 1) => coefAt (digitQuot (q := q) (d := d) ℓ (L / ℓ) S
        (fun k => (x.zip w)[k.1].1.1) (fun k => (x.zip w)[k.1].2.1.1) i) j) =
      digitQuot ℓ (L / ℓ) S (fun k => (x.zip w)[k.1].1.1) (fun k => (x.zip w)[k.1].2.1.1) i :=
    fun S i => ofDigits_coefAt fun j hj => (isBin_digitQuot _ _ _ i j).2 hj
  refine ⟨?_, hν, ?_, ?_, ?_⟩
  · rw [witCA, List.length_ofFn, hlenE]
  · refine forall_mem_zip_ofFn x w _ fun i => ?_
    simp only
    rw [hdp i, bits_digitPoly hℓ (hq2 i), hLL, idBits_idDigits hℓ hℓ256 (hq2 i)]
    simp only [hρ i, bits_toDigits hℓ hℓd (hq2 i) ((hE i).2.2 _)]
    exact (hE i).2.1
  · refine forall_mem_zip_ofFn x w _ fun i => ?_
    refine ⟨fun j => val_coefAt_lt (digits_digitPoly (hq2 i)) j,
      fun j => by rw [val_idDigits (hq2 i)]; exact idDigitNat_lt _ _ _,
      fun k j => val_coefAt_lt (digits_digitPoly (hq2 i)) j,
      fun j => val_coefAt_lt (digits_of_isBin hℓ (isBin_digitQuot _ _ _ i)) j⟩
  · intro a
    rw [witCA, sum_map_filter, sum_map_zip_ofFn]
    simp only [decide_eq_true_eq]
    rw [← Finset.sum_filter]
    set Sa := Finset.univ.filter fun i : Fin (x.zip w).length =>
      idDigits (q := q) ℓ (x.zip w)[i.1].2.1.2 = a with hSa
    rcases Finset.eq_empty_or_nonempty Sa with hS | ⟨i0, hi0⟩
    · rw [hS, Finset.sum_empty]
    · have hid : ∀ i ∈ Sa, (x.zip w)[i.1].2.1.2 = (x.zip w)[i0.1].2.1.2 := fun i hi => by
        have e1 := (Finset.mem_filter.mp hi).2
        have e2 := (Finset.mem_filter.mp hi0).2
        rw [← idBits_idDigits (q := q) hℓ hℓ256 (hq2 i) (x.zip w)[i.1].2.1.2,
          ← idBits_idDigits (q := q) hℓ hℓ256 (hq2 i0) (x.zip w)[i0.1].2.1.2, e1, e2]
      have hSeq : Sa = assetOf (x.zip w) i0 := by
        ext k
        simp only [hSa, assetOf, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hk; exact hid k (by simpa [hSa] using hk)
        · intro hk; rw [hk]; exact (Finset.mem_filter.mp hi0).2
      have hasset : ∀ i ∈ Sa, assetOf (x.zip w) i = assetOf (x.zip w) i0 := fun i hi => by
        ext k; simp only [assetOf, Finset.mem_filter, Finset.mem_univ, true_and, hid i hi]
      have hdc := digit_balance_complete (q := q) (d := d) (ℓ := ℓ) hLd (assetOf (x.zip w) i0)
        (fun k => (x.zip w)[k.1].1.1) (fun k => (x.zip w)[k.1].2.1.1)
        (fun i _ => by rw [hLL]; exact (hE i).1) (sum_sgn_asset hbal i0)
      rw [← hdc, hSeq]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ∈ Sa := hSeq ▸ hi
      simp only [termCA, hdp i, hω, hasset i hi']

/-! ## `thm:ca-arithmetization` -/

/-- **`thm:ca-arithmetization`**: `(map, wit, lift)` is an arithmetization of `R_CA` (with `TCom`,
at most `ν` entries) into `R^LU_CA`, for `β = 2^ℓ`, `ℓ ≥ 1`, `ℓ ∣ L`, `ℓ ∣ d`, `L ≤ d`, `d ∣ 256`
and `q > 2νβ²`. -/
noncomputable def caArith {ν L m ℓ : ℕ} (hℓ : 0 < ℓ) (hℓL : ℓ ∣ L) (hℓd : ℓ ∣ d) (hL : L ≤ d)
    (hd : d ∣ 256) (hq : 2 * ν * (2 ^ ℓ) ^ 2 < q) :
    Arithmetization (RCAν (q := q) (d := d) (h := h) (P' := P') ν L m) (RCAhν ν L m)
      (RCALU ν L m ℓ) (RCALU ν L m ℓ) where
  map _ x := x
  wit _ x w := witCA ℓ (L / ℓ) x w
  lift _ _ w := liftCA w
  complete pp x w hw := ca_complete hℓ hℓL hℓd hL hd hq pp x w hw
  sound pp x w hw := ca_sound hℓ hℓL hℓd hL hd hq pp x w hw

/-! ## Side conditions of `lemma:arith-composition` -/

theorem rcah_rca {ν L m : ℕ} (pp : FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d P')
    (x : Stmt (Fin h → ZMod q)) (w : Wit (Fin 256 → Bool) (Fin m → Rq q d))
    (hw : RCAhν ν L m pp x w) : RCAν ν L m pp x w :=
  ⟨hw.1, hw.2.rca⟩

theorem rca_rcah {ν L m : ℕ} (pp : FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d P')
    (x : Stmt (Fin h → ZMod q)) (w : Wit (Fin 256 → Bool) (Fin m → Rq q d))
    (hw : RCAν ν L m pp x w) : RCAhν ν L m pp x w :=
  ⟨hw.1, hw.2.1.imp fun _ _ ho => ⟨ho.1, ho.2.1, ho.2.2.1, mem_support_χR_of ho.2.2.2⟩, hw.2.2⟩

end CALLA.Arith
