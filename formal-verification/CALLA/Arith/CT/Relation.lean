import CALLA.Arith.CT.Props
import CALLA.Arith.TComFull
import CALLA.Core.Scheme
import CALLA.Core.Composition

/-! # The arithmetization of `R_CT` without lookups, into `(R'_CT(1), R'_CT(γ))`

* `RCT ν L m`, `RCTh ν L m`: `sec:definitions` with `Com := TCom` (`ctCom`), as `R_CA` over a
  one-element identifier type, for at most `ν` entries (the paper's "over `ν` inputs and outputs").
* `RCT' ν L m γ`: `R'_CT(γ)` with its seven constraints, stated over the entries
  `x.zip w.1 = ((σ_i, cm_i), (u_i, ρ_i))_i` and the quotient `ω = w.2`.
* `ctArith`: the arithmetization of `R_CT` without lookups, for `γ ≥ 1`, `L ≤ d`, `m ≥ 1`,
  `q > γ²νmd + γνmd` and `q > 3γν√L + ν`. `m ≥ 1` gives `md ≥ L`, so the first condition
  implies the bit range check for the amounts. -/

open CALLA.LNP22

namespace CALLA.Arith

variable {q d : ℕ} [NeZero d] [Fact (1 < q)] {h : ℕ} {P' : Type}

/-! ## Lists of entries as finite families -/

theorem sum_map_eq_sum_fin {α M : Type} [AddCommMonoid M] (l : List α) (f : α → M) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i.1] :=
  (Fin.sum_univ_fun_getElem l f).symm

theorem ct_list_sum (l : List (Rq q d)) : ct l.sum = (l.map ct).sum := by
  induction l with
  | nil => simp [ct_eq]
  | cons a l ih => simp [List.sum_cons, ← ih, ct_eq]

theorem forall_mem_iff_getElem {α : Type} {l : List α} {P : α → Prop} :
    (∀ a ∈ l, P a) ↔ ∀ i : Fin l.length, P l[i.1] := by
  constructor
  · intro hP i; exact hP _ (List.getElem_mem _)
  · intro hP a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact hP ⟨i, hi⟩

/-! ## The relations -/

/-- `R_CT` (`sec:definitions`) with `Com := TCom`, for at most `ν` entries. -/
def RCT (ν L m : ℕ) (pp : FPP q h (Option (Fin m)) d P') (x : Stmt (Fin h → ZMod q))
    (w : Wit Unit (Fin m → Rq q d)) : Prop :=
  x.length ≤ ν ∧ RCA (ctCom h L m P') L pp x w

/-- Its honest pairs (blinders in the support of `χ`). -/
def RCTh (ν L m : ℕ) (pp : FPP q h (Option (Fin m)) d P') (x : Stmt (Fin h → ZMod q))
    (w : Wit Unit (Fin m → Rq q d)) : Prop :=
  x.length ≤ ν ∧ RCAh (ctCom h L m P') L pp x w

/-- Witnesses of `R'_CT(γ)`: the entries `(u_i, ρ_i)` and the quotient `ω`. -/
abbrev WitCT' (q d m : ℕ) := List (Rq q d × (Fin m → Rq q d)) × Rq q d

/-- `R'_CT(γ)`, over the entries `x.zip w.1 = ((σ_i, cm_i),
(u_i, ρ_i))`. -/
def RCT' (ν L m : ℕ) (γ : ℝ) (pp : FPP q h (Option (Fin m)) d P') (x : Stmt (Fin h → ZMod q))
    (w : WitCT' q d m) : Prop :=
  x.length = w.1.length ∧ x.length ≤ ν ∧
  -- #1 opening check
  (∀ p ∈ x.zip w.1, p.1.2 = tcom pp.1 fun o => o.elim p.2.1 p.2.2) ∧
  -- #2 range check
  ct (((x.zip w.1).map fun p => star p.2.1 * (p.2.1 - gad L)).sum) = 0 ∧
  -- #3 valid blinders
  ct (((x.zip w.1).map fun p => ∑ k, star (p.2.2 k) * (p.2.2 k - gad d)).sum) = 0 ∧
  -- #4 balance check
  ((x.zip w.1).map fun p => if p.1.1 then -p.2.1 else p.2.1).sum = (ζ - 2) * w.2 ∧
  coefs w.2 top = 0 ∧
  -- #5 amount bounds
  Real.sqrt (((x.zip w.1).map fun p => ∑ j, (lift p.2.1 j : ℝ) ^ 2).sum) ≤
    γ * Real.sqrt (ν * L) ∧
  -- #6 blinder bounds
  Real.sqrt (((x.zip w.1).map fun p => ∑ k, ∑ j, (lift (p.2.2 k) j : ℝ) ^ 2).sum) ≤
    γ * Real.sqrt (ν * m * d) ∧
  -- #7 quotient bound
  Real.sqrt (∑ j, (lift w.2 j : ℝ) ^ 2) ≤ γ * ν * Real.sqrt L

/-- The empty transaction is in `R_CT` (a sanity check that the relation is not empty). -/
theorem rct_nil {ν L m : ℕ} (pp : FPP q h (Option (Fin m)) d P') : RCT ν L m pp [] [] :=
  ⟨Nat.zero_le _, List.Forall₂.nil, fun _ => by simp [entries]⟩

/-! ## `wit` and `lift` -/

/-- An honest entry with its amount replaced by its bit polynomial. -/
noncomputable def bitEntry {m : ℕ} (L : ℕ) (o : Val Unit × (Fin m → Rq q d)) :
    Rq q d × (Fin m → Rq q d) :=
  (bitPoly L o.1.1, o.2)

/-- `wit`: bit polynomials of the amounts, the blinders, and the quotient. -/
noncomputable def witCT {m : ℕ} (L : ℕ) (x : Stmt (Fin h → ZMod q)) (w : Wit Unit (Fin m → Rq q d)) :
    WitCT' q d m :=
  (w.map (bitEntry L),
    quotPoly (fun i : Fin (x.zip (w.map (bitEntry L))).length => (x.zip (w.map (bitEntry L)))[i.1].1.1)
      (fun i => (x.zip (w.map (bitEntry L)))[i.1].2.1))

/-- `lift`: the amounts `u_i(2)` and the blinders. -/
noncomputable def liftCT {m : ℕ} (w : WitCT' q d m) : Wit Unit (Fin m → Rq q d) :=
  w.1.map fun o => (((evalZ o.1 2).toNat, ()), o.2)

/-! ## Helpers -/

theorem sum_zipWith_congr {α β M : Type} [AddCommMonoid M] {R : α → β → Prop} {x : List α}
    {w : List β} (hF : List.Forall₂ R x w) {f g : α → β → M} (hfg : ∀ a b, R a b → f a b = g a b) :
    (List.zipWith f x w).sum = (List.zipWith g x w).sum := by
  induction hF with
  | nil => rfl
  | cons hab _ ih => simp [List.zipWith_cons_cons, hfg _ _ hab, ih]

theorem sq_lift_le_one_of_isBin {k : ℕ} {f : Rq q d} (hf : IsBin k f) (j : Fin d) :
    (lift f j : ℝ) ^ 2 ≤ 1 := by
  rw [lift_of_isBin hf j]; split_ifs <;> norm_num

theorem sum_sq_lift_le_of_isBin {k : ℕ} (hk : k ≤ d) {f : Rq q d} (hf : IsBin k f) :
    ∑ j, (lift f j : ℝ) ^ 2 ≤ k := by
  have h0 : ∀ j : Fin d, k ≤ (j : ℕ) → (lift f j : ℝ) ^ 2 = 0 := fun j hj => by
    rw [(lift_eq_zero_iff f j).mpr ((hf j).2 hj)]; simp
  calc ∑ j, (lift f j : ℝ) ^ 2 ≤ ∑ j : Fin d, (if (j : ℕ) < k then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun j _ => by
          split_ifs with h
          · exact sq_lift_le_one_of_isBin hf j
          · rw [h0 j (by omega)]
    _ = k := sum_ite_lt_fin hk

/-! ## Completeness -/

theorem ct_complete {ν L m : ℕ} (hL : L ≤ d) (hq : 2 * ν < q) (pp : FPP q h (Option (Fin m)) d P')
    (x : Stmt (Fin h → ZMod q)) (w : Wit Unit (Fin m → Rq q d)) (hw : RCTh ν L m pp x w) :
    RCT' ν L m 1 pp x (witCT L x w) := by
  obtain ⟨hν, hF, hbal⟩ := hw
  unfold witCT RCT'
  dsimp only
  have hlen : x.length = (w.map (bitEntry L)).length := by
    rw [List.length_map]; exact hF.length_eq
  -- per-entry facts
  have hE : ∀ p ∈ x.zip (w.map (bitEntry (q := q) (d := d) L)), IsBin L p.2.1 ∧
      (∀ k, IsBin d (p.2.2 k)) ∧ p.1.2 = tcom pp.1 (fun o => o.elim p.2.1 p.2.2) := by
    intro p hp
    rw [List.zip_map_right, List.mem_map] at hp
    obtain ⟨⟨e, o⟩, hp0, rfl⟩ := hp
    obtain ⟨_, _, hcm, hsupp⟩ := List.forall₂_zip hF hp0
    exact ⟨isBin_bitPoly, mem_support_χR hsupp, hcm⟩
  have hn : (x.zip (w.map (bitEntry (q := q) (d := d) L))).length ≤ ν := by
    rw [List.length_zip, ← hlen, Nat.min_self]; exact hν
  -- the balance
  have hsum : ∑ i : Fin (x.zip (w.map (bitEntry (q := q) (d := d) L))).length,
      sgn (x.zip (w.map (bitEntry L)))[i.1].1.1 (evalZ (x.zip (w.map (bitEntry L)))[i.1].2.1 2) =
        0 := by
    rw [← sum_map_eq_sum_fin (x.zip (w.map (bitEntry L))) fun p => sgn p.1.1 (evalZ p.2.1 2),
      List.zip_map_right, List.map_map, List.zip_eq_zipWith, List.map_zipWith]
    have hb := hbal ()
    rw [List.filter_eq_self.mpr (fun _ _ => by simp), entries, List.map_zipWith] at hb
    rw [← hb]
    refine sum_zipWith_congr hF fun e o ho => ?_
    simp only [Function.comp_apply, Prod.map, id, bitEntry, signed, sgn, evalZ_bitPoly hL ho.1]
  have hbc := balance_complete
    (fun i : Fin (x.zip (w.map (bitEntry L))).length => (x.zip (w.map (bitEntry L)))[i.1].1.1)
    (fun i => (x.zip (w.map (bitEntry L)))[i.1].2.1) hL
    (fun i => (hE _ (List.getElem_mem _)).1) (by omega) hsum
  refine ⟨hlen, hν, fun p hp => (hE p hp).2.2, ?_, ?_, ?_, hbc.2.1, ?_, ?_, ?_⟩
  · rw [ct_list_sum, List.map_map]
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    simp only [Function.comp_apply, ct_enc, (encZ_eq_zero_iff L _).mpr (hE p hp).1, Int.cast_zero]
  · rw [ct_list_sum, List.map_map]
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    simp only [Function.comp_apply]
    rw [show ct (∑ k, star (p.2.2 k) * (p.2.2 k - gad d)) =
      ∑ k, ct (star (p.2.2 k) * (p.2.2 k - gad d)) from (negacyclic q d).ct_sum _ _]
    exact Finset.sum_eq_zero fun k _ => by
      rw [ct_enc, (encZ_eq_zero_iff d _).mpr ((hE p hp).2.1 k), Int.cast_zero]
  · have := hbc.1
    rw [signedSum] at this
    rw [sum_map_eq_sum_fin]
    exact this
  · rw [one_mul]
    refine Real.sqrt_le_sqrt ((List.sum_le_card_nsmul _ (L : ℝ) fun a ha => ?_).trans ?_)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      exact sum_sq_lift_le_of_isBin hL (hE p hp).1
    · rw [List.length_map, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  · rw [one_mul]
    refine Real.sqrt_le_sqrt ((List.sum_le_card_nsmul _ ((m : ℝ) * d) fun a ha => ?_).trans ?_)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      calc ∑ k, ∑ j, (lift (p.2.2 k) j : ℝ) ^ 2 ≤ ∑ _k : Fin m, (d : ℝ) :=
            Finset.sum_le_sum fun k _ => sum_sq_lift_le_of_isBin le_rfl ((hE p hp).2.1 k)
        _ = m * d := by simp
    · rw [List.length_map, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  · calc _ ≤ (x.zip (w.map (bitEntry L))).length * Real.sqrt L := hbc.2.2
      _ ≤ 1 * ν * Real.sqrt L := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (Real.sqrt_nonneg _)

/-! ## Soundness -/

theorem ct_sound {ν L m : ℕ} {γ : ℝ} (hγ : 1 ≤ γ) (hL : L ≤ d) (hm : 1 ≤ m)
    (hq₁ : γ ^ 2 * ν * m * d + γ * ν * m * d < q) (hq₂ : 3 * (γ * ν * Real.sqrt L) + ν < q)
    (pp : FPP q h (Option (Fin m)) d P') (x : Stmt (Fin h → ZMod q)) (w : WitCT' q d m)
    (hw : RCT' ν L m γ pp x w) : RCT ν L m pp x (liftCT w) := by
  obtain ⟨hlen, hν, h1, h2, h3, h4, h4', h5, h6, h7⟩ := hw
  have hn : (x.zip w.1).length ≤ ν := by rw [List.length_zip, ← hlen, Nat.min_self]; exact hν
  have hγ0 : 0 ≤ γ := by linarith
  -- the bit range check for the amounts: `m ≥ 1` gives `L ≤ md`
  have hqL : γ ^ 2 * ν * L + γ * ν * L < q := by
    have hLmd : (L : ℝ) ≤ m * d := by
      have : L ≤ m * d := le_trans hL (Nat.le_mul_of_pos_left d hm)
      exact_mod_cast this
    have e1 := mul_le_mul_of_nonneg_left hLmd (by positivity : (0 : ℝ) ≤ γ ^ 2 * ν)
    have e2 := mul_le_mul_of_nonneg_left hLmd (by positivity : (0 : ℝ) ≤ γ * ν)
    nlinarith
  rw [sum_map_eq_sum_fin] at h2 h3 h5 h6
  have hbinU : ∀ i : Fin (x.zip w.1).length, IsBin L (x.zip w.1)[i.1].2.1 :=
    isBin_of_range (fun i : Fin (x.zip w.1).length => (x.zip w.1)[i.1].2.1)
      (by rw [Fintype.card_fin]; exact hn) hγ0 hL h2 h5 hqL
  -- the bit range check for the `νm` blinder polynomials, with `d` in place of `L`
  have hbinR : ∀ p : Fin (x.zip w.1).length × Fin m, IsBin d ((x.zip w.1)[p.1.1].2.2 p.2) := by
    have hcard : Fintype.card (Fin (x.zip w.1).length × Fin m) ≤ ν * m := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_le_mul_right m hn
    refine isBin_of_range (ν := ν * m) (fun p : Fin (x.zip w.1).length × Fin m =>
      (x.zip w.1)[p.1.1].2.2 p.2) hcard hγ0 le_rfl ?_ ?_ ?_
    · rw [Fintype.sum_prod_type]; exact h3
    · rw [Fintype.sum_prod_type]; push_cast; exact h6
    · push_cast; linarith
  -- the bit balance check
  have hsig : signedSum (fun i : Fin (x.zip w.1).length => (x.zip w.1)[i.1].1.1)
      (fun i => (x.zip w.1)[i.1].2.1) = (ζ - 2) * w.2 := by
    rw [signedSum, ← sum_map_eq_sum_fin (x.zip w.1) (fun p => if p.1.1 then -p.2.1 else p.2.1)]
    exact h4
  have hbal := balance (fun i : Fin (x.zip w.1).length => (x.zip w.1)[i.1].1.1)
    (fun i => (x.zip w.1)[i.1].2.1) w.2 hn hbinU hsig h4' h7 hq₂
  have hall : ∀ p ∈ x.zip w.1, IsBin L p.2.1 ∧ ∀ k, IsBin d (p.2.2 k) := by
    rw [forall_mem_iff_getElem]
    exact fun i => ⟨hbinU i, fun k => hbinR (i, k)⟩
  refine ⟨hν, ?_, ?_⟩
  · unfold liftCT
    rw [List.forall₂_map_right_iff, List.forall₂_iff_zip]
    refine ⟨hlen, fun {e o} hp => ?_⟩
    obtain ⟨hbu, hbr⟩ := hall (e, o) hp
    have hev := evalZ_lt_of_isBin hL hbu
    have hv : Valid L ((evalZ o.1 2).toNat, ()) := by
      have : ((evalZ o.1 2).toNat : ℤ) < ((2 ^ L : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hev.1]; exact_mod_cast hev.2
      exact_mod_cast this
    refine ⟨hv, hv, ?_, hbr⟩
    simp only [ctCom]
    rw [bitPoly_evalZ hL hbu]
    exact h1 (e, o) hp
  · intro id
    rw [List.filter_eq_self.mpr (fun _ _ => by simp), entries, liftCT, List.map_zipWith,
      List.zipWith_map_right]
    rw [← sum_map_eq_sum_fin (x.zip w.1) fun p => sgn p.1.1 (evalZ p.2.1 2), List.zip_eq_zipWith,
      List.map_zipWith] at hbal
    rw [← hbal]
    have hF2 : List.Forall₂ (fun (_ : Bool × (Fin h → ZMod q)) (o : Rq q d × (Fin m → Rq q d)) =>
        IsBin L o.1) x w.1 :=
      List.forall₂_iff_zip.mpr ⟨hlen, fun {a b} hp => (hall (a, b) hp).1⟩
    exact sum_zipWith_congr hF2 fun e o ho => by
      have := (evalZ_lt_of_isBin hL ho).1
      simp only [signed, sgn, Int.toNat_of_nonneg this]

/-! ## The arithmetization of `R_CT` without lookups -/

omit [Fact (1 < q)] in
theorem two_mul_lt_of_hq₁ {ν m : ℕ} {γ : ℝ} (hγ : 1 ≤ γ) (hm : 1 ≤ m)
    (hq₁ : γ ^ 2 * ν * m * d + γ * ν * m * d < q) : 2 * ν < q := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmd : (1 : ℝ) ≤ m * d := by nlinarith
  have hγ2 : (1 : ℝ) ≤ γ ^ 2 := by nlinarith
  have hν : (0 : ℝ) ≤ ν := by positivity
  have e1 : (ν : ℝ) ≤ γ ^ 2 * ν * m * d := by
    have : (1 : ℝ) ≤ γ ^ 2 * (m * d) := by nlinarith
    nlinarith
  have e2 : (ν : ℝ) ≤ γ * ν * m * d := by
    have : (1 : ℝ) ≤ γ * (m * d) := by nlinarith
    nlinarith
  exact_mod_cast (show (2 * ν : ℝ) < q by linarith)

/-- **The arithmetization of `R_CT` without lookups**: `(map, wit, lift)` is an arithmetization of
`R_CT` (with `TCom`,
at most `ν` entries) into `(R'_CT(1), R'_CT(γ))`, for `γ ≥ 1`, `L ≤ d`, `m ≥ 1`,
`q > γ²νmd + γνmd` and `q > 3γν√L + ν`. -/
noncomputable def ctArith {ν L m : ℕ} {γ : ℝ} (hγ : 1 ≤ γ) (hL : L ≤ d) (hm : 1 ≤ m)
    (hq₁ : γ ^ 2 * ν * m * d + γ * ν * m * d < q) (hq₂ : 3 * (γ * ν * Real.sqrt L) + ν < q) :
    Arithmetization (RCT (q := q) (d := d) (h := h) (P' := P') ν L m) (RCTh ν L m)
      (RCT' ν L m γ) (RCT' ν L m 1) where
  map _ x := x
  wit _ x w := witCT L x w
  lift _ _ w := liftCT w
  complete pp x w hw := ct_complete hL (two_mul_lt_of_hq₁ hγ hm hq₁) pp x w hw
  sound pp x w hw := ct_sound hγ hL hm hq₁ hq₂ pp x w hw

/-! ## Side conditions of `lemma:arith-composition` -/

/-- Honest pairs of `R_CT` are pairs of `R_CT` (`compose`'s `hsub`). -/
theorem rcth_rct {ν L m : ℕ} (pp : FPP q h (Option (Fin m)) d P') (x : Stmt (Fin h → ZMod q))
    (w : Wit Unit (Fin m → Rq q d)) (hw : RCTh ν L m pp x w) : RCT ν L m pp x w :=
  ⟨hw.1, hw.2.rca⟩

/-- Conversely, every pair of `R_CT` is honest (`χ̄ = supp χ`). -/
theorem rct_rcth {ν L m : ℕ} (pp : FPP q h (Option (Fin m)) d P') (x : Stmt (Fin h → ZMod q))
    (w : Wit Unit (Fin m → Rq q d)) (hw : RCT ν L m pp x w) : RCTh ν L m pp x w :=
  ⟨hw.1, hw.2.1.imp fun _ _ ho => ⟨ho.1, ho.2.1, ho.2.2.1, mem_support_χR_of ho.2.2.2⟩, hw.2.2⟩

/-- `R'_CT(1) ⊆ R'_CT(γ)` for `γ ≥ 1` (the `Rh_sub` of an argument for `R'_CT`). -/
theorem rct'_mono {ν L m : ℕ} {γ : ℝ} (hγ : 1 ≤ γ) (pp : FPP q h (Option (Fin m)) d P')
    (x : Stmt (Fin h → ZMod q)) (w : WitCT' q d m) (hw : RCT' ν L m 1 pp x w) :
    RCT' ν L m γ pp x w := by
  obtain ⟨a, b, c, e, f, g, g', h5, h6, h7⟩ := hw
  refine ⟨a, b, c, e, f, g, g', ?_, ?_, ?_⟩
  · exact h5.trans (by nlinarith [Real.sqrt_nonneg ((ν : ℝ) * L)])
  · exact h6.trans (by nlinarith [Real.sqrt_nonneg ((ν : ℝ) * m * d)])
  · refine h7.trans ?_
    have : (0 : ℝ) ≤ ν * Real.sqrt L := by positivity
    nlinarith

end CALLA.Arith
