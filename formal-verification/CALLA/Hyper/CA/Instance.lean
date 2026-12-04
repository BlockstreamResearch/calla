import CALLA.Hyper.CA.Matrix
import CALLA.Hyper.CT.Instance
import CALLA.Arith.CA.Relation

/-! # `R^LU_CA`'s opening and range checks as an `R_LU` statement (`subsec:ca-protocol`)

* The LNP22 short witness holds, per entry `i`, the amount `u_i` (slot `0`), the quotient `ω_i`
  (slot `1`), the `256/d` identifier blocks (slots `2 + b`) and the `m` blinder blocks
  (slots `2 + 256/d + k`) as ring elements whose low coefficients are the digits (`encodeCA`,
  `decodeCA`). There is no degree check: every constraint reads only the digits.
* `caLUStmt`: no LNP22 constraint, `Π` the digits (`projCA`), the table `(β)`, and `h n` table sums
  `phiCA` for the opening rows, whose TCom inputs are the amount bits (`none`), the identifier
  blocks (`some (inl b)`) and the blinders (`some (inr k)`). -/

namespace CALLA.Hyper

open CALLA.Arith LNP22 Finset

variable {q d : ℕ} [NeZero d] [Fact q.Prime] {h : ℕ}

/-! ## The CA short witness -/

section Witness

variable {n m : ℕ}

/-- The number of short witness elements: `2 + 256/d + m` per entry. -/
def mWCA (n m d : ℕ) : ℕ := n * (2 + 256 / d + m)

/-- Slot `j` of entry `i` (`0` out of range). -/
noncomputable def slotAt (xW : Fin (mWCA n m d) → Rq q d) (i j : ℕ) : Rq q d :=
  if hij : i < n ∧ j < 2 + 256 / d + m then xW (finProdFinEquiv (⟨i, hij.1⟩, ⟨j, hij.2⟩)) else 0

/-- `lift`: the digits of the `n` entries, read from the slots. -/
noncomputable def decodeCA (n m ℓ L' : ℕ) (xW : Fin (mWCA n m d) → Rq q d) :
    List (EntryCA q d m ℓ L') :=
  List.ofFn fun i : Fin n =>
    (fun k => coefAt (slotAt xW i 0) k,
     fun k => coefAt (slotAt xW i (2 + (k : ℕ) / (d / ℓ))) ((k : ℕ) % (d / ℓ)),
     fun j c => coefAt (slotAt xW i (2 + 256 / d + j)) c,
     fun k => coefAt (slotAt xW i 1) k)

/-- `wit`: the digits laid out in the slots. -/
noncomputable def encodeCA (n m ℓ L' : ℕ) (w : List (EntryCA q d m ℓ L')) :
    Fin (mWCA n m d) → Rq q d := fun t =>
  let p := finProdFinEquiv.symm t
  let e := w.getD p.1 0
  if (p.2 : ℕ) = 0 then ofDigits e.1
  else if (p.2 : ℕ) = 1 then ofDigits e.2.2.2
  else if (p.2 : ℕ) < 2 + 256 / d then
    ofDigits fun c : Fin (d / ℓ) =>
      if hk : ((p.2 : ℕ) - 2) * (d / ℓ) + c < 256 / ℓ then e.2.1 ⟨_, hk⟩ else 0
  else if hk : (p.2 : ℕ) - (2 + 256 / d) < m then ofDigits (e.2.2.1 ⟨_, hk⟩) else 0

theorem coefAt_ofDigits {k : ℕ} (v : Fin k → ZMod q) (j : Fin k) (hk : k ≤ d) :
    coefAt (ofDigits (d := d) v) j = v j := by
  rw [coefAt, dif_pos (lt_of_lt_of_le j.2 hk), ofDigits, coefs_ofCoefs]
  simp

omit [NeZero d] [Fact q.Prime] in
/-- `256/ℓ = (256/d)·(d/ℓ)`. -/
theorem id_split {ℓ : ℕ} (hℓd : ℓ ∣ d) (hd : d ∣ 256) (hd0 : 0 < d) :
    256 / ℓ = (256 / d) * (d / ℓ) := by
  obtain ⟨a, ha⟩ := hd
  obtain ⟨b, hb⟩ := hℓd
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero (by rintro rfl; simp at hb; omega)
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hb; omega)
  rw [ha, hb, Nat.mul_div_cancel_left _ (by omega : 0 < ℓ * b), mul_assoc,
    Nat.mul_div_cancel_left _ hℓ, Nat.mul_div_cancel_left _ hℓ, mul_comm]

theorem slotAt_encodeCA {ℓ L' : ℕ} (w : List (EntryCA q d m ℓ L')) (i : Fin n) {j : ℕ}
    (hj : j < 2 + 256 / d + m) :
    slotAt (encodeCA n m ℓ L' w) i j =
      encodeCA n m ℓ L' w (finProdFinEquiv (i, ⟨j, hj⟩)) := by
  rw [slotAt, dif_pos ⟨i.2, hj⟩]

theorem decodeCA_encodeCA {ℓ L' : ℕ} (hℓd : ℓ ∣ d) (hd : d ∣ 256) (hL' : L' ≤ d)
    (w : List (EntryCA q d m ℓ L')) (hw : w.length = n) :
    decodeCA n m ℓ L' (encodeCA n m ℓ L' w) = w := by
  have hd0 : 0 < d := NeZero.pos d
  have hdℓ : d / ℓ ≤ d := Nat.div_le_self _ _
  have hdℓ0 : 0 < d / ℓ := Nat.div_pos (Nat.le_of_dvd hd0 hℓd)
    (Nat.pos_of_dvd_of_pos hℓd hd0 |> fun h => by
      rcases Nat.eq_zero_or_pos ℓ with h0 | h0
      · subst h0; simp at hℓd; omega
      · exact h0)
  have hsplit := id_split hℓd hd hd0
  have hnb0 := Nat.zero_le (256 / d)
  have hid0 := Nat.zero_le (256 / ℓ)
  apply List.ext_getElem (by simp [decodeCA, hw])
  intro i h1 h2
  have hi : i < n := by simpa [decodeCA] using h1
  set e := w[i]
  have he : w.getD i 0 = e := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
  simp only [decodeCA, List.getElem_ofFn]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext k
    simp only
    rw [slotAt_encodeCA w ⟨i, hi⟩ (j := 0) (by omega)]
    simp only [encodeCA, Equiv.symm_apply_apply, Fin.val_mk, he, ↓reduceIte]
    exact coefAt_ofDigits _ k (by omega)
  · funext k
    simp only
    have hk : (k : ℕ) / (d / ℓ) < 256 / d := by
      rw [Nat.div_lt_iff_lt_mul hdℓ0, ← hsplit]; exact k.2
    have hc : (k : ℕ) % (d / ℓ) < d / ℓ := Nat.mod_lt _ hdℓ0
    have hk' : (k : ℕ) / (d / ℓ) * (d / ℓ) + (k : ℕ) % (d / ℓ) = k := Nat.div_add_mod' _ _
    generalize (k : ℕ) / (d / ℓ) = t at hk hk' ⊢
    rw [slotAt_encodeCA w ⟨i, hi⟩ (j := 2 + t) (by omega)]
    simp only [encodeCA, Equiv.symm_apply_apply, Fin.val_mk, he]
    rw [if_neg (show ¬ (2 + t = 0) by omega), if_neg (show ¬ (2 + t = 1) by omega),
      if_pos (show 2 + t < 2 + 256 / d by omega)]
    rw [show ((k : ℕ) % (d / ℓ)) = ((⟨_, hc⟩ : Fin (d / ℓ)) : ℕ) from rfl,
      coefAt_ofDigits _ _ hdℓ]
    simp only [Nat.add_sub_cancel_left]
    rw [dif_pos (by rw [hk']; exact k.2)]
    exact congrArg e.2.1 (Fin.ext hk')
  · funext j c
    simp only
    rw [slotAt_encodeCA w ⟨i, hi⟩ (j := 2 + 256 / d + j) (by omega)]
    simp only [encodeCA, Equiv.symm_apply_apply, Fin.val_mk, he]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), dif_pos (by omega),
      coefAt_ofDigits _ c hdℓ]
    exact congrFun (congrArg e.2.2.1 (Fin.ext (by simp))) c
  · funext k
    simp only
    rw [slotAt_encodeCA w ⟨i, hi⟩ (j := 1) (by omega)]
    simp only [encodeCA, Equiv.symm_apply_apply, Fin.val_mk, he, ↓reduceIte]
    exact coefAt_ofDigits _ k (by omega)

end Witness

/-! ## The statement -/

section Stmt

variable {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] {n m κA r s k : ℕ}

/-- Coefficient `e` of slot `j` of entry `i`, read from coefficient vectors (`0` out of range). -/
def yAt (y : Fin (mWCA n m d) ⊕ Fin 0 → Fin d → ZMod q) (i j e : ℕ) : ZMod q :=
  if hij : i < n ∧ j < 2 + 256 / d + m ∧ e < d then
    y (Sum.inl (finProdFinEquiv (⟨i, hij.1⟩, ⟨j, hij.2.1⟩))) ⟨e, hij.2.2⟩ else 0

/-- Digit `g` read from coefficient vectors. -/
def digRead {ℓ L' : ℕ} (y : Fin (mWCA n m d) ⊕ Fin 0 → Fin d → ZMod q) :
    CADig n m L' (256 / ℓ) (d / ℓ) → ZMod q
  | (i, Sum.inl k) => yAt y i 0 k
  | (i, Sum.inr (Sum.inl k)) => yAt y i 1 k
  | (i, Sum.inr (Sum.inr (Sum.inl k))) => yAt y i (2 + (k : ℕ) / (d / ℓ)) ((k : ℕ) % (d / ℓ))
  | (i, Sum.inr (Sum.inr (Sum.inr (j, c)))) => yAt y i (2 + 256 / d + j) c

omit [NeZero d] in
theorem digRead_add {ℓ L' : ℕ} (y y' : Fin (mWCA n m d) ⊕ Fin 0 → Fin d → ZMod q)
    (g : CADig n m L' (256 / ℓ) (d / ℓ)) : digRead (y + y') g = digRead y g + digRead y' g := by
  rcases g with ⟨i, k | k | k | ⟨j, c⟩⟩ <;> simp only [digRead, yAt] <;> split_ifs <;> simp

omit [NeZero d] in
theorem digRead_smul {ℓ L' : ℕ} (a : ZMod q) (y : Fin (mWCA n m d) ⊕ Fin 0 → Fin d → ZMod q)
    (g : CADig n m L' (256 / ℓ) (d / ℓ)) : digRead (a • y) g = a * digRead y g := by
  rcases g with ⟨i, k | k | k | ⟨j, c⟩⟩ <;> simp only [digRead, yAt] <;> split_ifs <;> simp

/-- `Π`: the digits of `(x, m_u)`. -/
noncomputable def projCA (n m ℓ L' : ℕ) :
    (Fin (mWCA n m d) ⊕ Fin 0 → Fin d → ZMod q) →ₗ[ZMod q]
      (Fin (Fintype.card (CADig n m L' (256 / ℓ) (d / ℓ))) → ZMod q) where
  toFun y j := digRead y ((Fintype.equivFin _).symm j)
  map_add' y y' := funext fun _ => digRead_add y y' _
  map_smul' a y := funext fun _ => digRead_smul a y _

/-- Digit `g` of a list of entries. -/
def digOfList {ℓ L' : ℕ} (w : List (EntryCA q d m ℓ L')) : CADig n m L' (256 / ℓ) (d / ℓ) → ZMod q
  | (i, Sum.inl k) => (w.getD i 0).1 k
  | (i, Sum.inr (Sum.inl k)) => (w.getD i 0).2.2.2 k
  | (i, Sum.inr (Sum.inr (Sum.inl k))) => (w.getD i 0).2.1 k
  | (i, Sum.inr (Sum.inr (Sum.inr (j, c)))) => (w.getD i 0).2.2.1 j c

/-- The table sum of entry `i` and TCom row `rw` at digit `g`: amount digit `k` feeds the amount
inputs `e` with `e / ℓ = k`; identifier digit `k` the inputs `(b, e)` of block `b` with
`(b d + e)/ℓ = k`; blinder digit `(j, c)` the inputs `e` of blinder `j` with `e / ℓ = c`, through
bit `e % ℓ` (`(b d + e) % ℓ`); quotient digits and other entries feed none. -/
noncomputable def phiCA (ℓ : ℕ) {L' : ℕ}
    (V : Matrix (Fin h) (Option (Fin (256 / d) ⊕ Fin m) × Fin d) (ZMod q)) (i : Fin n) (rw : Fin h) :
    CADig n m L' (256 / ℓ) (d / ℓ) → ZMod q → ZMod q
  | (i', Sum.inl k), α => if i' = i then
      ∑ e ∈ univ.filter (fun e : Fin d => (e : ℕ) / ℓ = k), V rw (none, e) * bitZ (e % ℓ) α else 0
  | (_, Sum.inr (Sum.inl _)), _ => 0
  | (i', Sum.inr (Sum.inr (Sum.inl k))), α => if i' = i then
      ∑ p ∈ univ.filter (fun p : Fin (256 / d) × Fin d =>
          ((p.1 : ℕ) * d + p.2) / ℓ = k ∧ (p.1 : ℕ) * d + p.2 < 256),
        V rw (some (Sum.inl p.1), p.2) * bitZ (((p.1 : ℕ) * d + p.2) % ℓ) α else 0
  | (i', Sum.inr (Sum.inr (Sum.inr (j, c)))), α => if i' = i then
      ∑ e ∈ univ.filter (fun e : Fin d => (e : ℕ) / ℓ = c), V rw (some (Sum.inr j), e) *
        bitZ (e % ℓ) α else 0

/-- **The `R_LU` statement of `R^LU_CA`'s lookups** (`subsec:ca-protocol`): no LNP22 constraint,
`Π` the digits, the table `(β)`, one table sum per entry and TCom row, `H = cm`. -/
noncomputable def caLUStmt (n m L ℓ : ℕ)
    (pp : FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d (HLParams q d κA (mWCA n m d) r s k))
    (x : CALLA.Stmt (Fin h → ZMod q)) :
    LUStmt (Rq q d) 𝔽 q d κA (mWCA n m d) r 0 s k 0 0 0
      (Fintype.card (CADig n m (L / ℓ) (256 / ℓ) (d / ℓ))) (n * h) where
  x0 :=
    { pp := pp.2.abd
      f := Fin.elim0
      F := Fin.elim0
      mi := Fin.elim0
      Pm := fun i => i.elim0
      bound := Fin.elim0
      pos := posNone
      σ := pp.2.σ
      σρ := pp.2.σρ
      σi := Fin.elim0 }
  proj := projCA n m ℓ (L / ℓ)
  tab := univ.filter fun a : ZMod q => a.val < 2 ^ ℓ
  φ := fun ir j α => algebraMap (ZMod q) 𝔽
    (phiCA ℓ pp.1 (finProdFinEquiv.symm ir).1 (finProdFinEquiv.symm ir).2
      ((Fintype.equivFin _).symm j) α)
  H := fun ir => algebraMap (ZMod q) 𝔽 (cmAt x (finProdFinEquiv.symm ir).1 (finProdFinEquiv.symm ir).2)

/-- `z` reads the decoded digits. -/
theorem zOf_caLU (n m L ℓ : ℕ)
    (pp : FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d (HLParams q d κA (mWCA n m d) r s k))
    (x : CALLA.Stmt (Fin h → ZMod q)) (xW : Fin (mWCA n m d) → Rq q d)
    (g : CADig n m (L / ℓ) (256 / ℓ) (d / ℓ)) :
    zOf (negacyclic q d) (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) xW Fin.elim0 (Fintype.equivFin _ g) =
      digOfList (decodeCA n m ℓ (L / ℓ) xW) g := by
  simp only [zOf, caLUStmt, projCA, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
  rcases g with ⟨i, k | k | k | ⟨j, c⟩⟩ <;>
    simp [digRead, digOfList, yAt, decodeCA, coefAt, slotAt, coefXM, coefs,
      List.getD_eq_getElem?_getD] <;> split_ifs <;> simp_all

end Stmt

/-! ## The opening rows -/

section Opening

variable {n m : ℕ}

omit [NeZero d] [Fact q.Prime] in
theorem sum_castLE_filter {M : Type} [AddCommMonoid M] {B : ℕ} (hB : B ≤ d) (f : Fin d → M) :
    ∑ k : Fin B, f (Fin.castLE hB k) = ∑ c ∈ univ.filter (fun c : Fin d => (c : ℕ) < B), f c := by
  rw [Finset.sum_filter]
  refine Fintype.sum_of_injective (Fin.castLE hB) (Fin.castLE_injective hB) _ _ (fun c hc => ?_)
    (fun k => by rw [if_pos (by simp)])
  rw [if_neg]
  intro h'
  exact hc ⟨⟨c, h'⟩, rfl⟩

/-- An amount or blinder block against its TCom inputs: by digit. -/
theorem sum_bits_ofDigits {ℓ B : ℕ} (hB : B ≤ d) (F : Fin d → ZMod q) (v : Fin B → ZMod q) :
    ∑ e, F e * coefs (bits ℓ (ofDigits (d := d) v)) e =
      ∑ k : Fin B, ∑ e ∈ univ.filter (fun e : Fin d => (e : ℕ) / ℓ = k),
        F e * bitZ (e % ℓ) (v k) := by
  simp only [coefs_bits]
  rw [← sum_digits (ℓ := ℓ) (fun e a => F e * bitZ (e % ℓ) a) (coefs (ofDigits (d := d) v)) B
    (fun e he => by simp [ofDigits, coefs_ofCoefs, not_lt.mpr he, bitZ]),
    ← sum_castLE_filter hB]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => ?_
  simp [ofDigits, coefs_ofCoefs]

/-- The identifier blocks against their TCom inputs: by identifier digit. -/
theorem sum_idPoly {ℓ : ℕ} (hℓ256 : ℓ ∣ 256) (F : Fin (256 / d) → Fin d → ZMod q)
    (a : Fin (256 / ℓ) → ZMod q) :
    ∑ b : Fin (256 / d), ∑ e, F b e * coefs (idPoly (d := d) (q := q) (idBits ℓ a) b) e =
      ∑ k : Fin (256 / ℓ), ∑ p ∈ univ.filter (fun p : Fin (256 / d) × Fin d =>
          ((p.1 : ℕ) * d + p.2) / ℓ = k ∧ (p.1 : ℕ) * d + p.2 < 256),
        F p.1 p.2 * bitZ (((p.1 : ℕ) * d + p.2) % ℓ) (a k) := by
  have hℓ : 0 < ℓ := Nat.pos_of_dvd_of_pos hℓ256 (by norm_num)
  rw [← Fintype.sum_prod_type' (f := fun b e => F b e * coefs (idPoly (d := d) (q := q) (idBits ℓ a) b) e)]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : (p.1 : ℕ) * d + p.2 < 256
  · have hk : ((p.1 : ℕ) * d + p.2) / ℓ < 256 / ℓ :=
      Nat.div_lt_div_of_lt_of_dvd hℓ256 hp
    rw [Finset.sum_eq_single ⟨_, hk⟩ (fun k _ hk' => by
      rw [if_neg (fun h' => hk' (Fin.ext h'.1.symm))]) (fun h' => absurd (Finset.mem_univ _) h')]
    rw [if_pos ⟨rfl, hp⟩]
    simp only [idPoly, coefs_ofCoefs, dif_pos hp, idBits, dif_pos hk, bitZ]
  · simp only [hp, and_false, if_false, Finset.sum_const_zero]
    simp [idPoly, coefs_ofCoefs, hp]

/-- **The opening rows are table sums** (`subsec:ca-protocol`): row `rw` of
`TCom(bits(u_i), bits(a_i), bits(ρ_i))` is the table sum of entry `i` and row `rw` over the digits. -/
theorem tcom_row_eq_CA {ℓ L : ℕ} (hℓd : ℓ ∣ d) (hd : d ∣ 256) (hL : L ≤ d)
    (V : Matrix (Fin h) (Option (Fin (256 / d) ⊕ Fin m) × Fin d) (ZMod q))
    (w : List (EntryCA q d m ℓ (L / ℓ))) (i : Fin n) (rw : Fin h) :
    tcom V (fun o => o.elim (bits ℓ (ofDigits (w.getD i 0).1))
        (Sum.elim (fun b => idPoly (idBits ℓ (w.getD i 0).2.1) b)
          fun k => bits ℓ (ofDigits ((w.getD i 0).2.2.1 k)))) rw =
      ∑ g : CADig n m (L / ℓ) (256 / ℓ) (d / ℓ), phiCA ℓ V i rw g (digOfList w g) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i (fun i' _ hi' => by
      simp [Fintype.sum_sum_type, phiCA, hi']) (fun h' => absurd (Finset.mem_univ _) h')]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, phiCA, ↓reduceIte, digOfList,
    Finset.sum_const_zero, zero_add]
  simp only [tcom, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_option,
    Fintype.sum_sum_type, Option.elim, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · exact sum_bits_ofDigits (le_trans (Nat.div_le_self _ _) hL) _ _
  · congr 1
    · exact sum_idPoly (hℓd.trans hd) _ _
    · exact Finset.sum_congr rfl fun k _ => sum_bits_ofDigits (Nat.div_le_self _ _) _ _

end Opening

/-! ## `R_LU` on `caLUStmt` and `R^LU_CA` -/

section Rel

variable {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] {m κA r s k : ℕ}

/-- The opening check of `R^LU_CA` for the `n` entries of `w`. -/
def CAopen (n ℓ L : ℕ) (V : Matrix (Fin h) (Option (Fin (256 / d) ⊕ Fin m) × Fin d) (ZMod q))
    (x : CALLA.Stmt (Fin h → ZMod q)) (w : List (EntryCA q d m ℓ (L / ℓ))) : Prop :=
  ∀ (i : Fin n) (rw : Fin h), cmAt x i rw = tcom V (fun o => o.elim (bits ℓ (ofDigits (w.getD i 0).1))
    (Sum.elim (fun b => idPoly (idBits ℓ (w.getD i 0).2.1) b)
      fun k => bits ℓ (ofDigits ((w.getD i 0).2.2.1 k)))) rw

/-- The range check of `R^LU_CA` for the `n` entries of `w`. -/
def CArange (n ℓ L : ℕ) (w : List (EntryCA q d m ℓ (L / ℓ))) : Prop :=
  ∀ i : Fin n, (∀ j, ZMod.val ((w.getD i 0).1 j) < 2 ^ ℓ) ∧
    (∀ j, ZMod.val ((w.getD i 0).2.1 j) < 2 ^ ℓ) ∧
    (∀ k j, ZMod.val ((w.getD i 0).2.2.1 k j) < 2 ^ ℓ) ∧
    ∀ j, ZMod.val ((w.getD i 0).2.2.2 j) < 2 ^ ℓ

/-- The opening and range checks of `R^LU_CA`. -/
def CAform (n ℓ L : ℕ) (V : Matrix (Fin h) (Option (Fin (256 / d) ⊕ Fin m) × Fin d) (ZMod q))
    (x : CALLA.Stmt (Fin h → ZMod q)) (w : List (EntryCA q d m ℓ (L / ℓ))) : Prop :=
  CAopen n ℓ L V x w ∧ CArange n ℓ L w

omit [NeZero d] in
theorem mem_tab_caLU (n m L ℓ : ℕ)
    (pp : FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d (HLParams q d κA (mWCA n m d) r s k))
    (x : CALLA.Stmt (Fin h → ZMod q)) (a : ZMod q) :
    a ∈ (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).tab ↔ a.val < 2 ^ ℓ := by
  simp [caLUStmt]

omit [NeZero d] in
theorem phi_caLU (n m L ℓ : ℕ)
    (pp : FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d (HLParams q d κA (mWCA n m d) r s k))
    (x : CALLA.Stmt (Fin h → ZMod q)) (ir : Fin (n * h))
    (j : Fin (Fintype.card (CADig n m (L / ℓ) (256 / ℓ) (d / ℓ)))) (α : ZMod q) :
    (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).φ ir j α = algebraMap (ZMod q) 𝔽
      (phiCA ℓ pp.1 (finProdFinEquiv.symm ir).1 (finProdFinEquiv.symm ir).2
        ((Fintype.equivFin _).symm j) α) :=
  rfl

omit [NeZero d] in
theorem H_caLU (n m L ℓ : ℕ)
    (pp : FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d (HLParams q d κA (mWCA n m d) r s k))
    (x : CALLA.Stmt (Fin h → ZMod q)) (ir : Fin (n * h)) :
    (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).H ir =
      algebraMap (ZMod q) 𝔽 (cmAt x (finProdFinEquiv.symm ir).1 (finProdFinEquiv.symm ir).2) :=
  rfl

/-- **`R_LU` on `caLUStmt` is `R^LU_CA`'s opening and range checks** on the decoded digits. -/
theorem rel_caLU_iff {n L ℓ : ℕ} (hℓd : ℓ ∣ d) (hd : d ∣ 256) (hL : L ≤ d) (γ : ℝ)
    (pp : FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d (HLParams q d κA (mWCA n m d) r s k))
    (x : CALLA.Stmt (Fin h → ZMod q)) (xW : Fin (mWCA n m d) → Rq q d) :
    RelLU (negacyclic q d) γ (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) xW Fin.elim0 ↔
      CAform n ℓ L pp.1 x (decodeCA n m ℓ (L / ℓ) xW) := by
  set w := decodeCA n m ℓ (L / ℓ) xW
  have hz : ∀ j, zOf (negacyclic q d) (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) xW Fin.elim0 j =
      digOfList w ((Fintype.equivFin _).symm j) := fun j => by
    rw [← zOf_caLU (𝔽 := 𝔽) n m L ℓ pp x xW, Equiv.apply_symm_apply]
  -- the inclusion constraint: the range check
  have hinc : (∀ j, zOf (negacyclic q d) (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) xW Fin.elim0 j ∈
      (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).tab) ↔ CArange n ℓ L w := by
    simp only [hz, mem_tab_caLU, CArange]
    constructor
    · intro h0 i
      have hg : ∀ g, ZMod.val (digOfList w g) < 2 ^ ℓ := fun g => by
        have := h0 (Fintype.equivFin _ g); rwa [Equiv.symm_apply_apply] at this
      exact ⟨fun j => hg (i, Sum.inl j), fun j => hg (i, Sum.inr (Sum.inr (Sum.inl j))),
        fun k j => hg (i, Sum.inr (Sum.inr (Sum.inr (k, j)))), fun j => hg (i, Sum.inr (Sum.inl j))⟩
    · intro h0 j
      generalize (Fintype.equivFin _).symm j = g
      rcases g with ⟨i, j | j | j | ⟨k, c⟩⟩
      · exact (h0 i).1 j
      · exact (h0 i).2.2.2 j
      · exact (h0 i).2.1 j
      · exact (h0 i).2.2.1 k c
  -- the table sums: the opening rows
  have hsum : (∀ ir : Fin (n * h), ∑ j, (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).φ ir j
      (zOf (negacyclic q d) (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) xW Fin.elim0 j) =
        (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).H ir) ↔ CAopen n ℓ L pp.1 x w := by
    have key : ∀ ir : Fin (n * h), (∑ j, (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).φ ir j
        (zOf (negacyclic q d) (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) xW Fin.elim0 j) =
          (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).H ir) ↔
        cmAt x (finProdFinEquiv.symm ir).1 (finProdFinEquiv.symm ir).2 =
          tcom pp.1 (fun o => o.elim (bits ℓ (ofDigits (w.getD (finProdFinEquiv.symm ir).1 0).1))
            (Sum.elim (fun b => idPoly (idBits ℓ (w.getD (finProdFinEquiv.symm ir).1 0).2.1) b)
              fun k => bits ℓ (ofDigits ((w.getD (finProdFinEquiv.symm ir).1 0).2.2.1 k))))
            (finProdFinEquiv.symm ir).2 := fun ir => by
      simp only [phi_caLU, H_caLU, hz, ← map_sum, algebraMap_injective.eq_iff]
      rw [(Fintype.equivFin _).symm.sum_comp (fun g => phiCA ℓ pp.1 (finProdFinEquiv.symm ir).1
        (finProdFinEquiv.symm ir).2 g (digOfList w g)), ← tcom_row_eq_CA hℓd hd hL, eq_comm]
    simp only [key, CAopen]
    constructor
    · intro hk i rw
      have := hk (finProdFinEquiv (i, rw)); rwa [Equiv.symm_apply_apply] at this
    · intro hk ir; exact hk _ _
  simp only [RelLU, LNP22.Rel, LookupOK, IsEmpty.forall_iff, true_and, hinc, hsum,
    CAform]
  exact and_comm

/-- `R^LU_CA` on lists of `n` entries: `n ≤ ν`, the opening and range checks, and the balance. -/
theorem rcalu_iff {n ν L ℓ : ℕ} {P' : Type} (pp : FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d P')
    {x : CALLA.Stmt (Fin h → ZMod q)} {w : List (EntryCA q d m ℓ (L / ℓ))}
    (hx : x.length = n) (hw : w.length = n) :
    RCALU ν L m ℓ pp x w ↔ n ≤ ν ∧ CAform n ℓ L pp.1 x w ∧
      ∀ a, (((x.zip w).filter fun p => p.2.2.1 = a).map termCA).sum = 0 := by
  simp only [RCALU, CAform, CAopen, CArange, cmAt, forall_zip_getD (false, 0) (0 : EntryCA q d m ℓ (L / ℓ)) hx hw,
    hx, hw, funext_iff]
  constructor
  · rintro ⟨-, hν, h1, h2, h3⟩
    exact ⟨hν, ⟨h1, h2⟩, h3⟩
  · rintro ⟨hν, ⟨h1, h2⟩, h3⟩
    exact ⟨trivial, hν, h1, h2, h3⟩

end Rel

/-! ## The CA parameters -/

/-- The table of the CA digits, `(β)` with `β = 2^ℓ`. -/
abbrev tabCA (q ℓ : ℕ) [NeZero q] : Finset (ZMod q) :=
  Finset.univ.filter fun a : ZMod q => a.val < 2 ^ ℓ

/-- The number of digits of a CA statement. -/
abbrev NCA (n m L ℓ d : ℕ) : ℕ := Fintype.card (CADig n m (L / ℓ) (256 / ℓ) (d / ℓ))

/-- **The parameters of the CA argument**: `caLUStmt`'s `HLParams`, with the key `pp''` of LNP22's
statement `x_0''` (long width `0 + n' + nη`: the masks, `G` and the weights). -/
structure CKParams (q d κA mWn r s k n' nη : ℕ) where
  hl : HLParams q d κA mWn r s k
  key : LNP22.PP (Rq q d) κA mWn r (0 + n' + nη) s k

end CALLA.Hyper
