import CALLA.Hyper.HyperLNP22
import CALLA.Arith.CT.Lookup
import CALLA.Arith.CT.LNP22

/-! # `R^LU_CT` as an instance of `R_LU` (`subsec:ct-circuits`)

`R^LU_CT` is an instance of `R_LU` with table `(β)`, where `Π` selects the coefficients below the
degrees of constraint #3. The opening check (constraint #1) consists of `hν` table-sum constraints,
the range check (#2) is the inclusion constraint, the degree check (#3) consists of the
constant-term constraints `ct(T^{-j} x) = 0`, and the balance check (#4) is one zero constraint.

* The short witness `x ∈ R_q^{n(m+2)}` holds, per entry `i`, `u_i` at `slotW i jU`, `ρ_{i,k}` at
  `slotW i (jP k)` and `ω_i` at `slotW i jΩ` (`encodeLU`, `decodeLU`); the user long message is
  empty and there are no norm constraints, so `R_LU(γ)` does not depend on `γ`.
* The digits are the coefficients below the bound `bnd j` of their polynomial (`DigIdx`): `L/ℓ`
  for `u`, `d/ℓ` for each `ρ_k`, `L/ℓ − 1` for `ω`; the others must vanish (`DegIdx`).
* `phiCT`: the table sum of entry `i` and TCom row `r`; digit `c` of the amount (`o = none`) or of
  `ρ_k` (`o = some k`) feeds the TCom inputs `(o, e)` with `e / ℓ = c`, through bit `e % ℓ`.
* `ctLUStmt`, `ctLUMap`: the `R_LU` statement of a CT statement with `n` entries. -/

namespace CALLA.Hyper

open CALLA.Arith LNP22 Finset

variable {q d : ℕ} [NeZero d] [Fact q.Prime] {h : ℕ}

/-! ## The witness layout -/

section Layout

variable {n m : ℕ}

/-- The number of short witness elements: `u_i, ρ_{i,1..m}, ω_i` per entry. -/
def mW (n m : ℕ) : ℕ := n * (m + 2)

/-- The slot of polynomial `j` of entry `i`. -/
def slotW (i : Fin n) (j : Fin (m + 2)) : Fin (mW n m) := finProdFinEquiv (i, j)

/-- The polynomial `u` of an entry. -/
def jU : Fin (m + 2) := 0

/-- The blinder polynomial `ρ_k` of an entry. -/
def jP (k : Fin m) : Fin (m + 2) := k.castSucc.succ

/-- The quotient `ω` of an entry. -/
def jΩ : Fin (m + 2) := (Fin.last m).succ

/-- Polynomial `j` of the entry `e = (u, ρ, ω)`. -/
def entryPoly (e : Rq q d × (Fin m → Rq q d) × Rq q d) (j : Fin (m + 2)) : Rq q d :=
  Fin.cases e.1 (fun j' => Fin.lastCases e.2.2 (fun k => e.2.1 k) j') j

omit [NeZero d] [Fact q.Prime] in
@[simp] theorem entryPoly_jU (e : Rq q d × (Fin m → Rq q d) × Rq q d) : entryPoly e jU = e.1 := rfl

omit [NeZero d] [Fact q.Prime] in
@[simp] theorem entryPoly_jP (e : Rq q d × (Fin m → Rq q d) × Rq q d) (k : Fin m) :
    entryPoly e (jP k) = e.2.1 k := by
  simp [entryPoly, jP]

omit [NeZero d] [Fact q.Prime] in
@[simp] theorem entryPoly_jΩ (e : Rq q d × (Fin m → Rq q d) × Rq q d) :
    entryPoly e jΩ = e.2.2 := by
  simp only [entryPoly, jΩ, Fin.cases_succ, Fin.lastCases_last]

/-- `wit`: a witness of `R^LU_CT` laid out as a short LNP22 witness (`(0, 0, 0)` past its end). -/
noncomputable def encodeLU (w : WitLU q d m) : Fin (mW n m) → Rq q d :=
  fun t => entryPoly (w.getD (finProdFinEquiv.symm t).1 (0, 0, 0)) (finProdFinEquiv.symm t).2

/-- `lift`: a short LNP22 witness read back as a witness of `R^LU_CT`. -/
def decodeLU (x : Fin (mW n m) → Rq q d) : WitLU q d m :=
  List.ofFn fun i : Fin n => (x (slotW i jU), fun k => x (slotW i (jP k)), x (slotW i jΩ))

omit [NeZero d] [Fact q.Prime] in
theorem encodeLU_slotW (w : WitLU q d m) (i : Fin n) (j : Fin (m + 2)) :
    encodeLU w (slotW i j) = entryPoly (w.getD i (0, 0, 0)) j := by
  simp [encodeLU, slotW]

omit [NeZero d] [Fact q.Prime] in
theorem decodeLU_encodeLU (w : WitLU q d m) (hw : w.length = n) :
    decodeLU (encodeLU (n := n) w) = w := by
  apply List.ext_getElem (by simp [decodeLU, hw])
  intro i h1 h2
  simp only [decodeLU, List.getElem_ofFn, encodeLU_slotW, entryPoly_jU, entryPoly_jP,
    entryPoly_jΩ]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

omit [NeZero d] [Fact q.Prime] in
theorem encodeLU_decodeLU (x : Fin (mW n m) → Rq q d) : encodeLU (n := n) (decodeLU x) = x := by
  funext t
  obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective t
  show encodeLU (decodeLU x) (slotW p.1 p.2) = x (slotW p.1 p.2)
  rw [encodeLU_slotW]
  simp only [decodeLU, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  rw [dif_pos p.1.2]
  simp only [Option.getD_some]
  refine Fin.cases ?_ (fun j' => ?_) p.2
  · rfl
  · refine Fin.lastCases ?_ (fun k => ?_) j'
    · simp only [entryPoly, Fin.cases_succ, Fin.lastCases_last]; rfl
    · simp only [entryPoly, Fin.cases_succ, Fin.lastCases_castSucc]; rfl

end Layout

/-! ## Digits, degree constraints and table sums -/

section Index

variable (n m ℓ L : ℕ)

/-- The degree bound of polynomial `j`: `L/ℓ` for `u`, `d/ℓ` for each `ρ_k`, `L/ℓ − 1` for `ω`. -/
def bnd (d : ℕ) (j : Fin (m + 2)) : ℕ :=
  Fin.cases (L / ℓ) (fun j' => Fin.lastCases (L / ℓ - 1) (fun _ => d / ℓ) j') j

@[simp] theorem bnd_jU (d : ℕ) : bnd m ℓ L d jU = L / ℓ := rfl
@[simp] theorem bnd_jP (d : ℕ) (k : Fin m) : bnd m ℓ L d (jP k) = d / ℓ := by simp [bnd, jP]
@[simp] theorem bnd_jΩ (d : ℕ) : bnd m ℓ L d jΩ = L / ℓ - 1 := by
  simp only [bnd, jΩ, Fin.cases_succ, Fin.lastCases_last]

/-- The digits: coefficient `c` of polynomial `j` of entry `i`, below the bound. -/
abbrev DigIdx (d : ℕ) := Fin n × Σ j : Fin (m + 2), {c : Fin d // (c : ℕ) < bnd m ℓ L d j}

/-- The degree constraints: coefficient `c` of polynomial `j` of entry `i`, at or above the bound. -/
abbrev DegIdx (d : ℕ) := Fin n × Σ j : Fin (m + 2), {c : Fin d // bnd m ℓ L d j ≤ (c : ℕ)}

variable {n m ℓ L}

/-- Which TCom input polynomial `j` feeds: `some none` for `u`, `some (some k)` for `ρ_k`, `none`
for `ω`. -/
def tcomIn (j : Fin (m + 2)) : Option (Option (Fin m)) :=
  Fin.cases (some none) (fun j' => Fin.lastCases none (fun k => some (some k)) j') j

@[simp] theorem tcomIn_jU : tcomIn (m := m) jU = some none := rfl
@[simp] theorem tcomIn_jP (k : Fin m) : tcomIn (jP k) = some (some k) := by simp [tcomIn, jP]
@[simp] theorem tcomIn_jΩ : tcomIn (m := m) jΩ = none := by
  simp only [tcomIn, jΩ, Fin.cases_succ, Fin.lastCases_last]

/-- Bit `t` of `α ∈ ℤ_q`, read on `α.val`, as in `bits`. -/
def bitZ (t : ℕ) (α : ZMod q) : ZMod q := if α.val.testBit t then 1 else 0

/-- The table sum of entry `i` and TCom row `rw` at the digit `g`: for digit `c` of a polynomial
feeding the TCom input `o`, `Σ_{e : e/ℓ = c} V_{rw,(o,e)} · bit_{e % ℓ}(α)`; `0` on `ω`'s digits and
on other entries. -/
noncomputable def phiAtCT (V : Matrix (Fin h) (Option (Fin m) × Fin d) (ZMod q)) (i : Fin n)
    (rw : Fin h) (i' : Fin n) (j : Fin (m + 2)) (c : Fin d) (α : ZMod q) : ZMod q :=
  if i' = i then (tcomIn j).elim 0 fun o =>
    ∑ e ∈ univ.filter (fun e : Fin d => (e : ℕ) / ℓ = c), V rw (o, e) * bitZ (e % ℓ) α
  else 0

/-- `phiAtCT` at a digit. -/
noncomputable def phiCT (V : Matrix (Fin h) (Option (Fin m) × Fin d) (ZMod q)) (i : Fin n)
    (rw : Fin h) (g : DigIdx n m ℓ L d) (α : ZMod q) : ZMod q :=
  phiAtCT (ℓ := ℓ) V i rw g.1 g.2.1 g.2.2.1 α

end Index

/-! ## The statement -/

section Stmt

variable {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] {n m κ r s k : ℕ}

/-- The LNP22 parameters of the CT lookup proof: ABDLOP's matrices and the widths of `z`, `z_ρ`
(there are no norm constraints). -/
structure HLParams (q d κ mWn r s k : ℕ) where
  abd : PP (Rq q d) κ mWn r 0 s k
  σ : ℝ
  σρ : ℝ

/-- The placement of no norm masks. -/
def posNone {s : ℕ} : Fin 0 × Fin 256 ↪ Fin s × Fin d :=
  ⟨fun p => p.1.elim0, fun a _ _ => a.1.elim0⟩

/-- The digit at position `j` of `z`. -/
noncomputable def digOf {ℓ L : ℕ} (j : Fin (Fintype.card (DigIdx n m ℓ L d))) : DigIdx n m ℓ L d :=
  (Fintype.equivFin _).symm j

/-- The coefficient of the degree constraint `t`. -/
noncomputable def degOf {ℓ L : ℕ} (t : Fin (Fintype.card (DegIdx n m ℓ L d))) : DegIdx n m ℓ L d :=
  (Fintype.equivFin _).symm t

/-- `Π`: the digits of `(x, m_u)`, read from its coefficients. -/
noncomputable def projCT (ℓ L : ℕ) :
    (Fin (mW n m) ⊕ Fin 0 → Fin d → ZMod q) →ₗ[ZMod q] (Fin (Fintype.card (DigIdx n m ℓ L d)) → ZMod q) where
  toFun y j := y (Sum.inl (slotW (digOf j).1 (digOf j).2.1)) (digOf j).2.2.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The balance coefficients: `±1` on `u_i`, `±(T − β)` on `ω_i`, with `−` for `σ_i = true`. -/
noncomputable def balCoef (ℓ : ℕ) (x : CALLA.Stmt (Fin h → ZMod q)) : Fin (mW n m) → Rq q d :=
  fun t => let p := finProdFinEquiv.symm t
    let s : Rq q d := if sgnAt x p.1 then -1 else 1
    if p.2 = jU then s else if p.2 = jΩ then s * (ζ - βR ℓ) else 0

/-- **The `R_LU` statement of a CT statement** (`subsec:ct-circuits`): the balance as the zero
constraint, the degree check as constant constraints, `Π` the digits, the table `(β)`, and one
table sum per entry and TCom row. -/
noncomputable def ctLUStmt (L ℓ : ℕ)
    (pp : FPP q h (Option (Fin m)) d (HLParams q d κ (mW n m) r s k))
    (x : CALLA.Stmt (Fin h → ZMod q)) :
    LUStmt (Rq q d) 𝔽 q d κ (mW n m) r 0 s k 1 (Fintype.card (DegIdx n m ℓ L d)) 0
      (Fintype.card (DigIdx n m ℓ L d)) (n * h) where
  x0 :=
    { pp := pp.2.abd
      f := fun _ => linX (balCoef ℓ x) 0
      F := fun t => affQuad (negacyclic q d)
        (Pi.single (Sum.inl (slotW (degOf t).1 (degOf t).2.1)) (Pi.single (degOf t).2.2.1 1)) 0
      mi := Fin.elim0
      Pm := fun i => i.elim0
      bound := Fin.elim0
      pos := posNone
      σ := pp.2.σ
      σρ := pp.2.σρ
      σi := Fin.elim0 }
  proj := projCT ℓ L
  tab := univ.filter fun a : ZMod q => a.val < 2 ^ ℓ
  φ := fun ir j α => algebraMap (ZMod q) 𝔽
    (phiCT pp.1 (finProdFinEquiv.symm ir).1 (finProdFinEquiv.symm ir).2 (digOf j) α)
  H := fun ir => algebraMap (ZMod q) 𝔽 (cmAt x (finProdFinEquiv.symm ir).1 (finProdFinEquiv.symm ir).2)

/-- `map`: `ctLUStmt` for a CT statement with exactly `n` entries; any other length goes to a
statement whose zero constraint is `1 = 0`, which no witness satisfies. -/
noncomputable def ctLUMap (n L ℓ : ℕ)
    (pp : FPP q h (Option (Fin m)) d (HLParams q d κ (mW n m) r s k))
    (x : CALLA.Stmt (Fin h → ZMod q)) :
    LUStmt (Rq q d) 𝔽 q d κ (mW n m) r 0 s k 1 (Fintype.card (DegIdx n m ℓ L d)) 0
      (Fintype.card (DigIdx n m ℓ L d)) (n * h) :=
  if x.length = n then ctLUStmt L ℓ pp x
  else { ctLUStmt L ℓ pp x with x0 := { (ctLUStmt (𝔽 := 𝔽) L ℓ pp x).x0 with f := fun _ => linX 0 1 } }

end Stmt

/-! ## The constraints of `ctLUStmt` on a laid-out witness -/

section Constraints

variable {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] {n m κ r s k L ℓ : ℕ}
  (pp : FPP q h (Option (Fin m)) d (HLParams q d κ (mW n m) r s k)) (x : CALLA.Stmt (Fin h → ZMod q))
  (xW : Fin (mW n m) → Rq q d)

omit [Fact q.Prime] in
theorem jU_ne_jΩ : (jU : Fin (m + 2)) ≠ jΩ := by
  simp [jU, jΩ, Fin.ext_iff]

/-- The zero constraint is the balance `Σ_i (−1)^{σ_i} (u_i + (T − β) ω_i)`. -/
theorem qeval_balance :
    qeval ((ctLUStmt (𝔽 := 𝔽) L ℓ pp x).x0.f 0) (extU (negacyclic q d) xW Fin.elim0) =
      ∑ i : Fin n, (if sgnAt x i then -1 else 1) *
        (xW (slotW i jU) + (ζ - βR ℓ) * xW (slotW i jΩ)) := by
  show qeval (linX (balCoef ℓ x) 0) _ = _
  rw [qeval_linX, add_zero]
  show ∑ t : Fin (n * (m + 2)), balCoef ℓ x t * xW t = _
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_add jU jΩ jU_ne_jΩ (fun j hj => by
    simp [balCoef, hj.1, hj.2])]
  simp only [balCoef, Equiv.symm_apply_apply, if_neg jU_ne_jΩ.symm, ↓reduceIte, slotW]
  ring

/-- Constant constraint `t` is coefficient `c` of polynomial `j` of entry `i`, for its digit. -/
theorem ct_degF (t : Fin (Fintype.card (DegIdx n m ℓ L d))) :
    (negacyclic q d).ct (qeval ((ctLUStmt (𝔽 := 𝔽) L ℓ pp x).x0.F t)
        (extU (negacyclic q d) xW Fin.elim0)) =
      coefs (xW (slotW (degOf t).1 (degOf t).2.1)) (degOf t).2.2.1 := by
  show (negacyclic q d).ct (qeval (affQuad (negacyclic q d) _ 0) _) = _
  rw [ct_qeval_affQuad, add_zero, Finset.sum_eq_single (Sum.inl (slotW (degOf t).1 (degOf t).2.1))]
  · simp [single_dotProduct, coefXM, coefs]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `z` lists the digits: position `j` is coefficient `c` of polynomial `j'` of entry `i`. -/
theorem zOf_ctLU (j : Fin (Fintype.card (DigIdx n m ℓ L d))) :
    zOf (negacyclic q d) (ctLUStmt (𝔽 := 𝔽) L ℓ pp x) xW Fin.elim0 j =
      coefs (xW (slotW (digOf j).1 (digOf j).2.1)) (digOf j).2.2.1 :=
  rfl

theorem mem_tab (a : ZMod q) : a ∈ (ctLUStmt (𝔽 := 𝔽) L ℓ pp x).tab ↔ a.val < 2 ^ ℓ := by
  simp [ctLUStmt]

/-! ## The opening rows as table sums -/

omit [NeZero d] [Fact q.Prime] in
theorem idx_lt {c t : ℕ} (ht : t < ℓ) (hc : c < d / ℓ) : ℓ * c + t < d := by
  have h1 : ℓ * (c + 1) ≤ d := (Nat.mul_le_mul_left ℓ hc).trans (Nat.mul_div_le d ℓ)
  calc ℓ * c + t < ℓ * c + ℓ := by omega
    _ = ℓ * (c + 1) := by ring
    _ ≤ d := h1

/-- Coefficient `e` of `bits(y)` is bit `e % ℓ` of digit `e / ℓ` of `y`. -/
theorem coefs_bits (y : Rq q d) (e : Fin d) :
    coefs (bits ℓ y) e =
      bitZ (e % ℓ) (coefs y ⟨(e : ℕ) / ℓ, lt_of_le_of_lt (Nat.div_le_self _ _) e.2⟩) := by
  simp [bits, bitZ]

omit [NeZero d] in
/-- Grouping the coefficients `e` by their digit `e / ℓ`, the digits at or above `B` contributing
nothing. -/
theorem sum_digits (F : Fin d → ZMod q → ZMod q) (y : Fin d → ZMod q) (B : ℕ)
    (hB : ∀ e : Fin d, B ≤ (e : ℕ) / ℓ →
      F e (y ⟨(e : ℕ) / ℓ, lt_of_le_of_lt (Nat.div_le_self _ _) e.2⟩) = 0) :
    ∑ c ∈ univ.filter (fun c : Fin d => (c : ℕ) < B),
        ∑ e ∈ univ.filter (fun e : Fin d => (e : ℕ) / ℓ = c), F e (y c) =
      ∑ e : Fin d, F e (y ⟨(e : ℕ) / ℓ, lt_of_le_of_lt (Nat.div_le_self _ _) e.2⟩) := by
  simp only [Finset.sum_filter]
  have h1 : ∀ c : Fin d, (if (c : ℕ) < B then
      ∑ e : Fin d, (if (e : ℕ) / ℓ = c then F e (y c) else 0) else 0) =
        ∑ e : Fin d, (if (c : ℕ) < B ∧ (e : ℕ) / ℓ = c then F e (y c) else 0) := fun c => by
    split_ifs with hc <;> simp [hc]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_eq_single ⟨(e : ℕ) / ℓ, lt_of_le_of_lt (Nat.div_le_self _ _) e.2⟩]
  · by_cases hlt : (e : ℕ) / ℓ < B
    · simp [hlt]
    · simp only [hlt, false_and, ↓reduceIte]
      exact (hB e (not_lt.mp hlt)).symm
  · intro c _ hc
    have : ¬ (e : ℕ) / ℓ = c := fun h' => hc (Fin.ext h'.symm)
    simp [this]
  · intro h'; exact absurd (Finset.mem_univ _) h'

omit [NeZero d] [Fact q.Prime] in
/-- A sum over the digits, polynomial by polynomial, as sums over the coefficients below the
bounds. -/
theorem sum_digIdx {M : Type} [AddCommMonoid M] (Φ : Fin n → Fin (m + 2) → Fin d → M) :
    ∑ g : DigIdx n m ℓ L d, Φ g.1 g.2.1 g.2.2.1 =
      ∑ i, ∑ j, ∑ c ∈ univ.filter (fun c : Fin d => (c : ℕ) < bnd m ℓ L d j), Φ i j c := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun j _ =>
    (Finset.sum_subtype _ (fun c => by simp) (fun c => Φ i j c)).symm

omit [NeZero d] in
/-- **`phiCT` is the paper's `φ_{r,j}(α) = Σ_{t<ℓ} V_{r,ℓj+t} α_t`** for digit `c < d/ℓ` of a
polynomial feeding the TCom input `o`. -/
theorem phiCT_eq_paper (hℓ : 0 < ℓ) (V : Matrix (Fin h) (Option (Fin m) × Fin d) (ZMod q))
    (i : Fin n) (rw : Fin h) (g : DigIdx n m ℓ L d) (o : Option (Fin m)) (hg : g.1 = i)
    (ho : tcomIn g.2.1 = some o) (hc : (g.2.2.1 : ℕ) < d / ℓ) (α : ZMod q) :
    phiCT V i rw g α = ∑ t : Fin ℓ, V rw (o, ⟨ℓ * g.2.2.1 + t, idx_lt t.2 hc⟩) * bitZ t α := by
  rw [phiCT, phiAtCT, if_pos hg, ho, Option.elim]
  refine Finset.sum_bij' (fun e _ => ⟨(e : ℕ) % ℓ, Nat.mod_lt _ hℓ⟩)
    (fun t _ => ⟨ℓ * g.2.2.1 + t, idx_lt t.2 hc⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro t _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hℓ, Nat.div_eq_of_lt t.2, zero_add]
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    ext; simp only; rw [← he]; exact Nat.div_add_mod e ℓ
  · intro t _
    ext; simp only; rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.2]
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    congr 3
    ext; simp only; rw [← he]; exact (Nat.div_add_mod e ℓ).symm

/-- **The opening rows are table sums**: with `u`'s digits at or above `L/ℓ` zero (the degree
check), row `rw` of `TCom(bits(u_i), bits(ρ_i))` is the table sum of entry `i` and row `rw` over
the digits. -/
theorem tcom_row_eq (hℓd : ℓ ∣ d) (V : Matrix (Fin h) (Option (Fin m) × Fin d) (ZMod q))
    (i : Fin n) (rw : Fin h) (hu : ∀ c : Fin d, L / ℓ ≤ (c : ℕ) → coefs (xW (slotW i jU)) c = 0) :
    tcom V (fun o => o.elim (bits ℓ (xW (slotW i jU))) fun k => bits ℓ (xW (slotW i (jP k)))) rw =
      ∑ g : DigIdx n m ℓ L d, phiCT V i rw g (coefs (xW (slotW g.1 g.2.1)) g.2.2.1) := by
  -- the right side: only entry `i`, then polynomial by polynomial
  have hR := sum_digIdx (ℓ := ℓ) (L := L)
    (fun i' j c => phiAtCT (ℓ := ℓ) V i rw i' j c (coefs (xW (slotW i' j)) c))
  refine Eq.trans ?_ hR.symm
  rw [Finset.sum_eq_single i (fun i' _ hi' => by simp [phiAtCT, hi'])
      (fun h' => absurd (Finset.mem_univ _) h'),
    Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [show (0 : Fin (m + 2)) = jU from rfl, show ∀ k : Fin m, k.castSucc.succ = jP k from
    fun _ => rfl, show (Fin.last m).succ = jΩ from rfl, phiAtCT, ↓reduceIte, tcomIn_jU,
    tcomIn_jP, tcomIn_jΩ, bnd_jU, bnd_jP, Option.elim, Finset.sum_const_zero, add_zero]
  -- the left side
  simp only [tcom, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_option,
    coefs_bits]
  congr 1
  · exact (sum_digits (fun e a => V rw (none, e) * bitZ (e % ℓ) a) (coefs (xW (slotW i jU)))
      (L / ℓ) fun e he => by rw [hu _ he]; simp [bitZ]).symm
  · exact Finset.sum_congr rfl fun k _ =>
      (sum_digits (fun e a => V rw (some k, e) * bitZ (e % ℓ) a) (coefs (xW (slotW i (jP k))))
        (d / ℓ) fun e he => absurd he (not_le.mpr (Nat.div_lt_div_of_lt_of_dvd hℓd e.2))).symm

end Constraints

/-! ## `R_LU` on `ctLUStmt` as a property of the slots -/

section Form

variable {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] {n m κ r s k : ℕ}

omit [NeZero d] [Fact q.Prime] in
theorem forall_fin_m2 {P : Fin (m + 2) → Prop} : (∀ j, P j) ↔ P jU ∧ (∀ k, P (jP k)) ∧ P jΩ := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ']
  rfl

/-- `R^LU_CT` read on the slots of `xW` (`U i`, `ρ_{i,k}`, `ω_i` at `slotW i jU`, `jP k`, `jΩ`). -/
def CTLUform (L ℓ : ℕ) (pp : FPP q h (Option (Fin m)) d (HLParams q d κ (mW n m) r s k))
    (x : CALLA.Stmt (Fin h → ZMod q)) (xW : Fin (mW n m) → Rq q d) : Prop :=
  -- #1 opening check
  (∀ (i : Fin n) (rw : Fin h), cmAt x i rw = tcom pp.1 (fun o => o.elim (bits ℓ (xW (slotW i jU)))
      fun k => bits ℓ (xW (slotW i (jP k)))) rw) ∧
  -- #2 range check
  (∀ (i : Fin n) (c : Fin d), ZMod.val (coefs (xW (slotW i jU)) c) < 2 ^ ℓ ∧
    (∀ k, ZMod.val (coefs (xW (slotW i (jP k))) c) < 2 ^ ℓ) ∧
    ZMod.val (coefs (xW (slotW i jΩ)) c) < 2 ^ ℓ) ∧
  -- #3 degree check
  (∀ (i : Fin n) (c : Fin d), (L / ℓ ≤ (c : ℕ) → coefs (xW (slotW i jU)) c = 0) ∧
    (L / ℓ - 1 ≤ (c : ℕ) → coefs (xW (slotW i jΩ)) c = 0) ∧
    (d / ℓ ≤ (c : ℕ) → ∀ k, coefs (xW (slotW i (jP k))) c = 0)) ∧
  -- #4 balance check
  ∑ i : Fin n, (if sgnAt x i then -(xW (slotW i jU) + (ζ - βR ℓ) * xW (slotW i jΩ))
    else xW (slotW i jU) + (ζ - βR ℓ) * xW (slotW i jΩ)) = 0

theorem rctlu_iff_form {ν L ℓ : ℕ} (pp : FPP q h (Option (Fin m)) d (HLParams q d κ (mW n m) r s k))
    {x : CALLA.Stmt (Fin h → ZMod q)} {w : WitLU q d m} (hx : x.length = n) (hw : w.length = n) :
    RCTLU ν L m ℓ pp x w ↔ n ≤ ν ∧ CTLUform L ℓ pp x (encodeLU w) := by
  simp only [RCTLU, CTLUform, encodeLU_slotW, entryPoly_jU, entryPoly_jP, entryPoly_jΩ, sgnAt,
    cmAt, sum_zip_getD (false, 0) (0, 0, 0) hx hw, forall_zip_getD (false, 0) (0, 0, 0) hx hw, hx,
    hw, funext_iff]
  constructor
  · rintro ⟨-, hν, h1, h2, h3, h4⟩
    exact ⟨hν, h1, h2, h3, h4⟩
  · rintro ⟨hν, h1, h2, h3, h4⟩
    exact ⟨trivial, hν, h1, h2, h3, h4⟩

theorem phi_ctLU {L ℓ : ℕ} (pp : FPP q h (Option (Fin m)) d (HLParams q d κ (mW n m) r s k))
    (x : CALLA.Stmt (Fin h → ZMod q)) (ir : Fin (n * h)) (j : Fin (Fintype.card (DigIdx n m ℓ L d)))
    (α : ZMod q) : (ctLUStmt (𝔽 := 𝔽) L ℓ pp x).φ ir j α = algebraMap (ZMod q) 𝔽
      (phiCT pp.1 (finProdFinEquiv.symm ir).1 (finProdFinEquiv.symm ir).2 (digOf j) α) :=
  rfl

theorem H_ctLU {L ℓ : ℕ} (pp : FPP q h (Option (Fin m)) d (HLParams q d κ (mW n m) r s k))
    (x : CALLA.Stmt (Fin h → ZMod q)) (ir : Fin (n * h)) :
    (ctLUStmt (𝔽 := 𝔽) L ℓ pp x).H ir =
      algebraMap (ZMod q) 𝔽 (cmAt x (finProdFinEquiv.symm ir).1 (finProdFinEquiv.symm ir).2) :=
  rfl

/-- **`R_LU` on `ctLUStmt` is `R^LU_CT` on the slots**, for any `γ` (there are no norm
constraints). -/
theorem rel_iff_form {L ℓ : ℕ} (hℓd : ℓ ∣ d) (γ : ℝ)
    (pp : FPP q h (Option (Fin m)) d (HLParams q d κ (mW n m) r s k))
    (x : CALLA.Stmt (Fin h → ZMod q)) (xW : Fin (mW n m) → Rq q d) :
    RelLU (negacyclic q d) γ (ctLUStmt (𝔽 := 𝔽) L ℓ pp x) xW Fin.elim0 ↔
      CTLUform L ℓ pp x xW := by
  -- the zero constraint: the balance
  have hbal : (∀ i : Fin 1, qeval ((ctLUStmt (𝔽 := 𝔽) L ℓ pp x).x0.f i)
      (extU (negacyclic q d) xW Fin.elim0) = 0) ↔
      ∑ i : Fin n, (if sgnAt x i then -(xW (slotW i jU) + (ζ - βR ℓ) * xW (slotW i jΩ))
        else xW (slotW i jU) + (ζ - βR ℓ) * xW (slotW i jΩ)) = 0 := by
    rw [Fin.forall_fin_one, qeval_balance]
    refine Eq.congr_left (Finset.sum_congr rfl fun i _ => ?_)
    split_ifs <;> ring
  -- the constant constraints: the degree check
  have hdeg : (∀ t, (negacyclic q d).ct (qeval ((ctLUStmt (𝔽 := 𝔽) L ℓ pp x).x0.F t)
      (extU (negacyclic q d) xW Fin.elim0)) = 0) ↔
      ∀ (i : Fin n) (c : Fin d), (L / ℓ ≤ (c : ℕ) → coefs (xW (slotW i jU)) c = 0) ∧
        (L / ℓ - 1 ≤ (c : ℕ) → coefs (xW (slotW i jΩ)) c = 0) ∧
        (d / ℓ ≤ (c : ℕ) → ∀ k, coefs (xW (slotW i (jP k))) c = 0) := by
    simp only [ct_degF, degOf]
    constructor
    · intro hg0 i c
      have hg : ∀ g : DegIdx n m ℓ L d, coefs (xW (slotW g.1 g.2.1)) g.2.2.1 = 0 := fun g => by
        have := hg0 (Fintype.equivFin _ g); rwa [Equiv.symm_apply_apply] at this
      exact ⟨fun hc => hg (i, ⟨jU, c, hc⟩),
        fun hc => hg (i, ⟨jΩ, c, by rw [bnd_jΩ]; exact hc⟩),
        fun hc k => hg (i, ⟨jP k, c, by rw [bnd_jP]; exact hc⟩)⟩
    · intro hg t
      generalize (Fintype.equivFin (DegIdx n m ℓ L d)).symm t = g
      obtain ⟨i, j, c, hc⟩ := g
      exact (forall_fin_m2 (P := fun j => ∀ c : Fin d, bnd m ℓ L d j ≤ (c : ℕ) →
        coefs (xW (slotW i j)) c = 0)).mpr
        ⟨fun c hc => (hg i c).1 hc,
          fun k c hc => (hg i c).2.2 (by rw [bnd_jP] at hc; exact hc) k,
          fun c hc => (hg i c).2.1 (by rw [bnd_jΩ] at hc; exact hc)⟩ j c hc
  -- the inclusion constraint: the range check of the digits
  have hinc : (∀ j, zOf (negacyclic q d) (ctLUStmt (𝔽 := 𝔽) L ℓ pp x) xW Fin.elim0 j ∈
      (ctLUStmt (𝔽 := 𝔽) L ℓ pp x).tab) ↔
      ∀ g : DigIdx n m ℓ L d, ZMod.val (coefs (xW (slotW g.1 g.2.1)) g.2.2.1) < 2 ^ ℓ := by
    simp only [zOf_ctLU, mem_tab, digOf]
    constructor
    · intro h0 g
      have := h0 (Fintype.equivFin _ g); rwa [Equiv.symm_apply_apply] at this
    · intro h0 j; exact h0 _
  -- the table sums: the opening rows
  have hsum : (∀ ir : Fin (n * h), ∑ j, (ctLUStmt (𝔽 := 𝔽) L ℓ pp x).φ ir j
      (zOf (negacyclic q d) (ctLUStmt (𝔽 := 𝔽) L ℓ pp x) xW Fin.elim0 j) =
        (ctLUStmt (𝔽 := 𝔽) L ℓ pp x).H ir) ↔
      ∀ (i : Fin n) (rw : Fin h),
        ∑ g : DigIdx n m ℓ L d, phiCT pp.1 i rw g (coefs (xW (slotW g.1 g.2.1)) g.2.2.1) =
          cmAt x i rw := by
    have key : ∀ ir : Fin (n * h), (∑ j, (ctLUStmt (𝔽 := 𝔽) L ℓ pp x).φ ir j
        (zOf (negacyclic q d) (ctLUStmt (𝔽 := 𝔽) L ℓ pp x) xW Fin.elim0 j) =
          (ctLUStmt (𝔽 := 𝔽) L ℓ pp x).H ir) ↔
        ∑ g : DigIdx n m ℓ L d, phiCT pp.1 (finProdFinEquiv.symm ir).1 (finProdFinEquiv.symm ir).2 g
          (coefs (xW (slotW g.1 g.2.1)) g.2.2.1) =
          cmAt x (finProdFinEquiv.symm ir).1 (finProdFinEquiv.symm ir).2 := fun ir => by
      simp only [phi_ctLU, H_ctLU, zOf_ctLU, ← map_sum, algebraMap_injective.eq_iff, digOf]
      rw [(Fintype.equivFin (DigIdx n m ℓ L d)).symm.sum_comp (fun g => phiCT pp.1
        (finProdFinEquiv.symm ir).1 (finProdFinEquiv.symm ir).2 g (coefs (xW (slotW g.1 g.2.1)) g.2.2.1))]
    simp only [key]
    constructor
    · intro hk i rw
      have := hk (finProdFinEquiv (i, rw)); rwa [Equiv.symm_apply_apply] at this
    · intro hk ir; exact hk _ _
  simp only [RelLU, LNP22.Rel, LookupOK, hbal, hdeg, hinc, hsum, IsEmpty.forall_iff, and_true]
  have hz : ∀ (y : Rq q d) (c : Fin d), coefs y c = 0 → ZMod.val (coefs y c) < 2 ^ ℓ :=
    fun y c h0 => by rw [h0, ZMod.val_zero]; exact Nat.two_pow_pos ℓ
  constructor
  · rintro ⟨⟨hb, hd⟩, hr, ho⟩
    refine ⟨fun i rw => ?_, fun i c => ⟨?_, fun k => ?_, ?_⟩, hd, hb⟩
    · rw [tcom_row_eq (L := L) xW hℓd pp.1 i rw fun c hc => (hd i c).1 hc]
      exact (ho i rw).symm
    · by_cases hc : (c : ℕ) < L / ℓ
      · exact hr (i, ⟨jU, c, hc⟩)
      · exact hz _ c ((hd i c).1 (not_lt.mp hc))
    · by_cases hc : (c : ℕ) < d / ℓ
      · exact hr (i, ⟨jP k, c, by rw [bnd_jP]; exact hc⟩)
      · exact hz _ c ((hd i c).2.2 (not_lt.mp hc) k)
    · by_cases hc : (c : ℕ) < L / ℓ - 1
      · exact hr (i, ⟨jΩ, c, by rw [bnd_jΩ]; exact hc⟩)
      · exact hz _ c ((hd i c).2.1 (not_lt.mp hc))
  · rintro ⟨ho, hr, hd, hb⟩
    refine ⟨⟨hb, hd⟩, fun g => ?_, fun i rw => ?_⟩
    · obtain ⟨i, j, c, -⟩ := g
      exact (forall_fin_m2 (P := fun j => ZMod.val (coefs (xW (slotW i j)) c) < 2 ^ ℓ)).mpr
        ⟨(hr i c).1, (hr i c).2.1, (hr i c).2.2⟩ j
    · rw [← tcom_row_eq (L := L) xW hℓd pp.1 i rw fun c hc => (hd i c).1 hc]
      exact (ho i rw).symm

end Form

/-! ## `R^LU_CT` is an instance of `R_LU`; `R_CT` into `R_LU` -/

section Arithm

variable {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] {n m κ r s k : ℕ}

/-- **`R^LU_CT` is an instance of `R_LU`** (`subsec:ct-circuits`): for a CT statement and a witness
with `n ≤ ν` entries, `R_LU(γ)` on `ctLUStmt` and the laid-out witness is `R^LU_CT`, for every `γ`. -/
theorem rel_ctLU_iff {ν L ℓ : ℕ} (hℓd : ℓ ∣ d) (γ : ℝ)
    (pp : FPP q h (Option (Fin m)) d (HLParams q d κ (mW n m) r s k))
    (x : CALLA.Stmt (Fin h → ZMod q)) (w : WitLU q d m) (hx : x.length = n) (hw : w.length = n)
    (hν : n ≤ ν) :
    RelLU (negacyclic q d) γ (ctLUStmt (𝔽 := 𝔽) L ℓ pp x) (encodeLU (n := n) w) Fin.elim0 ↔
      RCTLU ν L m ℓ pp x w := by
  rw [rel_iff_form hℓd, rctlu_iff_form pp hx hw]
  exact ⟨fun h' => ⟨hν, h'⟩, fun h' => h'.2⟩

/-- `R_LU(γ)` (`RelLU`) on the `R_LU` statements of CT statements with `n` entries. -/
def RLU (n m h κ r s k ℓ L : ℕ) (γ : ℝ)
    (_pp : FPP q h (Option (Fin m)) d (HLParams q d κ (mW n m) r s k))
    (st : LUStmt (Rq q d) 𝔽 q d κ (mW n m) r 0 s k 1 (Fintype.card (DegIdx n m ℓ L d)) 0
      (Fintype.card (DigIdx n m ℓ L d)) (n * h))
    (w : (Fin (mW n m) → Rq q d) × (Fin 0 → Rq q d)) : Prop :=
  RelLU (negacyclic q d) γ st w.1 w.2

theorem length_of_rel_ctLUMap {L ℓ : ℕ} {γ : ℝ}
    {pp : FPP q h (Option (Fin m)) d (HLParams q d κ (mW n m) r s k)}
    {x : CALLA.Stmt (Fin h → ZMod q)} {xW : Fin (mW n m) → Rq q d} {mu : Fin 0 → Rq q d}
    (hr : RelLU (negacyclic q d) γ (ctLUMap (𝔽 := 𝔽) n L ℓ pp x) xW mu) : x.length = n := by
  by_contra hx
  have := hr.1.1 0
  simp only [ctLUMap, if_neg hx, qeval_linX, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    zero_add] at this
  exact one_ne_zero_Rq this

/-- **`R^LU_CT` into `R_LU`**: for transactions with exactly `n ≤ ν` entries,
`(ctLUMap, encodeLU, decodeLU)` is an arithmetization of `(R^LU_CT, R^LU_CT)` into
`(R_LU(γ), R_LU(1))`. -/
noncomputable def ctHyperArith (n ν L ℓ : ℕ) (hℓd : ℓ ∣ d) (hn : n ≤ ν) {γ : ℝ} :
    Arithmetization
      (fun (pp : FPP q h (Option (Fin m)) d (HLParams q d κ (mW n m) r s k)) x w =>
        x.length = n ∧ RCTLU ν L m ℓ pp x w)
      (fun pp x w => x.length = n ∧ RCTLU ν L m ℓ pp x w)
      (RLU (𝔽 := 𝔽) n m h κ r s k ℓ L γ) (RLU n m h κ r s k ℓ L 1) where
  map pp x := ctLUMap n L ℓ pp x
  wit _ _ w := (encodeLU w, Fin.elim0)
  lift _ _ w := decodeLU w.1
  complete pp x w hw := by
    show RelLU (negacyclic q d) 1 (ctLUMap n L ℓ pp x) (encodeLU w) Fin.elim0
    rw [ctLUMap, if_pos hw.1]
    exact (rel_ctLU_iff hℓd 1 pp x w hw.1 (hw.2.1.symm.trans hw.1) hn).mpr hw.2
  sound pp x w hw := by
    have hx := length_of_rel_ctLUMap (𝔽 := 𝔽) (γ := γ) hw
    have hw' : RelLU (negacyclic q d) γ (ctLUMap (𝔽 := 𝔽) n L ℓ pp x) w.1 w.2 := hw
    rw [ctLUMap, if_pos hx, show w.2 = Fin.elim0 from funext fun i => i.elim0,
      ← encodeLU_decodeLU w.1] at hw'
    exact ⟨hx, (rel_ctLU_iff hℓd γ pp x (decodeLU w.1) hx (by simp [decodeLU]) hn).mp hw'⟩

/-- **`R_CT` into `R_LU`**: `ctLUArith` (`thm:ct-lookup-arithmetization`) restricted to
transactions with exactly `n ≤ ν` entries, composed with `ctHyperArith`. -/
noncomputable def ctToHyper (n : ℕ) {ν L ℓ : ℕ} (hℓ : 0 < ℓ) (hℓL : ℓ ∣ L) (hℓd : ℓ ∣ d)
    (hL : L ≤ d) (hq : 2 * ν * (2 ^ ℓ) ^ 2 < q) (hn : n ≤ ν) {γ : ℝ} :
    Arithmetization
      (fun (pp : FPP q h (Option (Fin m)) d (HLParams q d κ (mW n m) r s k)) x w =>
        x.length = n ∧ RCT ν L m pp x w)
      (fun pp x w => x.length = n ∧ RCTh ν L m pp x w)
      (RLU (𝔽 := 𝔽) n m h κ r s k ℓ L γ) (RLU n m h κ r s k ℓ L 1) :=
  ((ctLUArith hℓ hℓL hℓd hL hq).restrict (fun _ x => x.length = n) (fun _ x => x.length = n)
    (fun _ _ h => h) (fun _ _ h => h)).comp (ctHyperArith n ν L ℓ hℓd hn)

end Arithm

/-- `ctToHyper` at the implementation's parameters (`Arith/Params.lean`): `q = qCALLA`, `d = 128`,
`L = 64`, `m = 5`, `h = 38`, digits of `ℓ = 2` bits, `ν = 128`, for transactions of exactly `17`
entries (the implementation's example `1 → 16`), any field `𝔽` over `ℤ_q` and any ABDLOP
dimensions `κ, r, s, k`. -/
noncomputable def ctToHyper_params (𝔽 : Type) [Field 𝔽] [Algebra (ZMod qCALLA) 𝔽]
    (κ r s k : ℕ) (γ : ℝ) :
    Arithmetization
      (fun (pp : FPP qCALLA 38 (Option (Fin 5)) 128 (HLParams qCALLA 128 κ (mW 17 5) r s k)) x w =>
        x.length = 17 ∧ RCT 128 64 5 pp x w)
      (fun pp x w => x.length = 17 ∧ RCTh 128 64 5 pp x w)
      (RLU (𝔽 := 𝔽) 17 5 38 κ r s k 2 64 γ) (RLU 17 5 38 κ r s k 2 64 1) :=
  ctToHyper 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end CALLA.Hyper
