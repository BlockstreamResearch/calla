import CALLA.Arith.Params
import CALLA.LNP22.Scheme

/-! # `R'_CT(γ)` as an instance of `R_LNP22`

Every line is a constraint of `R_LNP22` over the short witness `x = ((u_i, ρ_i)_i, ω)`, with no
long part. For transactions with exactly `n` entries, `ctStmt` builds the LNP22 statement, and
`ctLNP22Arith` is an arithmetization of `R'_CT` into `(R_LNP22(1), R_LNP22(γ))`; composed with
`ctArith` it gives `ctToLNP22`, an arithmetization of `R_CT` into `(R_LNP22(1), R_LNP22(γ))`.

* The witness `x ∈ R_q^{n(m+1)+1}` holds `u_i` at `slot i 0`, `ρ_{i,k}` at `slot i (k+1)` and `ω`
  at `slotω` (`encodeCT`, `decodeCT`); the user part `m_u` of the long message is empty.
* The constraints are in `𝓕`: `linX a b = Σ_t a_t x_t + b`, `linXs a = Σ_t a_t x_t*` and
  `quadSX D = Σ_t D_t x_t* x_t` are `Quad`s over `(x, x*)`.
* `Arithmetization.comp` composes arithmetizations; `Arithmetization.restrict` restricts both
  sides to statements of one shape. -/

open Matrix CALLA.LNP22

namespace CALLA

/-! ## Composing and restricting arithmetizations -/

namespace Arithmetization

variable {PP S W S' W' S'' W'' : Type} {R Rh : PP → S → W → Prop} {R' Rh' : PP → S' → W' → Prop}
  {R'' Rh'' : PP → S'' → W'' → Prop}

/-- The composite of two arithmetizations. -/
def comp (a : Arithmetization R Rh R' Rh') (b : Arithmetization R' Rh' R'' Rh'') :
    Arithmetization R Rh R'' Rh'' where
  map pp x := b.map pp (a.map pp x)
  wit pp x w := b.wit pp (a.map pp x) (a.wit pp x w)
  lift pp x w := a.lift pp x (b.lift pp (a.map pp x) w)
  complete _ _ _ h := b.complete _ _ _ (a.complete _ _ _ h)
  sound _ _ _ h := a.sound _ _ _ (b.sound _ _ _ h)

/-- Both sides restricted to the statements with `P`, resp. `P'`, when `map` preserves and
reflects them. -/
def restrict (a : Arithmetization R Rh R' Rh') (P : PP → S → Prop) (P' : PP → S' → Prop)
    (hP : ∀ pp x, P' pp (a.map pp x) → P pp x) (hP' : ∀ pp x, P pp x → P' pp (a.map pp x)) :
    Arithmetization (fun pp x w => P pp x ∧ R pp x w) (fun pp x w => P pp x ∧ Rh pp x w)
      (fun pp x w => P' pp x ∧ R' pp x w) (fun pp x w => P' pp x ∧ Rh' pp x w) where
  map := a.map
  wit := a.wit
  lift := a.lift
  complete _ _ _ h := ⟨hP' _ _ h.1, a.complete _ _ _ h.2⟩
  sound _ _ _ h := ⟨hP _ _ h.1, a.sound _ _ _ h.2⟩

end Arithmetization

namespace Arith

variable {q d : ℕ} [NeZero d] [Fact (1 < q)]

/-! ## Constraints in `𝓕` over `(x, x*)` -/

section Builders

variable {mL : ℕ}

/-- `Σ_t a_t x_t + b`. -/
noncomputable def linX (a : Fin mL → Rq q d) (b : Rq q d) : Quad (Wu mL 0) (Rq q d) :=
  (0, Sum.elim (Sum.elim a 0) 0, b)

/-- `Σ_t a_t x_t*`. -/
noncomputable def linXs (a : Fin mL → Rq q d) : Quad (Wu mL 0) (Rq q d) :=
  (0, Sum.elim (Sum.elim 0 a) 0, 0)

/-- `Σ_t D_t x_t* x_t`. -/
noncomputable def quadSX (D : Fin mL → Rq q d) : Quad (Wu mL 0) (Rq q d) :=
  (fromBlocks (fromBlocks 0 0 (diagonal D) 0) 0 0 0, 0, 0)

variable (x : Fin mL → Rq q d) (mu : Fin 0 → Rq q d)

theorem qeval_linX (a : Fin mL → Rq q d) (b : Rq q d) :
    qeval (linX a b) (extU (negacyclic q d) x mu) = ∑ t, a t * x t + b := by
  simp [qeval, linX, extU, dotProduct]

theorem qeval_linXs (a : Fin mL → Rq q d) :
    qeval (linXs a) (extU (negacyclic q d) x mu) = ∑ t, a t * star (x t) := by
  simp [qeval, linXs, extU, dotProduct, CTRing.vstar, star]

theorem qeval_quadSX (D : Fin mL → Rq q d) :
    qeval (quadSX D) (extU (negacyclic q d) x mu) = ∑ t, star (x t) * (D t * x t) := by
  simp [qeval, quadSX, extU, dotProduct, CTRing.vstar, star, mulVec, diagonal]

end Builders

/-! ## The witness layout -/

section Layout

variable {n m : ℕ}

/-- The number of short witness elements: `u_i, ρ_{i,1..m}` per entry, then `ω`. -/
def mL (n m : ℕ) : ℕ := n * (m + 1) + 1

/-- The slot of `u_i` (`j = 0`) or `ρ_{i,j−1}`. -/
def slot (i : Fin n) (j : Fin (m + 1)) : Fin (mL n m) := Fin.castSucc (finProdFinEquiv (i, j))

/-- The slot of `ω`. -/
def slotω : Fin (mL n m) := Fin.last _

/-- The entry `(u_i, ρ_i)` of a list, `(0, 0)` past its end, at position `j`. -/
noncomputable def entryAt (l : List (Rq q d × (Fin m → Rq q d))) (i : ℕ) (j : Fin (m + 1)) :
    Rq q d :=
  Fin.cases (l.getD i (0, 0)).1 (fun k => (l.getD i (0, 0)).2 k) j

/-- `wit`: the witness of `R'_CT` laid out as a short LNP22 witness. -/
noncomputable def encodeCT (w : WitCT' q d m) : Fin (mL n m) → Rq q d :=
  Fin.lastCases w.2 fun t => entryAt w.1 (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2

/-- `lift`: a short LNP22 witness read back as a witness of `R'_CT`. -/
noncomputable def decodeCT (x : Fin (mL n m) → Rq q d) : WitCT' q d m :=
  (List.ofFn fun i : Fin n => (x (slot i 0), fun k => x (slot i k.succ)), x slotω)

omit [NeZero d] [Fact (1 < q)] in
theorem encodeCT_slot (w : WitCT' q d m) (i : Fin n) (j : Fin (m + 1)) :
    encodeCT w (slot i j) = entryAt w.1 i j := by
  simp only [encodeCT, slot, Fin.lastCases_castSucc, Equiv.symm_apply_apply]

omit [NeZero d] [Fact (1 < q)] in
theorem encodeCT_slotω (w : WitCT' q d m) : encodeCT (n := n) w slotω = w.2 := by
  simp [encodeCT, slotω]

omit [NeZero d] [Fact (1 < q)] in
theorem decode_encode (w : WitCT' q d m) (hw : w.1.length = n) :
    decodeCT (encodeCT (n := n) w) = w := by
  obtain ⟨l, ω⟩ := w
  simp only [decodeCT, encodeCT_slot, encodeCT_slotω, Prod.mk.injEq, and_true]
  apply List.ext_getElem (by simp [hw])
  intro i h1 h2
  simp only [List.getElem_ofFn, entryAt, Fin.cases_zero, Fin.cases_succ]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

end Layout

/-! ## The statement -/

section Stmt

variable {n m h κ r s k : ℕ}

theorem sum_mL {M : Type} [AddCommMonoid M] (g : Fin (mL n m) → M) :
    ∑ t, g t = ∑ i : Fin n, ∑ j : Fin (m + 1), g (slot i j) + g slotω := by
  show ∑ t : Fin (n * (m + 1) + 1), g t = _
  rw [Fin.sum_univ_castSucc, ← Fintype.sum_prod_type',
    ← (finProdFinEquiv (m := n) (n := m + 1)).sum_comp]
  rfl

/-- The LNP22 parameters of the CT proof: ABDLOP's matrices, the placement of the norm masks and
the widths of the verifier's norm checks. -/
structure LParams (q d κ mLn r s k : ℕ) where
  abd : PP (Rq q d) κ mLn r 0 s k
  pos : Fin 3 × Fin 256 ↪ Fin s × Fin d
  σ : ℝ
  σρ : ℝ
  σi : Fin 3 → ℝ

/-- The sign and the commitment of entry `i` of a statement. -/
def sgnAt (x : Stmt (Fin h → ZMod q)) (i : ℕ) : Bool := (x.getD i (false, 0)).1
def cmAt (x : Stmt (Fin h → ZMod q)) (i : ℕ) : Fin h → ZMod q := (x.getD i (false, 0)).2

/-- Column `j` of the blinder or amount polynomial in row `r` of `V`: `j = 0` is the amount. -/
def optOf (j : Fin (m + 1)) : Option (Fin m) := Fin.cases none some j

/-- Row `r` of `V` restricted to the polynomial `j`, as an element of `R_q`. -/
noncomputable def Vpoly (V : Matrix (Fin h) (Option (Fin m) × Fin d) (ZMod q)) (rw : Fin h)
    (j : Fin (m + 1)) : Rq q d :=
  ofCoefs fun e => V rw (optOf j, e)

/-- The coefficients `a` of a function `Σ_{i,j} a_{i,j} x_{slot i j} + a_ω ω`. -/
def onSlots {M : Type} (a : Fin n → Fin (m + 1) → M) (aω : M) : Fin (mL n m) → M :=
  Fin.lastCases aω fun t => a (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2

theorem onSlots_slot {M : Type} (a : Fin n → Fin (m + 1) → M) (aω : M) (i : Fin n)
    (j : Fin (m + 1)) : onSlots a aω (slot i j) = a i j := by
  simp only [onSlots, slot, Fin.lastCases_castSucc, Equiv.symm_apply_apply]

theorem onSlots_slotω {M : Type} (a : Fin n → Fin (m + 1) → M) (aω : M) :
    onSlots (n := n) a aω slotω = aω := by
  simp [onSlots, slotω]

/-- The constant constraints: the opening rows `(i, r)`, then the range check, the blinder check
and `ct(T ω)`. -/
noncomputable def constCT (L : ℕ) (V : Matrix (Fin h) (Option (Fin m) × Fin d) (ZMod q))
    (x : Stmt (Fin h → ZMod q)) : (Fin n × Fin h) ⊕ Fin 3 → Quad (Wu (mL n m) 0) (Rq q d)
  | Sum.inl (i, rw) => linX (onSlots (fun i' j => if i' = i then star (Vpoly V rw j) else 0) 0)
      (-(algebraMap (ZMod q) (Rq q d) (cmAt x i rw)))
  | Sum.inr t => Fin.cases
      (quadSX (onSlots (fun _ j => if j = 0 then 1 else 0) 0) +
        linXs (onSlots (fun _ j => if j = 0 then -gad L else 0) 0))
      (Fin.cases
        (quadSX (onSlots (fun _ j => if j = 0 then 0 else 1) 0) +
          linXs (onSlots (fun _ j => if j = 0 then 0 else -gad d) 0))
        (fun _ => linX (onSlots (fun _ _ => 0) ζ) 0)) t

/-- The index of the constant constraints. -/
def eM (n h : ℕ) : (Fin n × Fin h) ⊕ Fin 3 ≃ Fin (n * h + 3) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv

/-- The row counts of the norm constraints: amounts, blinders, `ω`. -/
def miCT (n m : ℕ) : Fin 3 → ℕ := ![n, n * m, 1]

/-- The slots the norm constraints select. -/
def selCT (n m : ℕ) : (i : Fin 3) → Fin (miCT n m i) → Fin (mL n m) :=
  Fin.cases (fun i => slot i 0)
    (Fin.cases (fun t => slot (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2.succ)
      (Fin.cases (fun _ => slotω) fun i => i.elim0))

/-- **The LNP22 statement of a CT statement with `n` entries.** -/
noncomputable def ctStmt (ν L : ℕ) (pp : FPP q h (Option (Fin m)) d (LParams q d κ (mL n m) r s k))
    (x : Stmt (Fin h → ZMod q)) : LNP22.Stmt (Rq q d) d κ (mL n m) r 0 s k 1 (n * h + 3) 3 where
  pp := pp.2.abd
  f _ := linX (onSlots (fun i j => if j = 0 then (if sgnAt x i then -1 else 1) else 0) (-(ζ - 2))) 0
  F t := constCT L pp.1 x ((eM n h).symm t)
  mi := miCT n m
  Pm i := fun row col => if col = selCT n m i row then 1 else 0
  bound := ![Real.sqrt (ν * L), Real.sqrt (ν * m * d), ν * Real.sqrt L]
  pos := pp.2.pos
  σ := pp.2.σ
  σρ := pp.2.σρ
  σi := pp.2.σi

end Stmt

/-! ## The constraints of `ctStmt` on a laid-out witness -/

section Eval

variable {n m h κ r s k : ℕ} (xL : Fin (mL n m) → Rq q d) (mu : Fin 0 → Rq q d)

/-- The amount, blinders and quotient of a short witness. -/
def Uof (i : Fin n) : Rq q d := xL (slot i 0)
def Pof (i : Fin n) (k : Fin m) : Rq q d := xL (slot i k.succ)
def ωof : Rq q d := xL slotω

theorem sum_slots_zero {M : Type} [AddCommMonoid M] (g : Fin (m + 1) → M) :
    ∑ j : Fin (m + 1), (if j = 0 then g j else 0) = g 0 := by
  rw [Fin.sum_univ_succ]; simp

theorem sum_slots_succ {M : Type} [AddCommMonoid M] (g : Fin (m + 1) → M) :
    ∑ j : Fin (m + 1), (if j = 0 then 0 else g j) = ∑ k : Fin m, g k.succ := by
  rw [Fin.sum_univ_succ]; simp [Fin.succ_ne_zero]

/-- The balance constraint. -/
theorem qeval_ctStmt_f (ν L : ℕ) (pp : FPP q h (Option (Fin m)) d (LParams q d κ (mL n m) r s k))
    (x : Stmt (Fin h → ZMod q)) (i0 : Fin 1) :
    qeval ((ctStmt ν L pp x).f i0) (extU (negacyclic q d) xL mu) =
      ∑ i : Fin n, (if sgnAt x i then -Uof xL i else Uof xL i) - (ζ - 2) * ωof xL := by
  have hi : ∀ i : Fin n, ∑ j : Fin (m + 1),
      (if j = 0 then (if sgnAt x i then (-1 : Rq q d) else 1) else 0) * xL (slot i j) =
        if sgnAt x i then -Uof xL i else Uof xL i := fun i => by
    rw [Fin.sum_univ_succ]
    simp only [if_true, Fin.succ_ne_zero, if_false, zero_mul, Finset.sum_const_zero, add_zero, Uof]
    split_ifs <;> simp
  simp only [ctStmt, qeval_linX, sum_mL, onSlots_slot, onSlots_slotω, add_zero, hi, ωof]
  ring

/-- An opening row: `ct(Σ_j V_{r,j}* x_{i,j}) − cm_{i,r} = TCom(u_i, ρ_i)_r − cm_{i,r}`. -/
theorem ct_constCT_open (L : ℕ) (V : Matrix (Fin h) (Option (Fin m) × Fin d) (ZMod q))
    (x : Stmt (Fin h → ZMod q)) (i : Fin n) (rw : Fin h) :
    ct (qeval (constCT L V x (Sum.inl (i, rw))) (extU (negacyclic q d) xL mu)) =
      tcom V (fun o => o.elim (Uof xL i) (Pof xL i)) rw - cmAt x i rw := by
  simp only [constCT, qeval_linX, sum_mL, onSlots_slot, onSlots_slotω, zero_mul, add_zero]
  rw [← sub_eq_add_neg]
  simp only [ct]
  rw [(negacyclic q d).ct_sub, (negacyclic q d).ct_algebraMap]
  congr 1
  rw [Finset.sum_eq_single i (fun i' _ hi' => by simp [hi']) (by simp)]
  simp only [if_true]
  rw [(negacyclic q d).ct_sum]
  have hj : ∀ j : Fin (m + 1), (negacyclic q d).ct (star (Vpoly V rw j) * xL (slot i j)) =
      ∑ e, V rw (optOf j, e) * coefs (xL (slot i j)) e := fun j => by
    rw [show (negacyclic q d).ct (star (Vpoly V rw j) * xL (slot i j)) =
      ct (star (Vpoly V rw j) * xL (slot i j)) from rfl, ct_star_mul_eq]
    simp [Vpoly, coefs_ofCoefs]
  simp only [hj, tcom, mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_option, Option.elim,
    Fin.sum_univ_succ, optOf, Fin.cases_zero, Fin.cases_succ, Uof, Pof]

/-- The range check: `Σ_i u_i*(u_i − g_L)`. -/
theorem qeval_constCT_range (L : ℕ) (V : Matrix (Fin h) (Option (Fin m) × Fin d) (ZMod q))
    (x : Stmt (Fin h → ZMod q)) :
    qeval (constCT (n := n) L V x (Sum.inr 0)) (extU (negacyclic q d) xL mu) =
      ∑ i, star (Uof xL i) * (Uof xL i - gad L) := by
  have hi : ∀ i : Fin n, ∑ j : Fin (m + 1), star (xL (slot i j)) *
      ((if j = 0 then (1 : Rq q d) else 0) * xL (slot i j)) +
      ∑ j : Fin (m + 1), (if j = 0 then -gad L else 0) * star (xL (slot i j)) =
        star (Uof xL i) * (Uof xL i - gad L) := fun i => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [if_true, Fin.succ_ne_zero, if_false, zero_mul, mul_zero, Finset.sum_const_zero,
      add_zero, one_mul, Uof]
    ring
  have hc : constCT (n := n) L V x (Sum.inr 0) =
      quadSX (onSlots (fun _ j => if j = 0 then 1 else 0) 0) +
        linXs (onSlots (fun _ j => if j = 0 then -gad L else 0) 0) := rfl
  simp only [hc, qeval_add, qeval_quadSX, qeval_linXs, sum_mL, onSlots_slot,
    onSlots_slotω, zero_mul, mul_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => hi i

/-- The blinder check: `Σ_{i,k} ρ_{i,k}*(ρ_{i,k} − g_d)`. -/
theorem qeval_constCT_blind (L : ℕ) (V : Matrix (Fin h) (Option (Fin m) × Fin d) (ZMod q))
    (x : Stmt (Fin h → ZMod q)) :
    qeval (constCT (n := n) L V x (Sum.inr 1)) (extU (negacyclic q d) xL mu) =
      ∑ i, ∑ k, star (Pof xL i k) * (Pof xL i k - gad d) := by
  have hi : ∀ i : Fin n, ∑ j : Fin (m + 1), star (xL (slot i j)) *
      ((if j = 0 then (0 : Rq q d) else 1) * xL (slot i j)) +
      ∑ j : Fin (m + 1), (if j = 0 then 0 else -gad d) * star (xL (slot i j)) =
        ∑ k, star (Pof xL i k) * (Pof xL i k - gad d) := fun i => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [if_true, Fin.succ_ne_zero, if_false, zero_mul, mul_zero, zero_add, one_mul, Pof]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hc : constCT (n := n) L V x (Sum.inr 1) =
      quadSX (onSlots (fun _ j => if j = 0 then 0 else 1) 0) +
        linXs (onSlots (fun _ j => if j = 0 then 0 else -gad d) 0) := rfl
  simp only [hc, qeval_add, qeval_quadSX, qeval_linXs,
    sum_mL, onSlots_slot, onSlots_slotω, zero_mul, mul_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => hi i

/-- `ct(T ω) = −ω_{d−1}`. -/
theorem ct_constCT_top (L : ℕ) (V : Matrix (Fin h) (Option (Fin m) × Fin d) (ZMod q))
    (x : Stmt (Fin h → ZMod q)) :
    ct (qeval (constCT (n := n) L V x (Sum.inr 2)) (extU (negacyclic q d) xL mu)) =
      -coefs (ωof xL) top := by
  have e : qeval (constCT (n := n) L V x (Sum.inr 2)) (extU (negacyclic q d) xL mu) =
      ζ * ωof xL := by
    have hc : constCT (n := n) L V x (Sum.inr 2) = linX (onSlots (fun _ _ => 0) ζ) 0 := rfl
    simp only [hc, qeval_linX, sum_mL, onSlots_slot, onSlots_slotω, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero, ωof]
  rw [e, ct_eq, coefs_ζ_mul]
  simp [shift]

/-- The norm selectors pick the slots. -/
theorem Pm_mulVec (ν L : ℕ) (pp : FPP q h (Option (Fin m)) d (LParams q d κ (mL n m) r s k))
    (x : Stmt (Fin h → ZMod q)) (i : Fin 3) :
    (ctStmt ν L pp x).Pm i *ᵥ xL = fun row => xL (selCT n m i row) := by
  funext row
  simp [ctStmt, mulVec, dotProduct]

theorem cnorm_eq {ι : Type} [Fintype ι] (v : ι → Rq q d) :
    cnorm (negacyclic q d) v = Real.sqrt (∑ i, ∑ e, (lift (v i) e : ℝ) ^ 2) := rfl

end Eval

/-! ## `R_LNP22` on `ctStmt` as a property of the slots -/

section Form

variable {n m h κ r s k : ℕ}

theorem selCT_zero : selCT n m 0 = fun i => slot i 0 := rfl
theorem selCT_one :
    selCT n m 1 = fun t => slot (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2.succ := rfl
theorem selCT_two : selCT n m 2 = fun _ => slotω := rfl

/-- `R'_CT(γ)` read on the slots of a short witness: the balance, `ω_{d−1} = 0`, the opening rows,
the range and blinder checks, and the three norm bounds. -/
def CTform (ν L m : ℕ) (γ : ℝ) (pp : FPP q h (Option (Fin m)) d (LParams q d κ (mL n m) r s k))
    (x : Stmt (Fin h → ZMod q)) (xL : Fin (mL n m) → Rq q d) : Prop :=
  ∑ i : Fin n, (if sgnAt x i then -Uof xL i else Uof xL i) = (ζ - 2) * ωof xL ∧
  coefs (ωof xL) top = 0 ∧
  (∀ (i : Fin n) (rw : Fin h), cmAt x i rw = tcom pp.1 (fun o => o.elim (Uof xL i) (Pof xL i)) rw) ∧
  ct (∑ i, star (Uof xL i) * (Uof xL i - gad L)) = 0 ∧
  ct (∑ i, ∑ k, star (Pof xL i k) * (Pof xL i k - gad d)) = 0 ∧
  Real.sqrt (∑ i, ∑ j, (lift (Uof xL i) j : ℝ) ^ 2) ≤ γ * Real.sqrt (ν * L) ∧
  Real.sqrt (∑ i, ∑ k, ∑ j, (lift (Pof xL i k) j : ℝ) ^ 2) ≤ γ * Real.sqrt (ν * m * d) ∧
  Real.sqrt (∑ j, (lift (ωof xL) j : ℝ) ^ 2) ≤ γ * ν * Real.sqrt L

theorem forall_fin_three {P : Fin 3 → Prop} : (∀ t, P t) ↔ P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ t; fin_cases t <;> assumption

section Norms

variable (ν L : ℕ) (pp : FPP q h (Option (Fin m)) d (LParams q d κ (mL n m) r s k))
  (x : Stmt (Fin h → ZMod q)) (xL : Fin (mL n m) → Rq q d)

theorem cnorm_Pm0 : cnorm (negacyclic q d) ((ctStmt ν L pp x).Pm 0 *ᵥ xL) =
    Real.sqrt (∑ i, ∑ j, (lift (Uof xL i) j : ℝ) ^ 2) := by
  rw [Pm_mulVec, cnorm_eq]; rfl

theorem cnorm_Pm1 : cnorm (negacyclic q d) ((ctStmt ν L pp x).Pm 1 *ᵥ xL) =
    Real.sqrt (∑ i, ∑ k, ∑ j, (lift (Pof xL i k) j : ℝ) ^ 2) := by
  rw [Pm_mulVec, cnorm_eq]
  show Real.sqrt (∑ t : Fin (n * m), ∑ j, (lift (xL (slot (finProdFinEquiv.symm t).1
    (finProdFinEquiv.symm t).2.succ)) j : ℝ) ^ 2) = _
  rw [(finProdFinEquiv (m := n) (n := m)).symm.sum_comp
    (fun p => ∑ j, (lift (xL (slot p.1 p.2.succ)) j : ℝ) ^ 2), Fintype.sum_prod_type]
  rfl

theorem cnorm_Pm2 : cnorm (negacyclic q d) ((ctStmt ν L pp x).Pm 2 *ᵥ xL) =
    Real.sqrt (∑ j, (lift (ωof xL) j : ℝ) ^ 2) := by
  rw [Pm_mulVec, cnorm_eq]
  show Real.sqrt (∑ _t : Fin 1, ∑ j, (lift (xL slotω) j : ℝ) ^ 2) = _
  rw [Fin.sum_univ_one]; rfl

theorem bound_ctStmt :
    (ctStmt ν L pp x).bound 0 = Real.sqrt (ν * L) ∧
    (ctStmt ν L pp x).bound 1 = Real.sqrt (ν * m * d) ∧
    (ctStmt ν L pp x).bound 2 = ν * Real.sqrt L := ⟨rfl, rfl, rfl⟩

end Norms

/-- **`R_LNP22(γ)` on `ctStmt` is `R'_CT(γ)` on the slots.** -/
theorem rel_ctStmt_iff (ν L : ℕ) (γ : ℝ)
    (pp : FPP q h (Option (Fin m)) d (LParams q d κ (mL n m) r s k)) (x : Stmt (Fin h → ZMod q))
    (xL : Fin (mL n m) → Rq q d) (mu : Fin 0 → Rq q d) :
    LNP22.Rel (negacyclic q d) γ (ctStmt ν L pp x) xL mu ↔ CTform ν L m γ pp x xL := by
  have hf : (∀ i0 : Fin 1, qeval ((ctStmt ν L pp x).f i0) (extU (negacyclic q d) xL mu) = 0) ↔
      ∑ i : Fin n, (if sgnAt x i then -Uof xL i else Uof xL i) = (ζ - 2) * ωof xL := by
    constructor
    · intro h; have := h 0; rwa [qeval_ctStmt_f, sub_eq_zero] at this
    · intro h i0; rw [qeval_ctStmt_f, sub_eq_zero]; exact h
  have hF : (∀ t, (negacyclic q d).ct (qeval ((ctStmt ν L pp x).F t)
      (extU (negacyclic q d) xL mu)) = 0) ↔
      (∀ (i : Fin n) (rw : Fin h), cmAt x i rw =
        tcom pp.1 (fun o => o.elim (Uof xL i) (Pof xL i)) rw) ∧
      ct (∑ i, star (Uof xL i) * (Uof xL i - gad L)) = 0 ∧
      ct (∑ i, ∑ k, star (Pof xL i k) * (Pof xL i k - gad d)) = 0 ∧ coefs (ωof xL) top = 0 := by
    show (∀ t, (negacyclic q d).ct (qeval (constCT L pp.1 x ((eM n h).symm t))
      (extU (negacyclic q d) xL mu)) = 0) ↔ _
    rw [(eM n h).symm.forall_congr_left]
    simp only [Equiv.symm_symm, Equiv.symm_apply_apply, Sum.forall, Prod.forall, forall_fin_three]
    have e1 : ∀ i rw, (negacyclic q d).ct (qeval (constCT L pp.1 x (Sum.inl (i, rw)))
        (extU (negacyclic q d) xL mu)) = 0 ↔
        cmAt x i rw = tcom pp.1 (fun o => o.elim (Uof xL i) (Pof xL i)) rw := fun i rw => by
      rw [show (negacyclic q d).ct _ = ct _ from rfl, ct_constCT_open, sub_eq_zero, eq_comm]
    have e2 : (negacyclic q d).ct (qeval (constCT (n := n) L pp.1 x (Sum.inr 0))
        (extU (negacyclic q d) xL mu)) = ct (∑ i, star (Uof xL i) * (Uof xL i - gad L)) := by
      rw [qeval_constCT_range]
    have e3 : (negacyclic q d).ct (qeval (constCT (n := n) L pp.1 x (Sum.inr 1))
        (extU (negacyclic q d) xL mu)) =
        ct (∑ i, ∑ k, star (Pof xL i k) * (Pof xL i k - gad d)) := by
      rw [qeval_constCT_blind]
    have e4 : (negacyclic q d).ct (qeval (constCT (n := n) L pp.1 x (Sum.inr 2))
        (extU (negacyclic q d) xL mu)) = -coefs (ωof xL) top := ct_constCT_top xL mu L pp.1 x
    simp only [e1, e2, e3, e4, neg_eq_zero]
  have hN : (∀ i : Fin 3, cnorm (negacyclic q d) ((ctStmt ν L pp x).Pm i *ᵥ xL) ≤
      γ * (ctStmt ν L pp x).bound i) ↔
      Real.sqrt (∑ i, ∑ j, (lift (Uof xL i) j : ℝ) ^ 2) ≤ γ * Real.sqrt (ν * L) ∧
      Real.sqrt (∑ i, ∑ k, ∑ j, (lift (Pof xL i k) j : ℝ) ^ 2) ≤ γ * Real.sqrt (ν * m * d) ∧
      Real.sqrt (∑ j, (lift (ωof xL) j : ℝ) ^ 2) ≤ γ * ν * Real.sqrt L := by
    obtain ⟨b0, b1, b2⟩ := bound_ctStmt ν L pp x
    rw [forall_fin_three, cnorm_Pm0, cnorm_Pm1, cnorm_Pm2, b0, b1, b2]
    simp only [mul_assoc]
  rw [LNP22.Rel, hf, hF, hN, CTform]
  tauto

end Form

/-! ## From lists to slots -/

section Lists

variable {n m h κ r s k : ℕ}

omit [NeZero d] [Fact (1 < q)] in
theorem encode_decode (xL : Fin (mL n m) → Rq q d) : encodeCT (n := n) (decodeCT xL) = xL := by
  funext t
  refine Fin.lastCases ?_ (fun t' => ?_) t
  · exact encodeCT_slotω _
  · obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective t'
    show encodeCT (decodeCT xL) (slot p.1 p.2) = xL (slot p.1 p.2)
    rw [encodeCT_slot]
    simp only [entryAt, decodeCT, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    refine Fin.cases ?_ (fun k => ?_) p.2 <;> simp [p.1.2]

theorem getElem_zip_getD {α β : Type} (x : List α) (w : List β) (dx : α) (dw : β) (i : ℕ)
    (hi : i < (x.zip w).length) : (x.zip w)[i] = (x.getD i dx, w.getD i dw) := by
  have h1 : i < x.length := by have := hi; simp [List.length_zip] at this; omega
  have h2 : i < w.length := by have := hi; simp [List.length_zip] at this; omega
  rw [List.getElem_zip, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

theorem sum_zip_getD {α β M : Type} [AddCommMonoid M] {x : List α} {w : List β} (dx : α) (dw : β)
    (hx : x.length = n) (hw : w.length = n) (f : α × β → M) :
    ((x.zip w).map f).sum = ∑ i : Fin n, f (x.getD i dx, w.getD i dw) := by
  have hl : (x.zip w).length = n := by rw [List.length_zip, hx, hw, Nat.min_self]
  rw [sum_map_eq_sum_fin]
  exact Fintype.sum_equiv (finCongr hl) _ _ fun i => by
    rw [getElem_zip_getD x w dx dw]; rfl

theorem forall_zip_getD {α β : Type} {x : List α} {w : List β} (dx : α) (dw : β)
    (hx : x.length = n) (hw : w.length = n) (P : α × β → Prop) :
    (∀ p ∈ x.zip w, P p) ↔ ∀ i : Fin n, P (x.getD i dx, w.getD i dw) := by
  have hl : (x.zip w).length = n := by rw [List.length_zip, hx, hw, Nat.min_self]
  rw [forall_mem_iff_getElem]
  constructor
  · intro hP i
    have := hP (Fin.cast hl.symm i)
    rwa [getElem_zip_getD x w dx dw] at this
  · intro hP i
    have := hP (Fin.cast hl i)
    rwa [getElem_zip_getD x w dx dw]

/-- **`R'_CT(γ)` on lists of `n` entries is `CTform` on their slots.** -/
theorem rct'_iff_form (ν L : ℕ) (γ : ℝ)
    (pp : FPP q h (Option (Fin m)) d (LParams q d κ (mL n m) r s k)) {x : Stmt (Fin h → ZMod q)}
    {w : WitCT' q d m} (hx : x.length = n) (hw : w.1.length = n) :
    RCT' ν L m γ pp x w ↔ n ≤ ν ∧ CTform ν L m γ pp x (encodeCT w) := by
  have hU : ∀ i : Fin n, Uof (encodeCT w) i = (w.1.getD i (0, 0)).1 := fun i => by
    simp [Uof, encodeCT_slot, entryAt]
  have hP : ∀ (i : Fin n) (k : Fin m), Pof (encodeCT w) i k = (w.1.getD i (0, 0)).2 k := fun i k => by
    simp [Pof, encodeCT_slot, entryAt]
  have hP' : ∀ i : Fin n, Pof (encodeCT w) i = (w.1.getD i (0, 0)).2 := fun i => funext (hP i)
  have hω : ωof (encodeCT (n := n) w) = w.2 := encodeCT_slotω w
  simp only [RCT', CTform, hU, hP, hP', hω, sgnAt, cmAt,
    sum_zip_getD (false, 0) (0, 0) hx hw, forall_zip_getD (false, 0) (0, 0) hx hw, hx, hw,
    funext_iff]
  constructor
  · rintro ⟨-, hν, h1, h2, h3, h4, h4', h5, h6, h7⟩
    exact ⟨hν, h4, h4', h1, h2, h3, h5, h6, h7⟩
  · rintro ⟨hν, h4, h4', h1, h2, h3, h5, h6, h7⟩
    exact ⟨trivial, hν, h1, h2, h3, h4, h4', h5, h6, h7⟩

end Lists

/-! ## The arithmetizations -/

section Arithm

variable {n m h κ r s k : ℕ}

/-- `map`: the LNP22 statement `ctStmt` of a CT statement with exactly `n` entries; a statement of
any other length goes to one whose zero constraint is `1 = 0`, which no witness satisfies. -/
noncomputable def ctMap (n ν L : ℕ) (pp : FPP q h (Option (Fin m)) d (LParams q d κ (mL n m) r s k))
    (x : Stmt (Fin h → ZMod q)) : LNP22.Stmt (Rq q d) d κ (mL n m) r 0 s k 1 (n * h + 3) 3 :=
  if x.length = n then ctStmt ν L pp x else { ctStmt ν L pp x with f := fun _ => linX 0 1 }

/-- `R_LNP22(γ)` (`LNP22.Rel`) on the LNP22 statements of CT statements with `n` entries. -/
def RLNP22 (n m h κ r s k : ℕ) (γ : ℝ)
    (_pp : FPP q h (Option (Fin m)) d (LParams q d κ (mL n m) r s k))
    (st : LNP22.Stmt (Rq q d) d κ (mL n m) r 0 s k 1 (n * h + 3) 3)
    (w : (Fin (mL n m) → Rq q d) × (Fin 0 → Rq q d)) : Prop :=
  LNP22.Rel (negacyclic q d) γ st w.1 w.2

theorem one_ne_zero_Rq : (1 : Rq q d) ≠ 0 := by
  intro h1
  have := congrArg (fun f => coefs f 0) h1
  simp only [coefs_zero, Pi.zero_apply] at this
  rw [show coefs (1 : Rq q d) = Pi.single 0 1 from (negacyclic q d).coef_one] at this
  simp at this

theorem length_of_rel_ctMap {ν L : ℕ} {γ : ℝ}
    {pp : FPP q h (Option (Fin m)) d (LParams q d κ (mL n m) r s k)} {x : Stmt (Fin h → ZMod q)}
    {xL : Fin (mL n m) → Rq q d} {mu : Fin 0 → Rq q d}
    (hr : LNP22.Rel (negacyclic q d) γ (ctMap n ν L pp x) xL mu) : x.length = n := by
  by_contra hx
  have := hr.1 0
  simp only [ctMap, if_neg hx, qeval_linX, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    zero_add] at this
  exact one_ne_zero_Rq this

/-- **`R'_CT(γ)` is an instance of `R_LNP22`**: for transactions with exactly `n ≤ ν` entries,
`(ctMap, encodeCT, decodeCT)` is an arithmetization of `(R'_CT(1), R'_CT(γ))` into
`(R_LNP22(1), R_LNP22(γ))`, i.e. `LNP22.Rel` on `LNP22.Stmt`. -/
noncomputable def ctLNP22Arith (n ν L : ℕ) {γ : ℝ} (hn : n ≤ ν) :
    Arithmetization
      (fun (pp : FPP q h (Option (Fin m)) d (LParams q d κ (mL n m) r s k)) x w =>
        x.length = n ∧ RCT' ν L m γ pp x w)
      (fun pp x w => x.length = n ∧ RCT' ν L m 1 pp x w)
      (RLNP22 n m h κ r s k γ) (RLNP22 n m h κ r s k 1) where
  map pp x := ctMap n ν L pp x
  wit _ _ w := (encodeCT w, Fin.elim0)
  lift _ _ w := decodeCT w.1
  complete pp x w hw := by
    show LNP22.Rel _ 1 (ctMap n ν L pp x) (encodeCT w) Fin.elim0
    rw [ctMap, if_pos hw.1]
    exact (rel_ctStmt_iff ν L 1 pp x _ _).mpr
      ((rct'_iff_form ν L 1 pp hw.1 (hw.2.1.symm.trans hw.1)).mp hw.2).2
  sound pp x w hw := by
    have hx := length_of_rel_ctMap (γ := γ) hw
    refine ⟨hx, (rct'_iff_form ν L γ pp hx (by simp [decodeCT])).mpr ⟨hn, ?_⟩⟩
    rw [encode_decode]
    have hw' : LNP22.Rel (negacyclic q d) γ (ctMap n ν L pp x) w.1 w.2 := hw
    rw [ctMap, if_pos hx] at hw'
    exact (rel_ctStmt_iff ν L γ pp x w.1 w.2).mp hw'

/-- **`R_CT` into `R_LNP22`**: `ctArith` restricted to transactions with exactly `n ≤ ν` entries,
composed with `ctLNP22Arith`. -/
noncomputable def ctToLNP22 (n : ℕ) {ν L : ℕ} {γ : ℝ} (hn : n ≤ ν) (hγ : 1 ≤ γ) (hL : L ≤ d)
    (hm : 1 ≤ m) (hq₁ : γ ^ 2 * ν * m * d + γ * ν * m * d < q)
    (hq₂ : 3 * (γ * ν * Real.sqrt L) + ν < q) :
    Arithmetization
      (fun (pp : FPP q h (Option (Fin m)) d (LParams q d κ (mL n m) r s k)) x w =>
        x.length = n ∧ RCT ν L m pp x w)
      (fun pp x w => x.length = n ∧ RCTh ν L m pp x w)
      (RLNP22 n m h κ r s k γ) (RLNP22 n m h κ r s k 1) :=
  ((ctArith hγ hL hm hq₁ hq₂).restrict (fun _ x => x.length = n) (fun _ x => x.length = n)
    (fun _ _ h => h) (fun _ _ h => h)).comp (ctLNP22Arith n ν L hn)

end Arithm

/-- Transactions of `n ≤ ν` zero-amount entries with zero blinders are in `R_CT` (the source
relations restricted to `n` entries are not empty). -/
theorem rct_zeros {P' : Type} {ν L m n h : ℕ} (hn : n ≤ ν) (pp : FPP q h (Option (Fin m)) d P') :
    RCT ν L m pp (List.replicate n (false, (ctCom h L m P').com pp (0, ()) 0))
      (List.replicate n ((0, ()), 0)) := by
  refine ⟨by simpa using hn, ?_, fun _ => ?_⟩
  · refine List.forall₂_iff_get.mpr ⟨by simp, fun i _ _ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_replicate]
    refine ⟨Nat.two_pow_pos L, Nat.two_pow_pos L, rfl, fun k j => ⟨fun _ => Or.inl ?_, fun _ => ?_⟩⟩ <;>
      simp
  · rw [entries_eq', List.zip_replicate']
    simp [signed]

/-! ## At the paper's parameters -/

/-- `ctToLNP22` at the implementation's parameters (`Params.lean`): `q = qCALLA`, `d = 128`,
`L = 64`, `m = 5`, `h = 38`, `γ = 1000`, for transactions of exactly `3` entries and `ν = 26`,
with `s = 6` blocks for the `3 · 256` norm-mask coefficients (`s d ≥ 768`; with fewer blocks the
parameters have no mask placement) and any ABDLOP dimensions `κ, r, k`. -/
noncomputable def ctToLNP22_params (κ r k : ℕ) :
    Arithmetization
      (fun (pp : FPP qCALLA 38 (Option (Fin 5)) 128 (LParams qCALLA 128 κ (mL 3 5) r 6 k)) x w =>
        x.length = 3 ∧ RCT 26 64 5 pp x w)
      (fun pp x w => x.length = 3 ∧ RCTh 26 64 5 pp x w)
      (RLNP22 3 5 38 κ r 6 k 1000) (RLNP22 3 5 38 κ r 6 k 1) :=
  ctToLNP22 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; rw [sqrt_64]; norm_num)

end Arith

end CALLA
