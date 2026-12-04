import CALLA.LNP22.Extract
import CALLA.LNP22.MSIS
import CALLA.LNP22.Probability
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Knowledge soundness of one LNP22 attempt (`thm:lnp22`)

The generic extraction bound (`TreeSpec.extract_bound`) for the interactive LNP22 protocol of
`fig:lnp22`, one attempt (an abort is a rejection).

* **The MSIS game** (`sec:preliminaries`): a uniform matrix, and a nonzero kernel vector whose
  coefficients' centred lifts are at most `β`. The matrix is `[A ‖ A_ρ]`.
* **The cheating prover** (`KSProver`), deterministic given its coins `ω`. Its messages are
  functions of the challenges so far:
  - `t_A` first;
  - `(t_B, t_p)` after optional **pre-rounds**;
  - `z_i` after `R`;
  - optional **mid-rounds**;
  - `p̂` after `ψ`;
  - `(t_y, t_Φ, v)` after `ϑ`;
  - `(z, z_ρ)` after `c`.

  The constraints of the statement may depend on the pre-rounds, `R` and the mid-rounds (in
  HyperLNP22 they hold the prover's `v`, `g`, sent after `R`); plain LNP22 fixes them from the
  coins (`KSProver.withF`). HyperLNP22 and the
  CA protocol use the slots; plain LNP22 leaves them `Unit`.
* **The tree of three runs** (`treeAt`) and its interpretation:
  - its kernel vector if nonzero (an MSIS solution, `interpAt_inl`);
  - otherwise its opening `(x̄, ρ̄)`. Two trees with different openings give an MSIS solution
    (`twoAt_isMSIS`), and an opening outside the bad sets is a witness (`rel_at`). -/

open ENNReal Matrix

namespace CALLA.LNP22

variable {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M K : ℕ}

/-! ## The MSIS game -/

/-- An MSIS solution (`sec:preliminaries`) for `A`: nonzero, in the kernel, with every
coefficient's centred
lift at most `β`. -/
def IsMSIS {ι : Type} [Fintype ι] (β : ℝ) (A : Matrix (Fin κ) ι R) (u : ι → R) : Prop :=
  u ≠ 0 ∧ A *ᵥ u = 0 ∧ ∀ i e, |(((Rg.coef (u i) e).valMinAbs : ℤ) : ℝ)| ≤ β

open scoped Classical in
/-- `Adv^MSIS_B`: a uniform `A`, and `B` outputs an MSIS solution for it. -/
noncomputable def msisAdv [Fintype R] [DecidableEq R] {ι : Type} [Fintype ι] [DecidableEq ι] (β : ℝ)
    (B : Matrix (Fin κ) ι R → PMF (Option (ι → R))) : ℝ≥0∞ :=
  ((PMF.uniformOfFintype (Matrix (Fin κ) ι R)).bind fun A =>
    (B A).map fun ou => decide (∃ u, ou = some u ∧ IsMSIS Rg β A u)) true

/-- A coefficient's centred lift is at most the norm. -/
theorem abs_coef_le_cnorm {ι : Type} [Fintype ι] (u : ι → R) (i : ι) (e : Fin d) :
    |(((Rg.coef (u i) e).valMinAbs : ℤ) : ℝ)| ≤ cnorm Rg u := by
  unfold cnorm
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  calc (((Rg.coef (u i) e).valMinAbs : ℤ) : ℝ) ^ 2
      ≤ ∑ e', (((Rg.coef (u i) e').valMinAbs : ℤ) : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun e' => (((Rg.coef (u i) e').valMinAbs : ℤ) : ℝ) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ e)
    _ ≤ ∑ i', ∑ e', (((Rg.coef (u i') e').valMinAbs : ℤ) : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun i' => ∑ e', (((Rg.coef (u i') e').valMinAbs : ℤ) : ℝ) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- A short nonzero kernel vector of `[A ‖ A_ρ]`, with norms `β₁`, `β₂`, is an MSIS solution with
`β = max β₁ β₂`. -/
theorem isMSIS_of_cnorm (A : Matrix (Fin κ) (Fin m) R) (Aρ : Matrix (Fin κ) (Fin r) R)
    (u : (Fin m → R) × (Fin r → R)) (h0 : u ≠ 0) (hk : A *ᵥ u.1 + Aρ *ᵥ u.2 = 0) {β₁ β₂ : ℝ}
    (h₁ : cnorm Rg u.1 ≤ β₁) (h₂ : cnorm Rg u.2 ≤ β₂) :
    IsMSIS Rg (max β₁ β₂) (fromCols A Aρ) (Sum.elim u.1 u.2) := by
  refine ⟨fun h => h0 (Prod.ext ?_ ?_), by rw [fromCols_mulVec_sumElim, hk], ?_⟩
  · funext i; exact congrFun h (Sum.inl i)
  · funext i; exact congrFun h (Sum.inr i)
  · rintro (i | i) e
    · exact (abs_coef_le_cnorm Rg u.1 i e).trans (h₁.trans (le_max_left _ _))
    · exact (abs_coef_le_cnorm Rg u.2 i e).trans (h₂.trans (le_max_right _ _))

/-! ## The statement and the cheating prover -/

/-- The statement with `A`, `A_ρ` from the coins and the constraints `f`, `F`; `mi` stays `st₀`'s. -/
def stAt (st₀ : Stmt R d κ m r n s k N M K)
    (AA : Matrix (Fin κ) (Fin m) R × Matrix (Fin κ) (Fin r) R) (f : Fin N → Quad (Wu m n) R)
    (F : Fin M → Quad (Wu m n) R) : Stmt R d κ m r n s k N M K :=
  { st₀ with pp := { st₀.pp with A := AA.1, Aρ := AA.2 }, f := f, F := F }

/-- The challenge `R = (R_i)`. -/
abbrev RCh (d K : ℕ) (mi : Fin K → ℕ) := (i : Fin K) → Matrix (Fin 256) (Fin (mi i) × Fin d) ℤ

/-- The challenge `ψ`. -/
abbrev PsiCh (q k M K : ℕ) := Fin k → Fin M ⊕ Fin K × Fin 256 → ZMod q

/-- The challenge `ϑ`. -/
abbrev ThetaCh (R : Type) (N k : ℕ) := Fin N ⊕ Fin k → R

/-- The challenges before `c`: the pre-rounds, `R`, the mid-rounds, `ψ`, `ϑ`. -/
abbrev KPx (R : Type) (q d k N M K : ℕ) (mi : Fin K → ℕ) (Pre Mid : Type) :=
  Pre × RCh d K mi × Mid × PsiCh q k M K × ThetaCh R N k

/-- **A cheating prover**, deterministic given its coins `ω`: every message is a function of the
coins and the challenges sent before it, and so are the constraints of the statement. -/
structure KSProver (R : Type) (q d κ m r n s k N M K : ℕ) (mi : Fin K → ℕ) (Ω Pre Mid : Type) where
  tA : Ω → Fin κ → R
  tB : Ω → Pre → L n s → R
  tp : Ω → Pre → Fin k → R
  zs : Ω → Pre → RCh d K mi → Fin K → Fin 256 → ℤ
  phat : Ω → Pre → RCh d K mi → Mid → PsiCh q k M K → Fin k → R
  ty : Ω → Pre → RCh d K mi → Mid → PsiCh q k M K → ThetaCh R N k → Fin κ → R
  tΦ : Ω → Pre → RCh d K mi → Mid → PsiCh q k M K → ThetaCh R N k → R
  v : Ω → Pre → RCh d K mi → Mid → PsiCh q k M K → ThetaCh R N k → R
  z : Ω → Pre → RCh d K mi → Mid → PsiCh q k M K → ThetaCh R N k → R → Fin m → R
  zρ : Ω → Pre → RCh d K mi → Mid → PsiCh q k M K → ThetaCh R N k → R → Fin r → R
  fF : Ω → Pre → RCh d K mi → Mid → Fin N → Quad (Wu m n) R
  FF : Ω → Pre → RCh d K mi → Mid → Fin M → Quad (Wu m n) R

section Prover

variable (st₀ : Stmt R d κ m r n s k N M K) {Ω Pre Mid : Type}
  (P : KSProver R q d κ m r n s k N M K st₀.mi Ω Pre Mid)
  (AAof : Ω → Matrix (Fin κ) (Fin m) R × Matrix (Fin κ) (Fin r) R)

/-- The statement at the coins, the pre-rounds, `R` and the mid-rounds. -/
def stP (ω : Ω) (pre : Pre) (Rc : RCh d K st₀.mi) (mid : Mid) : Stmt R d κ m r n s k N M K :=
  stAt st₀ (AAof ω) (P.fF ω pre Rc mid) (P.FF ω pre Rc mid)

/-- The prover with constraints chosen from the coins alone, as in plain LNP22. -/
def KSProver.withF (f₀ : Ω → Fin N → Quad (Wu m n) R) (F₀ : Ω → Fin M → Quad (Wu m n) R) :
    KSProver R q d κ m r n s k N M K st₀.mi Ω Pre Mid :=
  { P with fF := fun ω _ _ _ => f₀ ω, FF := fun ω _ _ _ => F₀ ω }

/-- `RBad` reads neither `A`, `A_ρ` nor the constraints: it is the same at every `stAt st₀`. -/
theorem RBad_stAt (AA : Matrix (Fin κ) (Fin m) R × Matrix (Fin κ) (Fin r) R)
    (f : Fin N → Quad (Wu m n) R) (F : Fin M → Quad (Wu m n) R) (O : Opening R m r) (tB : L n s → R)
    (γ : ℝ) (Rc : RCh d K st₀.mi) :
    RBad Rg (stAt st₀ AA f F) O tB γ Rc ↔ RBad Rg st₀ O tB γ Rc :=
  Iff.rfl

/-- The transcript of the run with challenges `(π, c)`. -/
def trAt (ω : Ω) (π : KPx R q d k N M K st₀.mi Pre Mid) (c : R) : Transcript R κ m r n s k K :=
  ⟨P.tA ω, P.tB ω π.1, P.tp ω π.1, P.zs ω π.1 π.2.1, P.phat ω π.1 π.2.1 π.2.2.1 π.2.2.2.1,
    P.ty ω π.1 π.2.1 π.2.2.1 π.2.2.2.1 π.2.2.2.2, P.tΦ ω π.1 π.2.1 π.2.2.1 π.2.2.2.1 π.2.2.2.2,
    P.v ω π.1 π.2.1 π.2.2.1 π.2.2.2.1 π.2.2.2.2, P.z ω π.1 π.2.1 π.2.2.1 π.2.2.2.1 π.2.2.2.2 c,
    P.zρ ω π.1 π.2.1 π.2.2.1 π.2.2.2.1 π.2.2.2.2 c⟩

/-- The verifier's challenges of the run. -/
def chAt (π : KPx R q d k N M K st₀.mi Pre Mid) (c : R) : Chal R q d k N M K st₀.mi :=
  ⟨π.2.1, π.2.2.2.1, π.2.2.2.2, c⟩

/-- The verifier accepts the run, norms included. -/
def accAt (ω : Ω) (π : KPx R q d k N M K st₀.mi Pre Mid) (c : R) : Prop :=
  verify Rg (stP st₀ P AAof ω π.1 π.2.1 π.2.2.1) (chAt st₀ π c) (trAt st₀ P ω π c)

/-- The tree of three runs with the same earlier challenges. -/
def treeAt (ω : Ω) (π : KPx R q d k N M K st₀.mi Pre Mid) (cs : Fin 3 → R) :
    Tree R q d κ m r n s k N M K st₀.mi :=
  ⟨P.tA ω, P.tB ω π.1, P.tp ω π.1, P.zs ω π.1 π.2.1, P.phat ω π.1 π.2.1 π.2.2.1 π.2.2.2.1,
    P.ty ω π.1 π.2.1 π.2.2.1 π.2.2.2.1 π.2.2.2.2, P.tΦ ω π.1 π.2.1 π.2.2.1 π.2.2.2.1 π.2.2.2.2,
    P.v ω π.1 π.2.1 π.2.2.1 π.2.2.2.1 π.2.2.2.2, π.2.1, π.2.2.2.1, π.2.2.2.2, cs,
    fun i => P.z ω π.1 π.2.1 π.2.2.1 π.2.2.2.1 π.2.2.2.2 (cs i),
    fun i => P.zρ ω π.1 π.2.1 π.2.2.1 π.2.2.2.1 π.2.2.2.2 (cs i)⟩

open scoped Classical in
/-- The tree's kernel vector if it is nonzero, else its opening `(x̄, ρ̄)`. -/
noncomputable def interpAt (ω : Ω) (π : KPx R q d k N M K st₀.mi Pre Mid) (cs : Fin 3 → R) :
    (Fin m ⊕ Fin r → R) ⊕ ((Fin m → R) × (Fin r → R)) :=
  if (treeAt st₀ P ω π cs).ker = 0 then Sum.inr ((treeAt st₀ P ω π cs).xbar, (treeAt st₀ P ω π cs).ρbar)
  else Sum.inl (Sum.elim (treeAt st₀ P ω π cs).ker.1 (treeAt st₀ P ω π cs).ker.2)

/-- The kernel vector of two trees at the same coins. -/
def twoAt (ω : Ω) (π : KPx R q d k N M K st₀.mi Pre Mid) (cs : Fin 3 → R)
    (π' : KPx R q d k N M K st₀.mi Pre Mid) (cs' : Fin 3 → R) : Fin m ⊕ Fin r → R :=
  Sum.elim (Tree.ker2 (treeAt st₀ P ω π cs) (treeAt st₀ P ω π' cs')).1
    (Tree.ker2 (treeAt st₀ P ω π cs) (treeAt st₀ P ω π' cs')).2

/-- The witness `(x, m_u)` of an opening: `m = t_B − B ρ`. -/
noncomputable def witAt (ω : Ω) (π : KPx R q d k N M K st₀.mi Pre Mid)
    (o : (Fin m → R) × (Fin r → R)) : (Fin m → R) × (Fin n → R) :=
  (o.1, mOf (stP st₀ P AAof ω π.1 π.2.1 π.2.2.1) ⟨o.1, o.2⟩ (P.tB ω π.1) ∘ Sum.inl)

/-- The three bad sets of `rel_of_tree`, at an opening. -/
def badAt (γ : ℝ) (ω : Ω) (o : (Fin m → R) × (Fin r → R)) (π : KPx R q d k N M K st₀.mi Pre Mid) :
    Prop :=
  RBad Rg (stP st₀ P AAof ω π.1 π.2.1 π.2.2.1) ⟨o.1, o.2⟩ (P.tB ω π.1) γ π.2.1 ∨
    ψBad Rg (stP st₀ P AAof ω π.1 π.2.1 π.2.2.1) ⟨o.1, o.2⟩ (P.tB ω π.1) (P.tp ω π.1) π.2.1
      (P.zs ω π.1 π.2.1) π.2.2.2.1 ∨
    ϑBad Rg (stP st₀ P AAof ω π.1 π.2.1 π.2.2.1) ⟨o.1, o.2⟩ (P.tB ω π.1) (P.tp ω π.1) π.2.1
      (P.zs ω π.1 π.2.1) π.2.2.2.1 (P.phat ω π.1 π.2.1 π.2.2.1 π.2.2.2.1) π.2.2.2.2

end Prover

/-! ## The tree lemmas -/

omit [NeZero d] [Algebra (ZMod q) R] in
/-- **The two-tree kernel vector from the linear checks alone**: it holds for two trees whose
statements share `A`, `A_ρ` but differ in their constraints. -/
theorem ker2_mem_of_linear {st : Stmt R d κ m r n s k N M K} (A : Matrix (Fin κ) (Fin m) R)
    (Aρ : Matrix (Fin κ) (Fin r) R) (T T' : Tree R q d κ m r n s k N M K st.mi)
    (hT : ∀ i, A *ᵥ T.z i + Aρ *ᵥ T.zρ i = T.c i • T.tA + T.ty)
    (hT' : ∀ i, A *ᵥ T'.z i + Aρ *ᵥ T'.zρ i = T'.c i • T'.tA + T'.ty) (hA : T'.tA = T.tA) :
    A *ᵥ (Tree.ker2 T T').1 + Aρ *ᵥ (Tree.ker2 T T').2 = 0 := by
  have hd : ∀ X : Tree R q d κ m r n s k N M K st.mi,
      (∀ i, A *ᵥ X.z i + Aρ *ᵥ X.zρ i = X.c i • X.tA + X.ty) →
      A *ᵥ (X.z 1 - X.z 0) + Aρ *ᵥ (X.zρ 1 - X.zρ 0) = (X.c 1 - X.c 0) • X.tA := by
    intro X hX
    have h1 := hX 1
    have h0 := hX 0
    rw [mulVec_sub, mulVec_sub, sub_smul]
    calc A *ᵥ X.z 1 - A *ᵥ X.z 0 + (Aρ *ᵥ X.zρ 1 - Aρ *ᵥ X.zρ 0)
        = (A *ᵥ X.z 1 + Aρ *ᵥ X.zρ 1) - (A *ᵥ X.z 0 + Aρ *ᵥ X.zρ 0) := by abel
      _ = _ := by rw [h1, h0]; abel
  have e : A *ᵥ (Tree.ker2 T T').1 + Aρ *ᵥ (Tree.ker2 T T').2 =
      (T.c 1 - T.c 0) • (A *ᵥ (T'.z 1 - T'.z 0) + Aρ *ᵥ (T'.zρ 1 - T'.zρ 0)) -
        (T'.c 1 - T'.c 0) • (A *ᵥ (T.z 1 - T.z 0) + Aρ *ᵥ (T.zρ 1 - T.zρ 0)) := by
    simp only [Tree.ker2, mulVec_sub, mulVec_smul, smul_add, smul_sub]
    abel
  rw [e, hd T' hT', hd T hT, hA, smul_smul, smul_smul, mul_comm, sub_self]

omit [NeZero d] [Algebra (ZMod q) R] in
/-- A tree's own opening has a zero difference vector. -/
theorem diffKer_opening {st : Stmt R d κ m r n s k N M K} (T : Tree R q d κ m r n s k N M K st.mi)
    (h01 : IsUnit (T.c 1 - T.c 0)) : T.diffKer T.opening = 0 := by
  refine Prod.ext ?_ ?_
  · simp only [Tree.diffKer, Tree.opening, Prod.fst_zero]
    rw [Tree.smul_xbar h01, sub_self]
  · simp only [Tree.diffKer, Tree.opening, Prod.snd_zero]
    rw [Tree.smul_ρbar h01, sub_self]

/-- `β` of the MSIS game: the larger of the two kernel-vector norms of `cnorm_ker_le`. -/
noncomputable def βks (st₀ : Stmt R d κ m r n s k N M K) (η : ℝ) : ℝ :=
  max (4 * η * (st₀.σ * Real.sqrt (2 * m * d))) (4 * η * (st₀.σρ * Real.sqrt (2 * r * d)))

section Lemmas

variable (st₀ : Stmt R d κ m r n s k N M K) {Ω Pre Mid : Type}
  (P : KSProver R q d κ m r n s k N M K st₀.mi Ω Pre Mid)
  (AAof : Ω → Matrix (Fin κ) (Fin m) R × Matrix (Fin κ) (Fin r) R) (C : Finset R)

/-- The tree of three accepted runs passes the equality checks, and its norms are checked. -/
theorem treeAt_accepts {ω : Ω} {π : KPx R q d k N M K st₀.mi Pre Mid} {cs : Fin 3 → R}
    (h : ∀ i, accAt Rg st₀ P AAof ω π (cs i)) :
    Tree.Accepts (st := stP st₀ P AAof ω π.1 π.2.1 π.2.2.1) Rg (treeAt st₀ P ω π cs) ∧
      ∀ i, normsOK Rg (stP st₀ P AAof ω π.1 π.2.1 π.2.2.1) ((treeAt st₀ P ω π cs).tr i) :=
  ⟨fun i => (h i).2, fun i => (h i).1⟩

variable {C}

/-- **The tree's kernel vector is an MSIS solution.** -/
theorem interpAt_inl {η : ℝ} (hη : 0 ≤ η)
    (hshort : ∀ c ∈ C, ∀ c' ∈ C, ShortMul Rg η (c - c')) {ω : Ω}
    {π : KPx R q d k N M K st₀.mi Pre Mid} {cs : Fin 3 → R} {u : Fin m ⊕ Fin r → R}
    (hcs : ∀ i, cs i ∈ C) (hacc : ∀ i, accAt Rg st₀ P AAof ω π (cs i))
    (h : interpAt st₀ P ω π cs = Sum.inl u) :
    IsMSIS Rg (βks st₀ η) (fromCols (AAof ω).1 (AAof ω).2) u := by
  classical
  obtain ⟨hT, hN⟩ := treeAt_accepts Rg st₀ P AAof hacc
  unfold interpAt at h
  split_ifs at h with hk
  obtain rfl := (Sum.inl.injEq _ _).mp h |>.symm
  have hb := Tree.cnorm_ker_le Rg hη hN fun i j => hshort _ (hcs i) _ (hcs j)
  exact isMSIS_of_cnorm Rg _ _ _ hk (Tree.ker_mem (st := stP st₀ P AAof ω π.1 π.2.1 π.2.2.1) hT) hb.1 hb.2

omit [NeZero d] [Algebra (ZMod q) R] in
/-- An opening of the interpretation is the tree's, and its kernel vector is zero. -/
theorem interpAt_inr {ω : Ω} {π : KPx R q d k N M K st₀.mi Pre Mid} {cs : Fin 3 → R}
    {o : (Fin m → R) × (Fin r → R)} (h : interpAt st₀ P ω π cs = Sum.inr o) :
    (treeAt st₀ P ω π cs).ker = 0 ∧
      o = ((treeAt st₀ P ω π cs).xbar, (treeAt st₀ P ω π cs).ρbar) := by
  classical
  unfold interpAt at h
  split_ifs at h with hk
  exact ⟨hk, ((Sum.inr.injEq _ _).mp h).symm⟩

/-- **Two trees with different openings give an MSIS solution.** -/
theorem twoAt_isMSIS {η : ℝ} (hη : 0 ≤ η)
    (hunit : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → IsUnit (c - c'))
    (hshort : ∀ c ∈ C, ∀ c' ∈ C, ShortMul Rg η (c - c')) {ω : Ω}
    {π π' : KPx R q d k N M K st₀.mi Pre Mid} {cs cs' : Fin 3 → R}
    {o o' : (Fin m → R) × (Fin r → R)} (hcs : ∀ i, cs i ∈ C) (hcs' : ∀ i, cs' i ∈ C)
    (hinj : Function.Injective cs) (hinj' : Function.Injective cs')
    (hacc : ∀ i, accAt Rg st₀ P AAof ω π (cs i)) (hacc' : ∀ i, accAt Rg st₀ P AAof ω π' (cs' i))
    (hi : interpAt st₀ P ω π cs = Sum.inr o) (hi' : interpAt st₀ P ω π' cs' = Sum.inr o')
    (hne : o ≠ o') : IsMSIS Rg (βks st₀ η) (fromCols (AAof ω).1 (AAof ω).2) (twoAt st₀ P ω π cs π' cs') := by
  obtain ⟨hT, hN⟩ := treeAt_accepts Rg st₀ P AAof hacc
  obtain ⟨hT', hN'⟩ := treeAt_accepts Rg st₀ P AAof hacc'
  obtain ⟨-, rfl⟩ := interpAt_inr st₀ P hi
  obtain ⟨-, rfl⟩ := interpAt_inr st₀ P hi'
  have h01 : IsUnit ((treeAt st₀ P ω π cs).c 1 - (treeAt st₀ P ω π cs).c 0) :=
    hunit _ (hcs 1) _ (hcs 0) fun h => absurd (hinj h) (by decide)
  have h01' : IsUnit ((treeAt st₀ P ω π' cs').c 1 - (treeAt st₀ P ω π' cs').c 0) :=
    hunit _ (hcs' 1) _ (hcs' 0) fun h => absurd (hinj' h) (by decide)
  have h0 : Tree.ker2 (treeAt st₀ P ω π cs) (treeAt st₀ P ω π' cs') ≠ 0 := by
    intro h
    have hd := (Tree.ker2_eq_zero_iff h01').mp h
    obtain ⟨hx, hρ⟩ := Tree.extracted_eq h01 hd
    exact hne (Prod.ext hx hρ)
  have hk2 := ker2_mem_of_linear (AAof ω).1 (AAof ω).2 (treeAt st₀ P ω π cs) (treeAt st₀ P ω π' cs')
    (fun i => (hT i).2.1) (fun i => (hT' i).2.1) rfl
  have hb := Tree.cnorm_ker2_le Rg hη hN hN' (hshort _ (hcs 1) _ (hcs 0))
    (hshort _ (hcs' 1) _ (hcs' 0))
  exact isMSIS_of_cnorm Rg _ _ _ h0 hk2 hb.1 hb.2

/-- **An opening outside the bad sets is a witness** of `R_LNP22(γ)` at the run's statement. -/
theorem rel_at [NeZero q] (γ : ℝ) (hstar : ∀ c ∈ C, Rg.star c = c)
    (hunit : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → IsUnit (c - c')) {ω : Ω}
    {π : KPx R q d k N M K st₀.mi Pre Mid} {cs : Fin 3 → R} {o : (Fin m → R) × (Fin r → R)}
    (hcs : ∀ i, cs i ∈ C) (hinj : Function.Injective cs) (hacc : ∀ i, accAt Rg st₀ P AAof ω π (cs i))
    (hi : interpAt st₀ P ω π cs = Sum.inr o) (hb : ¬ badAt Rg st₀ P AAof γ ω o π) :
    Rel Rg γ (stP st₀ P AAof ω π.1 π.2.1 π.2.2.1) (witAt st₀ P AAof ω π o).1 (witAt st₀ P AAof ω π o).2 := by
  obtain ⟨hT, hN⟩ := treeAt_accepts Rg st₀ P AAof hacc
  obtain ⟨hk, ho⟩ := interpAt_inr st₀ P hi
  have hu : ∀ i j, i ≠ j → IsUnit ((treeAt st₀ P ω π cs).c i - (treeAt st₀ P ω π cs).c j) :=
    fun i j hij => hunit _ (hcs i) _ (hcs j) fun h => hij (hinj h)
  have hd : (treeAt st₀ P ω π cs).diffKer ⟨o.1, o.2⟩ = 0 := by
    rw [ho]; exact diffKer_opening _ (hu 1 0 (by decide))
  rw [badAt, not_or, not_or] at hb
  exact Tree.rel_of_tree (st := stP st₀ P AAof ω π.1 π.2.1 π.2.2.1) (O := ⟨o.1, o.2⟩) γ hT (hN 0)
    (hu 1 0 (by decide)) (hu 2 0 (by decide)) (hu 2 1 (by decide)) (fun i => hstar _ (hcs i)) hk hd
    hb.1 hb.2.1 hb.2.2

end Lemmas

/-! ## The tree interpretation of plain LNP22 -/

section Spec

variable (st₀ : Stmt R d κ m r n s k N M K) {Ω : Type}
  (P : KSProver R q d κ m r n s k N M K st₀.mi Ω Unit Unit)
  (f₀ : Ω → Fin N → Quad (Wu m n) R) (F₀ : Ω → Fin M → Quad (Wu m n) R)
  (AAof : Ω → Matrix (Fin κ) (Fin m) R × Matrix (Fin κ) (Fin r) R) (C : Finset R)

/-- **LNP22's tree interpretation** (no pre- or mid-rounds; the constraints `f₀`, `F₀` are chosen
from the coins): the last challenge ranges over `C`; a witness is a witness of `R_LNP22(γ)` at the
statement the prover was accepted on; a solution is an MSIS solution for `[A ‖ A_ρ]`. -/
noncomputable def ksSpec (γ η : ℝ) :
    TreeSpec Ω (KPx R q d k N M K st₀.mi Unit Unit) C ((Fin m → R) × (Fin r → R))
      (Fin m ⊕ Fin r → R) ((Fin m → R) × (Fin n → R)) where
  Acc ω π c := accAt Rg st₀ (P.withF st₀ f₀ F₀) AAof ω π c.1
  interp ω π cs := interpAt st₀ (P.withF st₀ f₀ F₀) ω π fun i => (cs i).1
  two ω π cs π' cs' := twoAt st₀ (P.withF st₀ f₀ F₀) ω π (fun i => (cs i).1) π' fun i => (cs' i).1
  wit := witAt st₀ (P.withF st₀ f₀ F₀) AAof
  Bad := badAt Rg st₀ (P.withF st₀ f₀ F₀) AAof γ
  IsSol ω u := IsMSIS Rg (βks st₀ η) (fromCols (AAof ω).1 (AAof ω).2) u
  IsWit ω w := Rel Rg γ (stAt st₀ (AAof ω) (f₀ ω) (F₀ ω)) w.1 w.2

/-- **LNP22 is extractable**: the three conditions of the generic bound hold, for a challenge set of
self-conjugate elements with invertible and short differences. -/
theorem ksSpec_sound [NeZero q] (γ : ℝ) {η : ℝ} (hη : 0 ≤ η) (hstar : ∀ c ∈ C, Rg.star c = c)
    (hunit : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → IsUnit (c - c'))
    (hshort : ∀ c ∈ C, ∀ c' ∈ C, ShortMul Rg η (c - c')) :
    (ksSpec Rg st₀ P f₀ F₀ AAof C γ η).Sound where
  h_in _ _ cs _ hv h :=
    interpAt_inl Rg st₀ (P.withF st₀ f₀ F₀) AAof hη hshort (fun i => (cs i).2) (fun i => hv.2 i) h
  h_two _ _ cs _ cs' _ _ hv hv' hi hi' hne :=
    twoAt_isMSIS Rg st₀ (P.withF st₀ f₀ F₀) AAof hη hunit hshort (fun i => (cs i).2) (fun i => (cs' i).2)
      (Subtype.val_injective.comp hv.1) (Subtype.val_injective.comp hv'.1) (fun i => hv.2 i)
      (fun i => hv'.2 i) hi hi' hne
  h_wit _ _ cs _ hv hi hb :=
    rel_at Rg st₀ (P.withF st₀ f₀ F₀) AAof γ hstar hunit (fun i => (cs i).2) (Subtype.val_injective.comp hv.1)
      (fun i => hv.2 i) hi hb

end Spec

/-! ## Knowledge soundness of one attempt -/

section KS

variable [Fintype R] [DecidableEq R] (st₀ : Stmt R d κ m r n s k N M K) {Ω' : Type}
  (μΩ' : Matrix (Fin κ) (Fin m) R × Matrix (Fin κ) (Fin r) R → PMF Ω')
  (P : KSProver R q d κ m r n s k N M K st₀.mi
    ((Matrix (Fin κ) (Fin m) R × Matrix (Fin κ) (Fin r) R) × Ω') Unit Unit)
  (f₀ : (Matrix (Fin κ) (Fin m) R × Matrix (Fin κ) (Fin r) R) × Ω' → Fin N → Quad (Wu m n) R)
  (F₀ : (Matrix (Fin κ) (Fin m) R × Matrix (Fin κ) (Fin r) R) × Ω' → Fin M → Quad (Wu m n) R)
  (C : Finset R) [Nonempty C] (sampRP : PMF (RCh d K st₀.mi))

/-- The coins: `(A, A_ρ)` uniform, then everything else the prover and the statement use. -/
noncomputable def ksΩ : PMF ((Matrix (Fin κ) (Fin m) R × Matrix (Fin κ) (Fin r) R) × Ω') :=
  (PMF.uniformOfFintype _).bind fun AA => (μΩ' AA).map (AA, ·)

/-- The challenges before `c`: `R` from its sampler, `ψ` and `ϑ` uniform. -/
noncomputable def ksPx [NeZero q] : PMF (KPx R q d k N M K st₀.mi Unit Unit) :=
  sampRP.bind fun Rc => (PMF.uniformOfFintype (PsiCh q k M K)).bind fun ψ =>
    (PMF.uniformOfFintype (ThetaCh R N k)).map fun ϑ => ((), Rc, (), ψ, ϑ)

omit [DecidableEq R] in
/-- A uniform `ProbComp` sample is `PMF.uniformOfFintype`. -/
theorem probEvent_uniform {α : Type} [Fintype α] [Nonempty α] [SampleableType α] (p : α → Prop) :
    Pr[p | $ᵗ α] = (PMF.uniformOfFintype α).toOuterMeasure {x | p x} :=
  probEvent_eq_toOuterMeasure _ _ (evalDist_uniformSample α) p

/-- **The bad sets** (`joint`): for every coins and every opening, the earlier challenges are bad
with probability at most `K·ε + q^{−k} + B/#R`. -/
theorem ksBad_le [NeZero q] [Fact q.Prime] [SampleableType R] (sampR : ProbComp (RCh d K st₀.mi))
    (hRP : 𝒟[sampR] = liftM sampRP) (γ : ℝ) (ε : ℝ≥0∞)
    (hproj : ∀ i, Projection q ((fun Rc => Rc i) <$> sampR) ε)
    (hγ : ∀ i, 2 * st₀.σi i * Real.sqrt (512 / 26) ≤ γ * st₀.bound i)
    (hq : ∀ i, γ * st₀.bound i < q / (41 * (st₀.mi i * d))) (B : ℕ)
    (hB : ∀ a : R, a ≠ 0 → ∀ b : R, (Finset.univ.filter fun x : R => x * a = b).card ≤ B)
    (ω : (Matrix (Fin κ) (Fin m) R × Matrix (Fin κ) (Fin r) R) × Ω') (o : (Fin m → R) × (Fin r → R)) :
    (ksPx st₀ sampRP).toOuterMeasure {π | badAt Rg st₀ (P.withF st₀ f₀ F₀) Prod.fst γ ω o π} ≤
      K * ε + ((q : ℝ≥0∞) ^ k)⁻¹ + B / Fintype.card R := by
  set Q : PMF (PsiCh q k M K × ThetaCh R N k) :=
    (PMF.uniformOfFintype (PsiCh q k M K)).bind fun ψ =>
      (PMF.uniformOfFintype (ThetaCh R N k)).map (ψ, ·)
  have hP : ksPx st₀ sampRP = (sampRP.bind fun Rc => Q.map (Rc, ·)).map
      (fun x => ((), x.1, (), x.2.1, x.2.2)) := by
    simp only [ksPx, Q, PMF.map_bind, PMF.map_comp]
    rfl
  have hset : (fun x : RCh d K st₀.mi × PsiCh q k M K × ThetaCh R N k =>
      (((), x.1, (), x.2.1, x.2.2) : KPx R q d k N M K st₀.mi Unit Unit)) ⁻¹'
      {π | badAt Rg st₀ (P.withF st₀ f₀ F₀) Prod.fst γ ω o π} =
      {x | RBad Rg (stAt st₀ ω.1 (f₀ ω) (F₀ ω)) ⟨o.1, o.2⟩ (P.tB ω ()) γ x.1 ∨
        (ψBad Rg (stAt st₀ ω.1 (f₀ ω) (F₀ ω)) ⟨o.1, o.2⟩ (P.tB ω ()) (P.tp ω ()) x.1
          (P.zs ω () x.1) x.2.1 ∨
        ϑBad Rg (stAt st₀ ω.1 (f₀ ω) (F₀ ω)) ⟨o.1, o.2⟩ (P.tB ω ()) (P.tp ω ()) x.1 (P.zs ω () x.1)
          x.2.1 (P.phat ω () x.1 () x.2.1) x.2.2)} := rfl
  rw [hP, PMF.toOuterMeasure_map_apply, hset, add_assoc]
  refine seq_union_le sampRP (fun Rc => Q)
    (fun Rc => RBad Rg (stAt st₀ ω.1 (f₀ ω) (F₀ ω)) ⟨o.1, o.2⟩ (P.tB ω ()) γ Rc)
    (fun Rc y => ψBad Rg (stAt st₀ ω.1 (f₀ ω) (F₀ ω)) ⟨o.1, o.2⟩ (P.tB ω ()) (P.tp ω ()) Rc
        (P.zs ω () Rc) y.1 ∨
      ϑBad Rg (stAt st₀ ω.1 (f₀ ω) (F₀ ω)) ⟨o.1, o.2⟩ (P.tB ω ()) (P.tp ω ()) Rc (P.zs ω () Rc) y.1
        (P.phat ω () Rc () y.1) y.2) _ _ ?_ fun Rc _ => ?_
  · rw [← probEvent_eq_toOuterMeasure sampR sampRP hRP]
    exact prob_RBad_le Rg (stAt st₀ ω.1 (f₀ ω) (F₀ ω)) ⟨o.1, o.2⟩ (P.tB ω ()) γ ε sampR hproj hγ hq
  · refine seq_union_le (PMF.uniformOfFintype (PsiCh q k M K)) (fun _ => PMF.uniformOfFintype _)
      (fun ψ => ψBad Rg (stAt st₀ ω.1 (f₀ ω) (F₀ ω)) ⟨o.1, o.2⟩ (P.tB ω ()) (P.tp ω ()) Rc
        (P.zs ω () Rc) ψ)
      (fun ψ ϑ => ϑBad Rg (stAt st₀ ω.1 (f₀ ω) (F₀ ω)) ⟨o.1, o.2⟩ (P.tB ω ()) (P.tp ω ()) Rc
        (P.zs ω () Rc) ψ (P.phat ω () Rc () ψ) ϑ) _ _ ?_ fun ψ _ => ?_
    · rw [← probEvent_uniform]
      exact prob_ψBad_le Rg _ _ _ _ _ _
    · rw [← probEvent_uniform]
      exact prob_ϑBad_le Rg B hB _ _ _ _ _ _ _ _

omit [Fintype R] [DecidableEq R] in
/-- `[A ‖ A_ρ] ↦ (A, A_ρ)`. -/
def colsEquiv : Matrix (Fin κ) (Fin m ⊕ Fin r) R ≃
    Matrix (Fin κ) (Fin m) R × Matrix (Fin κ) (Fin r) R where
  toFun Mt := (Mt.toCols₁, Mt.toCols₂)
  invFun AA := fromCols AA.1 AA.2
  left_inv Mt := fromCols_toCols Mt
  right_inv AA := by simp

variable [NeZero q] (γ η : ℝ)

/-- **The MSIS adversary from the first reduction**: split the matrix into `(A, A_ρ)`, sample the
rest of the coins, find one tree, and output its kernel vector. -/
noncomputable def msisRed₁ (Mt : Matrix (Fin κ) (Fin m ⊕ Fin r) R) :
    PMF (Option (Fin m ⊕ Fin r → R)) :=
  (μΩ' (colsEquiv Mt)).bind fun ω' =>
    (ksSpec Rg st₀ P f₀ F₀ Prod.fst C γ η).red₁ (ksPx st₀ sampRP) (colsEquiv Mt, ω')

/-- **The MSIS adversary from the second reduction**: the same, with two trees. -/
noncomputable def msisRed₂ (Mt : Matrix (Fin κ) (Fin m ⊕ Fin r) R) :
    PMF (Option (Fin m ⊕ Fin r → R)) :=
  (μΩ' (colsEquiv Mt)).bind fun ω' =>
    (ksSpec Rg st₀ P f₀ F₀ Prod.fst C γ η).red₂ (ksPx st₀ sampRP) (colsEquiv Mt, ω')

omit [NeZero q] in
open scoped Classical in
/-- A game over the coins is an MSIS game over `[A ‖ A_ρ]`. -/
theorem game_eq_msis
    (G : (Matrix (Fin κ) (Fin m) R × Matrix (Fin κ) (Fin r) R) × Ω' → PMF (Option (Fin m ⊕ Fin r → R))) :
    ((ksΩ μΩ').bind fun ω => (G ω).map fun os =>
        decide (∃ x, os = some x ∧ IsMSIS Rg (βks st₀ η) (fromCols ω.1.1 ω.1.2) x)) true =
      msisAdv Rg (βks st₀ η) (fun Mt => (μΩ' (colsEquiv Mt)).bind fun ω' => G (colsEquiv Mt, ω')) := by
  unfold msisAdv ksΩ
  rw [← uniform_map_equiv (colsEquiv (R := R) (κ := κ) (m := m) (r := r)).symm, PMF.bind_map,
    PMF.bind_bind]
  congr 2
  funext AA
  simp only [Function.comp_apply, Equiv.apply_symm_apply, PMF.bind_map, PMF.map_bind]
  rfl

theorem red₁Game_eq :
    (ksSpec Rg st₀ P f₀ F₀ Prod.fst C γ η).red₁Game (ksΩ μΩ') (ksPx st₀ sampRP) true =
      msisAdv Rg (βks st₀ η) (msisRed₁ Rg st₀ μΩ' P f₀ F₀ C sampRP γ η) :=
  game_eq_msis Rg st₀ μΩ' η _

theorem red₂Game_eq :
    (ksSpec Rg st₀ P f₀ F₀ Prod.fst C γ η).red₂Game (ksΩ μΩ') (ksPx st₀ sampRP) true =
      msisAdv Rg (βks st₀ η) (msisRed₂ Rg st₀ μΩ' P f₀ F₀ C sampRP γ η) :=
  game_eq_msis Rg st₀ μΩ' η _

/-- **Knowledge soundness of one LNP22 attempt** (`thm:lnp22`, interactive, one attempt). Suppose:
- the matrices `(A, A_ρ)` are uniform;
- the last challenge is uniform on a set `C` of self-conjugate elements with invertible and short
  differences;
- `R` comes from a sampler whose marginals satisfy the projection lemma with error `ε`;
- `ψ` and `ϑ` are uniform.

Then a prover accepted with probability `ε_acc` yields, through the explicit extractor, a witness
of `R_LNP22(γ)` with probability at least
`ε_acc − 2/#C − (K·ε + q^{−k} + B/#R) − Adv^MSIS(msisRed₁) − θ − Adv^MSIS(msisRed₂)/θ`, for every
`θ > 0`. -/
theorem lnp22_ks [Fact q.Prime] [SampleableType R] (hη : 0 ≤ η)
    (hstar : ∀ c ∈ C, Rg.star c = c) (hunit : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → IsUnit (c - c'))
    (hshort : ∀ c ∈ C, ∀ c' ∈ C, ShortMul Rg η (c - c')) (sampR : ProbComp (RCh d K st₀.mi))
    (hRP : 𝒟[sampR] = liftM sampRP) (ε : ℝ≥0∞)
    (hproj : ∀ i, Projection q ((fun Rc => Rc i) <$> sampR) ε)
    (hγ : ∀ i, 2 * st₀.σi i * Real.sqrt (512 / 26) ≤ γ * st₀.bound i)
    (hq : ∀ i, γ * st₀.bound i < q / (41 * (st₀.mi i * d))) (B : ℕ)
    (hB : ∀ a : R, a ≠ 0 → ∀ b : R, (Finset.univ.filter fun x : R => x * a = b).card ≤ B)
    (θ : ℝ≥0∞) (hθ : θ ≠ 0) (hθt : θ ≠ ⊤) :
    (ksSpec Rg st₀ P f₀ F₀ Prod.fst C γ η).accGame (ksΩ μΩ') (ksPx st₀ sampRP) true ≤
      (ksSpec Rg st₀ P f₀ F₀ Prod.fst C γ η).extGame (ksΩ μΩ') (ksPx st₀ sampRP) true +
        2 / Fintype.card C + (K * ε + ((q : ℝ≥0∞) ^ k)⁻¹ + B / Fintype.card R) +
        msisAdv Rg (βks st₀ η) (msisRed₁ Rg st₀ μΩ' P f₀ F₀ C sampRP γ η) + θ +
        msisAdv Rg (βks st₀ η) (msisRed₂ Rg st₀ μΩ' P f₀ F₀ C sampRP γ η) / θ := by
  rw [← red₁Game_eq, ← red₂Game_eq]
  exact (ksSpec Rg st₀ P f₀ F₀ Prod.fst C γ η).extract_bound (ksSpec_sound Rg st₀ P f₀ F₀ Prod.fst C γ hη hstar
    hunit hshort) (ksΩ μΩ') (ksPx st₀ sampRP) _
    (fun ω o => ksBad_le Rg st₀ P f₀ F₀ sampRP sampR hRP γ ε hproj hγ hq B hB ω o) θ hθ hθt

/-- **Knowledge soundness of one LNP22 attempt, over the reals**, at the best `θ`:
`ε_acc ≤ Pr[E outputs a witness] + 2/#C + (K·ε + q^{−k} + B/#R) + Adv^MSIS(msisRed₁)
+ 2 √Adv^MSIS(msisRed₂)`. -/
theorem lnp22_ks_real [Fact q.Prime] [SampleableType R] (hη : 0 ≤ η)
    (hstar : ∀ c ∈ C, Rg.star c = c) (hunit : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → IsUnit (c - c'))
    (hshort : ∀ c ∈ C, ∀ c' ∈ C, ShortMul Rg η (c - c')) (sampR : ProbComp (RCh d K st₀.mi))
    (hRP : 𝒟[sampR] = liftM sampRP) (ε : ℝ) (hε : 0 ≤ ε)
    (hproj : ∀ i, Projection q ((fun Rc => Rc i) <$> sampR) (ENNReal.ofReal ε))
    (hγ : ∀ i, 2 * st₀.σi i * Real.sqrt (512 / 26) ≤ γ * st₀.bound i)
    (hq : ∀ i, γ * st₀.bound i < q / (41 * (st₀.mi i * d))) (B : ℕ)
    (hB : ∀ a : R, a ≠ 0 → ∀ b : R, (Finset.univ.filter fun x : R => x * a = b).card ≤ B) :
    ((ksSpec Rg st₀ P f₀ F₀ Prod.fst C γ η).accGame (ksΩ μΩ') (ksPx st₀ sampRP) true).toReal ≤
      ((ksSpec Rg st₀ P f₀ F₀ Prod.fst C γ η).extGame (ksΩ μΩ') (ksPx st₀ sampRP) true).toReal +
        2 / Fintype.card C + (K * ε + ((q : ℝ) ^ k)⁻¹ + B / Fintype.card R) +
        (msisAdv Rg (βks st₀ η) (msisRed₁ Rg st₀ μΩ' P f₀ F₀ C sampRP γ η)).toReal +
        2 * Real.sqrt (msisAdv Rg (βks st₀ η) (msisRed₂ Rg st₀ μΩ' P f₀ F₀ C sampRP γ η)).toReal := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hR0 : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hβ0 : 0 ≤ K * ε + ((q : ℝ) ^ k)⁻¹ + B / Fintype.card R := by positivity
  have heq : (K : ℝ≥0∞) * ENNReal.ofReal ε + ((q : ℝ≥0∞) ^ k)⁻¹ + B / Fintype.card R =
      ENNReal.ofReal (K * ε + ((q : ℝ) ^ k)⁻¹ + B / Fintype.card R) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
      (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_inv_of_pos (pow_pos hq0 k), ENNReal.ofReal_pow hq0.le, ENNReal.ofReal_natCast,
      ENNReal.ofReal_div_of_pos hR0, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have h := (ksSpec Rg st₀ P f₀ F₀ Prod.fst C γ η).extract_bound_real (ksSpec_sound Rg st₀ P f₀ F₀ Prod.fst C γ hη
    hstar hunit hshort) (ksΩ μΩ') (ksPx st₀ sampRP) _ hβ0
    (fun ω o => (ksBad_le Rg st₀ P f₀ F₀ sampRP sampR hRP γ _ hproj hγ hq B hB ω o).trans (le_of_eq heq))
  rwa [red₁Game_eq, red₂Game_eq] at h

end KS

end CALLA.LNP22
