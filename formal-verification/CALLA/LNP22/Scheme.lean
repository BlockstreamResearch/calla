import CALLA.LNP22.Ring
import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.ValMinAbs

/-! # LNP22: quadratic functions, ABDLOP and the relation (`section:lnp22`, `def:abdlop`)

* `Quad ι R` is the data `(Q, a, b)` of a quadratic function `f(w) = wᵀ Q w + ⟨a, w⟩ + b` over
  `ι`-indexed vectors (`𝓕`). Its value `qeval` is linear in the data, and the verifier's form
  `qveval F z c = zᵀ Q z + c⟨a, z⟩ + c² b` at `z = c w + y` is `c² f(w) + c·(cross terms) + yᵀ Q y`.
* The extended witness: `x` short, the long message `m = (m_u, m_y)` with the user part `m_u` and
  the block `m_y` that holds the norm masks `y_i`, and `w = ((x, x*, m_u, m_u*), (m_y, m_y*))`, the
  paper's `(x, x*, m, m*)` up to the order of coordinates. User constraints are quadratic functions
  of the first block (`Wu`); `liftU` extends them by zero.
* ABDLOP: `Com(x, m; ρ) = (A x + A_ρ ρ, B ρ + m)`.
* `Stmt` collects the public data: parameters, constraints, norm bounds, the placement of the
  masks and the widths. `Rel γ` is `R_LNP22(γ)` on `(x, m_u)`. -/

open Matrix

namespace CALLA.LNP22

variable {R : Type} [CommRing R]

/-! ## Quadratic functions -/

/-- The data `(Q, a, b)` of `f(w) = wᵀ Q w + ⟨a, w⟩ + b`. -/
abbrev Quad (ι R : Type) := Matrix ι ι R × (ι → R) × R

section Quad

variable {ι : Type} [Fintype ι]

/-- `f(w) = wᵀ Q w + ⟨a, w⟩ + b`. -/
def qeval (F : Quad ι R) (w : ι → R) : R := w ⬝ᵥ F.1 *ᵥ w + F.2.1 ⬝ᵥ w + F.2.2

/-- The verifier's form `zᵀ Q z + c⟨a, z⟩ + c² b`. -/
def qveval (F : Quad ι R) (z : ι → R) (c : R) : R := z ⬝ᵥ F.1 *ᵥ z + c * (F.2.1 ⬝ᵥ z) + c ^ 2 * F.2.2

/-- The cross term `wᵀ Q y + yᵀ Q w + ⟨a, y⟩`. -/
def qcross (F : Quad ι R) (w y : ι → R) : R := w ⬝ᵥ F.1 *ᵥ y + y ⬝ᵥ F.1 *ᵥ w + F.2.1 ⬝ᵥ y

theorem qeval_add (F G : Quad ι R) (w : ι → R) : qeval (F + G) w = qeval F w + qeval G w := by
  simp only [qeval, Prod.fst_add, Prod.snd_add, add_mulVec, dotProduct_add, add_dotProduct]
  ring

theorem qeval_smul (r : R) (F : Quad ι R) (w : ι → R) : qeval (r • F) w = r * qeval F w := by
  simp only [qeval, Prod.smul_fst, Prod.smul_snd, smul_mulVec, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]
  ring

theorem qeval_sub (F G : Quad ι R) (w : ι → R) : qeval (F - G) w = qeval F w - qeval G w := by
  simp only [qeval, Prod.fst_sub, Prod.snd_sub, sub_mulVec, dotProduct_sub, sub_dotProduct]
  ring

theorem qeval_sum {κ : Type} (s : Finset κ) (F : κ → Quad ι R) (w : ι → R) :
    qeval (∑ k ∈ s, F k) w = ∑ k ∈ s, qeval (F k) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qeval]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, qeval_add, ih]

theorem qveval_add (F G : Quad ι R) (z : ι → R) (c : R) :
    qveval (F + G) z c = qveval F z c + qveval G z c := by
  simp only [qveval, Prod.fst_add, Prod.snd_add, add_mulVec, dotProduct_add, add_dotProduct]
  ring

theorem qveval_smul (r : R) (F : Quad ι R) (z : ι → R) (c : R) :
    qveval (r • F) z c = r * qveval F z c := by
  simp only [qveval, Prod.smul_fst, Prod.smul_snd, smul_mulVec, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]
  ring

theorem qveval_sub (F G : Quad ι R) (z : ι → R) (c : R) :
    qveval (F - G) z c = qveval F z c - qveval G z c := by
  simp only [qveval, Prod.fst_sub, Prod.snd_sub, sub_mulVec, dotProduct_sub, sub_dotProduct]
  ring

theorem qveval_sum {κ : Type} (s : Finset κ) (F : κ → Quad ι R) (z : ι → R) (c : R) :
    qveval (∑ k ∈ s, F k) z c = ∑ k ∈ s, qveval (F k) z c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qveval]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, qveval_add, ih]

/-- At `z = c w + y`, the verifier's form is `c² f(w) + c·(cross terms) + yᵀ Q y`. -/
theorem qveval_affine (F : Quad ι R) (c : R) (w y : ι → R) :
    qveval F (c • w + y) c = c ^ 2 * qeval F w + c * qcross F w y + y ⬝ᵥ F.1 *ᵥ y := by
  simp only [qveval, qeval, qcross, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

end Quad

/-! ## The extended witness -/

/-- The user block `(x, x*, m_u, m_u*)`. -/
abbrev Wu (m n : ℕ) := (Fin m ⊕ Fin m) ⊕ (Fin n ⊕ Fin n)

/-- The full extended witness: the user block, then `(m_y, m_y*)`. -/
abbrev W (m n s : ℕ) := Wu m n ⊕ (Fin s ⊕ Fin s)

/-- The long message `m = (m_u, m_y)`. -/
abbrev L (n s : ℕ) := Fin n ⊕ Fin s

variable {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R) {m n s : ℕ}

/-- `(x, x*, m_u, m_u*)`. -/
def extU (x : Fin m → R) (mu : Fin n → R) : Wu m n → R :=
  Sum.elim (Sum.elim x (Rg.vstar x)) (Sum.elim mu (Rg.vstar mu))

/-- `w = ((x, x*, m_u, m_u*), (m_y, m_y*))` for the long message `mm = (m_u, m_y)`. -/
def ext (x : Fin m → R) (mm : L n s → R) : W m n s → R :=
  Sum.elim (extU Rg x (mm ∘ Sum.inl)) (Sum.elim (mm ∘ Sum.inr) (Rg.vstar (mm ∘ Sum.inr)))

/-- A user constraint on the full extended witness: zero outside the user block. -/
def liftU (F : Quad (Wu m n) R) : Quad (W m n s) R :=
  (fromBlocks F.1 0 0 0, Sum.elim F.2.1 0, F.2.2)

theorem qeval_liftU (F : Quad (Wu m n) R) (u : Wu m n → R) (v : Fin s ⊕ Fin s → R) :
    qeval (liftU F) (Sum.elim u v) = qeval F u := by
  simp [qeval, liftU, fromBlocks_mulVec, sumElim_dotProduct_sumElim]

theorem qeval_liftU_ext (F : Quad (Wu m n) R) (x : Fin m → R) (mm : L n s → R) :
    qeval (liftU F) (ext Rg x mm) = qeval F (extU Rg x (mm ∘ Sum.inl)) :=
  qeval_liftU F _ _

theorem extU_add (x x' : Fin m → R) (mu mu' : Fin n → R) :
    extU Rg (x + x') (mu + mu') = extU Rg x mu + extU Rg x' mu' := by
  funext i
  rcases i with (i | i) | (i | i) <;> simp [extU, CTRing.vstar]

theorem ext_add (x x' : Fin m → R) (mm mm' : L n s → R) :
    ext Rg (x + x') (mm + mm') = ext Rg x mm + ext Rg x' mm' := by
  funext i
  rcases i with ((i | i) | (i | i)) | (i | i) <;> simp [ext, extU, CTRing.vstar]

theorem ext_smul_of_star_eq (c : R) (hc : Rg.star c = c) (x : Fin m → R) (mm : L n s → R) :
    ext Rg (c • x) (c • mm) = c • ext Rg x mm := by
  funext i
  rcases i with ((i | i) | (i | i)) | (i | i) <;> simp [ext, extU, CTRing.vstar, hc]

/-! ## ABDLOP (`def:abdlop`) and the public data -/

/-- The public parameters: ABDLOP's `(A, A_ρ, B)`, `B_p` for the pads, `B_Φ` for `t_Φ`. -/
structure PP (R : Type) (κ m r n s k : ℕ) where
  A : Matrix (Fin κ) (Fin m) R
  Aρ : Matrix (Fin κ) (Fin r) R
  B : Matrix (L n s) (Fin r) R
  Bp : Matrix (Fin k) (Fin r) R
  BΦ : Fin r → R

/-- `Com(x, m; ρ) = (A x + A_ρ ρ, B ρ + m)`. -/
def com {κ r k : ℕ} (pp : PP R κ m r n s k) (x : Fin m → R) (mm : L n s → R) (ρ : Fin r → R) :
    (Fin κ → R) × (L n s → R) :=
  (pp.A *ᵥ x + pp.Aρ *ᵥ ρ, pp.B *ᵥ ρ + mm)

/-- The statement: public parameters, `N` zero constraints, `M` constant constraints and `K` norm
constraints on the user block, the placement of the `256 K` mask coefficients in `m_y` (injective;
the other coefficients of `m_y` are `0`), and the widths of the verifier's norm checks. -/
structure Stmt (R : Type) (d κ m r n s k N M K : ℕ) where
  pp : PP R κ m r n s k
  f : Fin N → Quad (Wu m n) R
  F : Fin M → Quad (Wu m n) R
  mi : Fin K → ℕ
  Pm : (i : Fin K) → Matrix (Fin (mi i)) (Fin m) R
  bound : Fin K → ℝ
  pos : Fin K × Fin 256 ↪ Fin s × Fin d
  σ : ℝ
  σρ : ℝ
  σi : Fin K → ℝ

/-! ## Norms and `R_LNP22(γ)` -/

/-- The `ℓ₂` norm of an integer vector. -/
noncomputable def inorm {ι : Type} [Fintype ι] (z : ι → ℤ) : ℝ := Real.sqrt (∑ i, ((z i : ℝ)) ^ 2)

/-- The `ℓ₂` norm of a vector over `R`, with coefficients lifted to `(-q/2, q/2]`. -/
noncomputable def cnorm {ι : Type} [Fintype ι] (v : ι → R) : ℝ :=
  Real.sqrt (∑ i, ∑ e, ((ZMod.valMinAbs (n := q) (Rg.coef (v i) e) : ℤ) : ℝ) ^ 2)

/-- `R_LNP22(γ)` on `(x, m_u)` (`section:lnp22`): the zero and constant constraints and
`‖Π_i x‖₂ ≤ γ B_i`, with `Π_i` the field `Pm i`. The opening clause `cm = Com(x, m; ρ)` is not
part of it: `cm` is the prover's first message (`msg1`). -/
def Rel {κ r k N M K : ℕ} (γ : ℝ) (st : Stmt R d κ m r n s k N M K) (x : Fin m → R)
    (mu : Fin n → R) : Prop :=
  (∀ i, qeval (st.f i) (extU Rg x mu) = 0) ∧ (∀ i, Rg.ct (qeval (st.F i) (extU Rg x mu)) = 0) ∧
    ∀ i, cnorm Rg (st.Pm i *ᵥ x) ≤ γ * st.bound i

/-- The exact constraints of `R_LNP22(γ)` (without the opening clause, as in `Rel`), all that
completeness uses. -/
def ExactRel {κ r k N M K : ℕ} (st : Stmt R d κ m r n s k N M K) (x : Fin m → R)
    (mu : Fin n → R) : Prop :=
  (∀ i, qeval (st.f i) (extU Rg x mu) = 0) ∧ (∀ i, Rg.ct (qeval (st.F i) (extU Rg x mu)) = 0)

theorem Rel.exact {κ r k N M K : ℕ} {γ : ℝ} {st : Stmt R d κ m r n s k N M K} {x : Fin m → R}
    {mu : Fin n → R} (h : Rel Rg γ st x mu) : ExactRel Rg st x mu :=
  ⟨h.1, h.2.1⟩

/-- `R_LNP22(1) ⊆ R_LNP22(γ)` for `γ ≥ 1`. -/
theorem Rel.of_one {κ r k N M K : ℕ} {γ : ℝ} (hγ : 1 ≤ γ) {st : Stmt R d κ m r n s k N M K}
    {x : Fin m → R} {mu : Fin n → R} (h : Rel Rg 1 st x mu) : Rel Rg γ st x mu := by
  refine ⟨h.1, h.2.1, fun i => ?_⟩
  have h3 := h.2.2 i
  have h0 : 0 ≤ cnorm Rg (st.Pm i *ᵥ x) := Real.sqrt_nonneg _
  have hb : 0 ≤ st.bound i := by linarith
  nlinarith

end CALLA.LNP22
