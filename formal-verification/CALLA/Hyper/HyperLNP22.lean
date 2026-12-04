import CALLA.Hyper.LookupSound
import CALLA.LNP22.Scheme

/-! # HyperLNP22 inside LNP22 (`fig:sc-protocol`, `subsec:lookups`)

* `affQuad`, `linQ`: every `ℤ_q`-affine functional of the coefficients of `(x, m_u)` is an LNP22
  constant constraint (`ct_qeval_affQuad`, `ct_qeval_linQ`), via `ct(f* g) = ⟨coef f, coef g⟩`;
* `pullQ`, `liftQ`: a constraint on `(x, m_u)` read on the enlarged message `m_u ++ e`
  (`qeval_liftQ`: it does not read `e`);
* `LUStmt`, `RelLU`: `R_LU(γ)`, with `z = Π · coef(x, m_u)`;
* `HParams`: the layout, `α₀`, and the public placement of the `2^κ` masks and the `k(1 + μD)`
  coordinates of `G`'s coefficients in the coefficients of `e`; `maskOf`, `Gof` read them,
  `writeE` writes them (`maskOf_writeE`, `Gof_writeE`);
* `addV`, `addG`: the `2k` added constraints `z̃(ζ) = v`, `G(ζ) = g`, coordinate by coordinate in a
  `ℤ_q`-basis of `𝔽` (`ct_addV`, `ct_addG`); `x0'`: `x_0` on `m_u ++ e` with them appended;
  `rel_x0'_iff`. -/

namespace CALLA.Hyper

open LNP22 Matrix

variable {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)

/-! ## Affine functionals of the coefficients as constant constraints -/

section Affine

variable {m n : ℕ}

/-- The coefficient vectors of `(x, m_u)`. -/
def coefXM (x : Fin m → R) (mu : Fin n → R) : Fin m ⊕ Fin n → Fin d → ZMod q :=
  Sum.elim (fun t => Rg.coef (x t)) (fun t => Rg.coef (mu t))

/-- The constraint `Σ_t ⟨a_t, coef(w_t)⟩ + c`: linear part `star(coef⁻¹ a_t)` on the `x` and `m_u`
slots, `0` on the starred slots, constant `c`. -/
noncomputable def affQuad (a : Fin m ⊕ Fin n → Fin d → ZMod q) (c : ZMod q) : Quad (Wu m n) R :=
  (0, Sum.elim (Sum.elim (fun t => Rg.star (Rg.coef.symm (a (Sum.inl t)))) 0)
      (Sum.elim (fun t => Rg.star (Rg.coef.symm (a (Sum.inr t)))) 0),
    algebraMap (ZMod q) R c)

theorem ct_qeval_affQuad (a : Fin m ⊕ Fin n → Fin d → ZMod q) (c : ZMod q) (x : Fin m → R)
    (mu : Fin n → R) :
    Rg.ct (qeval (affQuad Rg a c) (extU Rg x mu)) = ∑ t, a t ⬝ᵥ coefXM Rg x mu t + c := by
  have h0 : Rg.ct 0 = 0 := by simp [CTRing.ct]
  simp only [qeval, affQuad, zero_mulVec, mul_zero, h0, dotProduct,
    Fintype.sum_sum_type, extU, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, Rg.ct_add, Rg.ct_sum, Rg.ct_star_mul', Rg.ct_algebraMap,
    LinearEquiv.apply_symm_apply, coefXM]
  rw [zero_add]

/-- The rows of a linear functional on coefficient vectors. -/
def rowOf {ι : Type} [DecidableEq ι] (ℓ : (ι → Fin d → ZMod q) →ₗ[ZMod q] ZMod q) : ι → Fin d → ZMod q :=
  fun t e => ℓ (Pi.single t (Pi.single e 1))

omit [NeZero d] in
theorem apply_eq_rowOf {ι : Type} [Fintype ι] [DecidableEq ι]
    (ℓ : (ι → Fin d → ZMod q) →ₗ[ZMod q] ZMod q) (y : ι → Fin d → ZMod q) :
    ℓ y = ∑ t, rowOf ℓ t ⬝ᵥ y t := by
  conv_lhs => rw [← Finset.univ_sum_single y]
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h := LinearMap.pi_apply_eq_sum_univ
    (ℓ ∘ₗ LinearMap.single (ZMod q) (fun _ : ι => Fin d → ZMod q) t) (y t)
  simp only [LinearMap.comp_apply, LinearMap.coe_single] at h
  rw [h, dotProduct]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [smul_eq_mul, mul_comm, rowOf]
  congr 3
  funext j
  simp [Pi.single_apply, eq_comm]

/-- The constant constraint `ℓ(coef(x, m_u)) + c` of a linear functional `ℓ`. -/
noncomputable def linQ (ℓ : (Fin m ⊕ Fin n → Fin d → ZMod q) →ₗ[ZMod q] ZMod q) (c : ZMod q) :
    Quad (Wu m n) R :=
  affQuad Rg (rowOf ℓ) c

theorem ct_qeval_linQ (ℓ : (Fin m ⊕ Fin n → Fin d → ZMod q) →ₗ[ZMod q] ZMod q) (c : ZMod q)
    (x : Fin m → R) (mu : Fin n → R) :
    Rg.ct (qeval (linQ Rg ℓ c) (extU Rg x mu)) = ℓ (coefXM Rg x mu) + c := by
  rw [linQ, ct_qeval_affQuad, ← apply_eq_rowOf]

end Affine

/-! ## Reading a constraint on an enlarged message -/

section Lift

/-- `F` read through the index map `ι`: `qeval (pullQ ι F) w = qeval F (w ∘ ι)`. -/
def pullQ {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (ι : α → β) (F : Quad α R) :
    Quad β R :=
  let P : Matrix α β R := Matrix.of fun a i => if ι a = i then 1 else 0
  (Pᵀ * F.1 * P, F.2.1 ᵥ* P, F.2.2)

theorem qeval_pullQ {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (ι : α → β)
    (F : Quad α R) (w : β → R) : qeval (pullQ ι F) w = qeval F (w ∘ ι) := by
  have hP : (Matrix.of fun a i => if ι a = i then (1 : R) else 0) *ᵥ w = w ∘ ι := by
    funext a; simp [mulVec, dotProduct]
  simp only [qeval, pullQ]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← dotProduct_mulVec,
    hP]

variable {m n n' : ℕ}

/-- The slots of `(x, m_u)` inside `(x, m_u ++ e)`. -/
def liftIdx : Wu m n → Wu m (n + n') := Sum.map id (Sum.map (Fin.castAdd n') (Fin.castAdd n'))

/-- A constraint on `(x, m_u)`, read on `(x, m_u ++ e)`. -/
def liftQ (F : Quad (Wu m n) R) : Quad (Wu m (n + n')) R := pullQ liftIdx F

theorem qeval_liftQ (F : Quad (Wu m n) R) (x : Fin m → R) (mu : Fin n → R) (e : Fin n' → R) :
    qeval (liftQ F) (extU Rg x (Fin.append mu e)) = qeval F (extU Rg x mu) := by
  rw [liftQ, qeval_pullQ]
  congr 1
  funext i
  rcases i with (i | i) | (i | i) <;> simp [liftIdx, extU, CTRing.vstar]

end Lift


/-! ## `ẑ` is affine in `(z, r)` -/

namespace Layout

variable {μ κ N : ℕ} (L : Layout μ κ N)

theorem zhat_add (z z' : Fin N → ZMod q) (r r' : (Fin κ → Bool) → ZMod q) (b : Fin μ → Bool) :
    L.zhat (z + z') (r + r') 0 b = L.zhat z r 0 b + L.zhat z' r' 0 b := by
  unfold zhat; split_ifs <;> simp

theorem zhat_smul (c : ZMod q) (z : Fin N → ZMod q) (r : (Fin κ → Bool) → ZMod q)
    (b : Fin μ → Bool) : L.zhat (c • z) (c • r) 0 b = c * L.zhat z r 0 b := by
  unfold zhat; split_ifs <;> simp

theorem zhat_split (z : Fin N → ZMod q) (r : (Fin κ → Bool) → ZMod q) (α₀ : ZMod q)
    (b : Fin μ → Bool) : L.zhat z r α₀ b = L.zhat z r 0 b + L.zhat 0 0 α₀ b := by
  unfold zhat; split_ifs <;> simp

end Layout

theorem eval_libra {𝔽 : Type} [Field 𝔽] {μ D : ℕ} (ζ : Fin μ → 𝔽) (g₀ : 𝔽)
    (gs : Fin μ → Fin D → 𝔽) :
    MvPolynomial.eval ζ (libra g₀ gs) = g₀ + ∑ i, ∑ j : Fin D, gs i j * ζ i ^ (j.val + 1) := by
  simp [libra]

/-! ## `R_LU` -/

section RLU

variable {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] [Fact q.Prime]

/-- The statement of `R_LU(γ)`: the LNP22 statement `x_0`, the projection `Π`, the table, and
the table sums `Σ_j φ_{i,j}(z_j) = H_i`. -/
structure LUStmt (R 𝔽 : Type) [CommRing R] [Field 𝔽] (q d κA m nr n s k N₀ M K N J : ℕ) where
  x0 : Stmt R d κA m nr n s k N₀ M K
  proj : (Fin m ⊕ Fin n → Fin d → ZMod q) →ₗ[ZMod q] (Fin N → ZMod q)
  tab : Finset (ZMod q)
  φ : Fin J → Fin N → ZMod q → 𝔽
  H : Fin J → 𝔽

variable {κA m nr n s k N₀ M K N J : ℕ}

/-- `z = Π · coef(x, m_u)`. -/
def zOf (st : LUStmt R 𝔽 q d κA m nr n s k N₀ M K N J) (x : Fin m → R) (mu : Fin n → R) :
    Fin N → ZMod q :=
  st.proj (coefXM Rg x mu)

/-- `R_LU(γ)` (`subsec:lookups`): the LNP22 constraints, `z ∈ 𝒯^N`, and every table sum. -/
def RelLU (γ : ℝ) (st : LUStmt R 𝔽 q d κA m nr n s k N₀ M K N J) (x : Fin m → R)
    (mu : Fin n → R) : Prop :=
  Rel Rg γ st.x0 x mu ∧ LookupOK st.tab (zOf Rg st x mu) st.φ st.H

end RLU

/-! ## The added message and the `2k` constraints -/

section Added

variable {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] [Fact q.Prime] {kF : ℕ}
  (bF : Module.Basis (Fin kF) (ZMod q) 𝔽)

/-- HyperLNP22's public parameters: the layout, the padding element `α₀`, and the placement of
the `2^κ` masks and the `k(1 + μD)` coordinates of `G`'s coefficients in the coefficients of the
`n'` added ring elements. -/
structure HParams (q d μ κ N n' kF D : ℕ) where
  L : Layout μ κ N
  α₀ : ZMod q
  place : (Fin κ → Bool) ⊕ (Option (Fin μ × Fin D) × Fin kF) ↪ Fin n' × Fin d

variable {μ κ N n' D : ℕ} (hp : HParams q d μ κ N n' kF D)

/-- The masks, read from `e`. -/
def maskOf (e : Fin n' → R) : (Fin κ → Bool) → ZMod q :=
  fun b' => Rg.coef (e (hp.place (Sum.inl b')).1) (hp.place (Sum.inl b')).2

/-- `G`'s coefficients (`none` for `g_0`, `some (i, j)` for `g_{i,j}`), read from `e`. -/
noncomputable def gOf (e : Fin n' → R) : Option (Fin μ × Fin D) → 𝔽 :=
  fun o => ∑ l, Rg.coef (e (hp.place (Sum.inr (o, l))).1) (hp.place (Sum.inr (o, l))).2 • bF l

/-- The Libra mask `G`, read from `e`. -/
noncomputable def Gof (e : Fin n' → R) : MvPolynomial (Fin μ) 𝔽 :=
  libra (gOf Rg bF hp e none) fun i j => gOf Rg bF hp e (some (i, j))

/-- The value the honest prover puts at a slot. -/
noncomputable def slotVal (rm : (Fin κ → Bool) → ZMod q) (g₀ : 𝔽) (gs : Fin μ → Fin D → 𝔽) :
    (Fin κ → Bool) ⊕ (Option (Fin μ × Fin D) × Fin kF) → ZMod q
  | Sum.inl b' => rm b'
  | Sum.inr (o, l) => bF.repr (o.elim g₀ fun ij => gs ij.1 ij.2) l

open Classical in
/-- The honest added message: the masks `rm` and the coordinates of `g₀`, `gs` at their slots,
`0` elsewhere. -/
noncomputable def writeE (rm : (Fin κ → Bool) → ZMod q) (g₀ : 𝔽) (gs : Fin μ → Fin D → 𝔽) :
    Fin n' → R :=
  fun t => Rg.coef.symm fun e' =>
    if h : ∃ a, hp.place a = (t, e') then slotVal bF rm g₀ gs h.choose else 0

theorem coef_writeE_place (rm : (Fin κ → Bool) → ZMod q) (g₀ : 𝔽) (gs : Fin μ → Fin D → 𝔽)
    (a : (Fin κ → Bool) ⊕ (Option (Fin μ × Fin D) × Fin kF)) :
    Rg.coef (writeE Rg bF hp rm g₀ gs (hp.place a).1) (hp.place a).2 = slotVal bF rm g₀ gs a := by
  have h : ∃ a', hp.place a' = ((hp.place a).1, (hp.place a).2) := ⟨a, rfl⟩
  simp only [writeE, LinearEquiv.apply_symm_apply, dif_pos h]
  rw [hp.place.injective (h.choose_spec.trans Prod.mk.eta)]

theorem maskOf_writeE (rm : (Fin κ → Bool) → ZMod q) (g₀ : 𝔽) (gs : Fin μ → Fin D → 𝔽) :
    maskOf Rg hp (writeE Rg bF hp rm g₀ gs) = rm :=
  funext fun b' => coef_writeE_place Rg bF hp rm g₀ gs (Sum.inl b')

theorem Gof_writeE (rm : (Fin κ → Bool) → ZMod q) (g₀ : 𝔽) (gs : Fin μ → Fin D → 𝔽) :
    Gof Rg bF hp (writeE Rg bF hp rm g₀ gs) = libra g₀ gs := by
  have h : ∀ o, gOf Rg bF hp (writeE Rg bF hp rm g₀ gs) o = o.elim g₀ fun ij => gs ij.1 ij.2 :=
    fun o => by simp only [gOf, coef_writeE_place, slotVal, bF.sum_repr]
  simp only [Gof, h, Option.elim]

variable {m n : ℕ}

/-- The coefficient at a slot of `e`, inside the coefficient vector of `(x, m_u ++ e)`. -/
def eSlot (y : Fin m ⊕ Fin (n + n') → Fin d → ZMod q) (p : Fin n' × Fin d) : ZMod q :=
  y (Sum.inr (Fin.natAdd n p.1)) p.2

/-- The coefficients of `(x, m_u)` inside those of `(x, m_u ++ e)`. -/
def restr (y : Fin m ⊕ Fin (n + n') → Fin d → ZMod q) : Fin m ⊕ Fin n → Fin d → ZMod q :=
  fun t => y (Sum.map id (Fin.castAdd n') t)

omit [Fact q.Prime] in
theorem restr_coefXM (x : Fin m → R) (mu : Fin n → R) (e : Fin n' → R) :
    restr (coefXM Rg x (Fin.append mu e)) = coefXM Rg x mu := by
  funext t; rcases t with t | t <;> simp [restr, coefXM]

omit [Fact q.Prime] in
theorem eSlot_coefXM (x : Fin m → R) (mu : Fin n → R) (e : Fin n' → R) (p : Fin n' × Fin d) :
    eSlot (coefXM Rg x (Fin.append mu e)) p = Rg.coef (e p.1) p.2 := by
  simp [eSlot, coefXM]

omit [Fact q.Prime] in
theorem maskY_coefXM (x : Fin m → R) (mu : Fin n → R) (e : Fin n' → R) :
    (fun b' => eSlot (coefXM Rg x (Fin.append mu e)) (hp.place (Sum.inl b'))) = maskOf Rg hp e := by
  funext b'; simp [eSlot_coefXM, maskOf]

variable {κA nr s k N₀ M K J : ℕ}

/-- The linear part of the `l`-th coordinate of `z̃(ζ)`, as a functional of the coefficients of
`(x, m_u ++ e)`: the real points through `Π`, the mask points through the placement. -/
noncomputable def vLin (st : LUStmt R 𝔽 q d κA m nr n s k N₀ M K N J) (ζ : Fin μ → 𝔽)
    (l : Fin kF) : (Fin m ⊕ Fin (n + n') → Fin d → ZMod q) →ₗ[ZMod q] ZMod q where
  toFun y := bF.coord l (∑ b, eqF (pt b) ζ * algebraMap (ZMod q) 𝔽
    (hp.L.zhat (st.proj (restr y)) (fun b' => eSlot y (hp.place (Sum.inl b'))) 0 b))
  map_add' y y' := by
    have h1 : restr (y + y') = restr y + restr y' := rfl
    have h2 : (fun b' => eSlot (y + y') (hp.place (Sum.inl b'))) =
        (fun b' => eSlot y (hp.place (Sum.inl b'))) + fun b' => eSlot y' (hp.place (Sum.inl b')) :=
      rfl
    simp only [h1, h2, map_add, Layout.zhat_add, mul_add, Finset.sum_add_distrib]
  map_smul' c y := by
    have h1 : restr (c • y) = c • restr y := rfl
    have h2 : (fun b' => eSlot (c • y) (hp.place (Sum.inl b'))) =
        c • fun b' => eSlot y (hp.place (Sum.inl b')) := rfl
    simp only [h1, h2, map_smul, Layout.zhat_smul, RingHom.id_apply]
    rw [← map_smul]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, Algebra.smul_def]; ring

/-- The `l`-th coordinate of `G(ζ)`, as a functional of the coefficients of `(x, m_u ++ e)`. -/
noncomputable def gLin (ζ : Fin μ → 𝔽) (l : Fin kF) :
    (Fin m ⊕ Fin (n + n') → Fin d → ZMod q) →ₗ[ZMod q] ZMod q where
  toFun y := bF.coord l (MvPolynomial.eval ζ (libra
    (∑ l', eSlot y (hp.place (Sum.inr (none, l'))) • bF l')
    fun i j => ∑ l', eSlot y (hp.place (Sum.inr (some (i, j), l'))) • bF l'))
  map_add' y y' := by
    simp only [eval_libra, eSlot, Pi.add_apply, add_smul, Finset.sum_add_distrib, add_mul]
    rw [← map_add]; congr 1; ring
  map_smul' c y := by
    simp only [eval_libra, eSlot, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
      RingHom.id_apply, smul_mul_assoc, ← smul_add]
    rw [map_smul, smul_eq_mul]

/-- The `k` constraints `z̃(ζ) = v`. -/
noncomputable def addV (st : LUStmt R 𝔽 q d κA m nr n s k N₀ M K N J) (ζ : Fin μ → 𝔽) (v : 𝔽) :
    Fin kF → Quad (Wu m (n + n')) R :=
  fun l => linQ Rg (vLin bF hp st ζ l)
    (bF.coord l (∑ b, eqF (pt b) ζ * algebraMap (ZMod q) 𝔽 (hp.L.zhat 0 0 hp.α₀ b)) - bF.coord l v)

/-- The `k` constraints `G(ζ) = g`. -/
noncomputable def addG (ζ : Fin μ → 𝔽) (g : 𝔽) : Fin kF → Quad (Wu m (n + n')) R :=
  fun l => linQ Rg (gLin bF hp ζ l) (-bF.coord l g)

theorem ct_addV (st : LUStmt R 𝔽 q d κA m nr n s k N₀ M K N J) (ζ : Fin μ → 𝔽) (v : 𝔽)
    (l : Fin kF) (x : Fin m → R) (mu : Fin n → R) (e : Fin n' → R) :
    Rg.ct (qeval (addV Rg bF hp st ζ v l) (extU Rg x (Fin.append mu e))) =
      bF.coord l (MvPolynomial.eval ζ (hp.L.ztil (zOf Rg st x mu) (maskOf Rg hp e) hp.α₀)) -
        bF.coord l v := by
  rw [addV, ct_qeval_linQ]
  simp only [vLin, LinearMap.coe_mk, AddHom.coe_mk, restr_coefXM, maskY_coefXM]
  rw [Layout.ztil, eval_mle]
  have h : ∑ b, algebraMap (ZMod q) 𝔽 (hp.L.zhat (zOf Rg st x mu) (maskOf Rg hp e) hp.α₀ b) *
      eqF (pt b) ζ = ∑ b, eqF (pt b) ζ * algebraMap (ZMod q) 𝔽
        (hp.L.zhat (st.proj (coefXM Rg x mu)) (maskOf Rg hp e) 0 b) +
      ∑ b, eqF (pt b) ζ * algebraMap (ZMod q) 𝔽 (hp.L.zhat 0 0 hp.α₀ b) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Layout.zhat_split, map_add, zOf]
    ring
  rw [h, map_add]
  ring

theorem ct_addG (ζ : Fin μ → 𝔽) (g : 𝔽) (l : Fin kF) (x : Fin m → R) (mu : Fin n → R)
    (e : Fin n' → R) :
    Rg.ct (qeval (addG (m := m) (n := n) Rg bF hp ζ g l) (extU Rg x (Fin.append mu e))) =
      bF.coord l (MvPolynomial.eval ζ (Gof Rg bF hp e)) - bF.coord l g := by
  rw [addG, ct_qeval_linQ]
  simp only [gLin, LinearMap.coe_mk, AddHom.coe_mk, eSlot_coefXM, Gof, gOf]
  ring

/-- HyperLNP22's LNP22 statement `x_0'`: `x_0` on `(x, m_u ++ e)`, with the `2k` constraints
`z̃(ζ) = v`, `G(ζ) = g` appended to the constant constraints. -/
noncomputable def x0' (st : LUStmt R 𝔽 q d κA m nr n s k N₀ M K N J)
    (pp' : PP R κA m nr (n + n') s k) (ζ : Fin μ → 𝔽) (v g : 𝔽) :
    Stmt R d κA m nr (n + n') s k N₀ (M + (kF + kF)) K where
  pp := pp'
  f := fun i => liftQ (st.x0.f i)
  F := Fin.append (fun i => liftQ (st.x0.F i)) (Fin.append (addV Rg bF hp st ζ v) (addG Rg bF hp ζ g))
  mi := st.x0.mi
  Pm := st.x0.Pm
  bound := st.x0.bound
  pos := st.x0.pos
  σ := st.x0.σ
  σρ := st.x0.σρ
  σi := st.x0.σi

/-- **The LNP22 run of HyperLNP22**: an opening of `x_0'` is an opening of `x_0` whose
evaluations are the claimed `v = z̃(ζ)` and `g = G(ζ)`. -/
theorem rel_x0'_iff (γ : ℝ) (st : LUStmt R 𝔽 q d κA m nr n s k N₀ M K N J)
    (pp' : PP R κA m nr (n + n') s k) (ζ : Fin μ → 𝔽) (v g : 𝔽) (x : Fin m → R)
    (mu : Fin n → R) (e : Fin n' → R) :
    Rel Rg γ (x0' Rg bF hp st pp' ζ v g) x (Fin.append mu e) ↔
      Rel Rg γ st.x0 x mu ∧
        v = MvPolynomial.eval ζ (hp.L.ztil (zOf Rg st x mu) (maskOf Rg hp e) hp.α₀) ∧
        g = MvPolynomial.eval ζ (Gof Rg bF hp e) := by
  have hV : (∀ l, Rg.ct (qeval (addV Rg bF hp st ζ v l) (extU Rg x (Fin.append mu e))) = 0) ↔
      v = MvPolynomial.eval ζ (hp.L.ztil (zOf Rg st x mu) (maskOf Rg hp e) hp.α₀) := by
    simp only [ct_addV, Module.Basis.coord_apply, sub_eq_zero]
    rw [bF.ext_elem_iff]
    exact forall_congr' fun _ => eq_comm
  have hG : (∀ l, Rg.ct (qeval (addG (m := m) (n := n) Rg bF hp ζ g l)
      (extU Rg x (Fin.append mu e))) = 0) ↔ g = MvPolynomial.eval ζ (Gof Rg bF hp e) := by
    simp only [ct_addG, Module.Basis.coord_apply, sub_eq_zero]
    rw [bF.ext_elem_iff]
    exact forall_congr' fun _ => eq_comm
  rw [LNP22.Rel, LNP22.Rel, Fin.forall_fin_add, Fin.forall_fin_add]
  simp only [x0', Fin.append_left, Fin.append_right, qeval_liftQ]
  rw [hV, hG]
  constructor
  · rintro ⟨hf, ⟨hF, hv, hg⟩, hn⟩; exact ⟨⟨hf, hF, hn⟩, hv, hg⟩
  · rintro ⟨⟨hf, hF, hn⟩, hv, hg⟩; exact ⟨hf, ⟨hF, hv, hg⟩, hn⟩

end Added

/-! ## Completeness and the extraction premise -/

section Protocol

variable {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] [Fact q.Prime] {kF : ℕ}
  (bF : Module.Basis (Fin kF) (ZMod q) 𝔽)
variable {μ κ N n' κA m nr n s k N₀ M K J : ℕ}

open MvPolynomial in
/-- **Completeness of HyperLNP22** (`app:lookup-zk`): for a witness of `R_LU(1)`, any masks
`rm` and Libra mask `G = libra g₀ gs` written into `e`, and all challenges, the honest sum-check
on `Q + εG` from `u_0 = H + ε Σ_b G(b)` passes every round, the final check holds with the honest
`v = z̃(ζ)`, `g = G(ζ)`, and `(x, m_u ++ e)` satisfies the LNP22 statement `x_0'`. -/
theorem hyper_complete (st : LUStmt R 𝔽 q d κA m nr n s k N₀ M K N J)
    (hp : HParams q d μ κ N n' kF (st.tab.card + 2)) (pp' : PP R κA m nr (n + n') s k)
    (x : Fin m → R) (mu : Fin n → R) (hR : RelLU Rg 1 st x mu) (hα₀ : hp.α₀ ∈ st.tab)
    (rm : (Fin κ → Bool) → ZMod q) (g₀ : 𝔽) (gs : Fin μ → Fin (st.tab.card + 2) → 𝔽)
    (lam : Fin J → 𝔽) (ξ : Fin μ → 𝔽) (ε : 𝔽) (ζ : Fin μ → 𝔽) :
    RoundsOK (st.tab.card + 2) (batchH lam st.H + ε * hsum (libra g₀ gs))
        (honest (lookQ hp.L st.tab hp.α₀ (zOf Rg st x mu) rm (batchφ lam st.φ) ξ +
          C ε * libra g₀ gs)) ζ ∧
      qVal hp.L st.tab (batchφ lam st.φ) ξ ζ (eval ζ (hp.L.ztil (zOf Rg st x mu) rm hp.α₀)) +
          ε * eval ζ (libra g₀ gs) =
        finalClaim (batchH lam st.H + ε * hsum (libra g₀ gs))
          (honest (lookQ hp.L st.tab hp.α₀ (zOf Rg st x mu) rm (batchφ lam st.φ) ξ +
            C ε * libra g₀ gs)) ζ ∧
      LNP22.Rel Rg 1 (x0' Rg bF hp st pp' ζ (eval ζ (hp.L.ztil (zOf Rg st x mu) rm hp.α₀))
          (eval ζ (libra g₀ gs))) x (Fin.append mu (writeE Rg bF hp rm g₀ gs)) := by
  obtain ⟨hrel, hz, hH⟩ := hR
  obtain ⟨h1, h2⟩ := lookup_complete hp.L st.tab hp.α₀ (zOf Rg st x mu) rm st.φ st.H hα₀ hz hH
    lam ξ ε g₀ gs ζ
  refine ⟨h1, h2, ?_⟩
  rw [rel_x0'_iff, maskOf_writeE, Gof_writeE]
  exact ⟨hrel, rfl, rfl⟩

open MvPolynomial in
/-- **The extraction premise of HyperLNP22** (`app:lookup-ks`): let `(x, m_u ++ e)` be an
opening of the LNP22 statement `x_0'(ζ, v, g)` (what the LNP22 extractor returns), and let the
verifier accept the sum-check of any strategy `P` and the final check with the claimed `v`, `g`
and the prover's `σ_G`. Then `(x, m_u)` is a witness of `R_LU(γ)`, or its lookup constraints fail
(the hypothesis of `prob_badLam_le`) and one of the four bad events of `LookupSound.lean` happened
for the data of the opening: `z = Π · coef(x, m_u)`, the masks and `G` read from `e`. -/
theorem hyper_extract (γ : ℝ) (st : LUStmt R 𝔽 q d κA m nr n s k N₀ M K N J)
    (hp : HParams q d μ κ N n' kF (st.tab.card + 2)) (pp' : PP R κA m nr (n + n') s k)
    (x : Fin m → R) (mu : Fin n → R) (e : Fin n' → R) (σG : 𝔽) (lam : Fin J → 𝔽)
    (ξ : Fin μ → 𝔽) (ε : 𝔽) (P : Strategy 𝔽 μ) (ζ : Fin μ → 𝔽) (v g : 𝔽)
    (hrel : LNP22.Rel Rg γ (x0' Rg bF hp st pp' ζ v g) x (Fin.append mu e))
    (hacc : Accepts hp.L st.tab st.φ st.H σG lam ξ ε P ζ v g) :
    RelLU Rg γ st x mu ∨ ¬ LookupOK st.tab (zOf Rg st x mu) st.φ st.H ∧
      (BadLam st.tab (zOf Rg st x mu) st.φ st.H lam ∨
      (¬ BadLam st.tab (zOf Rg st x mu) st.φ st.H lam ∧
        BadXi hp.L st.tab hp.α₀ (zOf Rg st x mu) (maskOf Rg hp e) st.φ st.H lam ξ) ∨
      (¬ BadXi hp.L st.tab hp.α₀ (zOf Rg st x mu) (maskOf Rg hp e) st.φ st.H lam ξ ∧
        BadEps hp.L st.tab hp.α₀ (zOf Rg st x mu) (maskOf Rg hp e) st.φ st.H
          (gOf Rg bF hp e none) (fun i j => gOf Rg bF hp e (some (i, j))) σG lam ξ ε) ∨
      (¬ BadEps hp.L st.tab hp.α₀ (zOf Rg st x mu) (maskOf Rg hp e) st.φ st.H
          (gOf Rg bF hp e none) (fun i j => gOf Rg bF hp e (some (i, j))) σG lam ξ ε ∧
        Lucky hp.L st.tab hp.α₀ (zOf Rg st x mu) (maskOf Rg hp e) st.φ st.H
          (gOf Rg bF hp e none) (fun i j => gOf Rg bF hp e (some (i, j))) σG lam ξ ε P ζ)) := by
  obtain ⟨hrel0, hv, hg⟩ := (rel_x0'_iff Rg bF hp γ st pp' ζ v g x mu e).mp hrel
  by_cases hok : LookupOK st.tab (zOf Rg st x mu) st.φ st.H
  · exact Or.inl ⟨hrel0, hok⟩
  · subst hv hg
    exact Or.inr ⟨hok, lookup_cases hp.L st.tab hp.α₀ (zOf Rg st x mu) (maskOf Rg hp e) st.φ st.H
      (gOf Rg bF hp e none) (fun i j => gOf Rg bF hp e (some (i, j))) σG lam ξ ε P ζ hacc⟩

end Protocol

end CALLA.Hyper
