import CALLA.Hyper.CA.Protocol
import CALLA.Hyper.CA.Link

/-! # The CA protocol inside LNP22 (`subsec:ca-protocol`)

The weights are arbitrary elements of `𝔽`, so they go into the long message, `k` coordinates of
`ℤ_q` each, as a third block `e_η` after piece 2's `e` (masks and `G`):

* `etaOf`, `writeEta`: the weights read from `e_η` at the public placement `ηp`, and written into it;
* `addEta`: the `k` added constraints `η̃(ζ') = v_η`, coordinate by coordinate (`ct_addEta`);
* `x0''`: piece 2's `x_0'` on `m_u ++ e ++ e_η` with them appended; `rel_x0''_iff`. -/

namespace CALLA.Hyper

open LNP22 Matrix MvPolynomial

variable {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)

/-! ## The weights in the long message -/

section Weights

variable {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] [Fact q.Prime] {kF : ℕ}
  (bF : Module.Basis (Fin kF) (ZMod q) 𝔽) {μ' μ'' nη : ℕ}
  (ηp : (Fin μ' → Bool) × Fin kF ↪ Fin nη × Fin d)

/-- The weights, read from `e_η`: coordinate `l` of weight `rr` at coefficient `(ηp (rr, l)).2` of
`e_η (ηp (rr, l)).1`. -/
noncomputable def etaOf (eη : Fin nη → R) : (Fin μ' → Bool) → 𝔽 :=
  fun rr => ∑ l, Rg.coef (eη (ηp (rr, l)).1) (ηp (rr, l)).2 • bF l

open Classical in
/-- The honest weight block: the coordinates of `η` at their slots, `0` elsewhere. -/
noncomputable def writeEta (η : (Fin μ' → Bool) → 𝔽) : Fin nη → R :=
  fun t => Rg.coef.symm fun e' =>
    if h : ∃ a, ηp a = (t, e') then bF.repr (η h.choose.1) h.choose.2 else 0

theorem coef_writeEta (η : (Fin μ' → Bool) → 𝔽) (a : (Fin μ' → Bool) × Fin kF) :
    Rg.coef (writeEta Rg bF ηp η (ηp a).1) (ηp a).2 = bF.repr (η a.1) a.2 := by
  have h : ∃ a', ηp a' = ((ηp a).1, (ηp a).2) := ⟨a, rfl⟩
  simp only [writeEta, LinearEquiv.apply_symm_apply, dif_pos h]
  rw [ηp.injective (h.choose_spec.trans Prod.mk.eta)]

theorem etaOf_writeEta (η : (Fin μ' → Bool) → 𝔽) : etaOf Rg bF ηp (writeEta Rg bF ηp η) = η :=
  funext fun rr => by simp only [etaOf, coef_writeEta, bF.sum_repr]

variable {m n : ℕ}

/-- The coefficient at a slot of `e_η`, inside the coefficient vector of `(x, m_u ++ e_η)`. -/
def etaSlot (y : Fin m ⊕ Fin (n + nη) → Fin d → ZMod q) (p : Fin nη × Fin d) : ZMod q :=
  y (Sum.inr (Fin.natAdd n p.1)) p.2

omit [Fact q.Prime] in
theorem etaSlot_coefXM (x : Fin m → R) (mu : Fin n → R) (eη : Fin nη → R) (p : Fin nη × Fin d) :
    etaSlot (coefXM Rg x (Fin.append mu eη)) p = Rg.coef (eη p.1) p.2 := by
  simp [etaSlot, coefXM]

/-- Coordinate `l` of `η̃(ζr) = Σ_rr η_rr eq(rr, ζr)`, as a functional of the coefficients of
`(x, m_u ++ e_η)`. -/
noncomputable def etaLin (ζr : Fin μ' → 𝔽) (l : Fin kF) :
    (Fin m ⊕ Fin (n + nη) → Fin d → ZMod q) →ₗ[ZMod q] ZMod q where
  toFun y := bF.coord l (∑ rr, (∑ l', etaSlot y (ηp (rr, l')) • bF l') * eqF (pt rr) ζr)
  map_add' y y' := by
    simp only [etaSlot, Pi.add_apply, add_smul, Finset.sum_add_distrib, add_mul, map_add]
  map_smul' c y := by
    simp only [etaSlot, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_mul_assoc,
      map_smul, RingHom.id_apply]

/-- The `k` constraints `η̃(ζ') = v_η`. -/
noncomputable def addEta (ζr : Fin μ' → 𝔽) (vη : 𝔽) : Fin kF → Quad (Wu m (n + nη)) R :=
  fun l => linQ Rg (etaLin bF ηp ζr l) (-bF.coord l vη)

theorem ct_addEta (ζr : Fin μ' → 𝔽) (vη : 𝔽) (l : Fin kF) (x : Fin m → R) (mu : Fin n → R)
    (eη : Fin nη → R) :
    Rg.ct (qeval (addEta (m := m) (n := n) Rg bF ηp ζr vη l) (extU Rg x (Fin.append mu eη))) =
      bF.coord l (eval ζr (mle (etaOf Rg bF ηp eη))) - bF.coord l vη := by
  rw [addEta, ct_qeval_linQ]
  simp only [etaLin, LinearMap.coe_mk, AddHom.coe_mk, etaSlot_coefXM, eval_mle, etaOf]
  ring

variable {κA nr s k N₀ M K N J n' κ D : ℕ}

/-- **The LNP22 statement of the CA protocol** `x_0''`: `x_0'` on `m_u ++ e ++ e_η`, with the `k`
constraints `η̃(ζ') = v_η` appended. -/
noncomputable def x0'' (st : LUStmt R 𝔽 q d κA m nr n s k N₀ M K N J)
    (hp : HParams q d (μ' + μ'') κ N n' kF D) (pp'' : LNP22.PP R κA m nr (n + n' + nη) s k)
    (ζ : Fin (μ' + μ'') → 𝔽) (v g vη : 𝔽) :
    LNP22.Stmt R d κA m nr (n + n' + nη) s k N₀ (M + (kF + kF) + kF) K where
  pp := pp''
  f := fun i => liftQ (liftQ (st.x0.f i))
  F := Fin.append (fun i => liftQ (Fin.append (fun i => liftQ (st.x0.F i))
      (Fin.append (addV Rg bF hp st ζ v) (addG Rg bF hp ζ g)) i)) (addEta Rg bF ηp (rowF ζ) vη)
  mi := st.x0.mi
  Pm := st.x0.Pm
  bound := st.x0.bound
  pos := st.x0.pos
  σ := st.x0.σ
  σρ := st.x0.σρ
  σi := st.x0.σi

/-- **The LNP22 run of the CA protocol**: an opening of `x_0''` is an opening of `x_0` whose
evaluations are the claimed `v = z̃(ζ)`, `g = G(ζ)` and `v_η = η̃(ζ')`. -/
theorem rel_x0''_iff (γ : ℝ) (st : LUStmt R 𝔽 q d κA m nr n s k N₀ M K N J)
    (hp : HParams q d (μ' + μ'') κ N n' kF D) (pp'' : LNP22.PP R κA m nr (n + n' + nη) s k)
    (ζ : Fin (μ' + μ'') → 𝔽) (v g vη : 𝔽) (x : Fin m → R) (mu : Fin n → R) (e : Fin n' → R)
    (eη : Fin nη → R) :
    LNP22.Rel Rg γ (x0'' Rg bF ηp st hp pp'' ζ v g vη) x (Fin.append (Fin.append mu e) eη) ↔
      LNP22.Rel Rg γ st.x0 x mu ∧
        v = eval ζ (hp.L.ztil (zOf Rg st x mu) (maskOf Rg hp e) hp.α₀) ∧
        g = eval ζ (Gof Rg bF hp e) ∧ vη = eval (rowF ζ) (mle (etaOf Rg bF ηp eη)) := by
  have hV : (∀ l, Rg.ct (qeval (addV Rg bF hp st ζ v l) (extU Rg x (Fin.append mu e))) = 0) ↔
      v = eval ζ (hp.L.ztil (zOf Rg st x mu) (maskOf Rg hp e) hp.α₀) := by
    simp only [ct_addV, Module.Basis.coord_apply, sub_eq_zero]
    rw [bF.ext_elem_iff]
    exact forall_congr' fun _ => eq_comm
  have hG : (∀ l, Rg.ct (qeval (addG (m := m) (n := n) Rg bF hp ζ g l)
      (extU Rg x (Fin.append mu e))) = 0) ↔ g = eval ζ (Gof Rg bF hp e) := by
    simp only [ct_addG, Module.Basis.coord_apply, sub_eq_zero]
    rw [bF.ext_elem_iff]
    exact forall_congr' fun _ => eq_comm
  have hE : (∀ l, Rg.ct (qeval (addEta (m := m) (n := n + n') Rg bF ηp (rowF ζ) vη l)
      (extU Rg x (Fin.append (Fin.append mu e) eη))) = 0) ↔
        vη = eval (rowF ζ) (mle (etaOf Rg bF ηp eη)) := by
    simp only [ct_addEta, Module.Basis.coord_apply, sub_eq_zero]
    rw [bF.ext_elem_iff]
    exact forall_congr' fun _ => eq_comm
  rw [LNP22.Rel, LNP22.Rel, Fin.forall_fin_add, Fin.forall_fin_add, Fin.forall_fin_add]
  simp only [x0'', Fin.append_left, Fin.append_right, qeval_liftQ]
  rw [hV, hG, hE]
  constructor
  · rintro ⟨hf, ⟨⟨hF, hv, hg⟩, he⟩, hn⟩; exact ⟨⟨hf, hF, hn⟩, hv, hg, he⟩
  · rintro ⟨⟨hf, hF, hn⟩, hv, hg, he⟩; exact ⟨hf, ⟨⟨hF, hv, hg⟩, he⟩, hn⟩

end Weights

/-! ## Completeness for `R^LU_CA` -/

section CA

open CALLA.Arith

variable [Fact q.Prime] {h : ℕ}

/-- With `D_A = 0` for every asset, the scalar balance holds (`app:ca-security`, completeness):
its left side is `Σ_A η(A) D_A(τ)`. -/
theorem scalarBalance_of_Dpoly {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] [DecidableEq 𝔽]
    {ν L' Lid : ℕ} (D : CAData q ν L' Lid) (ψ : 𝔽) (θ : Fin Lid → 𝔽) (τ : 𝔽)
    (h0 : ∀ A, Dpoly D A = 0) : ScalarBalance D ψ θ τ := by
  unfold ScalarBalance
  rw [scalar_eq_poles]
  exact Finset.sum_eq_zero fun p _ => by simp [Np, h0]

/-- **The honest weights** (`subsec:ca-protocol`): `(ψ − f(a_i))⁻¹` at entry row `i`, any `ηL` at
the last row, `0` at the blinder and padding rows. -/
noncomputable def etaHon {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] {Lid μ' : ℕ} (n : ℕ)
    (a : Fin n → Fin Lid → ZMod q) (ψ : 𝔽) (θ : Fin Lid → 𝔽) (ηL : 𝔽) : (Fin μ' → Bool) → 𝔽 :=
  fun rr => if hr : rowNum rr < n then (ψ - fpr θ (a ⟨_, hr⟩))⁻¹ else if IsMask 0 rr then ηL else 0

theorem etaHon_rowE {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽]
    {n m L' Lid dℓ μ' μ'' κ : ℕ} (S : CAShape n m L' Lid dℓ μ' μ'' κ)
    (a : Fin n → Fin Lid → ZMod q) (ψ : 𝔽) (θ : Fin Lid → 𝔽) (ηL : 𝔽) (i : Fin n) :
    etaHon n a ψ θ ηL (rowE S i) = (ψ - fpr θ (a i))⁻¹ := by
  simp [etaHon, rowNum_rowE]

/-- **The honest weights satisfy the weight constraints** at every row but the last, when every
weight is defined: `η_i (ψ − f(a_i)) = 1` at the entry rows, `0 = 0` at the others. -/
theorem weights_etaHon {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] [DecidableEq 𝔽]
    {n m L' Lid dℓ μ' μ'' κ : ℕ} (S : CAShape n m L' Lid dℓ μ' μ'' κ) (σ : Fin n → Bool)
    (z : Fin (Fintype.card (CADig n m L' Lid dℓ)) → ZMod q) (r : (Fin κ → Bool) → ZMod q)
    (α₀ β : ZMod q) (ψ : 𝔽) (θ : Fin Lid → 𝔽) (ηL : 𝔽)
    (hW : WeightsDefined (caData σ (fun g => z (Fintype.equivFin _ g)) β) ψ θ) :
    ∀ rr, errInv ψ (etaHon n (caData σ (fun g => z (Fintype.equivFin _ g)) β).a ψ θ ηL) (entV n)
      (fpV L' θ) (Zof (caLayout S) z r α₀) rr = 0 := by
  intro rr
  unfold errInv
  split_ifs with hm
  · rfl
  rcases em (rowNum rr < n) with hn | hn
  · have hrr : rowE S ⟨rowNum rr, hn⟩ = rr := by simp [rowE, rowNum]
    rw [← hrr, etaHon_rowE, rowFp_eq S σ z r α₀ β θ, inv_mul_cancel₀ (sub_ne_zero.mpr (hW _))]
    simp [entV, rowNum_rowE, hn]
  · simp [etaHon, entV, hn, hm]

/-- The table `(β)` has at least the two elements `0, 1`, since `ℓ ≥ 1` (`ℓ ∣ d`, `d ≠ 0`): the
degree premise `2 ≤ #𝒯` of the CA sum-check always holds. -/
theorem two_le_card_tab_caLU {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] {n m L ℓ κA r s k : ℕ}
    (hℓd : ℓ ∣ d)
    (pp : FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d (HLParams q d κA (mWCA n m d) r s k))
    (x : CALLA.Stmt (Fin h → ZMod q)) :
    2 ≤ (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).tab.card := by
  have hℓ : 1 ≤ ℓ := Nat.pos_of_ne_zero fun h0 => NeZero.ne d (Nat.eq_zero_of_zero_dvd (h0 ▸ hℓd))
  have h2 : (2 : ℕ) ≤ 2 ^ ℓ := by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hℓ
  haveI : Fact (1 < q) := ⟨(Fact.out : q.Prime).one_lt⟩
  have hsub : ({0, 1} : Finset (ZMod q)) ⊆ (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).tab := by
    intro a ha
    rw [mem_tab_caLU]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · simp
    · rw [ZMod.val_one]; omega
  calc 2 = ({0, 1} : Finset (ZMod q)).card := by rw [Finset.card_pair zero_ne_one]
    _ ≤ _ := Finset.card_le_card hsub

/-- **Completeness of the CA protocol** (`app:ca-security`): for a witness `w` of `R^LU_CA` with
exactly `n` entries whose weights are all defined, the honest weights `etaHon`, any masks and
Libra mask, and all challenges, the honest sum-check on `Q_CA + εG` passes and the final check
holds with the true `v`, `v_η`, `g`, and `(encodeCA w, e ++ e_η)` satisfies the LNP22 statement
`x_0''`. -/
theorem ca_complete {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] [DecidableEq 𝔽] {kF : ℕ}
    (bF : Module.Basis (Fin kF) (ZMod q) 𝔽)
    {n m L ℓ ν μ' μ'' κ κA r s k n' nη : ℕ} (S : CAShape n m (L / ℓ) (256 / ℓ) (d / ℓ) μ' μ'' κ)
    (hℓd : ℓ ∣ d) (hd : d ∣ 256) (hL : L ≤ d)
    (pp : FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d (HLParams q d κA (mWCA n m d) r s k))
    {x : CALLA.Stmt (Fin h → ZMod q)} (hx : x.length = n) (w : List (EntryCA q d m ℓ (L / ℓ)))
    (hw : w.length = n) (hR : RCALU ν L m ℓ pp x w)
    (hp : HParams q d (μ' + μ'') κ (Fintype.card (CADig n m (L / ℓ) (256 / ℓ) (d / ℓ))) n' kF
      ((caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).tab.card + 2))
    (hL' : hp.L = caLayout S) (hα₀ : hp.α₀ ∈ (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).tab)
    (h2 : (2 : 𝔽) ≠ 0) (ηp : (Fin μ' → Bool) × Fin kF ↪ Fin nη × Fin d)
    (pp'' : LNP22.PP (Rq q d) κA (mWCA n m d) r (0 + n' + nη) s k)
    (ψ τ : 𝔽) (θ : Fin (256 / ℓ) → 𝔽) (hW : WeightsDefined (caDataL n x w) ψ θ) (ηL : 𝔽)
    (rm : (Fin κ → Bool) → ZMod q) (g₀ : 𝔽)
    (gs : Fin (μ' + μ'') → Fin ((caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).tab.card + 2) → 𝔽)
    (lam : Fin (n * h) → 𝔽) (ξ : Fin (μ' + μ'') → 𝔽) (ε : 𝔽) (ξinv : Fin μ' → 𝔽)
    (l : Fin 2 → 𝔽) (ζ : Fin (μ' + μ'') → 𝔽) :
    AcceptsCA hp.L (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).tab (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).φ (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).H (hsum (libra g₀ gs)) (sgnV fun i : Fin n => sgnAt x i) (entV n)
        (evV (L / ℓ) (algebraMap (ZMod q) 𝔽 (2 ^ ℓ)) τ) (fpV (L / ℓ) θ) ψ lam ξ ε ξinv l
        (honest (Qca hp.L (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).tab hp.α₀ (zOf (negacyclic q d) (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) (encodeCA n m ℓ (L / ℓ) w) Fin.elim0) rm (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).φ g₀ gs (sgnV fun i : Fin n => sgnAt x i) (entV n)
          (etaHon n (caDataL n x w).a ψ θ ηL) (evV (L / ℓ) (algebraMap (ZMod q) 𝔽 (2 ^ ℓ)) τ) (fpV (L / ℓ) θ) ψ lam ξ ε ξinv l)) ζ
        (eval ζ (hp.L.ztil (zOf (negacyclic q d) (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) (encodeCA n m ℓ (L / ℓ) w) Fin.elim0) rm hp.α₀)) (eval (rowF ζ) (mle (etaHon n (caDataL n x w).a ψ θ ηL)))
        (eval ζ (libra g₀ gs)) ∧
      LNP22.Rel (negacyclic q d) 1
        (x0'' (negacyclic q d) bF ηp (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) hp pp'' ζ (eval ζ (hp.L.ztil (zOf (negacyclic q d) (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) (encodeCA n m ℓ (L / ℓ) w) Fin.elim0) rm hp.α₀))
          (eval ζ (libra g₀ gs)) (eval (rowF ζ) (mle (etaHon n (caDataL n x w).a ψ θ ηL))))
        (encodeCA n m ℓ (L / ℓ) w) (Fin.append (Fin.append Fin.elim0 (writeE (negacyclic q d) bF hp rm g₀ gs))
          (writeEta (negacyclic q d) bF ηp (etaHon n (caDataL n x w).a ψ θ ηL))) := by
  have hL'' : L / ℓ ≤ d := le_trans (Nat.div_le_self _ _) hL
  have hdec : decodeCA n m ℓ (L / ℓ) (encodeCA n m ℓ (L / ℓ) w) = w := decodeCA_encodeCA hℓd hd hL'' w hw
  obtain ⟨-, hform, hbal⟩ := (rcalu_iff pp hx hw).mp hR
  have hrel : RelLU (negacyclic q d) 1 (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) (encodeCA n m ℓ (L / ℓ) w) Fin.elim0 :=
    (rel_caLU_iff hℓd hd hL 1 pp x _).mpr (by rw [hdec]; exact hform)
  have hSB := scalarBalance_of_Dpoly (caDataL n x w) ψ θ τ
    ((balance_iff_Dpoly hL'' hx hw).mp hbal)
  have hD := caData_zOf (𝔽 := 𝔽) n m L ℓ pp x (encodeCA n m ℓ (L / ℓ) w)
  rw [hdec] at hD
  have hWok : WeightsOK hp.L hp.α₀ (zOf (negacyclic q d) (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) (encodeCA n m ℓ (L / ℓ) w) Fin.elim0) rm (entV n) (etaHon n (caDataL n x w).a ψ θ ηL) (fpV (L / ℓ) θ) ψ := by
    unfold WeightsOK
    rw [hL']
    have := weights_etaHon S (fun i => sgnAt x i) (zOf (negacyclic q d) (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) (encodeCA n m ℓ (L / ℓ) w) Fin.elim0) rm hp.α₀ (2 ^ ℓ) ψ θ ηL (by rw [hD]; exact hW)
    rw [hD] at this
    exact this
  have hBok : BalOK hp.L hp.α₀ (zOf (negacyclic q d) (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) (encodeCA n m ℓ (L / ℓ) w) Fin.elim0) rm (sgnV fun i : Fin n => sgnAt x i) (etaHon n (caDataL n x w).a ψ θ ηL) (evV (L / ℓ) (algebraMap (ZMod q) 𝔽 (2 ^ ℓ)) τ) := by
    unfold BalOK
    rw [hL', hsum_Pbal_CA S (fun i => sgnAt x i) (zOf (negacyclic q d) (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) (encodeCA n m ℓ (L / ℓ) w) Fin.elim0) rm hp.α₀ (2 ^ ℓ) ψ τ θ (etaHon n (caDataL n x w).a ψ θ ηL)
      (fun i => by rw [hD, etaHon_rowE]), hD]
    exact hSB
  refine ⟨caProto_complete _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2 (two_le_card_tab_caLU hℓd pp x) hα₀ hrel.2 hWok hBok lam ξ ε ξinv l ζ, ?_⟩
  rw [rel_x0''_iff, maskOf_writeE, Gof_writeE, etaOf_writeEta]
  exact ⟨hrel.1, rfl, rfl, rfl⟩

/-- **Extraction for the CA protocol** (`app:ca-security`): let `(xW, e ++ e_η)` be an opening
of the LNP22 statement `x_0''(ζ, v, g, v_η)` (what the LNP22 extractor returns), and let the
verifier accept the sum-check of any strategy `P` and the final check with the claimed `v`, `g`,
`v_η`, the prover's `σ_G` and any weights `η` read from `e_η`. Then the decoded digits are a witness
of `R^LU_CA`; or some `D_A ≠ 0` while every weight is defined and the scalar balance holds, the
event of `lemma:ca-separation` at any `A₀` fixed by the digits (`separation_cases`); or the run
lies in one of the bad events of `BadRunCA`, for the data of the opening. -/
theorem ca_extract {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] [DecidableEq 𝔽] {kF : ℕ}
    (bF : Module.Basis (Fin kF) (ZMod q) 𝔽)
    {n m L ℓ ν μ' μ'' κ κA r s k n' nη : ℕ} (S : CAShape n m (L / ℓ) (256 / ℓ) (d / ℓ) μ' μ'' κ)
    (hℓd : ℓ ∣ d) (hd : d ∣ 256) (hL : L ≤ d) (hν : n ≤ ν) (γ : ℝ)
    (pp : FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d (HLParams q d κA (mWCA n m d) r s k))
    {x : CALLA.Stmt (Fin h → ZMod q)} (hx : x.length = n)
    (hp : HParams q d (μ' + μ'') κ (Fintype.card (CADig n m (L / ℓ) (256 / ℓ) (d / ℓ))) n' kF
      ((caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).tab.card + 2))
    (hL' : hp.L = caLayout S) (ηp : (Fin μ' → Bool) × Fin kF ↪ Fin nη × Fin d)
    (pp'' : LNP22.PP (Rq q d) κA (mWCA n m d) r (0 + n' + nη) s k)
    (xW : Fin (mWCA n m d) → Rq q d) (e : Fin n' → Rq q d) (eη : Fin nη → Rq q d)
    (σG ψ τ : 𝔽) (θ : Fin (256 / ℓ) → 𝔽) (lam : Fin (n * h) → 𝔽) (ξ : Fin (μ' + μ'') → 𝔽)
    (ε : 𝔽) (ξinv : Fin μ' → 𝔽) (l : Fin 2 → 𝔽) (P : Strategy 𝔽 (μ' + μ''))
    (ζ : Fin (μ' + μ'') → 𝔽) (v g vη : 𝔽)
    (hrel : LNP22.Rel (negacyclic q d) γ (x0'' (negacyclic q d) bF ηp (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) hp pp'' ζ v g vη) xW
      (Fin.append (Fin.append Fin.elim0 e) eη))
    (hacc : AcceptsCA hp.L (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).tab (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).φ (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).H σG (sgnV fun i : Fin n => sgnAt x i) (entV n) (evV (L / ℓ) (algebraMap (ZMod q) 𝔽 (2 ^ ℓ)) τ) (fpV (L / ℓ) θ) ψ
      lam ξ ε ξinv l P ζ v vη g) :
    RCALU ν L m ℓ pp x (decodeCA n m ℓ (L / ℓ) xW) ∨
      ((∃ A₀, Dpoly (caDataL n x (decodeCA n m ℓ (L / ℓ) xW)) A₀ ≠ 0) ∧ WeightsDefined (caDataL n x (decodeCA n m ℓ (L / ℓ) xW)) ψ θ ∧ ScalarBalance (caDataL n x (decodeCA n m ℓ (L / ℓ) xW)) ψ θ τ) ∨
      BadRunCA hp.L (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).tab hp.α₀ (zOf (negacyclic q d) (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) xW Fin.elim0) (maskOf (negacyclic q d) hp e) (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).φ (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x).H
        (gOf (negacyclic q d) bF hp e none) (fun i j => gOf (negacyclic q d) bF hp e (some (i, j)))
        σG (sgnV fun i : Fin n => sgnAt x i) (entV n) (etaOf (negacyclic q d) bF ηp eη) (evV (L / ℓ) (algebraMap (ZMod q) 𝔽 (2 ^ ℓ)) τ) (fpV (L / ℓ) θ) ψ lam ξ ε ξinv l P ζ := by
  obtain ⟨hrel0, hv, hg, hvη⟩ :=
    (rel_x0''_iff (negacyclic q d) bF ηp γ (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) hp pp'' ζ v g vη xW Fin.elim0 e eη).mp hrel
  subst hv hg hvη
  rcases ca_cases _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lam ξ ε ξinv l P ζ hacc with h | h
  · obtain ⟨hok, hW, hB⟩ := h
    have hinv : ∀ rr, errInv ψ (etaOf (negacyclic q d) bF ηp eη) (entV n) (fpV (L / ℓ) θ)
        (Zof (caLayout S) (zOf (negacyclic q d) (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) xW Fin.elim0) (maskOf (negacyclic q d) hp e) hp.α₀) rr = 0 := by
      have h' := hW
      unfold WeightsOK at h'
      rw [hL'] at h'
      exact h'
    have hbal : hsum (Pbal (sgnV fun i : Fin n => sgnAt x i) (etaOf (negacyclic q d) bF ηp eη) (evV (L / ℓ) (algebraMap (ZMod q) 𝔽 (2 ^ ℓ)) τ) (Zof (caLayout S) (zOf (negacyclic q d) (caLUStmt (𝔽 := 𝔽) n m L ℓ pp x) xW Fin.elim0) (maskOf (negacyclic q d) hp e) hp.α₀)) = 0 := by
      have h' := hB
      unfold BalOK at h'
      rw [hL'] at h'
      exact h'
    rcases ca_link S hℓd hd hL hν γ pp hx xW (maskOf (negacyclic q d) hp e) hp.α₀ ψ τ θ (etaOf (negacyclic q d) bF ηp eη) ⟨hrel0, hok⟩ hinv hbal
      with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr h)

end CA

end CALLA.Hyper
