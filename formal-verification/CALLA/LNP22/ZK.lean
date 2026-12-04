import CALLA.LNP22.ZKTools

/-! # Zero-knowledge of one LNP22 attempt (`thm:lnp22`)

One attempt of the honest prover (`attempt`, option A: `⊥` when a `Rej` rejects) is non-abort
honest-verifier zero-knowledge under `MLWE`. The ABDLOP rows `M = [A_ρ; B; B_p; B_Φ]` are uniform,
ρ is fresh, and the distinguisher sees `M` and the attempt's output.

**The transcript in terms of the responses and `u = M ρ`.**
- `cmpl` builds a transcript from `(t_A, t_B, t_p, z_i, p̂, t_Φ, z, z_ρ)`. It recomputes `t_y` and
  `v` from the verifier's two equations, and the honest transcript is `cmpl` of its own fields
  (`prove_eq_cmpl`).
- Read through its responses `z_j = y_j + v_j`, the honest transcript uses ρ only through `u`
  (`trU`, `attOut_eq_post`):
  - `t_A = A x + u_A`, `t_B = u_B + m`, `t_p = u_p + p`, `p̂ = p + s` with `ct(s) = 0`;
  - `t_Φ = u_Φ + Φ₁'(u_B, u_p)`, as `y_m = −(B z_ρ − c u_B)`, `y_p = −(B_p z_ρ − c u_p)` and
    `y = z − c x`.
- The map `u ↦ (t_A, t_B, t_p, t_Φ)` is a triangular bijection (`shiftE`). With uniform `u`, these
  four are uniform and independent of the rest, which is what the simulator's transcript `trS`
  uses (`trU_eq_trS`). -/

open ENNReal Matrix

namespace CALLA.LNP22

variable {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M K : ℕ}

/-! ## Integer coefficients -/

theorem ofIntCoef_add {m : ℕ} (a b : Fin (m * d) → ℤ) :
    ofIntCoef Rg (a + b) = ofIntCoef Rg a + ofIntCoef Rg b := by
  funext i
  simp only [ofIntCoef, Pi.add_apply, Int.cast_add, ← map_add]
  rfl

theorem ofIntCoef_liftCoef {m : ℕ} (v : Fin m → R) : ofIntCoef Rg (liftCoef Rg v) = v := by
  funext i
  simp [ofIntCoef, liftCoef, ZMod.coe_valMinAbs]

/-! ## Transcripts from the verifier's equations -/

/-- The transcript with `t_y` and `v` recomputed from the verifier's two equations. -/
def cmpl (st : Stmt R d κ m r n s k N M K) (ch : Chal R q d k N M K st.mi) (tA : Fin κ → R)
    (tB : L n s → R) (tp : Fin k → R) (zs : Fin K → Fin 256 → ℤ) (phat : Fin k → R) (tΦ : R)
    (z : Fin m → R) (zρ : Fin r → R) : Transcript R κ m r n s k K where
  tA := tA
  tB := tB
  tp := tp
  zs := zs
  phat := phat
  ty := st.pp.A *ᵥ z + st.pp.Aρ *ᵥ zρ - ch.c • tA
  tΦ := tΦ
  v := qveval (phiData Rg st ch.Ri ch.ψ ch.ϑ zs phat) (ext Rg z (ch.c • tB - st.pp.B *ᵥ zρ)) ch.c +
      ch.c * (ϑp ch.ϑ ⬝ᵥ (ch.c • tp - st.pp.Bp *ᵥ zρ)) - (ch.c * tΦ - st.pp.BΦ ⬝ᵥ zρ)
  z := z
  zρ := zρ

theorem cmpl_congr (st : Stmt R d κ m r n s k N M K) (ch : Chal R q d k N M K st.mi)
    {tA tA' : Fin κ → R} {tB tB' : L n s → R} {tp tp' : Fin k → R} {zs zs' : Fin K → Fin 256 → ℤ}
    {phat phat' : Fin k → R} {tΦ tΦ' : R} {z z' : Fin m → R} {zρ zρ' : Fin r → R} (h1 : tA = tA')
    (h2 : tB = tB') (h3 : tp = tp') (h4 : zs = zs') (h5 : phat = phat') (h6 : tΦ = tΦ') (h7 : z = z')
    (h8 : zρ = zρ') :
    cmpl Rg st ch tA tB tp zs phat tΦ z zρ = cmpl Rg st ch tA' tB' tp' zs' phat' tΦ' z' zρ' := by
  subst h1 h2 h3 h4 h5 h6 h7 h8; rfl

/-- The honest transcript is determined by its fields other than `t_y` and `v`. -/
theorem prove_eq_cmpl (st : Stmt R d κ m r n s k N M K) (wt : Wit R m n r) (co : Coins R m r k K)
    (ch : Chal R q d k N M K st.mi) (hw : ExactRel Rg st wt.x wt.mu) (hc : Rg.star ch.c = ch.c) :
    prove Rg st wt co ch = cmpl Rg st ch (prove Rg st wt co ch).tA (prove Rg st wt co ch).tB
      (prove Rg st wt co ch).tp (prove Rg st wt co ch).zs (prove Rg st wt co ch).phat
      (prove Rg st wt co ch).tΦ (prove Rg st wt co ch).z (prove Rg st wt co ch).zρ := by
  have h2 := linear_check Rg st wt co ch.c
  have h3 := quadratic_check Rg st wt co ch hw hc
  simp only [prove, cmpl, Transcript.mk.injEq, true_and, and_true]
  exact ⟨eq_sub_of_add_eq' h2.symm, h3.symm⟩

/-! ## The ABDLOP rows -/

/-- The rows of `[A_ρ; B; B_p; B_Φ]`. -/
abbrev Rows (κ n s k : ℕ) := Fin κ ⊕ (L n s ⊕ (Fin k ⊕ Unit))

/-- The statement with `A_ρ, B, B_p, B_Φ` replaced by the row blocks of `Mt`. -/
def stOf (st : Stmt R d κ m r n s k N M K) (Mt : Matrix (Rows κ n s k) (Fin r) R) :
    Stmt R d κ m r n s k N M K :=
  { st with pp := { st.pp with
      Aρ := Mt.submatrix Sum.inl id
      B := Mt.submatrix (Sum.inr ∘ Sum.inl) id
      Bp := Mt.submatrix (Sum.inr ∘ Sum.inr ∘ Sum.inl) id
      BΦ := Mt (Sum.inr (Sum.inr (Sum.inr ()))) } }

/-- Every component accepted: the triple of responses. -/
def zOf {α β γ : Type} {K : ℕ} (x : (Fin K → Option α) × Option β × Option γ) :
    Option ((Fin K → α) × β × γ) :=
  (optPi x.1).bind fun a => x.2.1.bind fun b => x.2.2.map fun c => (a, b, c)

theorem optPi_map {K : ℕ} {α β : Type} (a : Fin K → Option α) (f : Fin K → α → β) :
    optPi (fun i => (a i).map (f i)) = (optPi a).map fun g i => f i (g i) := by
  unfold optPi
  by_cases h : ∀ i, (a i).isSome
  · have h' : ∀ i, ((a i).map (f i)).isSome := fun i => by simpa using h i
    rw [dif_pos h', dif_pos h]
    simp [Option.get_map]
  · have h' : ¬ ∀ i, ((a i).map (f i)).isSome := fun h' => h fun i => by simpa using h' i
    rw [dif_neg h', dif_neg h]
    rfl

section Fixed

variable (st : Stmt R d κ m r n s k N M K) (x : Fin m → R) (mu : Fin n → R)

theorem attOut_eq_zOf (ρ : Fin r → R) (ch : Chal R q d k N M K st.mi) (p : Fin k → R)
    (cz : (Fin K → Option (Fin 256 → ℤ)) × Option (Fin (m * d) → ℤ) × Option (Fin (r * d) → ℤ)) :
    attOut Rg st ⟨x, mu, ρ⟩ ch p cz = (zOf cz).map fun zz =>
      (ch, prove Rg st ⟨x, mu, ρ⟩ ⟨zz.1, p, ofIntCoef Rg zz.2.1, ofIntCoef Rg zz.2.2⟩ ch) := by
  obtain ⟨ys, oy, oyρ⟩ := cz
  simp only [attOut, zOf]
  cases optPi ys <;> cases oy <;> cases oyρ <;> rfl

theorem zOf_shiftC (ρ : Fin r → R) (ch : Chal R q d k N M K st.mi)
    (cz : (Fin K → Option (Fin 256 → ℤ)) × Option (Fin (m * d) → ℤ) × Option (Fin (r * d) → ℤ)) :
    zOf (shiftC Rg st ⟨x, mu, ρ⟩ ch cz) = (zOf cz).map fun zz =>
      (fun i => zz.1 i + offI Rg st ⟨x, mu, ρ⟩ ch i, zz.2.1 + liftCoef Rg (ch.c • x),
        zz.2.2 + liftCoef Rg (ch.c • ρ)) := by
  obtain ⟨ys, oy, oyρ⟩ := cz
  simp only [zOf, shiftC]
  rw [optPi_map ys (fun i => (· + offI Rg st ⟨x, mu, ρ⟩ ch i))]
  cases optPi ys <;> cases oy <;> cases oyρ <;> rfl

/-- The coins behind the responses `zz = (z_i, z_ℤ, z_ρℤ)`: `y_i = z_i − v_i`, the pads `p`,
`y = z − c x`. The mask `y_ρ` would need ρ and is left `0`: nothing below reads it. -/
noncomputable def coinsU (ch : Chal R q d k N M K st.mi) (p : Fin k → R)
    (zz : (Fin K → Fin 256 → ℤ) × (Fin (m * d) → ℤ) × (Fin (r * d) → ℤ)) : Coins R m r k K :=
  ⟨fun i => zz.1 i - offI Rg st ⟨x, mu, 0⟩ ch i, p, ofIntCoef Rg zz.2.1 - ch.c • x, 0⟩

/-- The part of `p̂` other than the pads: `Σ_j ψ_{i,j} F_j(w)`. -/
noncomputable def sOf (ch : Chal R q d k N M K st.mi)
    (zz : (Fin K → Fin 256 → ℤ) × (Fin (m * d) → ℤ) × (Fin (r * d) → ℤ)) : Fin k → R :=
  msg3 Rg st ⟨x, mu, 0⟩ (coinsU Rg st x mu ch 0 zz) ch.Ri ch.ψ

/-- `p̂ = p + s` with `ct(s) = 0`, by the constraints and the norm functions. -/
theorem ct_sOf (hw : ExactRel Rg st x mu) (ch : Chal R q d k N M K st.mi)
    (zz : (Fin K → Fin 256 → ℤ) × (Fin (m * d) → ℤ) × (Fin (r * d) → ℤ)) (i : Fin k) :
    Rg.ct (sOf Rg st x mu ch zz i) = 0 :=
  ct_msg3_eq_zero Rg st ⟨x, mu, 0⟩ _ ch.Ri hw (fun _ => by simp [coinsU, CTRing.ct]) ch.ψ i

/-- `Φ₁` from the responses and the blocks `u_B`, `u_p` of `u = M ρ`. -/
noncomputable def phi1U (ch : Chal R q d k N M K st.mi) (p : Fin k → R)
    (zz : (Fin K → Fin 256 → ℤ) × (Fin (m * d) → ℤ) × (Fin (r * d) → ℤ)) (uB : L n s → R)
    (up : Fin k → R) : R :=
  qcross (proverPhi Rg st ⟨x, mu, 0⟩ (coinsU Rg st x mu ch p zz) ch.Ri ch.ψ ch.ϑ)
      (extWit Rg st ⟨x, mu, 0⟩ (coinsU Rg st x mu ch p zz))
      (ext Rg (coinsU Rg st x mu ch p zz).y (-(st.pp.B *ᵥ ofIntCoef Rg zz.2.2 - ch.c • uB))) +
    ϑp ch.ϑ ⬝ᵥ -(st.pp.Bp *ᵥ ofIntCoef Rg zz.2.2 - ch.c • up)

/-- The honest transcript from the responses `zz` and `u = M ρ`: it uses neither ρ nor the masks. -/
noncomputable def trU (Mt : Matrix (Rows κ n s k) (Fin r) R) (u : Rows κ n s k → R)
    (ch : Chal R q d k N M K st.mi) (p : Fin k → R)
    (zz : (Fin K → Fin 256 → ℤ) × (Fin (m * d) → ℤ) × (Fin (r * d) → ℤ)) :
    Transcript R κ m r n s k K :=
  cmpl Rg (stOf st Mt) ch (st.pp.A *ᵥ x + u ∘ Sum.inl)
    (u ∘ Sum.inr ∘ Sum.inl + Sum.elim mu (placeY Rg (stOf st Mt)
      (coinsU Rg (stOf st Mt) x mu ch p zz).yi))
    (u ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl + p) zz.1 (p + sOf Rg (stOf st Mt) x mu ch zz)
    (u (Sum.inr (Sum.inr (Sum.inr ()))) +
      phi1U Rg (stOf st Mt) x mu ch p zz (u ∘ Sum.inr ∘ Sum.inl) (u ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl))
    (ofIntCoef Rg zz.2.1) (ofIntCoef Rg zz.2.2)

/-- **The honest output in terms of the responses and `u = M ρ`.** -/
theorem attOut_eq_post (Mt : Matrix (Rows κ n s k) (Fin r) R) (ρ : Fin r → R)
    (ch : Chal R q d k N M K st.mi) (p : Fin k → R) (hw : ExactRel Rg st x mu)
    (hc : Rg.star ch.c = ch.c)
    (cz : (Fin K → Option (Fin 256 → ℤ)) × Option (Fin (m * d) → ℤ) × Option (Fin (r * d) → ℤ)) :
    attOut Rg (stOf st Mt) ⟨x, mu, ρ⟩ ch p cz =
      (zOf (shiftC Rg (stOf st Mt) ⟨x, mu, ρ⟩ ch cz)).map fun zz =>
        (ch, trU Rg st x mu Mt (Mt *ᵥ ρ) ch p zz) := by
  rw [attOut_eq_zOf, zOf_shiftC, Option.map_map]
  congr 1
  funext zz
  obtain ⟨yi, y, yρ⟩ := zz
  simp only [Function.comp_apply]
  refine congrArg (Prod.mk ch) ?_
  have hoff : ∀ i, offI Rg (stOf st Mt) ⟨x, mu, ρ⟩ ch i = offI Rg (stOf st Mt) ⟨x, mu, 0⟩ ch i :=
    fun i => rfl
  have hco : coinsU Rg (stOf st Mt) x mu ch p (fun i => yi i + offI Rg (stOf st Mt) ⟨x, mu, ρ⟩ ch i,
      y + liftCoef Rg (ch.c • x), yρ + liftCoef Rg (ch.c • ρ)) = ⟨yi, p, ofIntCoef Rg y, 0⟩ := by
    simp only [coinsU, hoff, ofIntCoef_add, ofIntCoef_liftCoef, add_sub_cancel_right]
  have hco0 : coinsU Rg (stOf st Mt) x mu ch 0 (fun i => yi i + offI Rg (stOf st Mt) ⟨x, mu, ρ⟩ ch i,
      y + liftCoef Rg (ch.c • x), yρ + liftCoef Rg (ch.c • ρ)) = ⟨yi, 0, ofIntCoef Rg y, 0⟩ := by
    simp only [coinsU, hoff, ofIntCoef_add, ofIntCoef_liftCoef, add_sub_cancel_right]
  have hzρ : ofIntCoef Rg (yρ + liftCoef Rg (ch.c • ρ)) = ofIntCoef Rg yρ + ch.c • ρ := by
    rw [ofIntCoef_add, ofIntCoef_liftCoef]
  have hz : ofIntCoef Rg (y + liftCoef Rg (ch.c • x)) = ofIntCoef Rg y + ch.c • x := by
    rw [ofIntCoef_add, ofIntCoef_liftCoef]
  rw [prove_eq_cmpl Rg (stOf st Mt) ⟨x, mu, ρ⟩ _ ch hw hc]
  unfold trU sOf phi1U
  rw [hco, hco0, hzρ, hz]
  refine cmpl_congr Rg (stOf st Mt) ch rfl rfl rfl ?_ ?_ ?_ ?_ ?_
  · funext i; exact add_comm _ _
  · funext i
    show _ = p i + ((0 : Fin k → R) i + _)
    rw [Pi.zero_apply, zero_add]
    rfl
  · have hBρ : (stOf st Mt).pp.B *ᵥ ρ = (Mt *ᵥ ρ) ∘ Sum.inr ∘ Sum.inl := rfl
    have hBpρ : (stOf st Mt).pp.Bp *ᵥ ρ = (Mt *ᵥ ρ) ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl := rfl
    simp only [prove, msg4, phi1, maskW, mulVec_add, mulVec_smul, hBρ, hBpρ, add_sub_cancel_right]
    rfl
  · simp only [prove, msg5]; exact add_comm _ _
  · simp only [prove, msg5]; exact add_comm _ _

/-- The triangular shift `u ↦ (a + u_A, u_B + b, u_p + c, u_Φ + f(u_B, u_p))` of `Rows → R`. -/
def shiftE (a : Fin κ → R) (b : L n s → R) (c : Fin k → R)
    (f : (L n s → R) → (Fin k → R) → R) : (Rows κ n s k → R) ≃ (Rows κ n s k → R) where
  toFun u := Sum.elim (a + u ∘ Sum.inl) (Sum.elim (u ∘ Sum.inr ∘ Sum.inl + b)
    (Sum.elim (u ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl + c) fun _ =>
      u (Sum.inr (Sum.inr (Sum.inr ()))) + f (u ∘ Sum.inr ∘ Sum.inl) (u ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl)))
  invFun t := Sum.elim (t ∘ Sum.inl - a) (Sum.elim (t ∘ Sum.inr ∘ Sum.inl - b)
    (Sum.elim (t ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl - c) fun _ =>
      t (Sum.inr (Sum.inr (Sum.inr ()))) -
        f (t ∘ Sum.inr ∘ Sum.inl - b) (t ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl - c)))
  left_inv u := by
    have hB : (Sum.elim (u ∘ Sum.inr ∘ Sum.inl + b) (Sum.elim (u ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl + c)
        fun _ : Unit => u (Sum.inr (Sum.inr (Sum.inr ()))) +
          f (u ∘ Sum.inr ∘ Sum.inl) (u ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl)) ∘ Sum.inl) - b =
        u ∘ Sum.inr ∘ Sum.inl := by
      funext i; simp
    have hp : (Sum.elim (u ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl + c) (fun _ : Unit =>
        u (Sum.inr (Sum.inr (Sum.inr ()))) +
          f (u ∘ Sum.inr ∘ Sum.inl) (u ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl)) ∘ Sum.inl) - c =
        u ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl := by
      funext i; simp
    funext i
    rcases i with i | i | i | ⟨⟩
    · simp
    · simp
    · simp
    · simp only [Function.comp_def, Sum.elim_inr, Sum.elim_inl] at hB hp ⊢
      rw [hB, hp]
      simp
  right_inv t := by
    funext i
    rcases i with i | i | i | ⟨⟩
    · simp
    · simp
    · simp
    · exact sub_add_cancel _ _

/-- The simulator's transcript: `(t_A, t_B, t_p, t_Φ)` read from `t`, the pads' part `p̂ = ph`, the
responses `zz`. It uses neither the witness, nor ρ, nor the pads. -/
noncomputable def trS (Mt : Matrix (Rows κ n s k) (Fin r) R) (ch : Chal R q d k N M K st.mi)
    (t : Rows κ n s k → R) (ph : Fin k → R)
    (zz : (Fin K → Fin 256 → ℤ) × (Fin (m * d) → ℤ) × (Fin (r * d) → ℤ)) :
    Transcript R κ m r n s k K :=
  cmpl Rg (stOf st Mt) ch (t ∘ Sum.inl) (t ∘ Sum.inr ∘ Sum.inl) (t ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl)
    zz.1 ph (t (Sum.inr (Sum.inr (Sum.inr ())))) (ofIntCoef Rg zz.2.1) (ofIntCoef Rg zz.2.2)

/-- **The honest transcript is the simulator's, at `t = shiftE u` and `p̂ = p + s`.** -/
theorem trU_eq_trS (Mt : Matrix (Rows κ n s k) (Fin r) R) (u : Rows κ n s k → R)
    (ch : Chal R q d k N M K st.mi) (p : Fin k → R)
    (zz : (Fin K → Fin 256 → ℤ) × (Fin (m * d) → ℤ) × (Fin (r * d) → ℤ)) :
    trU Rg st x mu Mt u ch p zz =
      trS Rg st Mt ch (shiftE (st.pp.A *ᵥ x)
        (Sum.elim mu (placeY Rg (stOf st Mt) (coinsU Rg (stOf st Mt) x mu ch p zz).yi)) p
        (phi1U Rg (stOf st Mt) x mu ch p zz) u) (p + sOf Rg (stOf st Mt) x mu ch zz) zz :=
  rfl

end Fixed

/-! ## The pads -/

section Pads

variable [Fintype R]

/-- `a` with its constant coefficient set to `0`. -/
noncomputable def zeroCt (a : R) : R := Rg.coef.symm (Function.update (Rg.coef a) 0 0)

/-- The paper's pads: uniform on `{p : ct(p_i) = 0}`, as the uniform distribution with the constant
coefficients set to `0`. -/
noncomputable def padD0 (k : ℕ) : PMF (Fin k → R) :=
  (PMF.uniformOfFintype (Fin k → R)).map fun p i => zeroCt Rg (p i)

theorem padD0_ct (k : ℕ) : ∀ p ∈ (padD0 Rg k).support, ∀ i, Rg.ct (p i) = 0 := by
  intro p hp i
  rw [padD0, PMF.support_map] at hp
  obtain ⟨p', -, rfl⟩ := hp
  simp [zeroCt, CTRing.ct]

/-- The pads are invariant under translation by a vector with `ct = 0`. -/
theorem padD0_map_add (k : ℕ) (s : Fin k → R) (hs : ∀ i, Rg.ct (s i) = 0) :
    (padD0 Rg k).map (· + s) = padD0 Rg k := by
  have hz : ∀ p : Fin k → R, (fun i => zeroCt Rg (p i)) + s = fun i => zeroCt Rg ((p + s) i) := by
    intro p
    funext i
    simp only [zeroCt, Pi.add_apply]
    rw [← Rg.coef.symm_apply_apply (s i), ← map_add, map_add Rg.coef, Rg.coef.symm_apply_apply]
    congr 1
    funext e
    by_cases he : e = 0
    · subst he; simp [show Rg.coef (s i) 0 = 0 from hs i]
    · simp [Function.update_of_ne he]
  rw [padD0, PMF.map_comp]
  simp only [Function.comp_def, hz]
  rw [show (fun p : Fin k → R => fun i => zeroCt Rg ((p + s) i)) =
      (fun p : Fin k → R => fun i => zeroCt Rg (p i)) ∘ (Equiv.addRight s) from rfl,
    ← PMF.map_comp, uniform_map_equiv]

end Pads

/-! ## The games -/

section Games

variable [Fintype R] (st : Stmt R d κ m r n s k N M K)
  (wx : Matrix (Rows κ n s k) (Fin r) R → Fin m → R) (wmu : Matrix (Rows κ n s k) (Fin r) R → Fin n → R)
  (psiD : PMF (Fin r → R)) (padD : PMF (Fin k → R)) (chD : PMF (Chal R q d k N M K st.mi))
  (hσ : 0 < st.σ) (hσρ : 0 < st.σρ) (hσi : ∀ i, 0 < st.σi i) (Ms : Fin K → ℝ≥0∞) (Mz Mρ : ℝ≥0∞)

/-- What the honest verifier sees of one attempt: `⊥`, or the challenges and the transcript. -/
abbrev View (q : ℕ) (st : Stmt R d κ m r n s k N M K) :=
  Option (Chal R q d k N M K st.mi × Transcript R κ m r n s k K)

/-- **Real**: uniform rows `M`, a fresh `ρ ← psiD`, one honest attempt on the statement with the
rows `M` and the witness `(x M, m_u M)`, then the distinguisher, which also sees `M`. -/
noncomputable def zkReal (D : Matrix (Rows κ n s k) (Fin r) R → View q st → PMF Bool) : PMF Bool :=
  (PMF.uniformOfFintype (Matrix (Rows κ n s k) (Fin r) R)).bind fun Mt => psiD.bind fun ρ =>
    (attempt Rg (stOf st Mt) ⟨wx Mt, wmu Mt, ρ⟩ hσ hσρ hσi padD chD Ms Mz Mρ).bind (D Mt)

/-- The output of the hybrid from the Ideal components and `u` in place of `M ρ`. -/
noncomputable def postU (Mt : Matrix (Rows κ n s k) (Fin r) R) (u : Rows κ n s k → R)
    (ch : Chal R q d k N M K st.mi) (p : Fin k → R)
    (cz : (Fin K → Option (Fin 256 → ℤ)) × Option (Fin (m * d) → ℤ) × Option (Fin (r * d) → ℤ)) :
    View q st :=
  (zOf cz).map fun zz => (ch, trU Rg st (wx Mt) (wmu Mt) Mt u ch p zz)

/-- The hybrid: the Ideal components, and `u` in place of `M ρ`. -/
noncomputable def redAtt (Mt : Matrix (Rows κ n s k) (Fin r) R) (u : Rows κ n s k → R) :
    PMF (View q st) :=
  chD.bind fun ch => padD.bind fun p =>
    (compsIdeal st hσ hσρ hσi Ms Mz Mρ).map (postU Rg st wx wmu Mt u ch p)

/-- **The reduction** to the module knapsack game: it runs the hybrid on `(M, u)`. -/
noncomputable def zkKnapRed (D : Matrix (Rows κ n s k) (Fin r) R → View q st → PMF Bool)
    (Mt : Matrix (Rows κ n s k) (Fin r) R) (u : Rows κ n s k → R) : PMF Bool :=
  (redAtt Rg st wx wmu padD chD hσ hσρ hσi Ms Mz Mρ Mt u).bind (D Mt)

/-- **The simulator's attempt**: challenges, the Ideal components, a uniform `t` for
`(t_A, t_B, t_p, t_Φ)`, `p̂ ← padD`, and `t_y`, `v` from the verifier's equations. It uses no
witness. -/
noncomputable def simAtt (Mt : Matrix (Rows κ n s k) (Fin r) R) : PMF (View q st) :=
  chD.bind fun ch => (compsIdeal st hσ hσρ hσi Ms Mz Mρ).bind fun cz =>
    (PMF.uniformOfFintype (Rows κ n s k → R)).bind fun t =>
      padD.map fun ph => (zOf cz).map fun zz => (ch, trS Rg st Mt ch t ph zz)

/-- **Sim**: uniform rows `M`, the simulator's attempt, then the distinguisher. -/
noncomputable def zkSim (D : Matrix (Rows κ n s k) (Fin r) R → View q st → PMF Bool) : PMF Bool :=
  (PMF.uniformOfFintype (Matrix (Rows κ n s k) (Fin r) R)).bind fun Mt =>
    (simAtt Rg st padD chD hσ hσρ hσi Ms Mz Mρ Mt).bind (D Mt)

omit [Fintype R] in
/-- The honest attempt, through its responses and `u = M ρ`. -/
theorem attempt_eq_post (hw : ∀ Mt, ExactRel Rg st (wx Mt) (wmu Mt))
    (hch : ∀ ch ∈ chD.support, Rg.star ch.c = ch.c) (Mt : Matrix (Rows κ n s k) (Fin r) R)
    (ρ : Fin r → R) :
    attempt Rg (stOf st Mt) ⟨wx Mt, wmu Mt, ρ⟩ hσ hσρ hσi padD chD Ms Mz Mρ =
      chD.bind fun ch => padD.bind fun p =>
        (compsZ Rg (stOf st Mt) ⟨wx Mt, wmu Mt, ρ⟩ hσ hσρ hσi ch Ms Mz Mρ).map
          (postU Rg st wx wmu Mt (Mt *ᵥ ρ) ch p) := by
  refine bind_congr_support chD fun ch hc => ?_
  congr 1; funext p
  rw [← attComp_map_shift, PMF.map_comp]
  congr 1; funext cz
  exact attOut_eq_post Rg st (wx Mt) (wmu Mt) Mt ρ ch p (hw Mt) (hch ch hc) cz

omit [Fintype R] in
/-- **Step 1 at fixed `M` and `ρ`** (rejection sampling): the honest attempt is within `δ + ε_RS` of
the reduction's hybrid at `u = M ρ`, when `δ` bounds the probability of a long offset at this
`ρ`. -/
theorem attempt_knap_etv_le (lam : ℕ) (Ti : Fin K → ℝ) (T Tρ : ℝ) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hw : ∀ Mt, ExactRel Rg st (wx Mt) (wmu Mt)) (hch : ∀ ch ∈ chD.support, Rg.star ch.c = ch.c)
    (Mt : Matrix (Rows κ n s k) (Fin r) R) (ρ : Fin r → R)
    (hδ : chD.toOuterMeasure {ch | ¬ OffShort Rg st ⟨wx Mt, wmu Mt, ρ⟩ ch Ti T Tρ} ≤
      ENNReal.ofReal δ)
    (D : Matrix (Rows κ n s k) (Fin r) R → View q st → PMF Bool) :
    ((attempt Rg (stOf st Mt) ⟨wx Mt, wmu Mt, ρ⟩ hσ hσρ hσi padD chD
        (fun i => ENNReal.ofReal (rejM (st.σi i) (Ti i) lam)) (ENNReal.ofReal (rejM st.σ T lam))
        (ENNReal.ofReal (rejM st.σρ Tρ lam))).bind (D Mt)).etvDist
      (zkKnapRed Rg st wx wmu padD chD hσ hσρ hσi
        (fun i => ENNReal.ofReal (rejM (st.σi i) (Ti i) lam)) (ENNReal.ofReal (rejM st.σ T lam))
        (ENNReal.ofReal (rejM st.σρ Tρ lam)) D Mt (Mt *ᵥ ρ)) ≤
      ENNReal.ofReal (δ + epsRS st lam Ti T Tρ) := by
  set Ms : Fin K → ℝ≥0∞ := fun i => ENNReal.ofReal (rejM (st.σi i) (Ti i) lam)
  set Mz := ENNReal.ofReal (rejM st.σ T lam)
  set Mρ := ENNReal.ofReal (rejM st.σρ Tρ lam)
  have hε := epsRS_nonneg st lam Ti T Tρ
  refine (PMF.etvDist_bind_right_le _ _ _).trans ?_
  rw [attempt_eq_post Rg st wx wmu padD chD hσ hσρ hσi Ms Mz Mρ hw hch Mt ρ]
  refine (etvDist_bind_left_le _ _ _).trans ?_
  calc _ ≤ ∑' ch, ({ch | ¬ OffShort Rg st ⟨wx Mt, wmu Mt, ρ⟩ ch Ti T Tρ}.indicator chD ch +
          chD ch * ENNReal.ofReal (epsRS st lam Ti T Tρ)) := by
        refine ENNReal.tsum_le_tsum fun ch => ?_
        have hk : (padD.bind fun p =>
            (compsZ Rg (stOf st Mt) ⟨wx Mt, wmu Mt, ρ⟩ hσ hσρ hσi ch Ms Mz Mρ).map
              (postU Rg st wx wmu Mt (Mt *ᵥ ρ) ch p)).etvDist
            (padD.bind fun p => (compsIdeal st hσ hσρ hσi Ms Mz Mρ).map
              (postU Rg st wx wmu Mt (Mt *ᵥ ρ) ch p)) ≤
            (compsZ Rg (stOf st Mt) ⟨wx Mt, wmu Mt, ρ⟩ hσ hσρ hσi ch Ms Mz Mρ).etvDist
              (compsIdeal st hσ hσρ hσi Ms Mz Mρ) :=
          etvDist_bind_le_of_le _ _ _ _ fun p => etvDist_map_le' _ _ _
        by_cases hsh : OffShort Rg st ⟨wx Mt, wmu Mt, ρ⟩ ch Ti T Tρ
        · rw [Set.indicator_of_notMem (by simpa using hsh), zero_add]
          exact mul_le_mul' le_rfl (hk.trans
            (compsZ_tv Rg (stOf st Mt) ⟨wx Mt, wmu Mt, ρ⟩ hσ hσρ hσi ch lam Ti T Tρ hsh))
        · rw [Set.indicator_of_mem (by simpa using hsh)]
          calc chD ch * _ ≤ chD ch * 1 := mul_le_mul' le_rfl (PMF.etvDist_le_one _ _)
            _ ≤ _ := by rw [mul_one]; exact le_self_add
    _ = chD.toOuterMeasure {ch | ¬ OffShort Rg st ⟨wx Mt, wmu Mt, ρ⟩ ch Ti T Tρ} +
          ENNReal.ofReal (epsRS st lam Ti T Tρ) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
          PMF.toOuterMeasure_apply]
    _ ≤ ENNReal.ofReal δ + ENNReal.ofReal (epsRS st lam Ti T Tρ) := add_le_add hδ le_rfl
    _ = _ := (ENNReal.ofReal_add hδ0 hε).symm

/-- **Step 1 (rejection sampling)**: Real is within `δ + ε_RS` of the knapsack game's real side
run by the reduction. -/
theorem real_tv_le (lam : ℕ) (Ti : Fin K → ℝ) (T Tρ : ℝ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hw : ∀ Mt, ExactRel Rg st (wx Mt) (wmu Mt))
    (hch : ∀ ch ∈ chD.support, Rg.star ch.c = ch.c)
    (hδ : ∀ Mt, ∀ ρ ∈ psiD.support,
      chD.toOuterMeasure {ch | ¬ OffShort Rg st ⟨wx Mt, wmu Mt, ρ⟩ ch Ti T Tρ} ≤ ENNReal.ofReal δ)
    (D : Matrix (Rows κ n s k) (Fin r) R → View q st → PMF Bool) :
    (zkReal Rg st wx wmu psiD padD chD hσ hσρ hσi (fun i => ENNReal.ofReal (rejM (st.σi i) (Ti i) lam))
        (ENNReal.ofReal (rejM st.σ T lam)) (ENNReal.ofReal (rejM st.σρ Tρ lam)) D).etvDist
      (mknapGame psiD (zkKnapRed Rg st wx wmu padD chD hσ hσρ hσi
        (fun i => ENNReal.ofReal (rejM (st.σi i) (Ti i) lam)) (ENNReal.ofReal (rejM st.σ T lam))
        (ENNReal.ofReal (rejM st.σρ Tρ lam)) D) true) ≤
      ENNReal.ofReal (δ + epsRS st lam Ti T Tρ) := by
  simp only [zkReal, mknapGame, if_true]
  refine etvDist_bind_le_of_le _ _ _ _ fun Mt => ?_
  rw [PMF.bind_map]
  refine etvDist_bind_le_of_le_on _ _ _ _ fun ρ hρ => ?_
  exact attempt_knap_etv_le Rg st wx wmu padD chD hσ hσρ hσi lam Ti T Tρ δ hδ0 hw hch Mt ρ
    (hδ Mt ρ hρ) D

/-- The hybrid at a uniform `u` is the simulator's attempt. -/
theorem unif_bind_redAtt (hw : ∀ Mt, ExactRel Rg st (wx Mt) (wmu Mt))
    (hpad : ∀ s : Fin k → R, (∀ i, Rg.ct (s i) = 0) → padD.map (· + s) = padD)
    (Mt : Matrix (Rows κ n s k) (Fin r) R) :
    (PMF.uniformOfFintype (Rows κ n s k → R)).bind
        (redAtt Rg st wx wmu padD chD hσ hσρ hσi Ms Mz Mρ Mt) =
      simAtt Rg st padD chD hσ hσρ hσi Ms Mz Mρ Mt := by
  set U := PMF.uniformOfFintype (Rows κ n s k → R)
  set C := compsIdeal st hσ hσρ hσi Ms Mz Mρ
  rw [show redAtt Rg st wx wmu padD chD hσ hσρ hσi Ms Mz Mρ Mt = fun u => chD.bind fun ch =>
      padD.bind fun p => C.map (postU Rg st wx wmu Mt u ch p) from rfl]
  simp only [simAtt]
  rw [PMF.bind_comm U chD]
  congr 1; funext ch
  rw [PMF.bind_comm U padD]
  have h1 : ∀ p, (U.bind fun u => C.map (postU Rg st wx wmu Mt u ch p)) =
      C.bind fun cz => U.bind fun u => PMF.pure (postU Rg st wx wmu Mt u ch p cz) := by
    intro p
    simp only [← PMF.bind_pure_comp]
    exact PMF.bind_comm U C _
  simp only [h1]
  rw [PMF.bind_comm padD C]
  congr 1; funext cz
  simp only [postU]
  rcases zOf cz with _ | zz
  · simp only [Option.map_none, PMF.bind_const]
    exact (PMF.map_const padD _).symm
  · simp only [Option.map_some]
    have h2 : ∀ p, (U.bind fun u => PMF.pure (some (ch, trU Rg st (wx Mt) (wmu Mt) Mt u ch p zz))) =
        U.bind fun t => PMF.pure (some (ch, trS Rg st Mt ch t
          (p + sOf Rg (stOf st Mt) (wx Mt) (wmu Mt) ch zz) zz)) := by
      intro p
      simp only [trU_eq_trS]
      exact uniform_bind_equiv _ (fun t => PMF.pure (some (ch, trS Rg st Mt ch t
        (p + sOf Rg (stOf st Mt) (wx Mt) (wmu Mt) ch zz) zz)))
    simp only [h2]
    rw [PMF.bind_comm padD U]
    congr 1; funext t
    rw [show (fun p : Fin k → R => PMF.pure ((some (ch, trS Rg st Mt ch t
        (p + sOf Rg (stOf st Mt) (wx Mt) (wmu Mt) ch zz) zz) : View q st))) =
        PMF.pure ∘ ((fun ph => (some (ch, trS Rg st Mt ch t ph zz) : View q st)) ∘
          (· + sOf Rg (stOf st Mt) (wx Mt) (wmu Mt) ch zz)) from rfl,
      PMF.bind_pure_comp, ← PMF.map_comp,
      hpad _ (ct_sOf Rg (stOf st Mt) (wx Mt) (wmu Mt) (hw Mt) ch zz)]

/-- **Step 2 (exact)**: the knapsack game's uniform side run by the reduction is Sim. -/
theorem unif_eq_sim (hw : ∀ Mt, ExactRel Rg st (wx Mt) (wmu Mt))
    (hpad : ∀ s : Fin k → R, (∀ i, Rg.ct (s i) = 0) → padD.map (· + s) = padD)
    (D : Matrix (Rows κ n s k) (Fin r) R → View q st → PMF Bool) :
    mknapGame psiD (zkKnapRed Rg st wx wmu padD chD hσ hσρ hσi Ms Mz Mρ D) false =
      zkSim Rg st padD chD hσ hσρ hσi Ms Mz Mρ D := by
  simp only [mknapGame, zkSim, Bool.false_eq_true, if_false]
  congr 1; funext Mt
  rw [show zkKnapRed Rg st wx wmu padD chD hσ hσρ hσi Ms Mz Mρ D Mt = fun u =>
      (redAtt Rg st wx wmu padD chD hσ hσρ hσi Ms Mz Mρ Mt u).bind (D Mt) from rfl,
    ← PMF.bind_bind, unif_bind_redAtt Rg st wx wmu padD chD hσ hσρ hσi Ms Mz Mρ hw hpad Mt]

/-- **Zero-knowledge of one attempt** (`thm:lnp22`, non-abort honest-verifier zero-knowledge). Take
a witness that satisfies the exact constraints (it may depend on the rows `M`), challenges with
`c* = c`, pads invariant under translation by vectors with `ct = 0`, and `δ` bounding the
probability of a long offset. Then for every distinguisher `D`, which sees `M`, the distance of Real
and Sim is at most `δ + ε_RS` plus the knapsack advantage of the explicit reduction `zkKnapRed D`. -/
theorem attempt_zk (lam : ℕ) (Ti : Fin K → ℝ) (T Tρ : ℝ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hw : ∀ Mt, ExactRel Rg st (wx Mt) (wmu Mt))
    (hch : ∀ ch ∈ chD.support, Rg.star ch.c = ch.c)
    (hpad : ∀ s : Fin k → R, (∀ i, Rg.ct (s i) = 0) → padD.map (· + s) = padD)
    (hδ : ∀ Mt, ∀ ρ ∈ psiD.support,
      chD.toOuterMeasure {ch | ¬ OffShort Rg st ⟨wx Mt, wmu Mt, ρ⟩ ch Ti T Tρ} ≤ ENNReal.ofReal δ)
    (D : Matrix (Rows κ n s k) (Fin r) R → View q st → PMF Bool) :
    (zkReal Rg st wx wmu psiD padD chD hσ hσρ hσi (fun i => ENNReal.ofReal (rejM (st.σi i) (Ti i) lam))
        (ENNReal.ofReal (rejM st.σ T lam)) (ENNReal.ofReal (rejM st.σρ Tρ lam)) D).tvDist
      (zkSim Rg st padD chD hσ hσρ hσi (fun i => ENNReal.ofReal (rejM (st.σi i) (Ti i) lam))
        (ENNReal.ofReal (rejM st.σ T lam)) (ENNReal.ofReal (rejM st.σρ Tρ lam)) D) ≤
      δ + epsRS st lam Ti T Tρ + mknapAdv psiD (zkKnapRed Rg st wx wmu padD chD hσ hσρ hσi
        (fun i => ENNReal.ofReal (rejM (st.σi i) (Ti i) lam)) (ENNReal.ofReal (rejM st.σ T lam))
        (ENNReal.ofReal (rejM st.σρ Tρ lam)) D) := by
  rw [← unif_eq_sim Rg st wx wmu psiD padD chD hσ hσρ hσi _ _ _ hw hpad D]
  refine (PMF.tvDist_triangle _ (mknapGame psiD (zkKnapRed Rg st wx wmu padD chD hσ hσρ hσi
    (fun i => ENNReal.ofReal (rejM (st.σi i) (Ti i) lam)) (ENNReal.ofReal (rejM st.σ T lam))
    (ENNReal.ofReal (rejM st.σρ Tρ lam)) D) true) _).trans (add_le_add ?_ le_rfl)
  have h := real_tv_le Rg st wx wmu psiD padD chD hσ hσρ hσi lam Ti T Tρ δ hδ0 hw hch hδ D
  rw [PMF.tvDist]
  calc _ ≤ (ENNReal.ofReal (δ + epsRS st lam Ti T Tρ)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    _ = _ := ENNReal.toReal_ofReal (add_nonneg hδ0 (epsRS_nonneg st lam Ti T Tρ))

/-- **Zero-knowledge of one attempt under `MLWE`** (`thm:lnp22`), at the paper's offsets.
- `T_i = √337·B_i`, from `R_LNP22(1)` and `ProjectionUpper` with errors `ε_i`.
- `T` and `T_ρ` bound `c x` and `c ρ` on the supports.
- The knapsack game is reduced to `MLWE` (`sec:preliminaries`) with columns placed by `e`.

The bound is `Σ ε_i + ε_RS + Adv^MLWE + ε_B`. Its `MLWE` instance has `κ + (n + s) + k + 1` rows,
and its secret distribution is `ψ^r ∘ e`, which is `sec:preliminaries`'s when `ψ` is uniform on a
box
(`boxD_map_equiv`). -/
theorem attempt_zk_mlwe [NeZero q] [DecidableEq R] (lam : ℕ) {l : ℕ} (e : Fin l ⊕ Rows κ n s k ≃ Fin r)
    (hrel : ∀ Mt, Rel Rg 1 st (wx Mt) (wmu Mt)) (εi : Fin K → ℝ) (hεi : ∀ i, 0 ≤ εi i)
    (hproj : ∀ i, ProjectionUpper q (chD.map fun ch => ch.Ri i) (ENNReal.ofReal (εi i)))
    (T Tρ : ℝ)
    (hT : ∀ Mt, ∀ ch ∈ chD.support, inorm (liftCoef Rg (ch.c • wx Mt)) ≤ T)
    (hTρ : ∀ ρ ∈ psiD.support, ∀ ch ∈ chD.support, inorm (liftCoef Rg (ch.c • ρ)) ≤ Tρ)
    (hch : ∀ ch ∈ chD.support, Rg.star ch.c = ch.c)
    (hpad : ∀ s : Fin k → R, (∀ i, Rg.ct (s i) = 0) → padD.map (· + s) = padD)
    (D : Matrix (Rows κ n s k) (Fin r) R → View q st → PMF Bool) :
    (zkReal Rg st wx wmu psiD padD chD hσ hσρ hσi
        (fun i => ENNReal.ofReal (rejM (st.σi i) (Real.sqrt 337 * st.bound i) lam))
        (ENNReal.ofReal (rejM st.σ T lam)) (ENNReal.ofReal (rejM st.σρ Tρ lam)) D).tvDist
      (zkSim Rg st padD chD hσ hσρ hσi
        (fun i => ENNReal.ofReal (rejM (st.σi i) (Real.sqrt 337 * st.bound i) lam))
        (ENNReal.ofReal (rejM st.σ T lam)) (ENNReal.ofReal (rejM st.σρ Tρ lam)) D) ≤
      ∑ i, εi i + epsRS st lam (fun i => Real.sqrt 337 * st.bound i) T Tρ +
        mlweAdv (psiD.map (· ∘ e)) (mlweRed e (zkKnapRed Rg st wx wmu padD chD hσ hσρ hσi
          (fun i => ENNReal.ofReal (rejM (st.σi i) (Real.sqrt 337 * st.bound i) lam))
          (ENNReal.ofReal (rejM st.σ T lam)) (ENNReal.ofReal (rejM st.σρ Tρ lam)) D)) +
        epsB R e := by
  have h := attempt_zk Rg st wx wmu psiD padD chD hσ hσρ hσi lam (fun i => Real.sqrt 337 * st.bound i)
    T Tρ (∑ i, εi i)
    (Finset.sum_nonneg fun i _ => hεi i) (fun Mt => (hrel Mt).exact) hch hpad
    (fun Mt ρ hρ => (offLong_le_proj Rg st ⟨wx Mt, wmu Mt, ρ⟩ chD (hrel Mt) _ hproj T Tρ (hT Mt)
      (hTρ ρ hρ)).trans (ENNReal.ofReal_sum_of_nonneg fun i _ => hεi i).ge) D
  have h2 := mknapAdv_le_mlweAdv e psiD (zkKnapRed Rg st wx wmu padD chD hσ hσρ hσi
    (fun i => ENNReal.ofReal (rejM (st.σi i) (Real.sqrt 337 * st.bound i) lam))
    (ENNReal.ofReal (rejM st.σ T lam)) (ENNReal.ofReal (rejM st.σρ Tρ lam)) D)
  linarith

/-- **At the paper's distributions.**
- `ρ ← ψ^r`, with `ψ` uniform on a box `S` (`S_η^∞` in the paper).
- The pads are uniform on `{ct = 0}` (`padD0`).

The `MLWE` secret is then uniform on the box, which is `sec:preliminaries`'s. -/
theorem attempt_zk_box [NeZero q] [DecidableEq R] (S : Set R) [DecidablePred (· ∈ S)] [Nonempty S]
    (lam : ℕ) {l : ℕ} (e : Fin l ⊕ Rows κ n s k ≃ Fin r)
    (hrel : ∀ Mt, Rel Rg 1 st (wx Mt) (wmu Mt)) (εi : Fin K → ℝ) (hεi : ∀ i, 0 ≤ εi i)
    (hproj : ∀ i, ProjectionUpper q (chD.map fun ch => ch.Ri i) (ENNReal.ofReal (εi i)))
    (T Tρ : ℝ) (hT : ∀ Mt, ∀ ch ∈ chD.support, inorm (liftCoef Rg (ch.c • wx Mt)) ≤ T)
    (hTρ : ∀ ρ : Fin r → R, (∀ j, ρ j ∈ S) → ∀ ch ∈ chD.support,
      inorm (liftCoef Rg (ch.c • ρ)) ≤ Tρ)
    (hch : ∀ ch ∈ chD.support, Rg.star ch.c = ch.c)
    (D : Matrix (Rows κ n s k) (Fin r) R → View q st → PMF Bool) :
    (zkReal Rg st wx wmu (boxD S (Fin r)) (padD0 Rg k) chD hσ hσρ hσi
        (fun i => ENNReal.ofReal (rejM (st.σi i) (Real.sqrt 337 * st.bound i) lam))
        (ENNReal.ofReal (rejM st.σ T lam)) (ENNReal.ofReal (rejM st.σρ Tρ lam)) D).tvDist
      (zkSim Rg st (padD0 Rg k) chD hσ hσρ hσi
        (fun i => ENNReal.ofReal (rejM (st.σi i) (Real.sqrt 337 * st.bound i) lam))
        (ENNReal.ofReal (rejM st.σ T lam)) (ENNReal.ofReal (rejM st.σρ Tρ lam)) D) ≤
      ∑ i, εi i + epsRS st lam (fun i => Real.sqrt 337 * st.bound i) T Tρ +
        mlweAdv (boxD S (Fin l ⊕ Rows κ n s k)) (mlweRed e (zkKnapRed Rg st wx wmu (padD0 Rg k) chD
          hσ hσρ hσi (fun i => ENNReal.ofReal (rejM (st.σi i) (Real.sqrt 337 * st.bound i) lam))
        (ENNReal.ofReal (rejM st.σ T lam)) (ENNReal.ofReal (rejM st.σρ Tρ lam)) D)) +
        epsB R e := by
  have hTρ' : ∀ ρ ∈ (boxD S (Fin r)).support, ∀ ch ∈ chD.support,
      inorm (liftCoef Rg (ch.c • ρ)) ≤ Tρ := by
    intro ρ hρ
    rw [boxD, PMF.support_map] at hρ
    obtain ⟨v, -, rfl⟩ := hρ
    exact hTρ v.1 v.2
  have h := attempt_zk_mlwe Rg st wx wmu (boxD S (Fin r)) (padD0 Rg k) chD hσ hσρ hσi lam e hrel εi
    hεi hproj T Tρ hT hTρ' hch (padD0_map_add Rg k) D
  rwa [boxD_map_equiv] at h

end Games

open scoped Classical in
/-- **Zero-knowledge of one attempt over `R_q = ℤ_q[X]/(X^d + 1)`** (`thm:lnp22`), at the paper's
ring, offsets and distributions: `attempt_zk_box` for `negacyclic q d`. -/
theorem attempt_zk_Rq {q d : ℕ} [NeZero d] [Fact (1 < q)] {κ m r n s k N M K : ℕ}
    (st : Stmt (Rq q d) d κ m r n s k N M K)
    (wx : Matrix (Rows κ n s k) (Fin r) (Rq q d) → Fin m → Rq q d)
    (wmu : Matrix (Rows κ n s k) (Fin r) (Rq q d) → Fin n → Rq q d)
    (chD : PMF (Chal (Rq q d) q d k N M K st.mi)) (hσ : 0 < st.σ) (hσρ : 0 < st.σρ)
    (hσi : ∀ i, 0 < st.σi i) (S : Set (Rq q d)) [Nonempty S] (lam : ℕ) {l : ℕ}
    (e : Fin l ⊕ Rows κ n s k ≃ Fin r) (hrel : ∀ Mt, Rel (negacyclic q d) 1 st (wx Mt) (wmu Mt))
    (εi : Fin K → ℝ) (hεi : ∀ i, 0 ≤ εi i)
    (hproj : ∀ i, ProjectionUpper q (chD.map fun ch => ch.Ri i) (ENNReal.ofReal (εi i)))
    (T Tρ : ℝ)
    (hT : ∀ Mt, ∀ ch ∈ chD.support, inorm (liftCoef (negacyclic q d) (ch.c • wx Mt)) ≤ T)
    (hTρ : ∀ ρ : Fin r → Rq q d, (∀ j, ρ j ∈ S) → ∀ ch ∈ chD.support,
      inorm (liftCoef (negacyclic q d) (ch.c • ρ)) ≤ Tρ)
    (hch : ∀ ch ∈ chD.support, (negacyclic q d).star ch.c = ch.c)
    (D : Matrix (Rows κ n s k) (Fin r) (Rq q d) → View q st → PMF Bool) :
    (zkReal (negacyclic q d) st wx wmu (boxD S (Fin r)) (padD0 (negacyclic q d) k) chD hσ hσρ hσi
        (fun i => ENNReal.ofReal (rejM (st.σi i) (Real.sqrt 337 * st.bound i) lam))
        (ENNReal.ofReal (rejM st.σ T lam)) (ENNReal.ofReal (rejM st.σρ Tρ lam)) D).tvDist
      (zkSim (negacyclic q d) st (padD0 (negacyclic q d) k) chD hσ hσρ hσi
        (fun i => ENNReal.ofReal (rejM (st.σi i) (Real.sqrt 337 * st.bound i) lam))
        (ENNReal.ofReal (rejM st.σ T lam)) (ENNReal.ofReal (rejM st.σρ Tρ lam)) D) ≤
      ∑ i, εi i + epsRS st lam (fun i => Real.sqrt 337 * st.bound i) T Tρ +
        mlweAdv (boxD S (Fin l ⊕ Rows κ n s k)) (mlweRed e (zkKnapRed (negacyclic q d) st wx wmu
          (padD0 (negacyclic q d) k) chD hσ hσρ hσi (fun i => ENNReal.ofReal (rejM (st.σi i) (Real.sqrt 337 * st.bound i) lam))
        (ENNReal.ofReal (rejM st.σ T lam)) (ENNReal.ofReal (rejM st.σρ Tρ lam)) D)) +
        epsB (Rq q d) e :=
  haveI : NeZero q := ⟨by have := (Fact.out : 1 < q); omega⟩
  attempt_zk_box (negacyclic q d) st wx wmu chD hσ hσρ hσi S lam e hrel εi hεi hproj T Tρ hT hTρ
    hch D

end CALLA.LNP22
