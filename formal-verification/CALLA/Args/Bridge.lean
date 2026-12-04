import CALLA.Args.CA
import CALLA.Core.CommitMorph
import CALLA.TCom.Instance

/-! # CALLA's commitments are TCom's on their `Setup`s

`caCom` and `ctCom` commit with all of `V`'s columns. TCom (`TCom/`) commits with the columns that
`restrictCA` and `restrictCT` keep: the amount columns `j < L`, the identifier columns (for CA) and
the blinder columns. On honest and general openings the two agree (`caCom_agree`, `ctCom_agree`),
through `g := flatten ∘ unbin` on the binary blinders. So each is a morphism of commitments
(`CommitMorph`) from the argument's `Setup` to `TCom.setup`, and TCom's binding (`bindAdv_le`) and
hiding (`hideAdv_le_lweAdv`) bound theirs.

- **The `Setup` law.** The extension draws a fresh uniform `V` and overwrites the columns TCom
  reads. A uniform `V` with its used columns overwritten by independent uniform ones is uniform
  (`uniform_overwrite`). So the extension after `TCom.setup` gives a uniform `V` independent of the
  rest of the parameters (`lawP_tcom_ext`), which is each `Setup`'s law.
-/

open OracleComp OracleSpec ENNReal Matrix CALLA.LNP22 CALLA.Arith CALLA.Hyper

namespace CALLA.Args

/-! ## Overwriting columns -/

section Overwrite

variable {V R : Type} [Fintype V] [Nonempty V] [Fintype R] [Nonempty R]
  (ow : V → R → V) (use : V → R) (h₁ : ∀ V r, use (ow V r) = r)
  (h₂ : ∀ V r, ow (ow V r) (use V) = V)

/-- `(V, r) ↦ (ow V r, use V)` is its own inverse. -/
def owEquiv : V × R ≃ V × R where
  toFun p := (ow p.1 p.2, use p.1)
  invFun p := (ow p.1 p.2, use p.1)
  left_inv _ := Prod.ext (h₂ _ _) (h₁ _ _)
  right_inv _ := Prod.ext (h₂ _ _) (h₁ _ _)

include h₁ h₂ in
/-- **A uniform `V` with columns overwritten by independent uniform ones is uniform.** -/
theorem uniform_overwrite :
    (PMF.uniformOfFintype (V × R)).map (fun p => ow p.1 p.2) = PMF.uniformOfFintype V := by
  rw [show (fun p : V × R => ow p.1 p.2) = Prod.fst ∘ owEquiv ow use h₁ h₂ from rfl,
    ← PMF.map_comp, LNP22.uniform_map_equiv, LNP22.uniform_map_fst]

end Overwrite

/-! ## Binary blinders -/

section Blinders

variable {q d : ℕ} [NeZero d] [Fact q.Prime]

theorem unbin_binR {m : ℕ} (b : Fin m → Fin d → Bool) : unbin (binR (q := q) b) = b := by
  funext i j
  simp only [unbin, binR, coefs_ofCoefs]
  cases b i j <;> simp

/-- `flatten` as an equivalence. -/
def flattenEquiv (m : ℕ) : (Fin m → Fin d → Bool) ≃ (Fin (m * d) → Bool) :=
  (Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl Bool))

omit [NeZero d] in
theorem flattenEquiv_apply {m : ℕ} (b : Fin m → Fin d → Bool) : flattenEquiv m b = flatten b :=
  rfl

/-- **The bits of uniform binary blinders, flattened, are uniform.** -/
theorem χR_map_flatten {m : ℕ} (ρ' : Fin (m * d) → Bool) :
    Pr[= ρ' | (fun ρ => flatten (unbin ρ)) <$> χR (q := q) (d := d) m] =
      Pr[= ρ' | $ᵗ (Fin (m * d) → Bool)] := by
  have hf : (fun ρ => flatten (unbin ρ)) <$> χR (q := q) (d := d) m =
      flattenEquiv m <$> ($ᵗ (Fin m → Fin d → Bool)) := by
    rw [χR, Functor.map_map]
    congr 1
    funext b
    rw [unbin_binR, flattenEquiv_apply]
  rw [hf, probOutput_map_bijective_uniform_cross _ _ (flattenEquiv m).bijective]

end Blinders

/-! ## The `Setup` law -/

section Law

variable {q : ℕ} [NeZero q] {h : ℕ}

/-- **TCom's `Setup`, then the extension, gives a uniform `V` independent of the rest.** -/
theorem lawP_tcom_ext {Vt P' : Type} [Fintype Vt] [Nonempty Vt] [SampleableType Vt] {a n : ℕ}
    (ow : Vt → Matrix (Fin h) (Fin a) (ZMod q) × Matrix (Fin h) (Fin n) (ZMod q) → Vt)
    (use : Vt → Matrix (Fin h) (Fin a) (ZMod q) × Matrix (Fin h) (Fin n) (ZMod q))
    (h₁ : ∀ V r, use (ow V r) = r) (h₂ : ∀ V r, ow (ow V r) (use V) = V) (rest : ProbComp P') :
    FS.lawP (TCom.setup (q := q) h a n rest >>= fun pT =>
        (fun V => (ow V (pT.1, pT.2.1), pT.2.2)) <$> ($ᵗ Vt)) =
      (PMF.uniformOfFintype Vt).bind fun V => (FS.lawP rest).map (V, ·) := by
  simp only [TCom.setup, bind_assoc, pure_bind, map_eq_bind_pure_comp, FS.lawP_bind,
    FS.lawP_uniform, FS.lawP_pure, Function.comp_def]
  -- the rest of the parameters after `V`
  have h1 : ∀ VX Vρ, ((FS.lawP rest).bind fun p => (PMF.uniformOfFintype Vt).bind fun V =>
      PMF.pure (ow V (VX, Vρ), p)) = (PMF.uniformOfFintype Vt).bind fun V =>
        (FS.lawP rest).map (ow V (VX, Vρ), ·) := fun VX Vρ => by
    rw [PMF.bind_comm]
    rfl
  simp only [h1]
  rw [uniform_bind_bind, uniform_bind_bind]
  set e : Vt × (Matrix (Fin h) (Fin a) (ZMod q) × Matrix (Fin h) (Fin n) (ZMod q)) ≃
      (Matrix (Fin h) (Fin n) (ZMod q) × Matrix (Fin h) (Fin a) (ZMod q)) × Vt :=
    { toFun := fun p => ((p.2.2, p.2.1), p.1)
      invFun := fun p => (p.2, (p.1.2, p.1.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← LNP22.uniform_map_equiv e, PMF.bind_map, ← uniform_overwrite ow use h₁ h₂, PMF.bind_map]
  rfl

end Law

/-! ## `ctCom` -/

section CT

variable {q d : ℕ} [NeZero d] [Fact q.Prime] [NeZero q] {h m L : ℕ} (hL : L ≤ d) {P' : Type}

/-- The columns of `V` that `restrictCT` reads: the amount columns `j < L` and the blinders. -/
def useCT (V : VCT q h m d) :
    Matrix (Fin h) (Fin (L + 0)) (ZMod q) × Matrix (Fin h) (Fin (m * d)) (ZMod q) :=
  (fun r j => V r (none, Fin.castLE hL j), restrictρ some V)

/-- Overwrite the columns `restrictCT` reads. -/
def owCT (V : VCT q h m d)
    (rr : Matrix (Fin h) (Fin (L + 0)) (ZMod q) × Matrix (Fin h) (Fin (m * d)) (ZMod q)) :
    VCT q h m d :=
  fun r c => match c with
  | (none, j) => if hj : (j : ℕ) < L then rr.1 r ⟨j, by omega⟩ else V r (none, j)
  | (some i, j) => rr.2 r (finProdFinEquiv (i, j))

omit [NeZero d] [Fact q.Prime] [NeZero q] in
theorem useCT_owCT (V : VCT q h m d)
    (rr : Matrix (Fin h) (Fin (L + 0)) (ZMod q) × Matrix (Fin h) (Fin (m * d)) (ZMod q)) :
    useCT hL (owCT V rr) = rr := by
  refine Prod.ext (funext fun r => funext fun j => ?_) (funext fun r => funext fun k => ?_)
  · simp [useCT, owCT]
  · simp only [useCT, owCT, restrictρ, Prod.mk.eta, Equiv.apply_symm_apply]

omit [NeZero d] [Fact q.Prime] [NeZero q] in
theorem owCT_owCT (V : VCT q h m d)
    (rr : Matrix (Fin h) (Fin (L + 0)) (ZMod q) × Matrix (Fin h) (Fin (m * d)) (ZMod q)) :
    owCT (owCT V rr) (useCT hL V) = V := by
  funext r c
  rcases c with ⟨_ | i, j⟩
  · by_cases hj : (j : ℕ) < L
    · simp [owCT, useCT, hj]
    · simp [owCT, hj]
  · simp [owCT, useCT, restrictρ]

/-- **`ctCom` on a `Setup` with `V` uniform and independent of the rest is TCom.** -/
noncomputable def morphCT (setup : ProbComp (FPP q h (Option (Fin m)) d P'))
    (hlaw : FS.lawP setup = (PMF.uniformOfFintype (VCT q h m d)).bind fun V =>
      (FS.lawP (Prod.snd <$> setup)).map (V, ·)) :
    CommitMorph (ctCom h L m P')
      (TCom.valCommitment (q := q) (h := h) (n := m * d) (P' := P') L
        (fun (_ : Unit) => (Fin.elim0 : Fin 0 → Bool)))
      setup (TCom.setup h (L + 0) (m * d) (Prod.snd <$> setup)) where
  restr := restrictCT hL
  g ρ := flatten (unbin ρ)
  ext pT := (fun V => (owCT V (pT.1, pT.2.1), pT.2.2)) <$> ($ᵗ VCT q h m d)
  law pp := by
    rw [← FS.lawP_apply, ← FS.lawP_apply, hlaw,
      lawP_tcom_ext owCT (useCT hL) (useCT_owCT hL) (owCT_owCT hL)]
  restr_ext p' pp hpp := by
    rw [support_map] at hpp
    obtain ⟨V, -, rfl⟩ := hpp
    change ((useCT hL (owCT V (p'.1, p'.2.1))).1, (useCT hL (owCT V (p'.1, p'.2.1))).2, p'.2.2) =
      p'
    rw [useCT_owCT]
  M_eq _ := Iff.rfl
  com_eq pp v ρ hρ := by
    conv_lhs => rw [← binR_unbin hρ]
    exact ctCom_agree hL pp v (unbin ρ)
  χbar_g _ _ := trivial
  χ_law := χR_map_flatten

/-- **TCom's binding bound for `ctCom`**: `3^{L+m·d}/q^h`, with `L` amount bits and `m·d` blinder
bits. -/
noncomputable def ctBindErr (q h L m d : ℕ) : ℝ≥0∞ := 3 ^ (L + m * d) / (q : ℝ≥0∞) ^ h

include hL in
/-- **Binding of `ctCom`**: `Adv^Bind ≤ 3^{L+m·d}/q^h`. -/
theorem bindAdv_ctCom_le (setup : ProbComp (FPP q h (Option (Fin m)) d P'))
    (hlaw : FS.lawP setup = (PMF.uniformOfFintype (VCT q h m d)).bind fun V =>
      (FS.lawP (Prod.snd <$> setup)).map (V, ·))
    (B : BindAdv (FPP q h (Option (Fin m)) d P') (Val Unit) (Fin m → Rq q d) (Fin h → ZMod q)) :
    bindAdv setup (ctCom h L m P') B ≤ ctBindErr q h L m d :=
  (bindAdv_le_morph (morphCT hL setup hlaw) B).trans
    (TCom.bindAdv_le (Fact.out : q.Prime).one_lt _ _ _ (fun v v' hv hv' he => TCom.valEnc_injOn L _
      (fun _ _ _ => Subsingleton.elim _ _) v v' hv hv' he) _)

/-- The LWE adversary `𝓑''` built from a hiding adversary `B` against `ctCom` (`prop:tcom`):
`B` on `TCom`'s parameters, the knapsack adversary of it, and its dual. -/
noncomputable def ctLWEAdv (h2 : 2 * h ≤ m * d) (setup : ProbComp (FPP q h (Option (Fin m)) d P'))
    (hlaw : FS.lawP setup = (PMF.uniformOfFintype (VCT q h m d)).bind fun V =>
      (FS.lawP (Prod.snd <$> setup)).map (V, ·))
    (B : HideAdv (FPP q h (Option (Fin m)) d P') (Val Unit) (Fin h → ZMod q)) :=
  TCom.dualRed (by omega) (TCom.knapRed (Prod.snd <$> setup)
    (TCom.valEnc L (fun (_ : Unit) => (Fin.elim0 : Fin 0 → Bool))) (Valid L)
    (hideMorph (morphCT hL setup hlaw) B))

/-- **TCom's hiding bound for `ctCom`**: `2·Adv^LWE + 4/q^h`. -/
noncomputable def ctHideErr (h2 : 2 * h ≤ m * d) (setup : ProbComp (FPP q h (Option (Fin m)) d P'))
    (hlaw : FS.lawP setup = (PMF.uniformOfFintype (VCT q h m d)).bind fun V =>
      (FS.lawP (Prod.snd <$> setup)).map (V, ·))
    (B : HideAdv (FPP q h (Option (Fin m)) d P') (Val Unit) (Fin h → ZMod q)) : ℝ :=
  2 * TCom.lweAdv (ctLWEAdv hL h2 setup hlaw B) + 4 / (q : ℝ) ^ h

/-- **Hiding of `ctCom`** under `LWE`: `Adv^Hide ≤ 2·Adv^LWE + 4/q^h`. -/
theorem hideAdv_ctCom_le (hq : 3 ≤ q) (h2 : 2 * h ≤ m * d)
    (setup : ProbComp (FPP q h (Option (Fin m)) d P'))
    (hlaw : FS.lawP setup = (PMF.uniformOfFintype (VCT q h m d)).bind fun V =>
      (FS.lawP (Prod.snd <$> setup)).map (V, ·))
    (B : HideAdv (FPP q h (Option (Fin m)) d P') (Val Unit) (Fin h → ZMod q)) :
    hideAdv setup (ctCom h L m P') B ≤ ctHideErr hL h2 setup hlaw B := by
  rw [hideAdv_eq_morph (morphCT hL setup hlaw)]
  exact TCom.hideAdv_le_lweAdv hq h2 _ _ _ _

end CT

/-! ## `caCom` -/

section CA

variable {q d : ℕ} [NeZero d] [Fact q.Prime] [NeZero q] {h m L : ℕ} (hL : L ≤ d) (hd : d ∣ 256)
  {P' : Type}

omit [NeZero d] in
theorem idx_lt (hd : d ∣ 256) (kb : Fin (256 / d)) (j : Fin d) : (kb : ℕ) * d + j < 256 := by
  have h1 : ((kb : ℕ) + 1) * d ≤ 256 / d * d := Nat.mul_le_mul_right _ kb.2
  rw [Nat.div_mul_cancel hd] at h1
  have := j.2
  nlinarith

/-- The columns of `V` that `restrictCA` reads: the amount columns `j < L`, the identifier columns
and the blinders. -/
def useCA (V : VCA q h m d) :
    Matrix (Fin h) (Fin (L + 256)) (ZMod q) × Matrix (Fin h) (Fin (m * d)) (ZMod q) :=
  ((restrictCA hL hd (V, ())).1, (restrictCA hL hd (V, ())).2.1)

/-- Overwrite the columns `restrictCA` reads. -/
def owCA (V : VCA q h m d)
    (rr : Matrix (Fin h) (Fin (L + 256)) (ZMod q) × Matrix (Fin h) (Fin (m * d)) (ZMod q)) :
    VCA q h m d :=
  fun r c => match c with
  | (none, j) => if hj : (j : ℕ) < L then rr.1 r (Fin.castAdd 256 ⟨j, hj⟩) else V r (none, j)
  | (some (Sum.inl kb), j) => rr.1 r (Fin.natAdd L ⟨kb * d + j, idx_lt hd kb j⟩)
  | (some (Sum.inr i), j) => rr.2 r (finProdFinEquiv (i, j))

omit [Fact q.Prime] [NeZero q] in
theorem useCA_owCA (V : VCA q h m d)
    (rr : Matrix (Fin h) (Fin (L + 256)) (ZMod q) × Matrix (Fin h) (Fin (m * d)) (ZMod q)) :
    useCA hL hd (owCA hd V rr) = rr := by
  refine Prod.ext (funext fun r => funext fun c => ?_) (funext fun r => funext fun k => ?_)
  · refine Fin.addCases (fun j => ?_) (fun k => ?_) c
    · simp [useCA, restrictCA, owCA]
    · simp only [useCA, restrictCA, owCA, Fin.addCases_right]
      exact congrArg (rr.1 r) (Fin.ext (by simp [Nat.div_add_mod']))
  · simp only [useCA, restrictCA, restrictρ, owCA, Prod.mk.eta, Equiv.apply_symm_apply]

omit [Fact q.Prime] [NeZero q] in
theorem owCA_owCA (V : VCA q h m d)
    (rr : Matrix (Fin h) (Fin (L + 256)) (ZMod q) × Matrix (Fin h) (Fin (m * d)) (ZMod q)) :
    owCA hd (owCA hd V rr) (useCA hL hd V) = V := by
  funext r c
  rcases c with ⟨_ | kb | i, j⟩
  · by_cases hj : (j : ℕ) < L
    · simp only [owCA, useCA, restrictCA, dif_pos hj, Fin.addCases_left]
      rfl
    · simp [owCA, hj]
  · have hdiv : ((kb : ℕ) * d + j) / d = kb := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (NeZero.pos d), Nat.div_eq_of_lt j.2, zero_add]
    simp only [owCA, useCA, restrictCA, Fin.addCases_right]
    congr 3
    · congr 1; ext; simp [hdiv]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  · simp only [owCA, useCA, restrictCA, restrictρ, Equiv.symm_apply_apply]

/-- **`caCom` on a `Setup` with `V` uniform and independent of the rest is TCom.** -/
noncomputable def morphCA (setup : ProbComp (FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d P'))
    (hlaw : FS.lawP setup = (PMF.uniformOfFintype (VCA q h m d)).bind fun V =>
      (FS.lawP (Prod.snd <$> setup)).map (V, ·)) :
    CommitMorph (caCom h L m P')
      (TCom.valCommitment (q := q) (h := h) (n := m * d) (P' := P') L
        (_root_.id : (Fin 256 → Bool) → Fin 256 → Bool))
      setup (TCom.setup h (L + 256) (m * d) (Prod.snd <$> setup)) where
  restr := restrictCA hL hd
  g ρ := flatten (unbin ρ)
  ext pT := (fun V => (owCA hd V (pT.1, pT.2.1), pT.2.2)) <$> ($ᵗ VCA q h m d)
  law pp := by
    rw [← FS.lawP_apply, ← FS.lawP_apply, hlaw,
      lawP_tcom_ext (owCA hd) (useCA hL hd) (useCA_owCA hL hd) (owCA_owCA hL hd)]
  restr_ext p' pp hpp := by
    rw [support_map] at hpp
    obtain ⟨V, -, rfl⟩ := hpp
    change ((useCA hL hd (owCA hd V (p'.1, p'.2.1))).1,
      (useCA hL hd (owCA hd V (p'.1, p'.2.1))).2, p'.2.2) = p'
    rw [useCA_owCA]
  M_eq _ := Iff.rfl
  com_eq pp v ρ hρ := by
    conv_lhs => rw [← binR_unbin hρ]
    exact caCom_agree hL hd pp v (unbin ρ)
  χbar_g _ _ := trivial
  χ_law := χR_map_flatten

/-- **TCom's binding bound for `caCom`**: `3^{L+256+m·d}/q^h`, with `L` amount bits, `256` identifier
bits and `m·d` blinder bits. -/
noncomputable def caBindErr (q h L m d : ℕ) : ℝ≥0∞ := 3 ^ ((L + 256) + m * d) / (q : ℝ≥0∞) ^ h

include hL hd in
/-- **Binding of `caCom`**: `Adv^Bind ≤ 3^{L+256+m·d}/q^h`. -/
theorem bindAdv_caCom_le
    (setup : ProbComp (FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d P'))
    (hlaw : FS.lawP setup = (PMF.uniformOfFintype (VCA q h m d)).bind fun V =>
      (FS.lawP (Prod.snd <$> setup)).map (V, ·))
    (B : BindAdv (FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d P') (Val (Fin 256 → Bool))
      (Fin m → Rq q d) (Fin h → ZMod q)) :
    bindAdv setup (caCom h L m P') B ≤ caBindErr q h L m d :=
  (bindAdv_le_morph (morphCA hL hd setup hlaw) B).trans
    (TCom.bindAdv_le (Fact.out : q.Prime).one_lt _ _ _ (fun v v' hv hv' he => TCom.valEnc_injOn L _
      Function.injective_id v v' hv hv' he) _)

/-- The LWE adversary `𝓑''` built from a hiding adversary `B` against `caCom` (`prop:tcom`):
`B` on `TCom`'s parameters, the knapsack adversary of it, and its dual. -/
noncomputable def caLWEAdv (h2 : 2 * h ≤ m * d)
    (setup : ProbComp (FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d P'))
    (hlaw : FS.lawP setup = (PMF.uniformOfFintype (VCA q h m d)).bind fun V =>
      (FS.lawP (Prod.snd <$> setup)).map (V, ·))
    (B : HideAdv (FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d P') (Val (Fin 256 → Bool))
      (Fin h → ZMod q)) :=
  TCom.dualRed (by omega) (TCom.knapRed (Prod.snd <$> setup)
    (TCom.valEnc L (_root_.id : (Fin 256 → Bool) → Fin 256 → Bool)) (Valid L)
    (hideMorph (morphCA hL hd setup hlaw) B))

/-- **TCom's hiding bound for `caCom`**: `2·Adv^LWE + 4/q^h`. -/
noncomputable def caHideErr (h2 : 2 * h ≤ m * d)
    (setup : ProbComp (FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d P'))
    (hlaw : FS.lawP setup = (PMF.uniformOfFintype (VCA q h m d)).bind fun V =>
      (FS.lawP (Prod.snd <$> setup)).map (V, ·))
    (B : HideAdv (FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d P') (Val (Fin 256 → Bool))
      (Fin h → ZMod q)) : ℝ :=
  2 * TCom.lweAdv (caLWEAdv hL hd h2 setup hlaw B) + 4 / (q : ℝ) ^ h

/-- **Hiding of `caCom`** under `LWE`: `Adv^Hide ≤ 2·Adv^LWE + 4/q^h`. -/
theorem hideAdv_caCom_le (hq : 3 ≤ q) (h2 : 2 * h ≤ m * d)
    (setup : ProbComp (FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d P'))
    (hlaw : FS.lawP setup = (PMF.uniformOfFintype (VCA q h m d)).bind fun V =>
      (FS.lawP (Prod.snd <$> setup)).map (V, ·))
    (B : HideAdv (FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d P') (Val (Fin 256 → Bool))
      (Fin h → ZMod q)) :
    hideAdv setup (caCom h L m P') B ≤ caHideErr hL hd h2 setup hlaw B := by
  rw [hideAdv_eq_morph (morphCA hL hd setup hlaw)]
  exact TCom.hideAdv_le_lweAdv hq h2 _ _ _ _

end CA

/-! ## The arguments' `Setup`s draw `V` uniformly, independently of the rest -/

section Laws

variable {q d : ℕ} [NeZero d] [Fact q.Prime] [NeZero q] [SampleableType (Rq q d)] {h : ℕ}

/-- **`V` of `ctSetup`** (the argument for `R_CT` from LNP22) is uniform and independent. -/
theorem lawP_ctSetup {Y : Type} {n m κ r s k : ℕ}
    (pa : NIParams Y (Rq q d) q d κ (mL n m) r 0 s k 1 (n * h + 3) 3) :
    FS.lawP (ctSetup (h := h) pa) = (PMF.uniformOfFintype (VCT q h m d)).bind fun V =>
      (FS.lawP (Prod.snd <$> ctSetup (h := h) pa)).map (V, ·) := by
  simp only [ctSetup, keySetup, ctV, mkCT, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_def, FS.lawP_bind, FS.lawP_uniform, FS.lawP_pure, PMF.map_bind, PMF.pure_map,
    PMF.bind_const]
  simp only [PMF.bind_comm _ (PMF.uniformOfFintype (VCT q h m d))]

/-- **`V` of `ctHSetup`** (the argument for `R_CT` from the lookup argument) is uniform and
independent. -/
theorem lawP_ctHSetup {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] {Y : Type}
    {n m κ r s k n' ℓ L μ κH kF : ℕ}
    (prm : CTHyperLNP22Params Y 𝔽 q d h n m ℓ L μ κH n' kF κ r s k) :
    FS.lawP (ctHSetup prm) = (PMF.uniformOfFintype (VCT q h m d)).bind fun V =>
      (FS.lawP (Prod.snd <$> ctHSetup prm)).map (V, ·) := by
  simp only [ctHSetup, keySetup, otherH, ctV, mkH, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_def, FS.lawP_bind, FS.lawP_uniform, FS.lawP_pure, PMF.map_bind, PMF.pure_map,
    PMF.bind_const]
  simp only [PMF.bind_comm _ (PMF.uniformOfFintype (VCT q h m d))]

/-- **`V` of `caSetup`** (the argument for `R_CA`) is uniform and independent. -/
theorem lawP_caSetup {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] {Y : Type}
    {n m L ℓ μ' μ'' κ n' nη kF κA r s k : ℕ}
    (prm : CAParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF κA r s k) :
    FS.lawP (caSetup prm) = (PMF.uniformOfFintype (VCA q h m d)).bind fun V =>
      (FS.lawP (Prod.snd <$> caSetup prm)).map (V, ·) := by
  simp only [caSetup, keySetup, otherCA, mkCA, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_def, FS.lawP_bind, FS.lawP_uniform, FS.lawP_pure, PMF.map_bind, PMF.pure_map,
    PMF.bind_const]
  simp only [PMF.bind_comm _ (PMF.uniformOfFintype (VCA q h m d))]

end Laws

end CALLA.Args
