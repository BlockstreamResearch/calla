import CALLA.LNP22.Extraction
import Mathlib.Data.Int.Lemmas

/-! # LNP22: soundness outside three bad sets of challenges (`thm:lnp22`)

The witness extracted from a tree depends on the last responses, which come after every earlier
challenge. So the bad sets are stated for an opening `O = (x°, ρ°)` of `t_A` that must not
depend on the challenges of this tree (in `MSIS.lean`, the opening of another tree; that it is
independent of them belongs to the extractor, which is not formalized): a tree's opening equals
`O` unless the kernel vector `diffKer` of `[A ‖ A_ρ]` is nonzero (`extracted_eq`; `diffKer` is
not short in general, its short multiple is `ker2` in `MSIS.lean`). Given `O`, each bad set
depends only on data fixed before its challenge:

* `RBad` (over `R_i`; data `O`, `t_B`): some `‖Π_i x°‖ > γ B_i`, yet
  `‖(R_i coef(Π_i x°) + y_i) mod q‖ ≤ σ_i √512`, where `y_i` are the masks committed in `t_B`;
* `ψBad` (over `ψ`; data `O, t_B, t_p, R_i, z_i`): some `ct(F_j(w°)) ≠ 0`, yet
  `ct(p°_i) + Σ_j ψ_{i,j} ct(F_j(w°)) = 0` for every `i`;
* `ϑBad` (over `ϑ`; data up to `p̂`): the batched values
  `e = (f_i(w°), p°_i + Σ_j ψ_{i,j} F_j(w°) - p̂_i)` are not all zero, yet `Σ ϑ_ι e_ι = 0`.

`rel_of_tree`: for an accepting tree with norms checked, self-conjugate challenges with
invertible differences, if both kernel vectors are zero and no challenge is bad, then `(x°, m°_u)`
is in `R_LNP22(γ)`, for any `γ` (the paper's `γ` enters through `prob_RBad_le`). -/

open Matrix

namespace CALLA.LNP22

/-! ## Centered norms modulo `q` -/

theorem natAbs_valMinAbs_intCast_le {q : ℕ} [NeZero q] (z : ℤ) :
    ((z : ZMod q).valMinAbs).natAbs ≤ z.natAbs := by
  by_cases h : 2 * z.natAbs < q
  · have hv : (z : ZMod q).valMinAbs = z := by
      rw [ZMod.valMinAbs_spec]
      refine ⟨rfl, ?_, ?_⟩ <;> omega
    rw [hv]
  · push Not at h
    exact (ZMod.natAbs_valMinAbs_le _).trans (by omega)

theorem sq_valMinAbs_intCast_le {q : ℕ} [NeZero q] (z : ℤ) :
    (((z : ZMod q).valMinAbs : ℤ) : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 := by
  have h := natAbs_valMinAbs_intCast_le (q := q) z
  have h' : ((z : ZMod q).valMinAbs) ^ 2 ≤ z ^ 2 := Int.natAbs_le_iff_sq_le.mp h
  exact_mod_cast h'

/-- The `ℓ₂` norm of a vector over `ℤ_q`, entries lifted to `(-q/2, q/2]`. -/
noncomputable def qnorm {q : ℕ} {ι : Type} [Fintype ι] (v : ι → ZMod q) : ℝ :=
  Real.sqrt (∑ j, (((v j).valMinAbs : ℤ) : ℝ) ^ 2)

/-- Reducing an integer vector modulo `q` does not increase its norm. -/
theorem qnorm_intCast_le {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] (z : ι → ℤ) :
    qnorm (fun j => ((z j : ℤ) : ZMod q)) ≤ inorm z :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => sq_valMinAbs_intCast_le (z j))

variable {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M K : ℕ}

/-! ## The norm functions at any extended witness -/

section NormFun

variable (st : Stmt R d κ m r n s k N M K)
  (Ri : (i : Fin K) → Matrix (Fin 256) (Fin (st.mi i) × Fin d) ℤ)

/-- The coefficient of `m_y` at the position of `y_i[j]`. -/
def yOf (mm : L n s → R) (i : Fin K) (j : Fin 256) : ZMod q :=
  Rg.coef (mm (Sum.inr (st.pos (i, j)).1)) (st.pos (i, j)).2

/-- `R_i coef(Π_i x) + y_i` over `ℤ_q`. -/
def projq (x : Fin m → R) (mm : L n s → R) (i : Fin K) : Fin 256 → ZMod q :=
  fun j => (∑ ke, (Ri i j ke : ZMod q) * coefPi Rg st x i ke) + yOf Rg st mm i j

theorem qeval_normFun_ext (z : Fin K → Fin 256 → ℤ) (ij : Fin K × Fin 256) (x : Fin m → R)
    (mm : L n s → R) :
    qeval (normFun Rg st Ri z ij) (ext Rg x mm) =
      (∑ l, Rg.star (rowPoly Rg st Ri ij.1 ij.2 l) * (st.Pm ij.1 *ᵥ x) l) +
        Rg.star (Rg.mono (st.pos ij).2) * mm (Sum.inr (st.pos ij).1) - ((z ij.1 ij.2 : ℤ) : R) := by
  simp only [qeval, normFun, ext, extU, zero_mulVec, dotProduct_zero, zero_add,
    sumElim_dotProduct_sumElim, zero_dotProduct, add_zero]
  rw [sub_eq_add_neg]
  congr 2
  · simp only [dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
  · simp [dotProduct]

/-- `ct` of a norm function: `(R_i coef(Π_i x) + y_i)_j - z_{i,j}`. -/
theorem ct_qeval_normFun_ext (z : Fin K → Fin 256 → ℤ) (ij : Fin K × Fin 256) (x : Fin m → R)
    (mm : L n s → R) :
    Rg.ct (qeval (normFun Rg st Ri z ij) (ext Rg x mm)) =
      projq Rg st Ri x mm ij.1 ij.2 - ((z ij.1 ij.2 : ℤ) : ZMod q) := by
  rw [qeval_normFun_ext, Rg.ct_sub, Rg.ct_add, Rg.ct_sum, Rg.ct_star_mono_mul, Rg.ct_intCast]
  simp only [CTRing.ct_star_mul', rowPoly, LinearEquiv.apply_symm_apply, projq, yOf, coefPi,
    dotProduct]
  rw [Fintype.sum_prod_type]

end NormFun

/-! ## The fixed opening and the bad sets -/

/-- An opening `(x°, ρ°)` of `t_A`, fixed by the first message. -/
structure Opening (R : Type) (m r : ℕ) where
  x : Fin m → R
  ρ : Fin r → R

section Bad

variable (st : Stmt R d κ m r n s k N M K) (O : Opening R m r) (tB : L n s → R) (tp : Fin k → R)

/-- `m° = t_B - B ρ°`. -/
def mOf : L n s → R := tB - st.pp.B *ᵥ O.ρ

/-- `p° = t_p - B_p ρ°`. -/
def pOf : Fin k → R := tp - st.pp.Bp *ᵥ O.ρ

/-- `w° = ext(x°, m°)`. -/
def wOf : W m n s → R := ext Rg O.x (mOf st O tB)

/-- The `R_i` that let a violated norm bound pass the verifier's norm check. -/
def RBad (γ : ℝ) (Ri : (i : Fin K) → Matrix (Fin 256) (Fin (st.mi i) × Fin d) ℤ) : Prop :=
  ∃ i, γ * st.bound i < cnorm Rg (st.Pm i *ᵥ O.x) ∧
    qnorm (projq Rg st Ri O.x (mOf st O tB) i) ≤ st.σi i * Real.sqrt 512

/-- The `ψ` that let a nonzero constant coefficient pass the checks `ct(p̂_i) = 0`. -/
def ψBad (Ri : (i : Fin K) → Matrix (Fin 256) (Fin (st.mi i) × Fin d) ℤ)
    (zs : Fin K → Fin 256 → ℤ) (ψ : Fin k → Fin M ⊕ Fin K × Fin 256 → ZMod q) : Prop :=
  (∃ j, Rg.ct (qeval (Fall Rg st Ri zs j) (wOf Rg st O tB)) ≠ 0) ∧
    ∀ i, Rg.ct (pOf st O tp i) + ∑ j, ψ i j * Rg.ct (qeval (Fall Rg st Ri zs j) (wOf Rg st O tB)) = 0

/-- The values batched by `ϑ`: `f_i(w°)` and `p°_i + Σ_j ψ_{i,j} F_j(w°) - p̂_i`. -/
def batchE (Ri : (i : Fin K) → Matrix (Fin 256) (Fin (st.mi i) × Fin d) ℤ)
    (zs : Fin K → Fin 256 → ℤ) (ψ : Fin k → Fin M ⊕ Fin K × Fin 256 → ZMod q)
    (phat : Fin k → R) : Fin N ⊕ Fin k → R :=
  Sum.elim (fun i => qeval (st.f i) (extU Rg O.x (mOf st O tB ∘ Sum.inl)))
    (fun i => pOf st O tp i + ∑ j, ψ i j • qeval (Fall Rg st Ri zs j) (wOf Rg st O tB) - phat i)

/-- The `ϑ` that cancel nonzero batched values. -/
def ϑBad (Ri : (i : Fin K) → Matrix (Fin 256) (Fin (st.mi i) × Fin d) ℤ)
    (zs : Fin K → Fin 256 → ℤ) (ψ : Fin k → Fin M ⊕ Fin K × Fin 256 → ZMod q)
    (phat : Fin k → R) (ϑ : Fin N ⊕ Fin k → R) : Prop :=
  batchE Rg st O tB tp Ri zs ψ phat ≠ 0 ∧ ∑ ι, ϑ ι * batchE Rg st O tB tp Ri zs ψ phat ι = 0

/-- `Φ(w°, p°) = Σ_ι ϑ_ι e_ι`. -/
theorem phi_eq_sum (Ri : (i : Fin K) → Matrix (Fin 256) (Fin (st.mi i) × Fin d) ℤ)
    (zs : Fin K → Fin 256 → ℤ) (ψ : Fin k → Fin M ⊕ Fin K × Fin 256 → ZMod q)
    (phat : Fin k → R) (ϑ : Fin N ⊕ Fin k → R) :
    qeval (phiData Rg st Ri ψ ϑ zs phat) (wOf Rg st O tB) + ϑp ϑ ⬝ᵥ pOf st O tp =
      ∑ ι, ϑ ι * batchE Rg st O tB tp Ri zs ψ phat ι := by
  simp only [phiData, qeval_add, qeval_sum, qeval_smul, qeval_sub, qeval_zsmul, qeval_const,
    wOf, qeval_liftU_ext, Fintype.sum_sum_type, batchE, Sum.elim_inl, Sum.elim_inr, ϑp,
    dotProduct]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Bad

/-! ## Soundness outside the bad sets -/

namespace Tree

variable {st : Stmt R d κ m r n s k N M K} (T : Tree R q d κ m r n s k N M K st.mi)
  (O : Opening R m r)

/-- The kernel vector `((c₁-c₀) x° - (z₁-z₀), (c₁-c₀) ρ° - (z_{ρ,1}-z_{ρ,0}))`, nonzero when the
tree's opening differs from `O`. -/
def diffKer : (Fin m → R) × (Fin r → R) :=
  ((T.c 1 - T.c 0) • O.x - (T.z 1 - T.z 0), (T.c 1 - T.c 0) • O.ρ - (T.zρ 1 - T.zρ 0))

variable {Rg T O}

theorem diffKer_mem (hT : T.Accepts Rg) (hO : T.tA = st.pp.A *ᵥ O.x + st.pp.Aρ *ᵥ O.ρ) :
    st.pp.A *ᵥ (T.diffKer O).1 + st.pp.Aρ *ᵥ (T.diffKer O).2 = 0 := by
  have h := sub_linear hT 1 0
  simp only [diffKer, mulVec_sub, mulVec_smul] at h ⊢
  calc _ = (T.c 1 - T.c 0) • (st.pp.A *ᵥ O.x + st.pp.Aρ *ᵥ O.ρ) -
        (st.pp.A *ᵥ T.z 1 - st.pp.A *ᵥ T.z 0 + (st.pp.Aρ *ᵥ T.zρ 1 - st.pp.Aρ *ᵥ T.zρ 0)) := by
          simp only [smul_add]; abel
    _ = 0 := by rw [← hO, h, sub_self]

omit [NeZero d] [Algebra (ZMod q) R] in
/-- **Uniqueness**: if the difference kernel vector is zero, the tree's opening is `O`. -/
theorem extracted_eq (h01 : IsUnit (T.c 1 - T.c 0)) (hd : T.diffKer O = 0) :
    T.xbar = O.x ∧ T.ρbar = O.ρ := by
  have h1 : (T.c 1 - T.c 0) • O.x = (T.c 1 - T.c 0) • T.xbar := by
    rw [smul_xbar h01]; exact sub_eq_zero.mp (congrArg Prod.fst hd)
  have h2 : (T.c 1 - T.c 0) • O.ρ = (T.c 1 - T.c 0) • T.ρbar := by
    rw [smul_ρbar h01]; exact sub_eq_zero.mp (congrArg Prod.snd hd)
  exact ⟨((h01.smul_left_cancel).mp h1).symm, ((h01.smul_left_cancel).mp h2).symm⟩

/-- **Soundness outside the bad sets.** For an accepting tree whose norms pass, with
self-conjugate challenges with invertible differences, if both kernel vectors are zero and no
challenge is bad, the fixed opening is a witness of `R_LNP22(γ)`. -/
theorem rel_of_tree [NeZero q] (γ : ℝ) (hT : T.Accepts Rg) (hN : normsOK Rg st (T.tr 0))
    (h01 : IsUnit (T.c 1 - T.c 0)) (h02 : IsUnit (T.c 2 - T.c 0)) (h12 : IsUnit (T.c 2 - T.c 1))
    (hc : ∀ i, Rg.star (T.c i) = T.c i) (hk : T.ker = 0) (hd : T.diffKer O = 0)
    (hR : ¬ RBad Rg st O T.tB γ T.Ri) (hψ : ¬ ψBad Rg st O T.tB T.tp T.Ri T.zs T.ψ)
    (hϑ : ¬ ϑBad Rg st O T.tB T.tp T.Ri T.zs T.ψ T.phat T.ϑ) :
    Rel Rg γ st O.x (mOf st O T.tB ∘ Sum.inl) := by
  obtain ⟨hx, hρ⟩ := extracted_eq h01 hd
  -- `Φ(w°, p°) = 0`
  have hΦ := phi_eq_zero_of_ker Rg hT h01 h02 h12 hc hk
  simp only [mbar, pbar, hx, hρ] at hΦ
  have hsum : ∑ ι, T.ϑ ι * batchE Rg st O T.tB T.tp T.Ri T.zs T.ψ T.phat ι = 0 := by
    rw [← phi_eq_sum]; exact hΦ
  -- the `ϑ`-batch: every batched value vanishes
  have he : batchE Rg st O T.tB T.tp T.Ri T.zs T.ψ T.phat = 0 := by
    by_contra hne; exact hϑ ⟨hne, hsum⟩
  have hf : ∀ i, qeval (st.f i) (extU Rg O.x (mOf st O T.tB ∘ Sum.inl)) = 0 := fun i =>
    congrFun he (Sum.inl i)
  have hp : ∀ i, T.phat i = pOf st O T.tp i +
      ∑ j, T.ψ i j • qeval (Fall Rg st T.Ri T.zs j) (wOf Rg st O T.tB) := fun i =>
    (sub_eq_zero.mp (congrFun he (Sum.inr i))).symm
  -- the `ψ`-batch: every constant coefficient vanishes
  have hct : ∀ i, Rg.ct (pOf st O T.tp i) +
      ∑ j, T.ψ i j * Rg.ct (qeval (Fall Rg st T.Ri T.zs j) (wOf Rg st O T.tB)) = 0 := fun i => by
    have h0 := (hT 0).1 i
    simp only [tr, hp, Rg.ct_add, Rg.ct_sum, Rg.ct_smul] at h0
    exact h0
  have ha : ∀ j, Rg.ct (qeval (Fall Rg st T.Ri T.zs j) (wOf Rg st O T.tB)) = 0 := by
    by_contra hne; push Not at hne; exact hψ ⟨hne, hct⟩
  refine ⟨hf, fun j => ?_, fun i => ?_⟩
  · have := ha (Sum.inl j)
    simpa [Fall, wOf, qeval_liftU_ext] using this
  · -- the norm bound: the projection is `z_i mod q`, whose norm the verifier checked
    have hproj : projq Rg st T.Ri O.x (mOf st O T.tB) i = fun j => ((T.zs i j : ℤ) : ZMod q) := by
      funext j
      have := ha (Sum.inr (i, j))
      simp only [Fall, Sum.elim_inr, wOf, ct_qeval_normFun_ext] at this
      exact sub_eq_zero.mp this
    have hq : qnorm (projq Rg st T.Ri O.x (mOf st O T.tB) i) ≤ st.σi i * Real.sqrt 512 := by
      rw [hproj]; exact (qnorm_intCast_le _).trans (hN.1 i)
    by_contra hlt
    exact hR ⟨i, lt_of_not_ge hlt, hq⟩

end Tree

end CALLA.LNP22
