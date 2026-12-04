import CALLA.LNP22.Rejection
import CALLA.Core.PMF
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # From the module knapsack game to `MLWE` (`sec:preliminaries`)

The hiding of Ajtai-type commitments rests on one step: for a uniform matrix `M` and a short
`ρ`, `M ρ` is indistinguishable from uniform under `MLWE`. Write `M = C·[A' ‖ I]` for an invertible
`C`, which is possible unless the last block of columns of `M` is singular (probability `ε_B`);
then `[A' ‖ I] ρ` is an `MLWE` sample (`sec:preliminaries`), and multiplying by the public `C`
preserves
pseudorandomness.

* `mknapGame`: the module knapsack game, `(M, M ρ)` against `(M, u)` with `M` and `u` uniform and
  `ρ ← psiD`. Its rows are indexed by any finite type `ι`.
* `mlweGame`: `sec:preliminaries`, `(A', [A' ‖ I] s)` against `(A', t)`, with the secret `s ← sD`
  indexed
  by `Fin l ⊕ ι` (the `ℓ` secret and the `k` error coordinates).
* `mlweRed e D`: samples a uniform invertible `C` and runs `D` on `(C·blk e A', C t)`, where
  `blk e A'` is `[A' ‖ I]` with its columns placed by `e : Fin l ⊕ ι ≃ Fin r`.
* `mknapAdv_le_mlweAdv`: `Adv^mknap ≤ Adv^MLWE + ε_B`, for the secret distribution `psiD ∘ e`.
  Conditioning on an invertible block costs `ε_B` once: the two games differ only on the
  matrices with a singular block.

The games are `PMF`s, not VCV-io `ProbComp`s: the reduction that uses them for LNP22 samples
discrete Gaussians. An advantage is the total variation distance of the two `PMF Bool`, which is
`|Pr[1] − Pr[1]|` (`tvDist_bool`). At the paper's `ψ`, uniform on a box `S`, the secret
distribution `ψ^r ∘ e` is `sec:preliminaries`'s (`boxD_map_equiv`). -/

open ENNReal Matrix

namespace CALLA.LNP22

/-! ## Uniform distributions and the distance of two coins -/

/-- A uniform distribution pushed forward by an equivalence is uniform. -/
theorem uniform_map_equiv {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp [PMF.uniformOfFintype_apply, Fintype.card_congr e]
  · intro a ha
    rw [if_neg]
    intro h; apply ha; rw [h, Equiv.symm_apply_apply]

/-- A uniform sample may be relabelled by an equivalence. -/
theorem uniform_bind_equiv {α β : Type} [Fintype α] [Nonempty α] (E : α ≃ α) (g : α → PMF β) :
    ((PMF.uniformOfFintype α).bind fun a => g (E a)) = (PMF.uniformOfFintype α).bind g := by
  calc _ = ((PMF.uniformOfFintype α).map E).bind g := (PMF.bind_map _ _ _).symm
    _ = _ := by rw [uniform_map_equiv]

/-- Two independent uniform samples are a uniform pair. -/
theorem uniform_prod {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    ((PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).map (a, ·)) =
      PMF.uniformOfFintype (α × β) := by
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp only [if_true, PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
      rw [ENNReal.mul_inv (Or.inr (natCast_ne_top _)) (Or.inl (natCast_ne_top _))]
    · intro b' hb'
      rw [if_neg]
      intro h; exact hb' (Prod.mk.inj h).2.symm
  · intro a' ha'
    refine mul_eq_zero_of_right _ ?_
    rw [PMF.map_apply]
    refine ENNReal.tsum_eq_zero.mpr fun b' => ?_
    rw [if_neg]
    intro h; exact ha' (Prod.mk.inj h).1.symm

/-! ## Uniform marginals -/

section Marginal

variable {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

/-- The first component of a uniform pair is uniform. -/
theorem uniform_map_fst :
    (PMF.uniformOfFintype (A × B)).map Prod.fst = PMF.uniformOfFintype A := by
  rw [← uniform_prod, PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure (PMF.uniformOfFintype A)]
  congr 1; funext a
  rw [PMF.map_comp]
  exact map_fun_const _ _

/-- The second component of a uniform pair is uniform. -/
theorem uniform_map_snd :
    (PMF.uniformOfFintype (A × B)).map Prod.snd = PMF.uniformOfFintype B := by
  rw [← uniform_prod, PMF.map_bind]
  have h : ∀ a : A, ((PMF.uniformOfFintype B).map (a, ·)).map Prod.snd =
      PMF.uniformOfFintype B := fun a => by
    rw [PMF.map_comp]
    exact PMF.map_id _
  simp only [h, PMF.bind_const]

end Marginal

/-- The total variation distance of two coins is the difference of their probabilities of `1`. -/
theorem tvDist_bool (p q : PMF Bool) : p.tvDist q = |(p true).toReal - (q true).toReal| := by
  have hf : ∀ r : PMF Bool, r false = 1 - r true := fun r => by
    have h := r.tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at h
    exact ENNReal.eq_sub_of_add_eq (PMF.apply_ne_top _ _) (by rw [add_comm]; exact h)
  have he : p.etvDist q = ENNReal.absDiff (p true) (q true) := by
    simp only [PMF.etvDist]
    rw [tsum_fintype, Fintype.sum_bool, hf p, hf q,
      ENNReal.absDiff_tsub_tsub (PMF.coe_le_one p _) (PMF.coe_le_one q _) one_ne_top,
      show ENNReal.absDiff (p true) (q true) + ENNReal.absDiff (p true) (q true) =
        2 * ENNReal.absDiff (p true) (q true) by ring, mul_div_assoc]
    simp [ENNReal.mul_div_cancel two_ne_zero ofNat_ne_top]
  rw [PMF.tvDist, he]
  exact ENNReal.absDiff_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

/-- The probability of `1` after a uniform sample is the average. -/
theorem toReal_uniform_bind_true {α : Type} [Fintype α] [Nonempty α] (k : α → PMF Bool) :
    (((PMF.uniformOfFintype α).bind k) true).toReal =
      (Fintype.card α : ℝ)⁻¹ * ∑ a, (k a true).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun a _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-! ## Uniform vectors on a box -/

section Box

variable {R : Type} (S : Set R) [DecidablePred (· ∈ S)] [hS : Nonempty S]

instance box_nonempty (ι : Type) : Nonempty {v : ι → R // ∀ i, v i ∈ S} :=
  ⟨⟨fun _ => hS.some, fun _ => hS.some.2⟩⟩

/-- The uniform distribution on `S^ι`, for instance `ψ^r` with `ψ` uniform on `S = S_η^∞`. -/
noncomputable def boxD [Fintype R] (ι : Type) [Fintype ι] [DecidableEq ι] : PMF (ι → R) :=
  (PMF.uniformOfFintype {v : ι → R // ∀ i, v i ∈ S}).map Subtype.val

/-- Relabelling the coordinates of a uniform vector on a box gives a uniform vector on the box. -/
theorem boxD_map_equiv [Fintype R] {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (e : ι ≃ ι') : (boxD S ι').map (· ∘ e) = boxD S ι := by
  let E : {v : ι' → R // ∀ i, v i ∈ S} ≃ {v : ι → R // ∀ i, v i ∈ S} :=
    { toFun := fun v => ⟨v.1 ∘ e, fun i => v.2 (e i)⟩
      invFun := fun v => ⟨v.1 ∘ e.symm, fun i => by simpa using v.2 (e.symm i)⟩
      left_inv := fun v => by ext i; simp
      right_inv := fun v => by ext i; simp }
  rw [boxD, boxD, PMF.map_comp, ← uniform_map_equiv E, PMF.map_comp]
  rfl

end Box

/-! ## The games -/

section Games

variable {R : Type} [CommRing R] [Fintype R] [DecidableEq R] {ι : Type} [Fintype ι] [DecidableEq ι]
  {r l : ℕ}

/-- The module knapsack game: `M` uniform, then `u = M ρ` with `ρ ← psiD` (`b = true`) or `u`
uniform (`b = false`), then the distinguisher. -/
noncomputable def mknapGame (psiD : PMF (Fin r → R)) (D : Matrix ι (Fin r) R → (ι → R) → PMF Bool)
    (b : Bool) : PMF Bool :=
  (PMF.uniformOfFintype (Matrix ι (Fin r) R)).bind fun Mt =>
    (if b then psiD.map (Mt *ᵥ ·) else PMF.uniformOfFintype (ι → R)).bind (D Mt)

/-- `Adv^mknap_D`, the distance of the two games' outputs. -/
noncomputable def mknapAdv (psiD : PMF (Fin r → R)) (D : Matrix ι (Fin r) R → (ι → R) → PMF Bool) :
    ℝ :=
  (mknapGame psiD D true).tvDist (mknapGame psiD D false)

/-- `MLWE` (`sec:preliminaries`): `A'` uniform, then `t = [A' ‖ I] s` with `s ← sD` (`b = true`) or
`t`
uniform (`b = false`), then the distinguisher. -/
noncomputable def mlweGame (sD : PMF (Fin l ⊕ ι → R)) (D : Matrix ι (Fin l) R → (ι → R) → PMF Bool)
    (b : Bool) : PMF Bool :=
  (PMF.uniformOfFintype (Matrix ι (Fin l) R)).bind fun A =>
    (if b then sD.map (fun s => A *ᵥ (s ∘ Sum.inl) + s ∘ Sum.inr)
      else PMF.uniformOfFintype (ι → R)).bind (D A)

/-- `Adv^MLWE_D`. -/
noncomputable def mlweAdv (sD : PMF (Fin l ⊕ ι → R)) (D : Matrix ι (Fin l) R → (ι → R) → PMF Bool) :
    ℝ :=
  (mlweGame sD D true).tvDist (mlweGame sD D false)

/-- `[A' ‖ I]`, with its columns placed by `e`. -/
def blk (e : Fin l ⊕ ι ≃ Fin r) (A : Matrix ι (Fin l) R) : Matrix ι (Fin r) R :=
  Matrix.of fun i j => Sum.elim (fun a => A i a) (fun i' => (1 : Matrix ι ι R) i i') (e.symm j)

/-- The block of columns `e (inr ·)` of `M` is invertible. -/
def Good (e : Fin l ⊕ ι ≃ Fin r) (Mt : Matrix ι (Fin r) R) : Prop :=
  IsUnit (Mt.submatrix id (e ∘ Sum.inr))

instance unitMat_nonempty : Nonempty {C : Matrix ι ι R // IsUnit C} := ⟨⟨1, isUnit_one⟩⟩

open scoped Classical in
/-- The reduction: a uniform invertible `C`, then `D (C·[A' ‖ I], C t)`. -/
noncomputable def mlweRed (e : Fin l ⊕ ι ≃ Fin r) (D : Matrix ι (Fin r) R → (ι → R) → PMF Bool)
    (A : Matrix ι (Fin l) R) (t : ι → R) : PMF Bool :=
  (PMF.uniformOfFintype {C : Matrix ι ι R // IsUnit C}).bind fun C => D (C.1 * blk e A) (C.1 *ᵥ t)

open scoped Classical in
/-- `ε_B`: the probability that the block of columns `e (inr ·)` of a uniform matrix is not
invertible. -/
noncomputable def epsB (R : Type) [CommRing R] [Fintype R] [DecidableEq R] (e : Fin l ⊕ ι ≃ Fin r) :
    ℝ :=
  (Fintype.card {Mt : Matrix ι (Fin r) R // ¬ Good e Mt} : ℝ) /
    Fintype.card (Matrix ι (Fin r) R)

/-! ## `M = C·[A' ‖ I]` -/

omit [Fintype R] [DecidableEq R] [Fintype ι] in
theorem blk_inl (e : Fin l ⊕ ι ≃ Fin r) (A : Matrix ι (Fin l) R) (i : ι) (a : Fin l) :
    blk e A i (e (Sum.inl a)) = A i a := by
  simp [blk]

omit [Fintype R] [DecidableEq R] [Fintype ι] in
theorem blk_inr (e : Fin l ⊕ ι ≃ Fin r) (A : Matrix ι (Fin l) R) (i j : ι) :
    blk e A i (e (Sum.inr j)) = (1 : Matrix ι ι R) i j := by
  simp [blk]

omit [Fintype R] [DecidableEq R] in
/-- `[A' ‖ I] ρ`, read through `e`. -/
theorem blk_mulVec (e : Fin l ⊕ ι ≃ Fin r) (A : Matrix ι (Fin l) R) (ρ : Fin r → R) :
    blk e A *ᵥ ρ = A *ᵥ (ρ ∘ e ∘ Sum.inl) + ρ ∘ e ∘ Sum.inr := by
  funext i
  simp only [mulVec, dotProduct, Pi.add_apply, Function.comp_apply]
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp [blk_inl, blk_inr, Matrix.one_apply]

omit [Fintype R] [DecidableEq R] in
theorem mul_blk_inr (e : Fin l ⊕ ι ≃ Fin r) (A : Matrix ι (Fin l) R) (C : Matrix ι ι R) :
    (C * blk e A).submatrix id (e ∘ Sum.inr) = C := by
  ext i j
  simp [Matrix.mul_apply, blk_inr, Matrix.one_apply]

omit [Fintype R] [DecidableEq R] in
theorem mul_blk_inl (e : Fin l ⊕ ι ≃ Fin r) (A : Matrix ι (Fin l) R) (C : Matrix ι ι R) :
    (C * blk e A).submatrix id (e ∘ Sum.inl) = C * A := by
  ext i j
  simp [Matrix.mul_apply, blk_inl]

/-- `(A', C) ↦ C·[A' ‖ I]` is a bijection onto the matrices with an invertible block. -/
noncomputable def goodEquiv (e : Fin l ⊕ ι ≃ Fin r) :
    Matrix ι (Fin l) R × {C : Matrix ι ι R // IsUnit C} ≃ {Mt : Matrix ι (Fin r) R // Good e Mt} where
  toFun x := ⟨x.2.1 * blk e x.1, by rw [Good, mul_blk_inr]; exact x.2.2⟩
  invFun Mt := ((Mt.1.submatrix id (e ∘ Sum.inr))⁻¹ * Mt.1.submatrix id (e ∘ Sum.inl),
    ⟨Mt.1.submatrix id (e ∘ Sum.inr), Mt.2⟩)
  left_inv x := by
    obtain ⟨A, C, hC⟩ := x
    have hd := (Matrix.isUnit_iff_isUnit_det C).mp hC
    simp only [mul_blk_inr, mul_blk_inl]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul C hd, Matrix.one_mul]
  right_inv Mt := by
    obtain ⟨Mt, hM⟩ := Mt
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp hM
    refine Subtype.ext ?_
    ext i j
    obtain ⟨x, rfl⟩ := e.surjective j
    rcases x with a | b
    · have h := congrFun (congrFun (mul_blk_inl e ((Mt.submatrix id (e ∘ Sum.inr))⁻¹ *
        Mt.submatrix id (e ∘ Sum.inl)) (Mt.submatrix id (e ∘ Sum.inr))) i) a
      simp only [submatrix_apply, id, Function.comp_apply] at h
      simp only
      rw [h, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.one_mul]
      rfl
    · have h := congrFun (congrFun (mul_blk_inr e ((Mt.submatrix id (e ∘ Sum.inr))⁻¹ *
        Mt.submatrix id (e ∘ Sum.inl)) (Mt.submatrix id (e ∘ Sum.inr))) i) b
      simp only [submatrix_apply, id, Function.comp_apply] at h
      simp only
      rw [h]

open scoped Classical in
instance good_nonempty (e : Fin l ⊕ ι ≃ Fin r) : Nonempty {Mt : Matrix ι (Fin r) R // Good e Mt} :=
  (inferInstance : Nonempty (Matrix ι (Fin l) R × {C : Matrix ι ι R // IsUnit C})).map (goodEquiv e)

open scoped Classical in
/-- The uniform distribution on the matrices with an invertible block. -/
noncomputable def unifGood (e : Fin l ⊕ ι ≃ Fin r) : PMF (Matrix ι (Fin r) R) :=
  (PMF.uniformOfFintype {Mt : Matrix ι (Fin r) R // Good e Mt}).map Subtype.val

open scoped Classical in
/-- A uniform `A'` and a uniform invertible `C` give a uniform matrix `C·[A' ‖ I]` with an
invertible block. -/
theorem bind_blk {β : Type} (e : Fin l ⊕ ι ≃ Fin r) (F : Matrix ι (Fin r) R → PMF β) :
    ((PMF.uniformOfFintype (Matrix ι (Fin l) R)).bind fun A =>
      (PMF.uniformOfFintype {C : Matrix ι ι R // IsUnit C}).bind fun C => F (C.1 * blk e A)) =
      (unifGood e).bind F := by
  calc _ = (PMF.uniformOfFintype (Matrix ι (Fin l) R × {C : Matrix ι ι R // IsUnit C})).bind
        (fun x => F (goodEquiv e x).1) := by
          rw [← uniform_prod, PMF.bind_bind]
          congr 1; funext A
          rw [PMF.bind_map]
          rfl
    _ = ((PMF.uniformOfFintype (Matrix ι (Fin l) R × {C : Matrix ι ι R // IsUnit C})).map
        (goodEquiv e)).bind (fun Mt => F Mt.1) := by
          rw [PMF.bind_map]; rfl
    _ = _ := by rw [uniform_map_equiv, unifGood, PMF.bind_map]; rfl

omit [DecidableEq R] in
/-- Multiplying a uniform vector by an invertible matrix gives a uniform vector. -/
theorem uniform_map_mulVec (C : {C : Matrix ι ι R // IsUnit C}) :
    (PMF.uniformOfFintype (ι → R)).map (C.1 *ᵥ ·) = PMF.uniformOfFintype (ι → R) := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp C.2
  let E : (ι → R) ≃ (ι → R) :=
    { toFun := (C.1 *ᵥ ·)
      invFun := (C.1⁻¹ *ᵥ ·)
      left_inv := fun t => by
        simp only [mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, one_mulVec]
      right_inv := fun t => by
        simp only [mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, one_mulVec] }
  exact uniform_map_equiv E

/-! ## Knapsack to `MLWE` -/

/-- The knapsack game over a uniform matrix with an invertible block. -/
noncomputable def mknapGood (e : Fin l ⊕ ι ≃ Fin r) (psiD : PMF (Fin r → R))
    (D : Matrix ι (Fin r) R → (ι → R) → PMF Bool) (b : Bool) : PMF Bool :=
  (unifGood e).bind fun Mt =>
    (if b then psiD.map (Mt *ᵥ ·) else PMF.uniformOfFintype (ι → R)).bind (D Mt)

/-- The reduction turns the `MLWE` game into the knapsack game over a good matrix. -/
theorem mlweGame_red (e : Fin l ⊕ ι ≃ Fin r) (psiD : PMF (Fin r → R))
    (D : Matrix ι (Fin r) R → (ι → R) → PMF Bool) (b : Bool) :
    mlweGame (psiD.map (· ∘ e)) (mlweRed e D) b = mknapGood e psiD D b := by
  cases b
  · simp only [mlweGame, mknapGood, Bool.false_eq_true, if_false]
    rw [← bind_blk e (fun Mt => (PMF.uniformOfFintype (ι → R)).bind (D Mt))]
    congr 1; funext A
    rw [show mlweRed e D A = fun t => (PMF.uniformOfFintype {C : Matrix ι ι R // IsUnit C}).bind
      fun C => D (C.1 * blk e A) (C.1 *ᵥ t) from rfl, PMF.bind_comm (PMF.uniformOfFintype (ι → R))]
    congr 1; funext C
    conv_rhs => rw [← uniform_map_mulVec C]
    rw [PMF.bind_map]
    rfl
  · simp only [mlweGame, mknapGood, if_true]
    rw [← bind_blk e (fun Mt => (psiD.map (Mt *ᵥ ·)).bind (D Mt))]
    congr 1; funext A
    rw [PMF.map_comp, PMF.bind_map]
    simp only [Function.comp_def, mlweRed]
    rw [PMF.bind_comm psiD]
    congr 1; funext C
    rw [PMF.bind_map]
    congr 1; funext ρ
    simp only [Function.comp_apply]
    rw [← mulVec_mulVec, blk_mulVec]
    rfl

open scoped Classical in
/-- **Knapsack to `MLWE`**: `Adv^mknap ≤ Adv^MLWE + ε_B`. -/
theorem mknapAdv_le_mlweAdv (e : Fin l ⊕ ι ≃ Fin r) (psiD : PMF (Fin r → R))
    (D : Matrix ι (Fin r) R → (ι → R) → PMF Bool) :
    mknapAdv psiD D ≤ mlweAdv (psiD.map (· ∘ e)) (mlweRed e D) + epsB R e := by
  set k : Bool → Matrix ι (Fin r) R → PMF Bool := fun b Mt =>
    (if b then psiD.map (Mt *ᵥ ·) else PMF.uniformOfFintype (ι → R)).bind (D Mt) with hk
  set g : Matrix ι (Fin r) R → ℝ := fun Mt => (k true Mt true).toReal - (k false Mt true).toReal
  have hg : ∀ Mt, |g Mt| ≤ 1 := fun Mt => by
    have h1 := ENNReal.toReal_mono one_ne_top (PMF.coe_le_one (k true Mt) true)
    have h2 := ENNReal.toReal_mono one_ne_top (PMF.coe_le_one (k false Mt) true)
    have h3 := ENNReal.toReal_nonneg (a := k true Mt true)
    have h4 := ENNReal.toReal_nonneg (a := k false Mt true)
    simp only [ENNReal.toReal_one] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  set N : ℝ := (Fintype.card (Matrix ι (Fin r) R) : ℝ)
  set cG : ℝ := (Fintype.card {Mt : Matrix ι (Fin r) R // Good e Mt} : ℝ)
  set cB : ℝ := (Fintype.card {Mt : Matrix ι (Fin r) R // ¬ Good e Mt} : ℝ)
  have hN : 0 < N := by simp only [N]; exact_mod_cast Fintype.card_pos
  have hG : 0 < cG := by simp only [cG]; exact_mod_cast Fintype.card_pos
  have hNG : N = cG + cB := by
    have h := Fintype.card_subtype_compl (fun Mt : Matrix ι (Fin r) R => Good e Mt)
    have hle := Fintype.card_subtype_le (fun Mt : Matrix ι (Fin r) R => Good e Mt)
    simp only [N, cG, cB]
    rw [h, Nat.cast_sub hle]
    ring
  have hknap : mknapAdv psiD D = N⁻¹ * |∑ Mt, g Mt| := by
    rw [mknapAdv, tvDist_bool, mknapGame, mknapGame, toReal_uniform_bind_true,
      toReal_uniform_bind_true, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (inv_pos.mpr hN)]
  have hmlwe : mlweAdv (psiD.map (· ∘ e)) (mlweRed e D) =
      cG⁻¹ * |∑ Mt : {Mt : Matrix ι (Fin r) R // Good e Mt}, g Mt.1| := by
    rw [mlweAdv, tvDist_bool, mlweGame_red, mlweGame_red, mknapGood, mknapGood, unifGood,
      PMF.bind_map, PMF.bind_map, toReal_uniform_bind_true, toReal_uniform_bind_true, ← mul_sub,
      ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hG)]
    rfl
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun Mt => Good e Mt) g
  have hbad : |∑ Mt : {Mt : Matrix ι (Fin r) R // ¬ Good e Mt}, g Mt.1| ≤ cB := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _Mt : {Mt : Matrix ι (Fin r) R // ¬ Good e Mt}, (1 : ℝ) :=
          Finset.sum_le_sum fun Mt _ => hg Mt.1
      _ = cB := by simp [cB]
  have hA : 0 ≤ mlweAdv (psiD.map (· ∘ e)) (mlweRed e D) := PMF.tvDist_nonneg _ _
  have hSG : |∑ Mt : {Mt : Matrix ι (Fin r) R // Good e Mt}, g Mt.1| =
      cG * mlweAdv (psiD.map (· ∘ e)) (mlweRed e D) := by
    rw [hmlwe, ← mul_assoc, mul_inv_cancel₀ hG.ne', one_mul]
  rw [hknap, ← hsplit, epsB]
  calc N⁻¹ * |_| ≤ N⁻¹ * (cG * mlweAdv (psiD.map (· ∘ e)) (mlweRed e D) + cB) := by
        gcongr
        exact (abs_add_le _ _).trans (by rw [hSG]; exact add_le_add le_rfl hbad)
    _ = cG / N * mlweAdv (psiD.map (· ∘ e)) (mlweRed e D) + cB / N := by ring
    _ ≤ 1 * mlweAdv (psiD.map (· ∘ e)) (mlweRed e D) + cB / N := by
        gcongr
        rw [div_le_one hN, hNG]; linarith [show (0 : ℝ) ≤ cB by positivity]
    _ = _ := by rw [one_mul]

end Games

end CALLA.LNP22
