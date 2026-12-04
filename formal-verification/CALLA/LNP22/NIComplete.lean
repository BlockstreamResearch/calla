import CALLA.LNP22.NIBridge
import CALLA.FS.Complete

/-! # Completeness of the non-interactive LNP22 argument

`ni_complete` instantiates `FS.fs_complete_chain` for `niArg`. Its three terms come from one attempt:
- **Aborts.** By the bridge (`idealAtt_map_eq`), an attempt with fresh answers is the interactive
  `attempt`, which aborts with probability at most `1 − (1 − Σ_i ε_i)·accB`
  (`attempt_accept_proj`).
- **Rejected transcripts.** An accepted transcript fails the check with probability at most `ε_c`
  (`attempt_complete`).
- **Guessing the first message** has probability at most `q^{−(d−1)k}`. The first message carries
  `t_p = B_p ρ + p`, and every pad has probability at most `1/#{ct = 0}^k = q^{−(d−1)k}`
  (`padD_le`). That follows from the pads' support and their shift invariance, the hypotheses of
  zero-knowledge.

The family `fam` has the shape of `st₀` on `Setup`'s support (`hshape`): every statement is `st₀`
with `A`, `f`, `F` and the rows replaced. So its widths, bounds and row counts are `st₀`'s, which
the coin tape uses. -/

open ENNReal Matrix OracleComp

namespace CALLA.LNP22

section Pads

variable {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  [Fintype R] [NeZero q]

/-- `#{a : ct(a) = 0} = q^{d−1}`: `R ≃ {ct = 0} × ℤ_q` by `a ↦ (a − ct(a), ct(a))`. -/
theorem card_ctZero : Fintype.card {a : R // Rg.ct a = 0} = q ^ (d - 1) := by
  have e : {a : R // Rg.ct a = 0} × ZMod q ≃ R :=
    { toFun := fun x => x.1.1 + algebraMap (ZMod q) R x.2
      invFun := fun a => (⟨a - algebraMap (ZMod q) R (Rg.ct a), by
        rw [Rg.ct_sub, Rg.ct_algebraMap, sub_self]⟩, Rg.ct a)
      left_inv := fun x => by
        obtain ⟨⟨a, ha⟩, c⟩ := x
        simp only [Rg.ct_add, Rg.ct_algebraMap, ha, zero_add, add_sub_cancel_right]
      right_inv := fun a => by simp }
  have hR : Fintype.card R = q ^ d := by
    rw [Fintype.card_congr Rg.coef.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have h := Fintype.card_congr e
  rw [Fintype.card_prod, ZMod.card, hR] at h
  have hd : q ^ d = q ^ (d - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))]
  rw [hd] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (NeZero.ne q)) h

/-- **A pad has probability at most `q^{−(d−1)k}`**, for pads supported on `{ct = 0}^k` and
invariant under its translations: the law is then uniform there. For `d = 1` or `k = 0` the bound
is `1`, and the terms it enters in `ni_complete` and `ni_zk` say nothing: the proof ignores the
entropy of `ρ` in `t_A` and `t_B`. -/
theorem padD_le {k : ℕ} (padD : PMF (Fin k → R))
    (hsupp : ∀ p ∈ padD.support, ∀ i, Rg.ct (p i) = 0)
    (hshift : ∀ s : Fin k → R, (∀ i, Rg.ct (s i) = 0) → padD.map (· + s) = padD)
    (p : Fin k → R) : padD p ≤ ((q : ℝ≥0∞) ^ ((d - 1) * k))⁻¹ := by
  by_cases hp : p ∈ padD.support
  swap
  · rw [(PMF.apply_eq_zero_iff padD p).mpr hp]
    exact zero_le
  have hpS := hsupp p hp
  have heq : ∀ p' : Fin k → R, (∀ i, Rg.ct (p' i) = 0) → padD p' = padD p := by
    intro p' hp'
    have hs : ∀ i, Rg.ct ((p' - p) i) = 0 := fun i => by
      rw [Pi.sub_apply, Rg.ct_sub, hp' i, hpS i, sub_self]
    conv_lhs => rw [← hshift (p' - p) hs]
    rw [PMF.map_apply, tsum_eq_single p]
    · rw [if_pos (add_sub_cancel p p').symm]
    · intro b hb
      rw [if_neg]
      intro h
      exact hb ((eq_sub_of_add_eq h.symm).trans (sub_sub_cancel p' p))
  set S := Finset.univ.filter fun p' : Fin k → R => ∀ i, Rg.ct (p' i) = 0
  have hcard : S.card = q ^ ((d - 1) * k) := by
    rw [← Fintype.card_subtype, Fintype.card_congr
      (Equiv.subtypePiEquivPi (β := fun _ : Fin k => R) (p := fun _ a => Rg.ct a = 0)),
      Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, card_ctZero Rg,
      pow_mul]
  have hsum : ∑ p' ∈ S, padD p' ≤ 1 :=
    (ENNReal.sum_le_tsum _).trans (PMF.tsum_coe padD).le
  rw [Finset.sum_congr rfl (fun p' hp' => heq p' (Finset.mem_filter.mp hp').2), Finset.sum_const,
    hcard, nsmul_eq_mul] at hsum
  rw [ENNReal.le_inv_iff_mul_le, mul_comm]
  exact_mod_cast hsum

end Pads

section Complete

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M K : ℕ} (pa : NIParams Y R q d κ m r n s k N M K) [Fintype R]

/-- **The first message is guessed with probability at most `γ`** when every pad is: its part
`t_p = B_p ρ + p` alone is. -/
theorem coinD_first_le {PP : Type} (γ : ℝ≥0∞) (hp : ∀ p, pa.padD p ≤ γ) (pp : PP)
    (st : Stmt R d κ m r n s k N M K) (w : (Fin m → R) × (Fin n → R)) (z : Msg1 R κ n s k) :
    ((pa.coinD Rg).map ((fsProt Rg pa (PP := PP)).first pp st w)) z ≤ γ := by
  refine (map_apply_le_map_comp _ _ (fun z : Msg1 R κ n s k => z.2.2) z).trans ?_
  have hmap : (pa.coinD Rg).map ((fun z : Msg1 R κ n s k => z.2.2) ∘
      (fsProt Rg pa (PP := PP)).first pp st w) =
      pa.psiD.bind fun ρ => pa.padD.map (st.pp.Bp *ᵥ ρ + ·) := by
    rw [NIParams.coinD, PMF.map_bind]
    congr 1; funext ρ
    rw [PMF.map_bind, ← PMF.bind_pure_comp]
    congr 1; funext p
    rw [PMF.map_comp]
    exact (map_congr_support _ (g := fun _ => st.pp.Bp *ᵥ ρ + p) fun x _ => rfl).trans
      (map_fun_const _ _)
  rw [hmap, PMF.bind_apply]
  calc ∑' ρ, pa.psiD ρ * (pa.padD.map (st.pp.Bp *ᵥ ρ + ·)) z.2.2 ≤ ∑' ρ, pa.psiD ρ * γ :=
        ENNReal.tsum_le_tsum fun ρ => mul_le_mul_right (map_add_left_apply_le _ _ _ _ hp) _
    _ = γ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The acceptance bound of one attempt at `pa`'s constants:
`Π_i (1 − 2^{−λ})/M_i · (1 − 2^{−λ})/M · (1 − 2^{−λ})/M_ρ`. -/
noncomputable def accB : ℝ≥0∞ :=
  (∏ i, ENNReal.ofReal ((1 - (2⁻¹ : ℝ) ^ pa.lam) /
      rejM (pa.st₀.σi i) (Real.sqrt 337 * pa.st₀.bound i) pa.lam)) *
    ENNReal.ofReal ((1 - (2⁻¹ : ℝ) ^ pa.lam) / rejM pa.st₀.σ pa.Tz pa.lam) *
    ENNReal.ofReal ((1 - (2⁻¹ : ℝ) ^ pa.lam) / rejM pa.st₀.σρ pa.Tρ pa.lam)

variable [Fintype Y] [Nonempty Y]

/-- An event of the attempts with fresh answers, read on the interactive view. -/
theorem idealAtt_preimage [NeZero q] {PP : Type} (hR : ∀ y i j l, |pa.dc.Rs pa.st₀.mi y i j l| ≤ 1)
    (hBo : ∀ i, pa.st₀.mi i * d * q ≤ 2 * pa.Bo) (A : Matrix (Fin κ) (Fin m) R)
    (f : Fin N → Quad (Wu m n) R) (F : Fin M → Quad (Wu m n) R)
    (Mt : Matrix (Rows κ n s k) (Fin r) R) (pp : PP) (w : (Fin m → R) × (Fin n → R))
    (E : Set (Option (Chal R q d k N M K pa.st₀.mi × Transcript R κ m r n s k K))) :
    ((fsProt Rg pa (PP := PP)).idealAtt pp (stOf (stAd pa.st₀ A f F) Mt) w).toOuterMeasure
        ((fun o => o.1.map ((pa.dc.chal pa.st₀.mi o.2), ·)) ⁻¹' E) =
      (pa.psiD.bind fun ρ => attempt Rg (stOf (stAd pa.st₀ A f F) Mt) ⟨w.1, w.2, ρ⟩ pa.hσ pa.hσρ
        pa.hσi pa.padD (chDOf pa.dc pa.st₀.mi) pa.Ms pa.Mz pa.Mρ).toOuterMeasure E := by
  rw [← PMF.toOuterMeasure_map_apply, idealAtt_map_eq Rg pa hR hBo]
  rfl

/-- **One attempt aborts with probability at most `1 − (1 − Σ ε_i)·accB`** (`attempt_accept_proj`),
for a witness of `R_LNP22(1)`. -/
theorem idealAtt_abort_le [NeZero q] {PP : Type} (hR : ∀ y i j l, |pa.dc.Rs pa.st₀.mi y i j l| ≤ 1)
    (hBo : ∀ i, pa.st₀.mi i * d * q ≤ 2 * pa.Bo) (εi : Fin K → ℝ)
    (hproj : ∀ i, ProjectionUpper q ((PMF.uniformOfFintype Y).map fun y => pa.dc.Rs pa.st₀.mi y i)
      (ENNReal.ofReal (εi i)))
    (A : Matrix (Fin κ) (Fin m) R) (f : Fin N → Quad (Wu m n) R) (F : Fin M → Quad (Wu m n) R)
    (Mt : Matrix (Rows κ n s k) (Fin r) R) (pp : PP) (w : (Fin m → R) × (Fin n → R))
    (hw : Rel Rg 1 (stOf (stAd pa.st₀ A f F) Mt) w.1 w.2)
    (hTz : ∀ y, inorm (liftCoef Rg (pa.dc.c y • w.1)) ≤ pa.Tz)
    (hTρ : ∀ ρ ∈ pa.psiD.support, ∀ y, inorm (liftCoef Rg (pa.dc.c y • ρ)) ≤ pa.Tρ) :
    ((fsProt Rg pa (PP := PP)).idealAtt pp (stOf (stAd pa.st₀ A f F) Mt) w).toOuterMeasure
        {o | o.1 = none} ≤ 1 - (1 - ∑ i, ENNReal.ofReal (εi i)) * accB pa := by
  classical
  set chD := chDOf pa.dc pa.st₀.mi
  have hprojD : ∀ i, ProjectionUpper q (chD.map fun ch => ch.Ri i) (ENNReal.ofReal (εi i)) :=
    fun i => by rw [chDOf_map_Ri]; exact hproj i
  have hTzD : ∀ ch ∈ chD.support, inorm (liftCoef Rg (ch.c • w.1)) ≤ pa.Tz := fun ch h => by
    obtain ⟨ys, rfl⟩ := mem_support_chDOf h
    exact hTz (ys 3)
  rw [show {o : Option (Transcript R κ m r n s k K) × (Fin 4 → Y) | o.1 = none} =
      (fun o => o.1.map ((pa.dc.chal pa.st₀.mi o.2), ·)) ⁻¹'
        {o : Option (Chal R q d k N M K pa.st₀.mi × Transcript R κ m r n s k K) | o = none} by
    ext o; simp]
  refine (idealAtt_preimage Rg pa hR hBo A f F Mt pp w _).trans_le
    (toOuterMeasure_bind_le_of_le _ _ _ _ fun ρ hρ => ?_)
  have hlow := attempt_accept_proj Rg (stOf (stAd pa.st₀ A f F) Mt) ⟨w.1, w.2, ρ⟩ pa.hσ pa.hσρ
    pa.hσi pa.padD chD pa.lam hw (fun i => ENNReal.ofReal (εi i)) hprojD pa.Tz pa.Tρ hTzD
    (fun ch h => by obtain ⟨ys, rfl⟩ := mem_support_chDOf h; exact hTρ ρ hρ (ys 3))
  set μ := attempt Rg (stOf (stAd pa.st₀ A f F) Mt) ⟨w.1, w.2, ρ⟩ pa.hσ pa.hσρ pa.hσi pa.padD chD
    pa.Ms pa.Mz pa.Mρ
  have hsplit : μ.toOuterMeasure {o | o = none} + μ.toOuterMeasure {o | o.isSome} = 1 := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    rw [show {o : View q (stOf (stAd pa.st₀ A f F) Mt) | o.isSome} = {o | o = none}ᶜ by
      ext o; cases o <;> simp]
    simp_rw [Set.indicator_self_add_compl_apply]
    exact PMF.tsum_coe μ
  have hne : μ.toOuterMeasure {o | o.isSome} ≠ ⊤ :=
    ne_top_of_le_ne_top one_ne_top (hsplit ▸ le_add_self)
  calc _ = 1 - μ.toOuterMeasure {o | o.isSome} := ENNReal.eq_sub_of_add_eq hne hsplit
    _ ≤ _ := tsub_le_tsub_left hlow 1

/-- **An accepted transcript fails the check with probability at most `ε_c`**
(`attempt_complete`), for a witness of `R_LNP22(1)`. -/
theorem idealAtt_check_le [NeZero q] {PP : Type} (hR : ∀ y i j l, |pa.dc.Rs pa.st₀.mi y i j l| ≤ 1)
    (hBo : ∀ i, pa.st₀.mi i * d * q ≤ 2 * pa.Bo)
    (A : Matrix (Fin κ) (Fin m) R) (f : Fin N → Quad (Wu m n) R) (F : Fin M → Quad (Wu m n) R)
    (Mt : Matrix (Rows κ n s k) (Fin r) R) (pp : PP) (w : (Fin m → R) × (Fin n → R))
    (hw : Rel Rg 1 (stOf (stAd pa.st₀ A f F) Mt) w.1 w.2)
    (hTz : ∀ y, inorm (liftCoef Rg (pa.dc.c y • w.1)) ≤ pa.Tz)
    (hTρ : ∀ ρ ∈ pa.psiD.support, ∀ y, inorm (liftCoef Rg (pa.dc.c y • ρ)) ≤ pa.Tρ)
    (hch : ∀ y, Rg.star (pa.dc.c y) = pa.dc.c y)
    (hpad0 : ∀ p ∈ pa.padD.support, ∀ i, Rg.ct (p i) = 0) :
    ((fsProt Rg pa (PP := PP)).idealAtt pp (stOf (stAd pa.st₀ A f F) Mt) w).toOuterMeasure
        {o | ∃ tr, o.1 = some tr ∧
          (fsProt Rg pa (PP := PP)).check pp (stOf (stAd pa.st₀ A f F) Mt) o.2 tr = false} ≤
      ENNReal.ofReal (epsC m r d K) := by
  classical
  set chD := chDOf pa.dc pa.st₀.mi
  have hchD : ∀ ch ∈ chD.support, Rg.star ch.c = ch.c := fun ch h => by
    obtain ⟨ys, rfl⟩ := mem_support_chDOf h
    exact hch (ys 3)
  have hb : ∀ i, 0 ≤ pa.st₀.bound i := fun i => by
    have h3 : cnorm Rg ((stOf (stAd pa.st₀ A f F) Mt).Pm i *ᵥ w.1) ≤ pa.st₀.bound i := by
      have := hw.2.2 i
      rwa [one_mul] at this
    exact (Real.sqrt_nonneg _).trans h3
  have hTz0 : 0 ≤ pa.Tz := (Real.sqrt_nonneg _).trans (hTz (Classical.arbitrary Y))
  have hTρ0 : 0 ≤ pa.Tρ := by
    obtain ⟨ρ, hρ⟩ := pa.psiD.support_nonempty
    exact (Real.sqrt_nonneg _).trans (hTρ ρ hρ (Classical.arbitrary Y))
  rw [show {o : Option (Transcript R κ m r n s k K) × (Fin 4 → Y) |
      ∃ tr, o.1 = some tr ∧
        (fsProt Rg pa (PP := PP)).check pp (stOf (stAd pa.st₀ A f F) Mt) o.2 tr = false} =
      (fun o => o.1.map ((pa.dc.chal pa.st₀.mi o.2), ·)) ⁻¹'
        {o : Option (Chal R q d k N M K pa.st₀.mi × Transcript R κ m r n s k K) |
          ∃ ch tr, o = some (ch, tr) ∧ ¬ verify Rg (stOf (stAd pa.st₀ A f F) Mt) ch tr} by
    ext ⟨o, ys⟩
    cases o with
    | none => simp
    | some tr =>
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Option.map_some, Option.some.injEq,
        Prod.mk.injEq]
      constructor
      · rintro ⟨tr', rfl, h⟩
        refine ⟨_, _, ⟨rfl, rfl⟩, fun hv => ?_⟩
        simp only [fsProt, decide_eq_false_iff_not] at h
        exact h hv
      · rintro ⟨ch, tr', ⟨rfl, rfl⟩, h⟩
        refine ⟨_, rfl, ?_⟩
        simp only [fsProt, decide_eq_false_iff_not]
        exact h]
  refine (idealAtt_preimage Rg pa hR hBo A f F Mt pp w _).trans_le
    (toOuterMeasure_bind_le_of_le _ _ _ _ fun ρ _ => ?_)
  exact attempt_complete Rg (stOf (stAd pa.st₀ A f F) Mt) ⟨w.1, w.2, ρ⟩ pa.hσ pa.hσρ pa.hσi
    pa.padD chD pa.Ms pa.Mz pa.Mρ hw.exact hchD hpad0
    (fun i => ENNReal.one_le_ofReal.mpr (one_le_rejM _ (pa.hσi i)
      (mul_nonneg (Real.sqrt_nonneg _) (hb i)) _))
    (ENNReal.one_le_ofReal.mpr (one_le_rejM _ pa.hσ hTz0 _))
    (ENNReal.one_le_ofReal.mpr (one_le_rejM _ pa.hσρ hTρ0 _))

variable [SampleableType Y] [Inhabited Y] [DecidableEq Y]

/-- **Completeness of the non-interactive LNP22 argument** (`thm:lnp22`, `app:def-nizk`):
Fiat–Shamir with `T` restarts has completeness error at most
`(1 − (1 − Σ_i ε_i)·accB)^T + T·ε_c + C(T,2)·q^{−(d−1)k}`.
- `1 − (1 − Σ_i ε_i)·accB` bounds one attempt's abort probability (`attempt_accept_proj`).
- `ε_c = K·gtail 256 + gtail(md) + gtail(rd)` bounds an accepted transcript failing the check
  (`attempt_complete`).
- `q^{−(d−1)k}` bounds guessing an attempt's first message (`padD_le`).

The hypotheses are those of the interactive theorems, stated over the decoder's outputs, and the
shape of the family on `Setup`'s support. -/
theorem ni_complete [NeZero q] {PP : Type} (setup : ProbComp PP)
    (fam : PP → Stmt R d κ m r n s k N M K → Prop) (γ : ℝ) (hγ : 1 ≤ γ) (T : ℕ)
    (hshape : ∀ pp ∈ support setup, ∀ st, fam pp st → ∃ A f F Mt,
      st = stOf (stAd pa.st₀ A f F) Mt)
    (hR : ∀ y i j l, |pa.dc.Rs pa.st₀.mi y i j l| ≤ 1)
    (hBo : ∀ i, pa.st₀.mi i * d * q ≤ 2 * pa.Bo) (εi : Fin K → ℝ)
    (hproj : ∀ i, ProjectionUpper q ((PMF.uniformOfFintype Y).map fun y => pa.dc.Rs pa.st₀.mi y i)
      (ENNReal.ofReal (εi i)))
    (hT : ∀ pp ∈ support setup, ∀ st (w : (Fin m → R) × (Fin n → R)), fam pp st →
      Rel Rg 1 st w.1 w.2 → ∀ y,
      inorm (liftCoef Rg (pa.dc.c y • w.1)) ≤ pa.Tz)
    (hTρ : ∀ ρ ∈ pa.psiD.support, ∀ y, inorm (liftCoef Rg (pa.dc.c y • ρ)) ≤ pa.Tρ)
    (hch : ∀ y, Rg.star (pa.dc.c y) = pa.dc.c y)
    (hpad0 : ∀ p ∈ pa.padD.support, ∀ i, Rg.ct (p i) = 0)
    (hpad : ∀ s : Fin k → R, (∀ i, Rg.ct (s i) = 0) → pa.padD.map (· + s) = pa.padD) :
    (niArg Rg pa fam γ hγ T).CompletenessError setup
      ((1 - (1 - ∑ i, ENNReal.ofReal (εi i)) * accB pa) ^ T + T * ENNReal.ofReal (epsC m r d K) +
        T.choose 2 * ((q : ℝ≥0∞) ^ ((d - 1) * k))⁻¹) := by
  refine FS.fs_complete_chain (fsProt Rg pa) _ _ _ T setup _ _ _ ?_ ?_ ?_
  · intro pp hpp st w hw
    obtain ⟨A, f, F, Mt, rfl⟩ := hshape pp hpp st hw.1
    exact idealAtt_abort_le Rg pa hR hBo εi hproj A f F Mt pp w hw.2 (hT pp hpp _ w hw.1 hw.2) hTρ
  · intro pp hpp st w hw
    obtain ⟨A, f, F, Mt, rfl⟩ := hshape pp hpp st hw.1
    exact idealAtt_check_le Rg pa hR hBo A f F Mt pp w hw.2 (hT pp hpp _ w hw.1 hw.2) hTρ hch hpad0
  · -- the first message is guessed with probability at most `q^{−(d−1)k}`
    intro pp _ st w _ z
    exact coinD_first_le Rg pa _ (padD_le Rg pa.padD hpad0 hpad) pp st w z

end Complete

end CALLA.LNP22
