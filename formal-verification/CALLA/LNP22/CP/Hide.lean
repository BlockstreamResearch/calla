import CALLA.LNP22.CP.Complete
import CALLA.LNP22.MLWE
import CALLA.FS.Tree

/-! # Hiding of the commit-then-prove LNP22's commitment (`app:def-commitments`)

`cp_hide`: the hiding advantage of `cm = (t_A, t_B)` (`CP.CPArg.hideAdv`, the paper's `Adv_MLWE`
in `thm:lookup` and `thm:ca-protocol`) is the module knapsack advantage of `cpHideRed` on the rows
`M = [A_ρ; B; B_p; B_Φ]`, for a `Setup` that draws `M` uniformly first.

- **The reduction** (`cpHideRed`): on `(M, u)`, the rest of `Setup` and the adversary's tape, then
  the adversary with `t_A = A x + u_{A_ρ}` and `t_B = u_B + (m, 0)`.
- **Real** (`u = M ρ`, `ρ ← psiD`): `t_A = A x + A_ρ ρ` and `t_B = B ρ + (m, 0)`, the commitment.
- **Uniform** (`u` uniform): `t_A` and `t_B` are uniform, whatever `x` and `m`, as in the hiding
  game's ideal side (`hideCore_unif`). -/

open ENNReal Matrix OracleComp OracleSpec

namespace CALLA.LNP22

section Unif

theorem probOutput_uniformSample_eq {α : Type} [Fintype α] [Nonempty α] [SampleableType α]
    (a : α) : Pr[= a | ($ᵗ α : ProbComp α)] = PMF.uniformOfFintype α a := by
  rw [probOutput_uniformSample, PMF.uniformOfFintype_apply]

/-- **A uniform vector on `α ⊕ β`** is a pair of independent uniform vectors. -/
theorem tsum_unif_sum {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [Nonempty γ] (Φ : (α → γ) → (β → γ) → ℝ≥0∞) :
    ∑' u : α ⊕ β → γ, PMF.uniformOfFintype (α ⊕ β → γ) u * Φ (u ∘ Sum.inl) (u ∘ Sum.inr) =
      ∑' a, PMF.uniformOfFintype (α → γ) a * ∑' b, PMF.uniformOfFintype (β → γ) b * Φ a b := by
  calc _ = ∑' v, ((PMF.uniformOfFintype (α ⊕ β → γ)).map
          (Equiv.sumArrowEquivProdArrow α β γ)) v * Φ v.1 v.2 :=
        (tsum_map_mul _ _ fun v : (α → γ) × (β → γ) => Φ v.1 v.2).symm
    _ = ∑' v, PMF.uniformOfFintype ((α → γ) × (β → γ)) v * Φ v.1 v.2 := by
        rw [uniform_map_equiv]
    _ = ∑' v, ((PMF.uniformOfFintype (α → γ)).bind fun a =>
          (PMF.uniformOfFintype (β → γ)).map (a, ·)) v * Φ v.1 v.2 := by rw [uniform_prod]
    _ = _ := by
        rw [tsum_bind_mul_eq]
        simp_rw [tsum_map_mul]

/-- **A uniform vector shifted is uniform.** -/
theorem tsum_unif_shift {α : Type} [AddCommGroup α] [Fintype α] [Nonempty α] (c : α)
    (H : α → ℝ≥0∞) :
    ∑' u, PMF.uniformOfFintype α u * H (c + u) = ∑' t, PMF.uniformOfFintype α t * H t := by
  simp only [PMF.uniformOfFintype_apply]
  exact (Equiv.addLeft c).tsum_eq fun t => (Fintype.card α : ℝ≥0∞)⁻¹ * H t

/-- **Uniform shifts in a two-stage run**: averaging the run with commitments `x_A(a) + u₁` and
`u₂ + x_B(mb)` over uniform `u₁`, `u₂` drawn first is averaging it over uniform commitments drawn
when used. -/
theorem unif_rearrange {α β A MB : Type} [AddCommGroup α] [Fintype α] [Nonempty α]
    [AddCommGroup β] [Fintype β] [Nonempty β] (P : A → ℝ≥0∞) (Q : A → α → MB → ℝ≥0∞)
    (G : MB → β → ℝ≥0∞) (xA : A → α) (xB : MB → β) :
    ∑' u1, PMF.uniformOfFintype α u1 * ∑' u2, PMF.uniformOfFintype β u2 *
        ∑' a, P a * ∑' mb, Q a (xA a + u1) mb * G mb (u2 + xB mb) =
      ∑' a, P a * ∑' tA, PMF.uniformOfFintype α tA * ∑' mb, Q a tA mb *
        ∑' tB, PMF.uniformOfFintype β tB * G mb tB := by
  set U1 := PMF.uniformOfFintype α
  set U2 := PMF.uniformOfFintype β
  calc _ = ∑' a, P a * ∑' u1, U1 u1 * ∑' mb, Q a (xA a + u1) mb *
        ∑' u2, U2 u2 * G mb (u2 + xB mb) := by
        simp_rw [← ENNReal.tsum_mul_left]
        calc _ = ∑' u1, ∑' a, ∑' u2, ∑' mb, U1 u1 * (U2 u2 * (P a *
              (Q a (xA a + u1) mb * G mb (u2 + xB mb)))) :=
              tsum_congr fun _ => ENNReal.tsum_comm
          _ = ∑' a, ∑' u1, ∑' u2, ∑' mb, U1 u1 * (U2 u2 * (P a *
              (Q a (xA a + u1) mb * G mb (u2 + xB mb)))) := ENNReal.tsum_comm
          _ = ∑' a, ∑' u1, ∑' mb, ∑' u2, U1 u1 * (U2 u2 * (P a *
              (Q a (xA a + u1) mb * G mb (u2 + xB mb)))) :=
              tsum_congr fun _ => tsum_congr fun _ => ENNReal.tsum_comm
          _ = _ := tsum_congr fun _ => tsum_congr fun _ => tsum_congr fun _ =>
              tsum_congr fun _ => by ring
    _ = _ := by
        refine tsum_congr fun a => congrArg _ ?_
        rw [tsum_unif_shift (xA a) fun tA => ∑' mb, Q a tA mb * ∑' u2, U2 u2 * G mb (u2 + xB mb)]
        refine tsum_congr fun tA => congrArg _ (tsum_congr fun mb => congrArg _ ?_)
        simp_rw [add_comm _ (xB mb)]
        exact tsum_unif_shift (xB mb) (G mb)

/-- Four nested sums in another order. -/
theorem tsum4_swap {A B C D : Type} (f : A → B → C → D → ℝ≥0∞) :
    ∑' a, ∑' b, ∑' c, ∑' d, f a b c d = ∑' d, ∑' a, ∑' c, ∑' b, f a b c d := by
  calc _ = ∑' a, ∑' b, ∑' d, ∑' c, f a b c d :=
        tsum_congr fun _ => tsum_congr fun _ => ENNReal.tsum_comm
    _ = ∑' a, ∑' d, ∑' b, ∑' c, f a b c d := tsum_congr fun _ => ENNReal.tsum_comm
    _ = ∑' d, ∑' a, ∑' b, ∑' c, f a b c d := ENNReal.tsum_comm
    _ = _ := tsum_congr fun _ => tsum_congr fun _ => ENNReal.tsum_comm

/-- Three nested sums in reverse order. -/
theorem tsum3_rev {A B C : Type} (f : A → B → C → ℝ≥0∞) :
    ∑' a, ∑' b, ∑' c, f a b c = ∑' c, ∑' b, ∑' a, f a b c := by
  calc _ = ∑' a, ∑' c, ∑' b, f a b c := tsum_congr fun _ => ENNReal.tsum_comm
    _ = ∑' c, ∑' a, ∑' b, f a b c := ENNReal.tsum_comm
    _ = _ := tsum_congr fun _ => ENNReal.tsum_comm

end Unif

section Hide

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M : ℕ} (pa : CPParams Y R q d κ m r n s k N M) {PP : Type}
  (keyOf : PP → CALLA.LNP22.PP R κ m r n s k) (Xo : Type) [SampleableType Y] [Inhabited Y]
  [DecidableEq (CPXc Xo R Y d κ m r n s k N M)]

/-- The hiding adversary's run at `pp` and its tape, with the commitments `t_A = fA x` and
`t_B = fB m`. -/
noncomputable def hideCore
    (B : CP.HideAdv PP (Fin m → R) (Fin n → R) (Fin κ → R) (L n s → R)
      (CPX Xo R Y d κ m r n s k N M) Y)
    (pp : PP) (rt : B.RT) (fA : (Fin m → R) → Fin κ → R) (fB : (Fin n → R) → L n s → R) :
    ProbComp Bool :=
  game (do
    let a ← B.chooseA pp rt
    let mb ← B.chooseB a.2 (fA a.1)
    B.guess mb.2 (fB mb.1))

/-- The hiding adversary's run with uniform commitments drawn when used. -/
noncomputable def idealCore [SampleableType (Fin κ → R)] [SampleableType (L n s → R)]
    (B : CP.HideAdv PP (Fin m → R) (Fin n → R) (Fin κ → R) (L n s → R)
      (CPX Xo R Y d κ m r n s k N M) Y)
    (pp : PP) (rt : B.RT) : ProbComp Bool :=
  game (do
    let a ← B.chooseA pp rt
    let tA ← (liftM ($ᵗ (Fin κ → R)) : RO (CPX Xo R Y d κ m r n s k N M) Y (Fin κ → R))
    let mb ← B.chooseB a.2 tA
    let tB ← (liftM ($ᵗ (L n s → R)) : RO (CPX Xo R Y d κ m r n s k N M) Y (L n s → R))
    B.guess mb.2 tB)

omit [SampleableType Y] [DecidableEq (CPXc Xo R Y d κ m r n s k N M)] in
theorem hideGame_false_eq [Fintype R] [SampleableType (Fin κ → R)] [SampleableType (L n s → R)]
    (T : ℕ) (setup : ProbComp PP)
    (B : CP.HideAdv PP (Fin m → R) (Fin n → R) (Fin κ → R) (L n s → R)
      (CPX Xo R Y d κ m r n s k N M) Y)
    (t : CPTape R d m r k pa.Bo T) (rt : B.RT) :
    Pr[= true | (cpArg Rg pa keyOf Xo T).hideGame setup B false (t, rt)] =
      ∑' pp, Pr[= pp | setup] * Pr[= true | hideCore Xo B pp rt
        (fun x => (keyOf pp).A *ᵥ x + (keyOf pp).Aρ *ᵥ t.ρ)
        (fun mu => (keyOf pp).B *ᵥ t.ρ + Sum.elim mu 0)] := by
  simp only [CP.CPArg.hideGame, game, hideCore, cpArg, Bool.false_eq_true, if_false, pure_bind]
  rw [StateT.run'_eq, StateT.run_bind,
    show StateT.run (liftM setup : RO (CPX Xo R Y d κ m r n s k N M) Y PP) ∅ =
      setup >>= fun pp => pure (pp, ∅) from rfl]
  simp only [bind_assoc, pure_bind, map_bind]
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun pp => congrArg _ ?_
  simp only [StateT.run'_eq, StateT.run_bind, map_bind]

omit [SampleableType Y] [DecidableEq (CPXc Xo R Y d κ m r n s k N M)] in
theorem hideGame_true_eq [Fintype R] [SampleableType (Fin κ → R)] [SampleableType (L n s → R)]
    (T : ℕ) (setup : ProbComp PP)
    (B : CP.HideAdv PP (Fin m → R) (Fin n → R) (Fin κ → R) (L n s → R)
      (CPX Xo R Y d κ m r n s k N M) Y)
    (t : CPTape R d m r k pa.Bo T) (rt : B.RT) :
    Pr[= true | (cpArg Rg pa keyOf Xo T).hideGame setup B true (t, rt)] =
      ∑' pp, Pr[= pp | setup] * Pr[= true | idealCore Xo B pp rt] := by
  simp only [CP.CPArg.hideGame, game, idealCore, if_true]
  rw [StateT.run'_eq, StateT.run_bind,
    show StateT.run (liftM setup : RO (CPX Xo R Y d κ m r n s k N M) Y PP) ∅ =
      setup >>= fun pp => pure (pp, ∅) from rfl]
  simp only [bind_assoc, pure_bind, map_bind]
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun pp => congrArg _ ?_
  simp only [StateT.run'_eq, StateT.run_bind, map_bind]

omit [NeZero d] [SampleableType Y] [Inhabited Y] [DecidableEq (CPXc Xo R Y d κ m r n s k N M)] in
theorem hideCore_eq
    (B : CP.HideAdv PP (Fin m → R) (Fin n → R) (Fin κ → R) (L n s → R)
      (CPX Xo R Y d κ m r n s k N M) Y)
    (pp : PP) (rt : B.RT) (fA : (Fin m → R) → Fin κ → R) (fB : (Fin n → R) → L n s → R) :
    Pr[= true | hideCore Xo B pp rt fA fB] =
      ∑' a, Pr[= a | (B.chooseA pp rt).run ∅] *
        ∑' mb, Pr[= mb | (B.chooseB a.1.2 (fA a.1.1)).run a.2] *
          Pr[= true | (B.guess mb.1.2 (fB mb.1.1)).run' mb.2] := by
  simp only [hideCore, game, StateT.run'_eq, StateT.run_bind, map_bind]
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun a => congrArg _ ?_
  rw [probOutput_bind_eq_tsum]

omit [NeZero d] [SampleableType Y] [Inhabited Y] [DecidableEq (CPXc Xo R Y d κ m r n s k N M)] in
theorem idealCore_eq [SampleableType (Fin κ → R)] [SampleableType (L n s → R)]
    (B : CP.HideAdv PP (Fin m → R) (Fin n → R) (Fin κ → R) (L n s → R)
      (CPX Xo R Y d κ m r n s k N M) Y)
    (pp : PP) (rt : B.RT) :
    Pr[= true | idealCore Xo B pp rt] =
      ∑' a, Pr[= a | (B.chooseA pp rt).run ∅] *
        ∑' tA, Pr[= tA | ($ᵗ (Fin κ → R) : ProbComp _)] *
          ∑' mb, Pr[= mb | (B.chooseB a.1.2 tA).run a.2] *
            ∑' tB, Pr[= tB | ($ᵗ (L n s → R) : ProbComp _)] *
              Pr[= true | (B.guess mb.1.2 tB).run' mb.2] := by
  simp only [idealCore, game, StateT.run'_eq, StateT.run_bind, map_bind]
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun a => congrArg _ ?_
  rw [show StateT.run (liftM ($ᵗ (Fin κ → R)) : RO (CPX Xo R Y d κ m r n s k N M) Y _) a.2 =
    ($ᵗ (Fin κ → R)) >>= fun tA => pure (tA, a.2) from rfl]
  simp only [bind_assoc, pure_bind]
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun tA => congrArg _ ?_
  rw [probOutput_bind_eq_tsum]
  refine tsum_congr fun mb => congrArg _ ?_
  rw [show StateT.run (liftM ($ᵗ (L n s → R)) : RO (CPX Xo R Y d κ m r n s k N M) Y _) mb.2 =
    ($ᵗ (L n s → R)) >>= fun tB => pure (tB, mb.2) from rfl]
  rw [bind_assoc]
  simp only [pure_bind]
  rw [probOutput_bind_eq_tsum]

omit [NeZero d] [SampleableType Y] [Inhabited Y] [DecidableEq (CPXc Xo R Y d κ m r n s k N M)] in
theorem hideCore_unif [Fintype R] [DecidableEq R] [SampleableType (Fin κ → R)]
    [SampleableType (L n s → R)]
    (B : CP.HideAdv PP (Fin m → R) (Fin n → R) (Fin κ → R) (L n s → R)
      (CPX Xo R Y d κ m r n s k N M) Y)
    (pp : PP) (rt : B.RT) :
    ∑' u, PMF.uniformOfFintype (Rows κ n s k → R) u *
        Pr[= true | hideCore Xo B pp rt (fun x => (keyOf pp).A *ᵥ x + u ∘ Sum.inl)
          (fun mu => u ∘ (Sum.inr ∘ Sum.inl) + Sum.elim mu 0)] =
      Pr[= true | idealCore Xo B pp rt] := by
  classical
  have hsplit : ∀ Φ : (Fin κ → R) → (L n s → R) → ℝ≥0∞,
      ∑' u, PMF.uniformOfFintype (Rows κ n s k → R) u * Φ (u ∘ Sum.inl) (u ∘ (Sum.inr ∘ Sum.inl)) =
        ∑' u1, PMF.uniformOfFintype (Fin κ → R) u1 *
          ∑' u2, PMF.uniformOfFintype (L n s → R) u2 * Φ u1 u2 := fun Φ => by
    refine (tsum_unif_sum (α := Fin κ) (β := L n s ⊕ (Fin k ⊕ Unit))
      (fun u1 w => Φ u1 (w ∘ Sum.inl))).trans (tsum_congr fun u1 => congrArg _ ?_)
    refine (tsum_unif_sum (α := L n s) (β := Fin k ⊕ Unit)
      (fun u2 (_ : Fin k ⊕ Unit → R) => Φ u1 u2)).trans (tsum_congr fun u2 => congrArg _ ?_)
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simp_rw [hideCore_eq, idealCore_eq, probOutput_uniformSample_eq]
  refine (hsplit fun u1 u2 => ∑' a, Pr[= a | (B.chooseA pp rt).run ∅] *
    ∑' mb, Pr[= mb | (B.chooseB a.1.2 ((keyOf pp).A *ᵥ a.1.1 + u1)).run a.2] *
      Pr[= true | (B.guess mb.1.2 (u2 + Sum.elim mb.1.1 0)).run' mb.2]).trans ?_
  exact unif_rearrange (fun a => Pr[= a | (B.chooseA pp rt).run ∅])
    (fun a tA mb => Pr[= mb | (B.chooseB a.1.2 tA).run a.2])
    (fun mb tB => Pr[= true | (B.guess mb.1.2 tB).run' mb.2])
    (fun a => (keyOf pp).A *ᵥ a.1.1) (fun mb => Sum.elim mb.1.1 0)

variable [Fintype R] [DecidableEq R]

/-- **The reduction to the module knapsack game** on the rows `M`: the rest of `Setup` (`S M`), the
adversary's tape, and its run with `t_A = A x + u_{A_ρ}`, `t_B = u_B + (m, 0)`. -/
noncomputable def cpHideRed (S : Matrix (Rows κ n s k) (Fin r) R → ProbComp PP)
    (B : CP.HideAdv PP (Fin m → R) (Fin n → R) (Fin κ → R) (L n s → R)
      (CPX Xo R Y d κ m r n s k N M) Y)
    (Mt : Matrix (Rows κ n s k) (Fin r) R) (u : Rows κ n s k → R) : PMF Bool :=
  (FS.lawP (S Mt)).bind fun pp => B.tapeD.bind fun rt =>
    FS.lawP (hideCore Xo B pp rt (fun x => (keyOf pp).A *ᵥ x + u ∘ Sum.inl)
      (fun mu => u ∘ (Sum.inr ∘ Sum.inl) + Sum.elim mu 0))

omit [SampleableType Y] [DecidableEq (CPXc Xo R Y d κ m r n s k N M)] in
/-- **Hiding of the commit-then-prove LNP22** (`app:def-commitments`): for a `Setup` that draws the
rows `M = [A_ρ; B; B_p; B_Φ]` uniformly first (`hS`, `hkey`), the hiding advantage is the module
knapsack advantage of `cpHideRed` (at most `Adv^MLWE + ε_B`, `mknapAdv_le_mlweAdv`). -/
theorem cp_hide [SampleableType (Fin κ → R)] [SampleableType (L n s → R)] (T : ℕ)
    (setup : ProbComp PP) (S : Matrix (Rows κ n s k) (Fin r) R → ProbComp PP)
    (hS : FS.lawP setup = (PMF.uniformOfFintype _).bind fun Mt => FS.lawP (S Mt))
    (hkey : ∀ Mt, ∀ pp ∈ support (S Mt), keyOf pp = CALLA.LNP22.keyOf (keyOf pp).A Mt)
    (B : CP.HideAdv PP (Fin m → R) (Fin n → R) (Fin κ → R) (L n s → R)
      (CPX Xo R Y d κ m r n s k N M) Y) :
    (cpArg Rg pa keyOf Xo T).hideAdv setup B = mknapAdv pa.psiD (cpHideRed keyOf Xo S B) := by
  classical
  set U := PMF.uniformOfFintype (Matrix (Rows κ n s k) (Fin r) R) with hU
  -- the tapes: only `ρ` and the adversary's tape matter
  have htapes : ∀ F : CPTape R d m r k pa.Bo T × B.RT → ℝ≥0∞,
      (∀ t t' rt, t.ρ = t'.ρ → F (t, rt) = F (t', rt)) →
      ∑' tr, ((cpArg Rg pa keyOf Xo T).tapeD.bind fun t => B.tapeD.map (t, ·)) tr * F tr =
        ∑' ρ, pa.psiD ρ * ∑' rt, B.tapeD rt * F (⟨ρ, 0, fun _ => default⟩, rt) := by
    intro F hF
    rw [tsum_bind_mul_eq]
    simp_rw [tsum_map_mul]
    simp only [cpArg, CPParams.tapeD]
    rw [tsum_bind_mul_eq]
    refine tsum_congr fun ρ => congrArg _ ?_
    rw [tsum_bind_mul_eq]
    simp_rw [tsum_map_mul]
    calc _ = ∑' p, pa.padD p * ∑' a, (pmfPi fun _ : Fin T => pa.comps Rg) a *
          ∑' rt, B.tapeD rt * F (⟨ρ, 0, fun _ => default⟩, rt) :=
          tsum_congr fun p => congrArg _ (tsum_congr fun a => congrArg _ (tsum_congr fun rt =>
            congrArg _ (hF ⟨ρ, p, a⟩ ⟨ρ, 0, fun _ => default⟩ rt rfl)))
      _ = _ := by simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hL : ∀ pp, Pr[= pp | setup] = ∑' Mt, U Mt * FS.lawP (S Mt) pp := fun pp => by
    rw [← FS.lawP_apply, hS, PMF.bind_apply]
  have hreal : mixPr ((cpArg Rg pa keyOf Xo T).tapeD.bind fun t => B.tapeD.map (t, ·))
      ((cpArg Rg pa keyOf Xo T).hideGame setup B false) true =
        mknapGame pa.psiD (cpHideRed keyOf Xo S B) true true := by
    have hF : ∀ (t t' : CPTape R d m r k pa.Bo T) rt, t.ρ = t'.ρ →
        Pr[= true | (cpArg Rg pa keyOf Xo T).hideGame setup B false (t, rt)] =
          Pr[= true | (cpArg Rg pa keyOf Xo T).hideGame setup B false (t', rt)] := by
      intro t t' rt h
      rw [hideGame_false_eq, hideGame_false_eq, h]
    unfold mixPr
    rw [htapes _ hF]
    simp_rw [hideGame_false_eq, hL, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    rw [tsum4_swap]
    simp only [mknapGame, if_true, PMF.bind_apply, PMF.bind_map, Function.comp_def, cpHideRed,
      FS.lawP_apply]
    simp_rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun Mt => tsum_congr fun ρ => tsum_congr fun pp => tsum_congr fun rt => ?_
    by_cases hpp : pp ∈ support (S Mt)
    · have hk := hkey Mt pp hpp
      have e1 : (keyOf pp).Aρ *ᵥ ρ = (Mt *ᵥ ρ) ∘ Sum.inl := by rw [hk]; rfl
      have e2 : (keyOf pp).B *ᵥ ρ = (Mt *ᵥ ρ) ∘ (Sum.inr ∘ Sum.inl) := by rw [hk]; rfl
      simp only [e1, e2, hU, Function.comp_def]
      ring
    · simp [probOutput_eq_zero_of_not_mem_support hpp]
  have hideal : mixPr ((cpArg Rg pa keyOf Xo T).tapeD.bind fun t => B.tapeD.map (t, ·))
      ((cpArg Rg pa keyOf Xo T).hideGame setup B true) true =
        mknapGame pa.psiD (cpHideRed keyOf Xo S B) false true := by
    have hF : ∀ (t t' : CPTape R d m r k pa.Bo T) rt, t.ρ = t'.ρ →
        Pr[= true | (cpArg Rg pa keyOf Xo T).hideGame setup B true (t, rt)] =
          Pr[= true | (cpArg Rg pa keyOf Xo T).hideGame setup B true (t', rt)] := by
      intro t t' rt _
      rw [hideGame_true_eq, hideGame_true_eq]
    unfold mixPr
    rw [htapes _ hF]
    simp_rw [hideGame_true_eq]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    simp only [mknapGame, Bool.false_eq_true, if_false, PMF.bind_apply, cpHideRed,
      FS.lawP_apply]
    have hR : ∀ Mt, ∑' u, PMF.uniformOfFintype (Rows κ n s k → R) u * ∑' pp, Pr[= pp | S Mt] *
        ∑' rt, B.tapeD rt * Pr[= true | hideCore Xo B pp rt
          (fun x => (keyOf pp).A *ᵥ x + u ∘ Sum.inl)
          (fun mu => u ∘ (Sum.inr ∘ Sum.inl) + Sum.elim mu 0)] =
        ∑' pp, Pr[= pp | S Mt] * ∑' rt, B.tapeD rt * Pr[= true | idealCore Xo B pp rt] := by
      intro Mt
      simp_rw [← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun pp => ?_
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun rt => ?_
      rw [← hideCore_unif, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun u => by ring
    symm
    refine (tsum_congr fun Mt => congrArg (U Mt * ·) (hR Mt)).trans ?_
    simp_rw [hL, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, FS.lawP_apply]
    rw [tsum3_rev]
    exact tsum_congr fun _ => tsum_congr fun _ => tsum_congr fun _ => by ring
  rw [CP.CPArg.hideAdv, hreal, hideal, mknapAdv, tvDist_bool]

omit [SampleableType Y] [DecidableEq (CPXc Xo R Y d κ m r n s k N M)] in
/-- **Hiding under `MLWE`**: `Adv^hide ≤ Adv^MLWE(mlweRed e (cpHideRed …)) + ε_B`, with `e` placing
`MLWE`'s columns. -/
theorem cp_hide_mlwe [SampleableType (Fin κ → R)] [SampleableType (L n s → R)] (T : ℕ)
    (setup : ProbComp PP) (S : Matrix (Rows κ n s k) (Fin r) R → ProbComp PP)
    (hS : FS.lawP setup = (PMF.uniformOfFintype _).bind fun Mt => FS.lawP (S Mt))
    (hkey : ∀ Mt, ∀ pp ∈ support (S Mt), keyOf pp = CALLA.LNP22.keyOf (keyOf pp).A Mt)
    (B : CP.HideAdv PP (Fin m → R) (Fin n → R) (Fin κ → R) (L n s → R)
      (CPX Xo R Y d κ m r n s k N M) Y) {l : ℕ} (e : Fin l ⊕ Rows κ n s k ≃ Fin r) :
    (cpArg Rg pa keyOf Xo T).hideAdv setup B ≤
      mlweAdv (pa.psiD.map (· ∘ e)) (mlweRed e (cpHideRed keyOf Xo S B)) + epsB R e := by
  rw [cp_hide Rg pa keyOf Xo T setup S hS hkey B]
  exact mknapAdv_le_mlweAdv e pa.psiD _

end Hide

end CALLA.LNP22
