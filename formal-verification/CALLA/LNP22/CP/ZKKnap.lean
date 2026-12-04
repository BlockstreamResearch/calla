import CALLA.LNP22.CP.ZKGames

/-! # Hops 5 and 6 of `cp_zk`: the knapsack step and the simulator (plan Revision 5)

- **The hybrid's hiding adversary** `uHide`: the zero-knowledge adversary with the prover of
  `uStrat` (tape: `u_p`, `u_Φ`, the pads, `T` ideal attempts). `uHideAt up uΦ` fixes `u_p`, `u_Φ`.
- **Hop 5** (`zkRed₁`): `cpHideRed`'s reduction for `uHideAt` at `u`'s own `u_p`, `u_Φ`. Its real
  side is the hybrid after hop 4 (`knap₁_true`); its uniform side is `uHide`'s idealized game
  (`knap₁_false`).
- **Hop 6a** (`uHide_ideal_eq_sim`): `uHide`'s idealized game is the simulator's
  (`uStrat_law_eq`). -/

open ENNReal Matrix OracleComp OracleSpec

namespace CALLA.LNP22

section Unif

/-- `unif_rearrange` with a last stage that also reads the first outcome and `t_A`. -/
theorem unif_rearrange₂ {α β A MB : Type} [AddCommGroup α] [Fintype α] [Nonempty α]
    [AddCommGroup β] [Fintype β] [Nonempty β] (P : A → ℝ≥0∞) (Q : A → α → MB → ℝ≥0∞)
    (G : A → α → MB → β → ℝ≥0∞) (xA : A → α) (xB : MB → β) :
    ∑' u1, PMF.uniformOfFintype α u1 * ∑' u2, PMF.uniformOfFintype β u2 *
        ∑' a, P a * ∑' mb, Q a (xA a + u1) mb * G a (xA a + u1) mb (u2 + xB mb) =
      ∑' a, P a * ∑' tA, PMF.uniformOfFintype α tA * ∑' mb, Q a tA mb *
        ∑' tB, PMF.uniformOfFintype β tB * G a tA mb tB := by
  set U1 := PMF.uniformOfFintype α
  set U2 := PMF.uniformOfFintype β
  calc _ = ∑' a, P a * ∑' u1, U1 u1 * ∑' mb, Q a (xA a + u1) mb *
        ∑' u2, U2 u2 * G a (xA a + u1) mb (u2 + xB mb) := by
        simp_rw [← ENNReal.tsum_mul_left]
        calc _ = ∑' u1, ∑' a, ∑' u2, ∑' mb, U1 u1 * (U2 u2 * (P a *
              (Q a (xA a + u1) mb * G a (xA a + u1) mb (u2 + xB mb)))) :=
              tsum_congr fun _ => ENNReal.tsum_comm
          _ = ∑' a, ∑' u1, ∑' u2, ∑' mb, U1 u1 * (U2 u2 * (P a *
              (Q a (xA a + u1) mb * G a (xA a + u1) mb (u2 + xB mb)))) := ENNReal.tsum_comm
          _ = ∑' a, ∑' u1, ∑' mb, ∑' u2, U1 u1 * (U2 u2 * (P a *
              (Q a (xA a + u1) mb * G a (xA a + u1) mb (u2 + xB mb)))) :=
              tsum_congr fun _ => tsum_congr fun _ => ENNReal.tsum_comm
          _ = _ := tsum_congr fun _ => tsum_congr fun _ => tsum_congr fun _ =>
              tsum_congr fun _ => by ring
    _ = _ := by
        refine tsum_congr fun a => congrArg _ ?_
        rw [tsum_unif_shift (xA a) fun tA => ∑' mb, Q a tA mb *
          ∑' u2, U2 u2 * G a tA mb (u2 + xB mb)]
        refine tsum_congr fun tA => congrArg _ (tsum_congr fun mb => congrArg _ ?_)
        simp_rw [add_comm _ (xB mb)]
        exact tsum_unif_shift (xB mb) (G a tA mb)

/-- A uniform vector on `Rows` is four independent uniform blocks. -/
theorem tsum_unif_rows {R : Type} [Fintype R] [Nonempty R] [DecidableEq R] {κ n s k : ℕ}
    (Φ : (Fin κ → R) → (L n s → R) → (Fin k → R) → R → ℝ≥0∞) :
    ∑' u, PMF.uniformOfFintype (Rows κ n s k → R) u * Φ (u ∘ Sum.inl) (u ∘ (Sum.inr ∘ Sum.inl))
        (u ∘ (Sum.inr ∘ Sum.inr ∘ Sum.inl)) (u (Sum.inr (Sum.inr (Sum.inr ())))) =
      ∑' u1, PMF.uniformOfFintype (Fin κ → R) u1 * ∑' u2, PMF.uniformOfFintype (L n s → R) u2 *
        ∑' u3, PMF.uniformOfFintype (Fin k → R) u3 * ∑' u4, PMF.uniformOfFintype R u4 *
          Φ u1 u2 u3 u4 := by
  classical
  refine (tsum_unif_sum (α := Fin κ) (β := L n s ⊕ (Fin k ⊕ Unit))
    (fun u1 w => Φ u1 (w ∘ Sum.inl) (w ∘ (Sum.inr ∘ Sum.inl)) (w (Sum.inr (Sum.inr ()))))).trans
    (tsum_congr fun u1 => congrArg _ ?_)
  refine (tsum_unif_sum (α := L n s) (β := Fin k ⊕ Unit)
    (fun u2 w => Φ u1 u2 (w ∘ Sum.inl) (w (Sum.inr ())))).trans
    (tsum_congr fun u2 => congrArg _ ?_)
  refine (tsum_unif_sum (α := Fin k) (β := Unit) (fun u3 w => Φ u1 u2 u3 (w ()))).trans
    (tsum_congr fun u3 => congrArg _ ?_)
  calc ∑' w : Unit → R, PMF.uniformOfFintype (Unit → R) w * Φ u1 u2 u3 (w ())
      = ∑' t, ((PMF.uniformOfFintype (Unit → R)).map (Equiv.funUnique Unit R)) t *
          Φ u1 u2 u3 t := (tsum_map_mul _ _ _).symm
    _ = _ := by rw [uniform_map_equiv]

end Unif

section Knap

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M : ℕ} (pa : CPParams Y R q d κ m r n s k N M) {PP : Type}
  (keyOf : PP → CALLA.LNP22.PP R κ m r n s k) (Xo : Type) [SampleableType Y]
  [DecidableEq (CPXc Xo R Y d κ m r n s k N M)] [Inhabited Y] [Fintype R] [DecidableEq R]
  [Fintype Y] [Nonempty Y]
  (B : CP.ZKAdv PP (Fin m → R) (Fin n → R) (Stmt R d κ m r n s k N M 0) (Fin κ → R) (L n s → R)
    (CPProof R Y κ m r n s k) (CPX Xo R Y d κ m r n s k N M) Y)

/-- The hybrid's tape without `u_p`, `u_Φ`: the pads and `T` ideal attempts. -/
noncomputable def CPParams.phD (T : ℕ) : PMF ((Fin k → R) × (Fin T → CPCompsI m r d × Y)) :=
  pa.padD.bind fun p => (pmfPi fun _ : Fin T => pa.idealD).map fun h => (p, h)

/-- **The hybrid's prover**: the staged game of `uStrat`. -/
noncomputable def uPrv (T : ℕ) (_pp : PP) (x : Fin m → R) (mu : Fin n → R) (tA : Fin κ → R)
    (tB : L n s → R) (cns : Stmt R d κ m r n s k N M 0)
    (rt : (Fin k → R) × R × (Fin k → R) × (Fin T → CPCompsI m r d × Y)) :
    RO (CPX Xo R Y d κ m r n s k N M) Y (CPProof R Y κ m r n s k) :=
  stagedP Xo cns tA tB (uStrat Rg pa cns x mu tA tB rt)

/-- **The hybrid's hiding adversary**, with the tape `(u_p, u_Φ, p, attempts)`. -/
noncomputable def uHide (T : ℕ) :
    CP.HideAdv PP (Fin m → R) (Fin n → R) (Fin κ → R) (L n s → R)
      (CPX Xo R Y d κ m r n s k N M) Y :=
  (cpArg Rg pa keyOf Xo T).zkHideP (pa.uTapeD T) (uPrv Rg pa Xo T) B

/-- The hybrid's hiding adversary at fixed `u_p`, `u_Φ`, with the tape `(p, attempts)`. -/
noncomputable def uHideAt (T : ℕ) (up : Fin k → R) (uΦ : R) :
    CP.HideAdv PP (Fin m → R) (Fin n → R) (Fin κ → R) (L n s → R)
      (CPX Xo R Y d κ m r n s k N M) Y :=
  (cpArg Rg pa keyOf Xo T).zkHideP (pa.phD T)
    (fun pp x mu tA tB cns ph => uPrv Rg pa Xo T pp x mu tA tB cns (up, uΦ, ph.1, ph.2)) B

/-- **Hop 5's reduction**: `cpHideRed` for `uHideAt` at `u`'s own `u_p`, `u_Φ`. -/
noncomputable def zkRed₁ (S : Matrix (Rows κ n s k) (Fin r) R → ProbComp PP) (T : ℕ)
    (Mt : Matrix (Rows κ n s k) (Fin r) R) (u : Rows κ n s k → R) : PMF Bool :=
  cpHideRed keyOf Xo S (uHideAt Rg pa keyOf Xo B T (u ∘ (Sum.inr ∘ Sum.inr ∘ Sum.inl))
    (u (Sum.inr (Sum.inr (Sum.inr ()))))) Mt u

/-- The proof stage's value of the hybrid's prover at the tape `rt`. -/
noncomputable def uVal (T : ℕ) (pp : PP)
    (rt : (Fin k → R) × R × (Fin k → R) × (Fin T → CPCompsI m r d × Y)) (x : Fin m → R)
    (mu : Fin n → R) (tA : Fin κ → R) (tB : L n s → R) (cns : Stmt R d κ m r n s k N M 0)
    (st : B.S₃) (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache) : ℝ≥0∞ :=
  Pr[= true | (uPrv Rg pa Xo T pp x mu tA tB cns rt >>= fun π => runRO (B.guess st π)).run' c]

omit [Inhabited Y] [DecidableEq R] [Fintype Y] [Nonempty Y] in
/-- `Wf` averaged over uniform commitment masks is `WfU`. -/
theorem Wf_unif (pp : PP)
    (V : (Fin m → R) → (Fin n → R) → (Fin κ → R) → (L n s → R) → Stmt R d κ m r n s k N M 0 →
      B.S₃ → (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache → ℝ≥0∞) :
    ∑' u1, PMF.uniformOfFintype (Fin κ → R) u1 * ∑' u2, PMF.uniformOfFintype (L n s → R) u2 *
        Wf Rg pa keyOf Xo B pp (fun x => (keyOf pp).A *ᵥ x + u1) (fun mu => u2 + Sum.elim mu 0) V =
      WfU Rg pa keyOf Xo B pp V := by
  classical
  unfold Wf WfU
  exact unif_rearrange₂ (fun a => Pr[= a | (runRO (B.chooseA pp)).run ∅])
    (fun a tA b => Pr[= b | (runRO (B.chooseB a.1.2 tA)).run a.2])
    (fun a tA b tB => ∑' c, Pr[= c | (runRO (B.chooseC b.1.2 tB)).run b.2] *
      if CPRh Rg pa (keyOf pp) a.1.1 b.1.1 c.1.1 then V a.1.1 b.1.1 tA tB c.1.1 c.1.2 c.2 else 0)
    (fun a => (keyOf pp).A *ᵥ a.1.1) (fun b => Sum.elim b.1.1 0)

/-- Five nested sums in another order. -/
theorem tsum5_perm {A₁ A₂ A₃ A₄ A₅ : Type} (f : A₁ → A₂ → A₃ → A₄ → A₅ → ℝ≥0∞) :
    ∑' a, ∑' b, ∑' c, ∑' d, ∑' e, f a b c d e = ∑' c, ∑' d, ∑' e, ∑' a, ∑' b, f a b c d e := by
  calc _ = ∑' a, ∑' c, ∑' b, ∑' d, ∑' e, f a b c d e := tsum_congr fun _ => ENNReal.tsum_comm
    _ = ∑' a, ∑' c, ∑' d, ∑' b, ∑' e, f a b c d e :=
        tsum_congr fun _ => tsum_congr fun _ => ENNReal.tsum_comm
    _ = ∑' a, ∑' c, ∑' d, ∑' e, ∑' b, f a b c d e :=
        tsum_congr fun _ => tsum_congr fun _ => tsum_congr fun _ => ENNReal.tsum_comm
    _ = ∑' c, ∑' a, ∑' d, ∑' e, ∑' b, f a b c d e := ENNReal.tsum_comm
    _ = ∑' c, ∑' d, ∑' a, ∑' e, ∑' b, f a b c d e := tsum_congr fun _ => ENNReal.tsum_comm
    _ = _ := tsum_congr fun _ => tsum_congr fun _ => ENNReal.tsum_comm

omit [NeZero d] [Algebra (ZMod q) R] [Inhabited Y] [DecidableEq R] [SampleableType Y] in
/-- Sums against the hybrid's tape, coordinate by coordinate. -/
theorem uTapeD_tsum (T : ℕ)
    (F : (Fin k → R) × R × (Fin k → R) × (Fin T → CPCompsI m r d × Y) → ℝ≥0∞) :
    ∑' rt, pa.uTapeD T rt * F rt = ∑' up, PMF.uniformOfFintype (Fin k → R) up *
      ∑' uΦ, PMF.uniformOfFintype R uΦ * ∑' ph, pa.phD T ph * F (up, uΦ, ph.1, ph.2) := by
  simp only [CPParams.uTapeD, CPParams.phD, tsum_bind_mul, tsum_map_mul]

omit [Inhabited Y] [DecidableEq R] [Fintype Y] [Nonempty Y] in
open Classical in
/-- `WfU` reads its proof stage only on honest outcomes. -/
theorem WfU_congr (pp : PP)
    (V₁ V₂ : (Fin m → R) → (Fin n → R) → (Fin κ → R) → (L n s → R) → Stmt R d κ m r n s k N M 0 →
      B.S₃ → (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache → ℝ≥0∞)
    (h : ∀ x mu tA tB cns st c, CPRh Rg pa (keyOf pp) x mu cns →
      V₁ x mu tA tB cns st c = V₂ x mu tA tB cns st c) :
    WfU Rg pa keyOf Xo B pp V₁ = WfU Rg pa keyOf Xo B pp V₂ := by
  unfold WfU
  refine tsum_congr fun a => congrArg _ (tsum_congr fun tA => congrArg _ (tsum_congr fun b =>
    congrArg _ (tsum_congr fun tB => congrArg _ (tsum_congr fun c => congrArg _ ?_))))
  split_ifs with hR
  · exact h _ _ _ _ _ _ _ hR
  · rfl

/-- **Hop 5, uniform side**: `zkRed₁` on a uniform `u` is the hybrid's idealized game. -/
theorem knap₁_false (T : ℕ) (setup : ProbComp PP)
    (S : Matrix (Rows κ n s k) (Fin r) R → ProbComp PP)
    (hS : FS.lawP setup = (PMF.uniformOfFintype _).bind fun Mt => FS.lawP (S Mt)) :
    mknapGame pa.psiD (zkRed₁ Rg pa keyOf Xo B S T) false true =
      ∑' pp, Pr[= pp | setup] * ∑' rt, pa.uTapeD T rt *
        WfU Rg pa keyOf Xo B pp (uVal Rg pa Xo B T pp rt) := by
  classical
  set U := PMF.uniformOfFintype (Matrix (Rows κ n s k) (Fin r) R)
  have hL : ∀ pp, Pr[= pp | setup] = ∑' Mt, U Mt * Pr[= pp | S Mt] := fun pp => by
    rw [← FS.lawP_apply, hS, PMF.bind_apply]; rfl
  -- one `pp`: the masks `u_A`, `u_B` give `WfU`, and `u_p`, `u_Φ` join the tape
  have key : ∀ pp, ∑' u, PMF.uniformOfFintype (Rows κ n s k → R) u * ∑' ph, pa.phD T ph *
      Wf Rg pa keyOf Xo B pp (fun x => (keyOf pp).A *ᵥ x + u ∘ Sum.inl)
        (fun mu => u ∘ (Sum.inr ∘ Sum.inl) + Sum.elim mu 0)
        (uVal Rg pa Xo B T pp (u ∘ (Sum.inr ∘ Sum.inr ∘ Sum.inl), u (Sum.inr (Sum.inr (Sum.inr ()))),
          ph.1, ph.2)) =
      ∑' rt, pa.uTapeD T rt * WfU Rg pa keyOf Xo B pp (uVal Rg pa Xo B T pp rt) := by
    intro pp
    rw [tsum_unif_rows (fun u1 u2 u3 u4 => ∑' ph, pa.phD T ph *
      Wf Rg pa keyOf Xo B pp (fun x => (keyOf pp).A *ᵥ x + u1) (fun mu => u2 + Sum.elim mu 0)
        (uVal Rg pa Xo B T pp (u3, u4, ph.1, ph.2))), uTapeD_tsum]
    simp_rw [← Wf_unif Rg pa keyOf Xo B pp, ← ENNReal.tsum_mul_left]
    rw [tsum5_perm]
    exact tsum_congr fun _ => tsum_congr fun _ => tsum_congr fun _ => tsum_congr fun _ =>
      tsum_congr fun _ => by ring
  have htd : ∀ up uΦ, (uHideAt Rg pa keyOf Xo B T up uΦ).tapeD = pa.phD T := fun _ _ => rfl
  have hcore : ∀ up uΦ pp ph fA fB,
      Pr[= true | hideCore Xo (uHideAt Rg pa keyOf Xo B T up uΦ) pp ph fA fB] =
        Wf Rg pa keyOf Xo B pp fA fB (uVal Rg pa Xo B T pp (up, uΦ, ph.1, ph.2)) :=
    fun up uΦ pp ph fA fB => hideCore_zkHideP_eq Rg pa keyOf Xo B T (pa.phD T) _ pp ph fA fB
  have swap : ∀ {A₁ A₂ : Type} (f : A₁ → ℝ≥0∞) (g : A₂ → ℝ≥0∞) (Z : A₁ → A₂ → ℝ≥0∞),
      ∑' a, f a * ∑' b, g b * Z a b = ∑' b, g b * ∑' a, f a * Z a b := fun f g Z => by
    simp_rw [← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun _ => tsum_congr fun _ => by ring
  simp only [mknapGame, Bool.false_eq_true, if_false, PMF.bind_apply, zkRed₁, cpHideRed,
    FS.lawP_apply, htd, hcore]
  simp_rw [hL]
  symm
  calc _ = ∑' Mt, U Mt * ∑' pp, Pr[= pp | S Mt] * ∑' rt, pa.uTapeD T rt *
        WfU Rg pa keyOf Xo B pp (uVal Rg pa Xo B T pp rt) := by
        simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun _ => tsum_congr fun _ => by ring_nf
    _ = _ := by
        refine tsum_congr fun Mt => congrArg _ ?_
        refine Eq.trans ?_ (swap _ _ _).symm
        exact tsum_congr fun pp => congrArg _ (key pp).symm

omit [DecidableEq R] in
/-- **Hop 5, real side**: `zkRed₁` on `u = M ρ` is the hybrid after hop 4, whose proof stage is
the hybrid's prover at `u_p = B_p ρ`, `u_Φ = B_Φ ρ` averaged over the pads and ideal attempts. -/
theorem knap₁_true (T : ℕ) (setup : ProbComp PP)
    (S : Matrix (Rows κ n s k) (Fin r) R → ProbComp PP)
    (hS : FS.lawP setup = (PMF.uniformOfFintype _).bind fun Mt => FS.lawP (S Mt))
    (hkey : ∀ Mt, ∀ pp ∈ support (S Mt), keyOf pp = CALLA.LNP22.keyOf (keyOf pp).A Mt) :
    mknapGame pa.psiD (zkRed₁ Rg pa keyOf Xo B S T) true true =
      ∑' ρ, pa.psiD ρ * ∑' pp, Pr[= pp | setup] * Wf Rg pa keyOf Xo B pp
        (fun x => (keyOf pp).A *ᵥ x + (keyOf pp).Aρ *ᵥ ρ)
        (fun mu => (keyOf pp).B *ᵥ ρ + Sum.elim mu 0)
        (fun x mu tA tB cns st c => ∑' ph, pa.phD T ph * uVal Rg pa Xo B T pp
          ((keyOf pp).Bp *ᵥ ρ, (keyOf pp).BΦ ⬝ᵥ ρ, ph.1, ph.2) x mu tA tB cns st c) := by
  classical
  have hL : ∀ pp, Pr[= pp | setup] = ∑' Mt, PMF.uniformOfFintype (Matrix (Rows κ n s k) (Fin r) R)
      Mt * Pr[= pp | S Mt] := fun pp => by
    rw [← FS.lawP_apply, hS, PMF.bind_apply]; rfl
  have htd : ∀ up uΦ, (uHideAt Rg pa keyOf Xo B T up uΦ).tapeD = pa.phD T := fun _ _ => rfl
  have hcore : ∀ up uΦ pp ph fA fB,
      Pr[= true | hideCore Xo (uHideAt Rg pa keyOf Xo B T up uΦ) pp ph fA fB] =
        Wf Rg pa keyOf Xo B pp fA fB (uVal Rg pa Xo B T pp (up, uΦ, ph.1, ph.2)) :=
    fun up uΦ pp ph fA fB => hideCore_zkHideP_eq Rg pa keyOf Xo B T (pa.phD T) _ pp ph fA fB
  simp only [mknapGame, if_true, PMF.bind_apply, PMF.bind_map, Function.comp_apply, zkRed₁,
    cpHideRed, FS.lawP_apply, htd, hcore]
  simp_rw [Wf_mix, hL, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  symm
  calc _ = ∑' ρ, ∑' Mt, ∑' pp, pa.psiD ρ * (PMF.uniformOfFintype (Matrix (Rows κ n s k) (Fin r) R) Mt *
        Pr[= pp | S Mt] * Wf Rg pa keyOf Xo B pp
        (fun x => (keyOf pp).A *ᵥ x + (keyOf pp).Aρ *ᵥ ρ)
        (fun mu => (keyOf pp).B *ᵥ ρ + Sum.elim mu 0)
        (fun x mu tA tB cns st c => ∑' ph, pa.phD T ph * uVal Rg pa Xo B T pp
          ((keyOf pp).Bp *ᵥ ρ, (keyOf pp).BΦ ⬝ᵥ ρ, ph.1, ph.2) x mu tA tB cns st c)) :=
        tsum_congr fun _ => ENNReal.tsum_comm
    _ = _ := by
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun Mt => tsum_congr fun ρ => tsum_congr fun pp => ?_
        by_cases hpp : pp ∈ support (S Mt)
        · have hk := hkey Mt pp hpp
          have e1 : (keyOf pp).Aρ *ᵥ ρ = (Mt *ᵥ ρ) ∘ Sum.inl := by rw [hk]; rfl
          have e2 : (keyOf pp).B *ᵥ ρ = (Mt *ᵥ ρ) ∘ (Sum.inr ∘ Sum.inl) := by rw [hk]; rfl
          have e3 : (keyOf pp).Bp *ᵥ ρ = (Mt *ᵥ ρ) ∘ (Sum.inr ∘ Sum.inr ∘ Sum.inl) := by
            rw [hk]; rfl
          have e4 : (keyOf pp).BΦ ⬝ᵥ ρ = (Mt *ᵥ ρ) (Sum.inr (Sum.inr (Sum.inr ()))) := by
            rw [hk]; rfl
          simp only [e1, e2, e3, e4]
          rw [mul_assoc (PMF.uniformOfFintype (Matrix (Rows κ n s k) (Fin r) R) Mt),
            mul_left_comm (pa.psiD ρ)]
          rfl
        · simp [probOutput_eq_zero_of_not_mem_support hpp]

omit [DecidableEq R] in
/-- **Hop 6a**: the hybrid's idealized game is the simulator's, at every `pp`. -/
theorem uHide_ideal_eq_sim (T : ℕ)
    (hpad : ∀ s : Fin k → R, (∀ i, Rg.ct (s i) = 0) → pa.padD.map (· + s) = pa.padD) (pp : PP) :
    ∑' rt, pa.uTapeD T rt * WfU Rg pa keyOf Xo B pp (uVal Rg pa Xo B T pp rt) =
      ∑' st, pa.simTapeD T st * WfU Rg pa keyOf Xo B pp (fun _ _ tA tB cns st₃ c =>
        Pr[= true | ((cpSim Rg pa (PP := PP) Xo T).simP pp (tA, tB, cns) st >>=
          fun π => runRO (B.guess st₃ π)).run' c]) := by
  rw [WfU_mix, WfU_mix]
  refine WfU_congr Rg pa keyOf Xo B pp _ _ fun x mu tA tB cns st₃ c hR => ?_
  simp only [uVal, uPrv]
  rw [stagedP_mix Xo c cns tA tB (pa.uTapeD T) (uStrat Rg pa cns x mu tA tB)]
  refine Eq.trans ?_ (stagedP_mix Xo c cns tA tB (pa.simTapeD T)
    (fun st => ⟨st.tp, fun _ => st.ph, simOut Rg pa cns tA tB st⟩)
    (fun π => runRO (B.guess st₃ π))).symm
  congr 1
  funext y₀ y₁
  exact uStrat_law_eq Rg pa cns x mu tA tB hR.2.1.exact hpad T y₀ y₁

end Knap

end CALLA.LNP22
