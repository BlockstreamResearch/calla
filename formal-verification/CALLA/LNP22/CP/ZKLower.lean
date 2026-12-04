import CALLA.LNP22.CP.ZKOracle

/-! # Hops 1–3 of `cp_zk` at one outcome (plan Revision 6)

The honest prover queries `H` at the points of `t_p` (round 0) and `p̂` (round 1), which are the
staged game's (`cpPre0_eq`, `cpPre1_eq`), then runs the attempts. From the cache `c` left by the
choices, its value is the staged one up to
- the pads whose `t_p` is among `c`'s non-outer points (`badPad_le`: `|N|·q^{−(d−1)k}`), where an
  attempt's round-2 point might be cached;
- `loop_le`'s `C(T,2)·collYAt + T·Q₂·gmaxAt` on the other pads (`prove_le`). -/

open ENNReal Matrix OracleComp OracleSpec

namespace CALLA.LNP22

section Points

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M : ℕ} (pa : CPParams Y R q d κ m r n s k N M) (Xo : Type) [Inhabited Y]
  (key : CALLA.LNP22.PP R κ m r n s k) (f : Fin N → Quad (Wu m n) R) (F : Fin M → Quad (Wu m n) R)
  (w : (Fin m → R) × (Fin n → R)) {T₀ : ℕ} (t : CPTape R d m r k pa.Bo T₀)

/-- `t_p` of a hash input's messages, if it is LNP22's. -/
def tpOfPt (z : CPX Xo R Y d κ m r n s k N M) : Option (Fin k → R) :=
  match z.2.1 with
  | Sum.inr cn => some cn.2.1.2.2
  | Sum.inl _ => none

omit [Inhabited Y] in
/-- **The prover's round-0 point is the staged game's.** -/
theorem cpPre0_eq (a : CPComps R d m r pa.Bo) (ys : Fin 3 → Y) :
    cpPre Rg pa Xo (stK pa.st₀ key f F) w (t.coin a) 0 ys =
      stP0 Xo (stK pa.st₀ key f F) (tAOf key w t.ρ) (tBOf key w t.ρ) (key.Bp *ᵥ t.ρ + t.p) := by
  have hb : FS.before (0 : Fin 3) ys = fun _ => none := by
    funext j
    simp [FS.before]
  simp [cpPre, stP0, cpfx, prove, msg1, com, longMsg, placeY_eq_zero, witOf, coinsOf,
    CPTape.coin, stK, tAOf, tBOf, hb]

/-- **The prover's round-1 point is the staged game's**, with `p̂ = p + s`. -/
theorem cpPre1_eq (a : CPComps R d m r pa.Bo) (y₀ y₁ y₂ : Y) :
    cpPre Rg pa Xo (stK pa.st₀ key f F) w (t.coin a) 1 ![y₀, y₁, y₂] =
      stP1 Xo (stK pa.st₀ key f F) (tAOf key w t.ρ) (tBOf key w t.ρ) (key.Bp *ᵥ t.ρ + t.p)
        (t.p + s0 Rg pa (stK pa.st₀ key f F) w.1 w.2 y₀) y₀ := by
  set ch := chal3 pa.dc (stK pa.st₀ key f F).mi ![y₀, y₁, y₂]
  set tr := prove Rg (stK pa.st₀ key f F) (witOf w (t.coin a)) (coinsOf Rg (t.coin a)) ch
  have htA : tr.tA = tAOf key w t.ρ := by
    simp [tr, prove, msg1, com, longMsg, witOf, CPTape.coin, stK, tAOf]
  have htB : tr.tB = tBOf key w t.ρ := by
    simp [tr, prove, msg1, com, longMsg, placeY_eq_zero, witOf, CPTape.coin, stK, tBOf]
  have htp : tr.tp = key.Bp *ᵥ t.ρ + t.p := by
    simp [tr, prove, msg1, witOf, coinsOf, CPTape.coin, stK]
  have hphat : tr.phat = t.p + s0 Rg pa (stK pa.st₀ key f F) w.1 w.2 y₀ := by
    show msg3 Rg _ (witOf w (t.coin a)) (coinsOf Rg (t.coin a)) ch.Ri ch.ψ = _
    rw [msg3_eq_add_sOf Rg _ _ _ ch default]
    exact congrArg (t.p + ·) (sOf_congr Rg _ w.1 w.2 ch _ default default rfl)
  have hc : cpfx 1 tr = ((tAOf key w t.ρ, tBOf key w t.ρ, key.Bp *ᵥ t.ρ + t.p),
      some (t.p + s0 Rg pa (stK pa.st₀ key f F) w.1 w.2 y₀, none)) := by
    simp only [cpfx]
    rw [htA, htB, htp, hphat]
    rfl
  have hb : FS.before (1 : Fin 3) ![y₀, y₁, y₂] = FS.before 1 ![y₀, default, default] := by
    funext j
    fin_cases j <;> simp [FS.before]
  simp only [cpPre, stP1]
  rw [hc, hb]

end Points

section Outcome

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M : ℕ} (pa : CPParams Y R q d κ m r n s k N M) (Xo : Type) [Inhabited Y]
  [SampleableType Y] [DecidableEq (CPXc Xo R Y d κ m r n s k N M)]
  (key : CALLA.LNP22.PP R κ m r n s k) (f : Fin N → Quad (Wu m n) R) (F : Fin M → Quad (Wu m n) R)
  (w : (Fin m → R) × (Fin n → R))

/-- **The honest prover's value through its first two rounds.** -/
theorem cpProve_val {T : ℕ} (t : CPTape R d m r k pa.Bo T)
    (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (kc : CPProof R Y κ m r n s k → RO (CPX Xo R Y d κ m r n s k N M) Y Bool) :
    Pr[= true | (runRO (cpProve Rg pa Xo (stK pa.st₀ key f F) w t) >>= kc).run' c] =
      ∑' a₁, qlaw Xo c (stP0 Xo (stK pa.st₀ key f F) (tAOf key w t.ρ) (tBOf key w t.ρ)
          (key.Bp *ᵥ t.ρ + t.p)) a₁ *
        ∑' a₂, qlaw Xo a₁.2 (stP1 Xo (stK pa.st₀ key f F) (tAOf key w t.ρ) (tBOf key w t.ρ)
            (key.Bp *ᵥ t.ρ + t.p) (t.p + s0 Rg pa (stK pa.st₀ key f F) w.1 w.2 a₁.1) a₁.1) a₂ *
          Pr[= true | (runRO (cpLoop Rg pa Xo (stK pa.st₀ key f F) w t a₁.1 a₂.1 T t.att) >>=
            kc).run' a₂.2] := by
  unfold cpProve
  rw [runRO_bind, bind_assoc, run'_bind_tsum, cpPre0_eq Rg pa Xo key f F w t default default]
  refine tsum_congr fun a₁ => congrArg _ ?_
  rw [runRO_bind, bind_assoc, run'_bind_tsum,
    cpPre1_eq Rg pa Xo key f F w t default a₁.1 default default]
  rfl

omit [NeZero d] in
/-- **The staged value at fixed `t_p` and `p̂`.** -/
theorem stagedV_det (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (cns : Stmt R d κ m r n s k N M 0) (tA : Fin κ → R) (tB : L n s → R) (tp : Fin k → R)
    (ph : Y → Fin k → R) (O : Y → Y → PMF (Option (Transcript R κ m r n s k 0 × Y)))
    (kc : CPProof R Y κ m r n s k → RO (CPX Xo R Y d κ m r n s k N M) Y Bool) :
    stagedV Xo c cns tA tB (fun y₀ y₁ => (O y₀ y₁).map fun o => (tp, ph y₀, o)) kc =
      ∑' a₁, qlaw Xo c (stP0 Xo cns tA tB tp) a₁ *
        ∑' a₂, qlaw Xo a₁.2 (stP1 Xo cns tA tB tp (ph a₁.1) a₁.1) a₂ *
          ∑' o, O a₁.1 a₂.1 o * outV Xo cns tA tB kc a₁.1 a₂.1 a₂.2 o := by
  unfold stagedV
  simp_rw [tsum_map_mul, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun a₁ => tsum_congr fun a₂ => tsum_congr fun o => by ring

omit [NeZero d] [Inhabited Y] in
/-- A query leaves the cache unchanged off its point. -/
theorem qlaw_off (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (z : CPX Xo R Y d κ m r n s k N M) :
    ∀ a ∈ (qlaw Xo c z).support, ∀ x, x ≠ z → a.2 x = c x := by
  intro a ha x hx
  rw [PMF.mem_support_iff, qlaw, FS.lawP_apply] at ha
  have ha' : a ∈ support ((runRO (FS.hashQ (Y := Y) z)).run c) := by
    by_contra hn; exact ha ((probOutput_eq_zero_iff _ _).mpr hn)
  cases hz : c z with
  | some y =>
    rw [FS.runRO_hashQ_some z c y hz, support_pure, Set.mem_singleton_iff] at ha'
    rw [ha']
  | none =>
    rw [FS.runRO_hashQ_none z c hz, support_map, Set.mem_image] at ha'
    obtain ⟨u, -, rfl⟩ := ha'
    exact QueryCache.cacheQuery_of_ne _ _ hx

variable [Fintype R] [Fintype Y] [Nonempty Y]

omit [SampleableType Y] [DecidableEq (CPXc Xo R Y d κ m r n s k N M)] in
/-- The attempt law's outcome is `cpRealA`'s. -/
theorem atD_fst {T₀ : ℕ} (t : CPTape R d m r k pa.Bo T₀) (y₀ y₁ : Y) :
    (atD Rg pa Xo key f F w t y₀ y₁).map Prod.fst = cpRealA Rg pa key f F w t.ρ t.p y₀ y₁ := by
  simp only [atD, cpRealA, PMF.map_bind, PMF.map_comp]
  simp only [← PMF.bind_pure_comp, Function.comp_def]
  exact PMF.bind_comm _ _ _

open Classical in
omit [NeZero d] [Algebra (ZMod q) R] [Inhabited Y] [SampleableType Y]
  [DecidableEq (CPXc Xo R Y d κ m r n s k N M)] [Fintype Y] [Nonempty Y] in
/-- **The pads whose `t_p` is among the cached points**: at most `|N|·γ`. -/
theorem badPad_le (ρ : Fin r → R) (S : Finset (CPX Xo R Y d κ m r n s k N M)) (γ : ℝ≥0∞)
    (hγ : ∀ v, pa.padD v ≤ γ) :
    ∑' p, pa.padD p * (if ∃ z ∈ S, tpOfPt Xo z = some (key.Bp *ᵥ ρ + p) then 1 else 0) ≤
      S.card * γ := by
  calc _ ≤ ∑' p, pa.padD p * ∑ z ∈ S, (if tpOfPt Xo z = some (key.Bp *ᵥ ρ + p) then 1 else 0) := by
        refine ENNReal.tsum_le_tsum fun p => mul_le_mul' le_rfl ?_
        split_ifs with h
        · obtain ⟨z, hz, hzp⟩ := h
          exact (le_of_eq (if_pos hzp).symm).trans (Finset.single_le_sum (f := fun z =>
            if tpOfPt Xo z = some (key.Bp *ᵥ ρ + p) then (1 : ℝ≥0∞) else 0)
            (fun _ _ => zero_le) hz)
        · exact zero_le
    _ = ∑ z ∈ S, ∑' p, pa.padD p * (if tpOfPt Xo z = some (key.Bp *ᵥ ρ + p) then 1 else 0) := by
        simp_rw [Finset.mul_sum]
        exact Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
    _ ≤ ∑ _z ∈ S, γ := by
        refine Finset.sum_le_sum fun z _ => ?_
        rcases hz : tpOfPt Xo z with _ | v
        · simp
        · rw [tsum_eq_single (v - key.Bp *ᵥ ρ)]
          · rw [if_pos (by rw [add_sub_cancel]), mul_one]
            exact hγ _
          · intro p hp
            rw [if_neg, mul_zero]
            intro e
            exact hp (by rw [Option.some.inj e, add_sub_cancel_left])
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

omit [SampleableType Y] [DecidableEq (CPXc Xo R Y d κ m r n s k N M)] [Fintype R] [Fintype Y]
  [Nonempty Y] in
theorem tpOfPt_pt2 {T₀ : ℕ} (t : CPTape R d m r k pa.Bo T₀) (y₀ y₁ : Y) (a : CPComps R d m r pa.Bo) :
    tpOfPt Xo (pt2 Rg pa Xo key f F w t y₀ y₁ a) = some (key.Bp *ᵥ t.ρ + t.p) := by
  simp [tpOfPt, pt2, cpPre, cpfx, prove, msg1, witOf, coinsOf, CPTape.coin, stK]

omit [Fintype R] [Fintype Y] [Nonempty Y] in
/-- An attempt's point is cached in neither round-0 nor round-1 query's place. -/
theorem pt2_ne_P01 {T₀ : ℕ} (t : CPTape R d m r k pa.Bo T₀) (y₀ y₁ : Y) (a : CPComps R d m r pa.Bo)
    (c₀ : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (a₁ : Y × (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (z₀ : CPX Xo R Y d κ m r n s k N M) (hz₀ : z₀.1 = 0)
    (z₁ : CPX Xo R Y d κ m r n s k N M) (hz₁ : z₁.1 = 1)
    (h₁ : a₁ ∈ (qlaw Xo c₀ z₀).support)
    (a₂ : Y × (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (h₂ : a₂ ∈ (qlaw Xo a₁.2 z₁).support) :
    a₂.2 (pt2 Rg pa Xo key f F w t y₀ y₁ a) = c₀ (pt2 Rg pa Xo key f F w t y₀ y₁ a) := by
  have hp1 : (pt2 Rg pa Xo key f F w t y₀ y₁ a).1 = 2 := rfl
  rw [qlaw_off Xo a₁.2 z₁ a₂ h₂ _ (fun e => by rw [e, hz₁] at hp1; exact absurd hp1 (by decide)),
    qlaw_off Xo c₀ z₀ a₁ h₁ _ (fun e => by rw [e, hz₀] at hp1; exact absurd hp1 (by decide))]

open Classical in
/-- **Hops 2–3 at one good pad**: no cached non-outer point carries its `t_p`. -/
theorem prove_good_le (T : ℕ) (ρ : Fin r → R) (p : Fin k → R)
    (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (S : Finset (CPX Xo R Y d κ m r n s k N M))
    (hS : ∀ z, c z ≠ none → z ∉ OuterPts Xo → z ∈ S)
    (hp : ¬ ∃ z ∈ S, tpOfPt Xo z = some (key.Bp *ᵥ ρ + p))
    (g : CPProof R Y κ m r n s k → OracleComp (spec (CPX Xo R Y d κ m r n s k N M) Y) Bool)
    (Q₂ : ℕ) (hguess : ∀ π c', ∀ z ∈ support ((runRO (g π)).run c'),
      ∃ S' : Finset (CPX Xo R Y d κ m r n s k N M), S'.card ≤ Q₂ ∧
        ∀ x, z.2 x ≠ none → c' x = none → x ∉ OuterPts Xo → x ∈ S') :
    ∑' att, (pmfPi fun _ : Fin T => pa.comps Rg) att *
        Pr[= true | (runRO (cpProve Rg pa Xo (stK pa.st₀ key f F) w
          (⟨ρ, p, att⟩ : CPTape R d m r k pa.Bo T)) >>= fun π => runRO (g π)).run' c] ≤
      stagedV Xo c (stK pa.st₀ key f F) (tAOf key w ρ) (tBOf key w ρ) (fun y₀ y₁ =>
        (FS.firstD (cpRealA Rg pa key f F w ρ p y₀ y₁) T).map fun o =>
          (key.Bp *ᵥ ρ + p, p + s0 Rg pa (stK pa.st₀ key f F) w.1 w.2 y₀, o))
        (fun π => runRO (g π)) +
        ((T.choose 2 : ℕ) * collYAt Rg pa (fromCols key.A key.Aρ) +
          T * Q₂ * gmaxAt Rg pa (fromCols key.A key.Aρ)) ∧
    stagedV Xo c (stK pa.st₀ key f F) (tAOf key w ρ) (tBOf key w ρ) (fun y₀ y₁ =>
        (FS.firstD (cpRealA Rg pa key f F w ρ p y₀ y₁) T).map fun o =>
          (key.Bp *ᵥ ρ + p, p + s0 Rg pa (stK pa.st₀ key f F) w.1 w.2 y₀, o))
        (fun π => runRO (g π)) ≤
      ∑' att, (pmfPi fun _ : Fin T => pa.comps Rg) att *
        Pr[= true | (runRO (cpProve Rg pa Xo (stK pa.st₀ key f F) w
          (⟨ρ, p, att⟩ : CPTape R d m r k pa.Bo T)) >>= fun π => runRO (g π)).run' c] +
        ((T.choose 2 : ℕ) * collYAt Rg pa (fromCols key.A key.Aρ) +
          T * Q₂ * gmaxAt Rg pa (fromCols key.A key.Aρ)) := by
  set E' := (T.choose 2 : ℕ) * collYAt Rg pa (fromCols key.A key.Aρ) +
    T * Q₂ * gmaxAt Rg pa (fromCols key.A key.Aρ)
  set t₀ : CPTape R d m r k pa.Bo 0 := ⟨ρ, p, Fin.elim0⟩
  set P0 := stP0 Xo (stK pa.st₀ key f F) (tAOf key w ρ) (tBOf key w ρ) (key.Bp *ᵥ ρ + p)
  set P1 := fun y₀ => stP1 Xo (stK pa.st₀ key f F) (tAOf key w ρ) (tBOf key w ρ) (key.Bp *ᵥ ρ + p)
    (p + s0 Rg pa (stK pa.st₀ key f F) w.1 w.2 y₀) y₀
  set Lr := fun (a₁ a₂ : Y × (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache) =>
    ∑' att, (pmfPi fun _ : Fin T => pa.comps Rg) att * Pr[= true |
      (runRO (cpLoop Rg pa Xo (stK pa.st₀ key f F) w t₀ a₁.1 a₂.1 T att) >>=
        fun π => runRO (g π)).run' a₂.2]
  set Ls := fun (a₁ a₂ : Y × (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache) =>
    ∑' o, FS.firstD (cpRealA Rg pa key f F w ρ p a₁.1 a₂.1) T o *
      outV Xo (stK pa.st₀ key f F) (tAOf key w ρ) (tBOf key w ρ) (fun π => runRO (g π)) a₁.1 a₂.1
        a₂.2 o
  have hR : ∑' att, (pmfPi fun _ : Fin T => pa.comps Rg) att *
      Pr[= true | (runRO (cpProve Rg pa Xo (stK pa.st₀ key f F) w
        (⟨ρ, p, att⟩ : CPTape R d m r k pa.Bo T)) >>= fun π => runRO (g π)).run' c] =
      ∑' a₁, qlaw Xo c P0 a₁ * ∑' a₂, qlaw Xo a₁.2 (P1 a₁.1) a₂ * Lr a₁ a₂ := by
    have hl : ∀ (att : Fin T → CPComps R d m r pa.Bo) (y₀ y₁ : Y),
        cpLoop Rg pa Xo (stK pa.st₀ key f F) w (⟨ρ, p, att⟩ : CPTape R d m r k pa.Bo T) y₀ y₁ T att =
          cpLoop Rg pa Xo (stK pa.st₀ key f F) w t₀ y₀ y₁ T att := fun att y₀ y₁ =>
      cpLoop_tape Rg pa Xo (stK pa.st₀ key f F) w (⟨ρ, p, att⟩ : CPTape R d m r k pa.Bo T) t₀
        rfl rfl y₀ y₁ T att
    simp_rw [cpProve_val Rg pa Xo key f F w _ c, hl]
    simp only [Lr]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun a₁ => ?_
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun a₂ => tsum_congr fun att => by ring
  have hS' : stagedV Xo c (stK pa.st₀ key f F) (tAOf key w ρ) (tBOf key w ρ) (fun y₀ y₁ =>
      (FS.firstD (cpRealA Rg pa key f F w ρ p y₀ y₁) T).map fun o =>
        (key.Bp *ᵥ ρ + p, p + s0 Rg pa (stK pa.st₀ key f F) w.1 w.2 y₀, o))
      (fun π => runRO (g π)) = ∑' a₁, qlaw Xo c P0 a₁ * ∑' a₂, qlaw Xo a₁.2 (P1 a₁.1) a₂ * Ls a₁ a₂ :=
    stagedV_det Xo c _ _ _ _ _ _ _
  -- the loop at each pair of answers in the support
  have hloop : ∀ a₁ ∈ (qlaw Xo c P0).support, ∀ a₂ ∈ (qlaw Xo a₁.2 (P1 a₁.1)).support,
      Lr a₁ a₂ ≤ Ls a₁ a₂ + E' ∧ Ls a₁ a₂ ≤ Lr a₁ a₂ + E' := by
    intro a₁ h₁ a₂ h₂
    have hc : ∀ a, a₂.2 (pt2 Rg pa Xo key f F w t₀ a₁.1 a₂.1 a) = none := by
      intro a
      rw [pt2_ne_P01 Rg pa Xo key f F w t₀ a₁.1 a₂.1 a c a₁ P0 rfl (P1 a₁.1) rfl h₁ a₂ h₂]
      by_contra hne
      refine hp ⟨_, hS _ hne (notMem_outerPts Xo (z := (stK pa.st₀ key f F, _)) rfl), ?_⟩
      exact tpOfPt_pt2 Rg pa Xo key f F w t₀ a₁.1 a₂.1 a
    have hl := loop_le Rg pa Xo key f F w t₀ a₁.1 a₂.1 a₂.2 hc g Q₂ hguess T
    rw [atD_fst] at hl
    simp only [← outV_eq_progV] at hl
    exact hl
  have hsum : ∀ (V₁ V₂ : Y × (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache →
      Y × (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache → ℝ≥0∞),
      (∀ a₁ ∈ (qlaw Xo c P0).support, ∀ a₂ ∈ (qlaw Xo a₁.2 (P1 a₁.1)).support,
        V₁ a₁ a₂ ≤ V₂ a₁ a₂ + E') →
      ∑' a₁, qlaw Xo c P0 a₁ * ∑' a₂, qlaw Xo a₁.2 (P1 a₁.1) a₂ * V₁ a₁ a₂ ≤
        ∑' a₁, qlaw Xo c P0 a₁ * ∑' a₂, qlaw Xo a₁.2 (P1 a₁.1) a₂ * V₂ a₁ a₂ + E' := by
    intro V₁ V₂ h
    calc _ ≤ ∑' a₁, qlaw Xo c P0 a₁ * ∑' a₂, qlaw Xo a₁.2 (P1 a₁.1) a₂ * (V₂ a₁ a₂ + E') := by
          refine ENNReal.tsum_le_tsum fun a₁ => ?_
          rcases eq_or_ne (qlaw Xo c P0 a₁) 0 with h0 | h0
          · simp [h0]
          refine mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun a₂ => ?_)
          rcases eq_or_ne (qlaw Xo a₁.2 (P1 a₁.1) a₂) 0 with h0' | h0'
          · simp [h0']
          exact mul_le_mul' le_rfl (h a₁ ((PMF.mem_support_iff _ _).mpr h0) a₂
            ((PMF.mem_support_iff _ _).mpr h0'))
      _ = _ := by
          simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hR, hS']
  exact ⟨hsum _ _ fun a₁ h₁ a₂ h₂ => (hloop a₁ h₁ a₂ h₂).1,
    hsum _ _ fun a₁ h₁ a₂ h₂ => (hloop a₁ h₁ a₂ h₂).2⟩

omit [NeZero d] [Fintype R] [Fintype Y] [Nonempty Y] in
theorem stagedV_det_le_one (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (cns : Stmt R d κ m r n s k N M 0) (tA : Fin κ → R) (tB : L n s → R) (tp : Fin k → R)
    (ph : Y → Fin k → R) (O : Y → Y → PMF (Option (Transcript R κ m r n s k 0 × Y)))
    (kc : CPProof R Y κ m r n s k → RO (CPX Xo R Y d κ m r n s k N M) Y Bool) :
    stagedV Xo c cns tA tB (fun y₀ y₁ => (O y₀ y₁).map fun o => (tp, ph y₀, o)) kc ≤ 1 := by
  rw [stagedV_det]
  calc _ ≤ ∑' a₁, qlaw Xo c (stP0 Xo cns tA tB tp) a₁ * ∑' a₂,
        qlaw Xo a₁.2 (stP1 Xo cns tA tB tp (ph a₁.1) a₁.1) a₂ * ∑' o, O a₁.1 a₂.1 o * 1 :=
        ENNReal.tsum_le_tsum fun a₁ => mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun a₂ =>
          mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun o => mul_le_mul' le_rfl
            (outV_le_one Xo cns tA tB kc _ _ _ o)))
    _ = 1 := by simp only [mul_one, PMF.tsum_coe]

open Classical in
/-- **Hops 1–3 at one outcome**: from a cache whose non-outer points lie in `S`, the honest prover
is within `|S|·γ + C(T,2)·collYAt + T·Q₂·gmaxAt` of the staged one, both ways. -/
theorem prove_le (T : ℕ) (ρ : Fin r → R) (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (S : Finset (CPX Xo R Y d κ m r n s k N M))
    (hS : ∀ z, c z ≠ none → z ∉ OuterPts Xo → z ∈ S)
    (g : CPProof R Y κ m r n s k → OracleComp (spec (CPX Xo R Y d κ m r n s k N M) Y) Bool)
    (Q₂ : ℕ) (hguess : ∀ π c', ∀ z ∈ support ((runRO (g π)).run c'),
      ∃ S' : Finset (CPX Xo R Y d κ m r n s k N M), S'.card ≤ Q₂ ∧
        ∀ x, z.2 x ≠ none → c' x = none → x ∉ OuterPts Xo → x ∈ S')
    (γ : ℝ≥0∞) (hγ : ∀ v, pa.padD v ≤ γ) :
    ∑' p, pa.padD p * ∑' att, (pmfPi fun _ : Fin T => pa.comps Rg) att *
        Pr[= true | (runRO (cpProve Rg pa Xo (stK pa.st₀ key f F) w
          (⟨ρ, p, att⟩ : CPTape R d m r k pa.Bo T)) >>= fun π => runRO (g π)).run' c] ≤
      ∑' p, pa.padD p * stagedV Xo c (stK pa.st₀ key f F) (tAOf key w ρ) (tBOf key w ρ)
        (fun y₀ y₁ => (FS.firstD (cpRealA Rg pa key f F w ρ p y₀ y₁) T).map fun o =>
          (key.Bp *ᵥ ρ + p, p + s0 Rg pa (stK pa.st₀ key f F) w.1 w.2 y₀, o))
        (fun π => runRO (g π)) +
        (S.card * γ + ((T.choose 2 : ℕ) * collYAt Rg pa (fromCols key.A key.Aρ) +
          T * Q₂ * gmaxAt Rg pa (fromCols key.A key.Aρ))) ∧
    ∑' p, pa.padD p * stagedV Xo c (stK pa.st₀ key f F) (tAOf key w ρ) (tBOf key w ρ)
        (fun y₀ y₁ => (FS.firstD (cpRealA Rg pa key f F w ρ p y₀ y₁) T).map fun o =>
          (key.Bp *ᵥ ρ + p, p + s0 Rg pa (stK pa.st₀ key f F) w.1 w.2 y₀, o))
        (fun π => runRO (g π)) ≤
      ∑' p, pa.padD p * ∑' att, (pmfPi fun _ : Fin T => pa.comps Rg) att *
        Pr[= true | (runRO (cpProve Rg pa Xo (stK pa.st₀ key f F) w
          (⟨ρ, p, att⟩ : CPTape R d m r k pa.Bo T)) >>= fun π => runRO (g π)).run' c] +
        (S.card * γ + ((T.choose 2 : ℕ) * collYAt Rg pa (fromCols key.A key.Aρ) +
          T * Q₂ * gmaxAt Rg pa (fromCols key.A key.Aρ))) := by
  set E' := (T.choose 2 : ℕ) * collYAt Rg pa (fromCols key.A key.Aρ) +
    T * Q₂ * gmaxAt Rg pa (fromCols key.A key.Aρ)
  set Rp : (Fin k → R) → ℝ≥0∞ := fun p => ∑' att, (pmfPi fun _ : Fin T => pa.comps Rg) att *
    Pr[= true | (runRO (cpProve Rg pa Xo (stK pa.st₀ key f F) w
      (⟨ρ, p, att⟩ : CPTape R d m r k pa.Bo T)) >>= fun π => runRO (g π)).run' c]
  set Sp : (Fin k → R) → ℝ≥0∞ := fun p => stagedV Xo c (stK pa.st₀ key f F) (tAOf key w ρ)
    (tBOf key w ρ) (fun y₀ y₁ => (FS.firstD (cpRealA Rg pa key f F w ρ p y₀ y₁) T).map fun o =>
      (key.Bp *ᵥ ρ + p, p + s0 Rg pa (stK pa.st₀ key f F) w.1 w.2 y₀, o)) (fun π => runRO (g π))
  set bad : (Fin k → R) → ℝ≥0∞ := fun p =>
    if ∃ z ∈ S, tpOfPt Xo z = some (key.Bp *ᵥ ρ + p) then 1 else 0
  have hR1 : ∀ p, Rp p ≤ 1 := fun p =>
    (ENNReal.tsum_le_tsum fun att => mul_le_mul' le_rfl probOutput_le_one).trans
      (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  have hS1 : ∀ p, Sp p ≤ 1 := fun p => stagedV_det_le_one Xo c _ _ _ _ _ _ _
  have hper : ∀ p, Rp p ≤ Sp p + E' + bad p ∧ Sp p ≤ Rp p + E' + bad p := by
    intro p
    by_cases hb : ∃ z ∈ S, tpOfPt Xo z = some (key.Bp *ᵥ ρ + p)
    · simp only [bad, if_pos hb]
      exact ⟨(hR1 p).trans le_add_self, (hS1 p).trans le_add_self⟩
    · simp only [bad, if_neg hb, add_zero]
      exact prove_good_le Rg pa Xo key f F w T ρ p c S hS hb g Q₂ hguess
  have hbad := badPad_le pa Xo key ρ S γ hγ
  have hfin : ∀ X Z : (Fin k → R) → ℝ≥0∞, (∀ p, X p ≤ Z p + E' + bad p) →
      ∑' p, pa.padD p * X p ≤ ∑' p, pa.padD p * Z p + (S.card * γ + E') := by
    intro X Z h
    calc _ ≤ ∑' p, pa.padD p * (Z p + E' + bad p) :=
          ENNReal.tsum_le_tsum fun p => mul_le_mul' le_rfl (h p)
      _ = ∑' p, pa.padD p * Z p + E' + ∑' p, pa.padD p * bad p := by
          simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ ∑' p, pa.padD p * Z p + E' + S.card * γ := add_le_add le_rfl hbad
      _ = _ := by ring
  exact ⟨hfin Rp Sp fun p => (hper p).1, hfin Sp Rp fun p => (hper p).2⟩

end Outcome

/-! ## New points under a query bound on a set of points -/

section NewP

variable {X Y : Type} [DecidableEq X] [SampleableType Y]

open Classical in
/-- **A run with at most `Q` queries outside `D` caches at most `Q` new points outside `D`.** -/
theorem runRO_newOut_card_le {α : Type} (D : Set X) (oa : OracleComp (spec X Y) α) :
    ∀ (Q : ℕ), IsQueryBoundP oa (fun t => ∃ x, x ∉ D ∧ t = Sum.inr x) Q →
      ∀ (s : (hSpec X Y).QueryCache), ∀ z ∈ support ((runRO oa).run s),
        ∃ Nn : Finset X, Nn.card ≤ Q ∧ ∀ x, z.2 x ≠ none → s x = none → x ∉ D → x ∈ Nn := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro Q _ s z hz
    simp only [runRO, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    exact ⟨∅, by simp, fun x hx hs _ => absurd (by rw [hz]; exact hs) hx⟩
  | query_bind t mx ih =>
    intro Q hQ s z hz
    rw [isQueryBoundP_query_bind_iff] at hQ
    rw [FS.runRO_query_bind, support_bind, Set.mem_iUnion₂] at hz
    obtain ⟨p, hp, hz⟩ := hz
    rcases t with n | x
    · have hpt : ¬ (∃ y, y ∉ D ∧ (Sum.inl n : ℕ ⊕ X) = Sum.inr y) := by simp
      have hb := hQ.2 p.1
      rw [if_neg hpt] at hb
      rw [← FS.mem_support_roImpl_inl hp]
      exact ih p.1 Q hb p.2 z hz
    · by_cases hxD : x ∈ D
      · have hpt : ¬ (∃ y, y ∉ D ∧ (Sum.inr x : ℕ ⊕ X) = Sum.inr y) := by
          rintro ⟨y, hy, he⟩; cases he; exact hy hxD
        have hb : ∀ u, IsQueryBoundP (mx u) (fun t => ∃ x, x ∉ D ∧ t = Sum.inr x) Q := fun u => by
          have := hQ.2 u; rwa [if_neg hpt] at this
        cases hs : s x with
        | some y =>
          rw [FS.mem_support_roImpl_inr_some hs hp] at hz
          exact ih y Q (hb y) s z hz
        | none =>
          obtain ⟨u, rfl⟩ := FS.mem_support_roImpl_inr_none hs hp
          obtain ⟨Nn, hN, hnew⟩ := ih u Q (hb u) _ z hz
          refine ⟨Nn, hN, fun x' hx' hs' hx'D => ?_⟩
          by_cases hxx : x' = x
          · exact absurd (hxx ▸ hxD) hx'D
          · exact hnew x' hx' (by
              show s.cacheQuery x u x' = none
              rw [QueryCache.cacheQuery_of_ne _ _ hxx]; exact hs') hx'D
      · have hpt : (∃ y, y ∉ D ∧ (Sum.inr x : ℕ ⊕ X) = Sum.inr y) := ⟨x, hxD, rfl⟩
        have hQ0 : 0 < Q := hQ.1.resolve_left (not_not.mpr hpt)
        have hb : ∀ u, IsQueryBoundP (mx u) (fun t => ∃ x, x ∉ D ∧ t = Sum.inr x) (Q - 1) :=
          fun u => by have := hQ.2 u; rwa [if_pos hpt] at this
        cases hs : s x with
        | some y =>
          rw [FS.mem_support_roImpl_inr_some hs hp] at hz
          obtain ⟨Nn, hN, hnew⟩ := ih y (Q - 1) (hb y) s z hz
          exact ⟨Nn, hN.trans (Nat.sub_le _ _), hnew⟩
        | none =>
          obtain ⟨u, rfl⟩ := FS.mem_support_roImpl_inr_none hs hp
          obtain ⟨Nn, hN, hnew⟩ := ih u (Q - 1) (hb u) _ z hz
          refine ⟨insert x Nn, (Finset.card_insert_le _ _).trans (by omega),
            fun x' hx' hs' hx'D => ?_⟩
          by_cases hxx : x' = x
          · rw [hxx]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hnew x' hx' (by
              show s.cacheQuery x u x' = none
              rw [QueryCache.cacheQuery_of_ne _ _ hxx]; exact hs') hx'D)

end NewP

end CALLA.LNP22
