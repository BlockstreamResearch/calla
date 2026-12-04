import CALLA.LNP22.CP.ZKSim
import CALLA.LNP22.CP.Complete

/-! # The staged game through laws (`cp_zk`, plan Revision 5)

- **The first accepted view.** `firstD` commutes with post-processing (`firstD_map`) and with a
  kernel that keeps `none` and `some` apart (`firstD_bind_kernel`); `T` attempts within `ε` each
  give first accepted views within `T·ε` (`firstD_etv_le`).
- **The staged game's value** depends on its strategy only through the laws, for each pair of
  answers `(y₀, y₁)`, of `(t_p, p̂, outcome)`: `stagedV` is the value as a formula in such a family,
  and `stagedP_mix` turns a tape of strategies into it. At fixed `t_p`, `p̂`, outcome laws within
  `ε` give values within `ε` (`stagedV_le`). -/

open ENNReal Matrix OracleComp OracleSpec

namespace CALLA.LNP22

section Tools

/-- A coin's probability of `1` is at most the other's plus their distance. -/
theorem bool_le_add_etv (P Q : PMF Bool) : P true ≤ Q true + P.etvDist Q := by
  have h := tvDist_bool P Q
  rw [PMF.tvDist] at h
  rw [← ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.etvDist_ne_top _ _⟩),
    ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.etvDist_ne_top _ _), h]
  have := le_abs_self ((P true).toReal - (Q true).toReal)
  linarith

/-- **An average of values in `[0, 1]` moves at most by the distance of the laws.** -/
theorem tsum_mul_le_add_etv {α : Type} (μ ν : PMF α) (V : α → ℝ≥0∞) (hV : ∀ a, V a ≤ 1) :
    ∑' a, μ a * V a ≤ ∑' a, ν a * V a + μ.etvDist ν := by
  have h1 : ∀ ρ : PMF α, (ρ.bind fun a => coin (V a)) true = ∑' a, ρ a * V a := fun ρ => by
    rw [PMF.bind_apply]
    exact tsum_congr fun a => by rw [coin_true, min_eq_left (hV a)]
  rw [← h1, ← h1]
  exact (bool_le_add_etv _ _).trans (add_le_add le_rfl (PMF.etvDist_bind_right_le _ _ _))

variable {V W : Type}

/-- The first accepted value commutes with post-processing. -/
theorem firstOf_map (g : V → W) : ∀ (T : ℕ) (f : Fin T → Option V),
    FS.firstOf T (fun j => (f j).map g) = (FS.firstOf T f).map g
  | 0, _ => rfl
  | T + 1, f => by
    simp only [FS.firstOf]
    rw [show (Fin.tail fun j => (f j).map g : Fin T → Option W) =
      fun j => (Fin.tail f j).map g from rfl, firstOf_map g T (Fin.tail f)]
    cases f 0 <;> rfl

/-- `firstD` commutes with post-processing. -/
theorem firstD_map (vD : PMF (Option V)) (g : V → W) :
    ∀ T, FS.firstD (vD.map (Option.map g)) T = (FS.firstD vD T).map (Option.map g)
  | 0 => by rw [FS.firstD, FS.firstD, PMF.pure_map]; rfl
  | T + 1 => by
    simp only [FS.firstD, PMF.map_bind, PMF.bind_map, PMF.map_comp, firstD_map vD g T]
    congr 1; funext v
    simp only [Function.comp_apply]
    congr 1; funext o
    cases v <;> cases o <;> rfl

/-- **`firstD` commutes with a kernel that keeps `none` and `some` apart.** -/
theorem firstD_bind_kernel (vD : PMF (Option V)) (K : Option V → PMF (Option W))
    (h0 : K none = PMF.pure none) (hs : ∀ v, ∀ o ∈ (K (some v)).support, o.isSome) :
    ∀ T, FS.firstD (vD.bind K) T = (FS.firstD vD T).bind K
  | 0 => by simp [FS.firstD, h0]
  | T + 1 => by
    simp only [FS.firstD, PMF.bind_bind, PMF.bind_map, firstD_bind_kernel vD K h0 hs T]
    congr 1; funext v
    rcases v with _ | v
    · simp only [h0, PMF.pure_bind, Function.comp_def, Option.none_or]
      rw [show (Option.or (none : Option W)) = id from funext fun _ => Option.none_or, PMF.map_id]
    · simp only [Function.comp_def, Option.some_or, PMF.bind_const]
      calc (K (some v)).bind (fun w => ((FS.firstD vD T).bind K).map w.or)
          = (K (some v)).bind PMF.pure := by
            refine bind_congr_support _ fun w hw => ?_
            obtain ⟨w', rfl⟩ := Option.isSome_iff_exists.mp (hs v w hw)
            rw [show Option.or (some w') = fun _ => some w' from funext fun _ => rfl]
            exact PMF.map_const _ _
        _ = K (some v) := PMF.bind_pure _

/-- **`T` attempts within `ε` each have first accepted views within `T·ε`.** -/
theorem firstD_etv_le (a b : PMF (Option V)) :
    ∀ T, (FS.firstD a T).etvDist (FS.firstD b T) ≤ T * a.etvDist b
  | 0 => by simp [FS.firstD]
  | T + 1 => by
    simp only [FS.firstD]
    calc _ ≤ (a.bind fun v => (FS.firstD a T).map v.or).etvDist
            (b.bind fun v => (FS.firstD a T).map v.or) +
          (b.bind fun v => (FS.firstD a T).map v.or).etvDist
            (b.bind fun v => (FS.firstD b T).map v.or) := PMF.etvDist_triangle _ _ _
      _ ≤ a.etvDist b + T * a.etvDist b := add_le_add (PMF.etvDist_bind_right_le _ _ _)
          (etvDist_bind_le_of_le _ _ _ _ fun v =>
            (etvDist_map_le' _ _ _).trans (firstD_etv_le a b T))
      _ = (T + 1 : ℕ) * a.etvDist b := by push_cast; ring

end Tools

section Staged

variable {Y R : Type} [CommRing R] {d κ m r n s k N M : ℕ} (Xo : Type) [Inhabited Y]
  [SampleableType Y] [DecidableEq (CPXc Xo R Y d κ m r n s k N M)]

/-- The law of one query to `H` at `z` from the cache `c`. -/
noncomputable def qlaw (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (z : CPX Xo R Y d κ m r n s k N M) :
    PMF (Y × (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache) :=
  FS.lawP ((runRO (FS.hashQ z)).run c)

/-- The value of the continuation `kc` after the outcome `o` at the answers `y₀`, `y₁` and the
cache `c`: the proof, and the outcome's round-2 point programmed. -/
noncomputable def outV (cns : Stmt R d κ m r n s k N M 0) (tA : Fin κ → R) (tB : L n s → R)
    (kc : CPProof R Y κ m r n s k → RO (CPX Xo R Y d κ m r n s k N M) Y Bool) (y₀ y₁ : Y)
    (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (o : Option (Transcript R κ m r n s k 0 × Y)) : ℝ≥0∞ :=
  o.elim Pr[= true | (kc none).run' c] fun o =>
    Pr[= true | (kc (some (o.1, ![y₀, y₁, o.2]))).run'
      (c.cacheQuery (stP2 Xo cns tA tB o.1 y₀ y₁) o.2)]

omit [SampleableType Y] in
theorem outV_le_one (cns : Stmt R d κ m r n s k N M 0) (tA : Fin κ → R) (tB : L n s → R)
    (kc : CPProof R Y κ m r n s k → RO (CPX Xo R Y d κ m r n s k N M) Y Bool) (y₀ y₁ : Y)
    (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (o : Option (Transcript R κ m r n s k 0 × Y)) : outV Xo cns tA tB kc y₀ y₁ c o ≤ 1 := by
  cases o <;> exact probOutput_le_one

/-- **The staged game's value from a family of laws** `Lw y₀ y₁` of `(t_p, p̂, outcome)`. -/
noncomputable def stagedV (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (cns : Stmt R d κ m r n s k N M 0) (tA : Fin κ → R) (tB : L n s → R)
    (Lw : Y → Y → PMF ((Fin k → R) × (Fin k → R) × Option (Transcript R κ m r n s k 0 × Y)))
    (kc : CPProof R Y κ m r n s k → RO (CPX Xo R Y d κ m r n s k N M) Y Bool) : ℝ≥0∞ :=
  ∑' a₁, ∑' a₂, ∑' v, Lw a₁.1 a₂.1 v * (qlaw Xo c (stP0 Xo cns tA tB v.1) a₁ *
    (qlaw Xo a₁.2 (stP1 Xo cns tA tB v.1 v.2.1 a₁.1) a₂ * outV Xo cns tA tB kc a₁.1 a₂.1 a₂.2 v.2.2))

omit [Inhabited Y] [SampleableType Y] [DecidableEq (CPXc Xo R Y d κ m r n s k N M)] in
theorem run'_bind_tsum {X α β : Type} [DecidableEq X] (A : RO X Y α) (B : α → RO X Y β)
    (c : (hSpec X Y).QueryCache) (b : β) :
    Pr[= b | (A >>= B).run' c] = ∑' p, Pr[= p | A.run c] * Pr[= b | (B p.1).run' p.2] := by
  rw [StateT.run'_eq, StateT.run_bind, map_bind, probOutput_bind_eq_tsum]
  rfl

/-- The staged game's value at one strategy. -/
theorem stagedP_val (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (cns : Stmt R d κ m r n s k N M 0) (tA : Fin κ → R) (tB : L n s → R)
    (σ : CPStrat R Y κ m r n s k)
    (kc : CPProof R Y κ m r n s k → RO (CPX Xo R Y d κ m r n s k N M) Y Bool) :
    Pr[= true | (stagedP Xo cns tA tB σ >>= kc).run' c] =
      ∑' a₁, qlaw Xo c (stP0 Xo cns tA tB σ.tp) a₁ *
        ∑' a₂, qlaw Xo a₁.2 (stP1 Xo cns tA tB σ.tp (σ.ph a₁.1) a₁.1) a₂ *
          outV Xo cns tA tB kc a₁.1 a₂.1 a₂.2 (σ.out a₁.1 a₂.1) := by
  unfold stagedP
  rw [bind_assoc, run'_bind_tsum]
  refine tsum_congr fun a₁ => congrArg _ ?_
  rw [bind_assoc, run'_bind_tsum]
  refine tsum_congr fun a₂ => congrArg _ ?_
  rcases σ.out a₁.1 a₂.1 with _ | o
  · simp [outV]
  · simp [outV, StateT.run'_eq, StateT.run_bind, StateT.run_modify]

/-- **A tape of strategies, through the laws of `(t_p, p̂, outcome)`.** -/
theorem stagedP_mix (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (cns : Stmt R d κ m r n s k N M 0) (tA : Fin κ → R) (tB : L n s → R) {H : Type} (HD : PMF H)
    (σ : H → CPStrat R Y κ m r n s k)
    (kc : CPProof R Y κ m r n s k → RO (CPX Xo R Y d κ m r n s k N M) Y Bool) :
    ∑' h, HD h * Pr[= true | (stagedP Xo cns tA tB (σ h) >>= kc).run' c] =
      stagedV Xo c cns tA tB (fun y₀ y₁ => HD.map fun h => ((σ h).tp, (σ h).ph y₀, (σ h).out y₀ y₁))
        kc := by
  unfold stagedV
  simp_rw [stagedP_val, tsum_map_mul]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a₁ => ?_
  rw [ENNReal.tsum_comm]

/-- **At fixed `t_p` and `p̂`, outcome laws within `ε` give values within `ε`.** -/
theorem stagedV_le (c : (hSpec (CPX Xo R Y d κ m r n s k N M) Y).QueryCache)
    (cns : Stmt R d κ m r n s k N M 0) (tA : Fin κ → R) (tB : L n s → R) (tp : Fin k → R)
    (ph : Y → Fin k → R) (O₁ O₂ : Y → Y → PMF (Option (Transcript R κ m r n s k 0 × Y)))
    (ε : ℝ≥0∞) (hε : ∀ y₀ y₁, (O₁ y₀ y₁).etvDist (O₂ y₀ y₁) ≤ ε)
    (kc : CPProof R Y κ m r n s k → RO (CPX Xo R Y d κ m r n s k N M) Y Bool) :
    stagedV Xo c cns tA tB (fun y₀ y₁ => (O₁ y₀ y₁).map fun o => (tp, ph y₀, o)) kc ≤
      stagedV Xo c cns tA tB (fun y₀ y₁ => (O₂ y₀ y₁).map fun o => (tp, ph y₀, o)) kc + ε := by
  have hform : ∀ O : Y → Y → PMF (Option (Transcript R κ m r n s k 0 × Y)),
      stagedV Xo c cns tA tB (fun y₀ y₁ => (O y₀ y₁).map fun o => (tp, ph y₀, o)) kc =
        ∑' a₁, qlaw Xo c (stP0 Xo cns tA tB tp) a₁ *
          ∑' a₂, qlaw Xo a₁.2 (stP1 Xo cns tA tB tp (ph a₁.1) a₁.1) a₂ *
            ∑' o, O a₁.1 a₂.1 o * outV Xo cns tA tB kc a₁.1 a₂.1 a₂.2 o := fun O => by
    unfold stagedV
    simp_rw [tsum_map_mul, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun a₁ => tsum_congr fun a₂ => tsum_congr fun o => by ring
  rw [hform, hform]
  calc _ ≤ ∑' a₁, qlaw Xo c (stP0 Xo cns tA tB tp) a₁ *
        ∑' a₂, qlaw Xo a₁.2 (stP1 Xo cns tA tB tp (ph a₁.1) a₁.1) a₂ *
          (∑' o, O₂ a₁.1 a₂.1 o * outV Xo cns tA tB kc a₁.1 a₂.1 a₂.2 o + ε) :=
        ENNReal.tsum_le_tsum fun a₁ => mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun a₂ =>
          mul_le_mul' le_rfl ((tsum_mul_le_add_etv _ _ _ fun o => outV_le_one Xo cns tA tB kc _ _
            _ o).trans (add_le_add le_rfl (hε _ _))))
    _ = _ := by
        simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end Staged

/-! ## Hop 4: rejection sampling, attempt by attempt -/

section Hop4

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M : ℕ} (pa : CPParams Y R q d κ m r n s k N M)

/-- The rows `[A_ρ; B; B_p; B_Φ]` of a key. -/
def rowsOf (key : CALLA.LNP22.PP R κ m r n s k) : Matrix (Rows κ n s k) (Fin r) R :=
  Matrix.of fun i => Sum.elim key.Aρ (Sum.elim key.B (Sum.elim key.Bp fun _ => key.BΦ)) i

omit [CommRing R] [NeZero d] in
theorem stOf_rowsOf (st : Stmt R d κ m r n s k N M 0) : stOf st (rowsOf st.pp) = st := rfl

omit [CommRing R] [NeZero d] in
theorem rowsOf_keyOf (A : Matrix (Fin κ) (Fin m) R) (Mt : Matrix (Rows κ n s k) (Fin r) R) :
    rowsOf (keyOf A Mt) = Mt := by
  ext i j
  rcases i with i | i | i | ⟨⟩ <;> rfl

/-- **The transcript from the responses**, with `t_A`, `t_B` given and the blocks `u_B`, `u_p`,
`u_Φ` of `u = M ρ`: `t_p = u_p + p`, `p̂ = p + s`, `t_Φ = u_Φ + Φ₁'(u_B, u_p)`, and `t_y`, `v` from
the verifier's equations (`trU` with `t_A`, `t_B` as arguments). -/
noncomputable def trV (cns : Stmt R d κ m r n s k N M 0) (x : Fin m → R) (mu : Fin n → R)
    (tA : Fin κ → R) (tB : L n s → R) (uB : L n s → R) (up : Fin k → R) (uΦ : R)
    (ch : Chal R q d k N M 0 cns.mi) (p : Fin k → R)
    (zz : (Fin 0 → Fin 256 → ℤ) × (Fin (m * d) → ℤ) × (Fin (r * d) → ℤ)) :
    Transcript R κ m r n s k 0 :=
  cmpl Rg cns ch tA tB (up + p) zz.1 (p + sOf Rg cns x mu ch zz)
    (uΦ + phi1U Rg cns x mu ch p zz uB up) (ofIntCoef Rg zz.2.1) (ofIntCoef Rg zz.2.2)

/-- `trU` at the key's own rows is `trV` at `t_A = A x + A_ρ ρ`, `t_B = B ρ + (m, 0)`. -/
theorem trU_rowsOf (cns : Stmt R d κ m r n s k N M 0) (x : Fin m → R) (mu : Fin n → R)
    (ρ : Fin r → R) (ch : Chal R q d k N M 0 cns.mi) (p : Fin k → R)
    (zz : (Fin 0 → Fin 256 → ℤ) × (Fin (m * d) → ℤ) × (Fin (r * d) → ℤ)) :
    trU Rg cns x mu (rowsOf cns.pp) (rowsOf cns.pp *ᵥ ρ) ch p zz =
      trV Rg cns x mu (cns.pp.A *ᵥ x + cns.pp.Aρ *ᵥ ρ) (cns.pp.B *ᵥ ρ + Sum.elim mu 0)
        (cns.pp.B *ᵥ ρ) (cns.pp.Bp *ᵥ ρ) (cns.pp.BΦ ⬝ᵥ ρ) ch p zz := by
  unfold trU trV
  rw [placeY_eq_zero]
  rfl

/-- Without projections, `s` reads the challenges only through `ψ`, and not the responses. -/
theorem sOf_congr (st : Stmt R d κ m r n s k N M 0) (x : Fin m → R) (mu : Fin n → R)
    (ch ch' : Chal R q d k N M 0 st.mi)
    (zz zz' : (Fin 0 → Fin 256 → ℤ) × (Fin (m * d) → ℤ) × (Fin (r * d) → ℤ))
    (hψ : ch.ψ = ch'.ψ) : sOf Rg st x mu ch zz = sOf Rg st x mu ch' zz' := by
  obtain ⟨Ri, ψ, ϑ, c⟩ := ch
  obtain ⟨Ri', ψ', ϑ', c'⟩ := ch'
  obtain rfl : Ri = Ri' := Subsingleton.elim _ _
  simp only at hψ
  subst hψ
  have key : ∀ co co' : Coins R m r k 0, co.p = co'.p →
      msg3 Rg st ⟨x, mu, 0⟩ co Ri ψ = msg3 Rg st ⟨x, mu, 0⟩ co' Ri ψ := by
    intro co co' hp
    obtain ⟨yi, p, y, yρ⟩ := co
    obtain ⟨yi', p', y', yρ'⟩ := co'
    obtain rfl : yi = yi' := Subsingleton.elim _ _
    simp only at hp
    subst hp
    rfl
  exact key _ _ rfl

/-- **The honest `p̂` is the pads plus `s`.** -/
theorem msg3_eq_add_sOf (st : Stmt R d κ m r n s k N M 0) (wt : Wit R m n r) (co : Coins R m r k 0)
    (ch : Chal R q d k N M 0 st.mi)
    (zz : (Fin 0 → Fin 256 → ℤ) × (Fin (m * d) → ℤ) × (Fin (r * d) → ℤ)) :
    msg3 Rg st wt co ch.Ri ch.ψ = co.p + sOf Rg st wt.x wt.mu ch zz := by
  obtain ⟨x, mu, ρ⟩ := wt
  obtain ⟨yi, p, y, yρ⟩ := co
  obtain ⟨Ri, ψ, ϑ, c⟩ := ch
  obtain rfl : yi = fun i => zz.1 i - offI Rg st ⟨x, mu, 0⟩ ⟨Ri, ψ, ϑ, c⟩ i := Subsingleton.elim _ _
  funext i
  simp only [msg3, sOf, coinsU, Pi.add_apply, Pi.zero_apply, zero_add]
  rfl

/-- `s` at the first answer `y₀` (it reads no other). -/
noncomputable def s0 (cns : Stmt R d κ m r n s k N M 0) (x : Fin m → R) (mu : Fin n → R)
    [Inhabited Y] (y₀ : Y) : Fin k → R :=
  sOf Rg cns x mu (chal3 pa.dc cns.mi ![y₀, default, default]) default

variable [Fintype R] [Fintype Y] [Nonempty Y]

/-- **The real attempt's law** at the answers `y₀`, `y₁`: a fresh answer `y₂`, the components,
then the attempt's transcript and `y₂`, or `none`. -/
noncomputable def cpRealA (key : CALLA.LNP22.PP R κ m r n s k) (f : Fin N → Quad (Wu m n) R)
    (F : Fin M → Quad (Wu m n) R) (w : (Fin m → R) × (Fin n → R)) (ρ : Fin r → R) (p : Fin k → R)
    (y₀ y₁ : Y) : PMF (Option (Transcript R κ m r n s k 0 × Y)) :=
  (PMF.uniformOfFintype Y).bind fun y₂ => (pa.comps Rg).map fun a =>
    (attCh Rg (stK pa.st₀ key f F) w (⟨ρ, p, a.1, a.2.1, a.2.2⟩ : NICoin R d m r k 0 pa.Bo)
      (chal3 pa.dc pa.st₀.mi ![y₀, y₁, y₂])).map fun o => (o.2, y₂)

/-- **The ideal attempt's law**: a fresh answer `y₂`, the ideal components, and `trV`. -/
noncomputable def cpIdealA (cns : Stmt R d κ m r n s k N M 0) (x : Fin m → R) (mu : Fin n → R)
    (tA : Fin κ → R) (tB : L n s → R) (uB : L n s → R) (up : Fin k → R) (uΦ : R) (p : Fin k → R)
    (y₀ y₁ : Y) : PMF (Option (Transcript R κ m r n s k 0 × Y)) :=
  (PMF.uniformOfFintype Y).bind fun y₂ =>
    (compsIdeal pa.st₀ pa.hσ pa.hσρ pa.hσi pa.Ms pa.Mz pa.Mρ).map fun cz =>
      (zOf cz).map fun zz => (trV Rg cns x mu tA tB uB up uΦ (chal3 pa.dc cns.mi ![y₀, y₁, y₂]) p zz,
        y₂)

/-- **One attempt is within `ε_RS` of the ideal one** (`compsZ_tv`), at pinned constraints, a
witness with short `c x` and a `ρ` with short `c ρ`. -/
theorem cpRealA_etv_le (key : CALLA.LNP22.PP R κ m r n s k) (f : Fin N → Quad (Wu m n) R)
    (F : Fin M → Quad (Wu m n) R) (w : (Fin m → R) × (Fin n → R)) (ρ : Fin r → R) (p : Fin k → R)
    (y₀ y₁ : Y) (hw : ExactRel Rg (stK pa.st₀ key f F) w.1 w.2)
    (hch : ∀ y, Rg.star (pa.dc.c y) = pa.dc.c y)
    (hTz : ∀ y, inorm (liftCoef Rg (pa.dc.c y • w.1)) ≤ pa.Tz)
    (hTρ : ∀ y, inorm (liftCoef Rg (pa.dc.c y • ρ)) ≤ pa.Tρ) :
    (cpRealA Rg pa key f F w ρ p y₀ y₁).etvDist
      (cpIdealA Rg pa (stK pa.st₀ key f F) w.1 w.2 (key.A *ᵥ w.1 + key.Aρ *ᵥ ρ)
        (key.B *ᵥ ρ + Sum.elim w.2 0) (key.B *ᵥ ρ) (key.Bp *ᵥ ρ) (key.BΦ ⬝ᵥ ρ) p y₀ y₁) ≤
      ENNReal.ofReal (epsRS pa.st₀ pa.lam (fun i => Real.sqrt 337 * pa.st₀.bound i) pa.Tz pa.Tρ) := by
  set cns := stK pa.st₀ key f F
  refine etvDist_bind_le_of_le _ _ _ _ fun y₂ => ?_
  set ch : Chal R q d k N M 0 cns.mi := chal3 pa.dc pa.st₀.mi ![y₀, y₁, y₂]
  set wt : Wit R m n r := ⟨w.1, w.2, ρ⟩
  have hpost : attOut Rg cns wt ch p = fun cz => (zOf (shiftC Rg cns wt ch cz)).map fun zz =>
      (ch, trU Rg cns w.1 w.2 (rowsOf cns.pp) (rowsOf cns.pp *ᵥ ρ) ch p zz) :=
    funext fun cz => attOut_eq_post Rg cns w.1 w.2 (rowsOf cns.pp) ρ ch p hw (hch _) cz
  have hreal : (pa.comps Rg).map (fun a => (attCh Rg cns w
        (⟨ρ, p, a.1, a.2.1, a.2.2⟩ : NICoin R d m r k 0 pa.Bo) ch).map fun o => (o.2, y₂)) =
      (compsZ Rg cns wt pa.hσ pa.hσρ pa.hσi ch pa.Ms pa.Mz pa.Mρ).map fun cz =>
        (zOf cz).map fun zz => (trU Rg cns w.1 w.2 (rowsOf cns.pp) (rowsOf cns.pp *ᵥ ρ) ch p zz, y₂) := by
    have h := comps_map_attCh Rg pa key f F w (⟨ρ, p, Fin.elim0⟩ : CPTape R d m r k pa.Bo 0) ch
    rw [show (fun a : CPComps R d m r pa.Bo => (attCh Rg cns w
        (⟨ρ, p, a.1, a.2.1, a.2.2⟩ : NICoin R d m r k 0 pa.Bo) ch).map fun o => (o.2, y₂)) =
        Option.map (fun o => (o.2, y₂)) ∘ fun a => attCh Rg cns w
          ((⟨ρ, p, Fin.elim0⟩ : CPTape R d m r k pa.Bo 0).coin a) ch from rfl,
      ← PMF.map_comp, h, PMF.map_comp, ← attComp_map_shift, PMF.map_comp]
    congr 1
    funext cz
    exact (congrArg (Option.map fun o => (o.2, y₂)) (congrFun hpost cz)).trans
      (by rw [Option.map_map])
  rw [hreal]
  simp only [trU_rowsOf]
  refine (etvDist_map_le' _ _ _).trans ?_
  exact compsZ_tv Rg cns wt pa.hσ pa.hσρ pa.hσi ch pa.lam (fun i => Real.sqrt 337 * pa.st₀.bound i)
    pa.Tz pa.Tρ ⟨fun i => i.elim0, hTz _, hTρ _⟩

end Hop4

/-! ## Hop 6a: with uniform `u`, the simulator's laws -/

section Hop6

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M : ℕ} (pa : CPParams Y R q d κ m r n s k N M) [Fintype R] [Fintype Y]
  [Nonempty Y] [Inhabited Y]

/-- One ideal attempt's tape: the ideal components and the answer. -/
noncomputable def CPParams.idealD : PMF (CPCompsI m r d × Y) :=
  (compsIdeal pa.st₀ pa.hσ pa.hσρ pa.hσi pa.Ms pa.Mz pa.Mρ).bind fun cz =>
    (PMF.uniformOfFintype Y).map fun y => (cz, y)

/-- The tape of the hybrid with uniform `u_p`, `u_Φ`: them, the pads, `T` ideal attempts. -/
noncomputable def CPParams.uTapeD (T : ℕ) :
    PMF ((Fin k → R) × R × (Fin k → R) × (Fin T → CPCompsI m r d × Y)) :=
  (PMF.uniformOfFintype (Fin k → R)).bind fun up => (PMF.uniformOfFintype R).bind fun uΦ =>
    pa.padD.bind fun p => (pmfPi fun _ : Fin T => pa.idealD).map fun h => (up, uΦ, p, h)

/-- **The hybrid's strategy** from `u_p`, `u_Φ`, the pads and `T` ideal attempts: `t_p = u_p + p`,
`p̂ = p + s`, and the first accepted attempt's `trV` with `u_B = t_B − (m, 0)`. -/
noncomputable def uStrat (cns : Stmt R d κ m r n s k N M 0) (x : Fin m → R) (mu : Fin n → R)
    (tA : Fin κ → R) (tB : L n s → R) {T : ℕ}
    (rt : (Fin k → R) × R × (Fin k → R) × (Fin T → CPCompsI m r d × Y)) :
    CPStrat R Y κ m r n s k :=
  ⟨rt.1 + rt.2.2.1, fun y₀ => rt.2.2.1 + s0 Rg pa cns x mu y₀, fun y₀ y₁ =>
    FS.firstOf T fun j => (zOf (rt.2.2.2 j).1).map fun zz =>
      (trV Rg cns x mu tA tB (tB - Sum.elim mu 0) rt.1 rt.2.1
        (chal3 pa.dc cns.mi ![y₀, y₁, (rt.2.2.2 j).2]) rt.2.2.1 zz, (rt.2.2.2 j).2)⟩

/-- The simulator's attempt law at `t_p` and `p̂`. -/
noncomputable def simLaw (cns : Stmt R d κ m r n s k N M 0) (tA : Fin κ → R) (tB : L n s → R)
    (tp ph : Fin k → R) (y₀ y₁ : Y) : PMF (Option (Transcript R κ m r n s k 0 × Y)) :=
  pa.simAttD.map fun a => (zOf a.1).map fun zz =>
    (cmpl Rg cns (chal3 pa.dc cns.mi ![y₀, y₁, a.2.2]) tA tB tp zz.1 ph a.2.1 (ofIntCoef Rg zz.2.1)
      (ofIntCoef Rg zz.2.2), a.2.2)

/-- **Step (ii)**: a uniform `u_Φ` turns the ideal attempts into the simulator's, whose `t_Φ` is
uniform. -/
theorem unif_uΦ_eq (cns : Stmt R d κ m r n s k N M 0) (x : Fin m → R) (mu : Fin n → R)
    (tA : Fin κ → R) (tB : L n s → R) (up p : Fin k → R) (y₀ y₁ : Y) (T : ℕ) :
    (PMF.uniformOfFintype R).bind (fun uΦ => FS.firstD (pa.idealD.map fun a =>
        (zOf a.1).map fun zz => (trV Rg cns x mu tA tB (tB - Sum.elim mu 0) up uΦ
          (chal3 pa.dc cns.mi ![y₀, y₁, a.2]) p zz, a.2)) T) =
      FS.firstD (simLaw Rg pa cns tA tB (up + p) (p + s0 Rg pa cns x mu y₀) y₀ y₁) T := by
  set U := PMF.uniformOfFintype R
  set β : CPCompsI m r d × Y → Option (((Fin 0 → Fin 256 → ℤ) × (Fin (m * d) → ℤ) ×
      (Fin (r * d) → ℤ)) × Y) := fun a => (zOf a.1).map fun zz => (zz, a.2)
  set G : R → ((Fin 0 → Fin 256 → ℤ) × (Fin (m * d) → ℤ) × (Fin (r * d) → ℤ)) × Y →
      Transcript R κ m r n s k 0 × Y := fun uΦ v =>
    (trV Rg cns x mu tA tB (tB - Sum.elim mu 0) up uΦ (chal3 pa.dc cns.mi ![y₀, y₁, v.2]) p v.1, v.2)
  have hg : ∀ uΦ, (pa.idealD.map fun a => (zOf a.1).map fun zz => (trV Rg cns x mu tA tB
      (tB - Sum.elim mu 0) up uΦ (chal3 pa.dc cns.mi ![y₀, y₁, a.2]) p zz, a.2)) =
      (pa.idealD.map β).map (Option.map (G uΦ)) := fun uΦ => by
    rw [PMF.map_comp]
    congr 1; funext a
    simp only [β, G, Function.comp_apply, Option.map_map]
    rfl
  simp_rw [hg, firstD_map]
  set K : Option (((Fin 0 → Fin 256 → ℤ) × (Fin (m * d) → ℤ) × (Fin (r * d) → ℤ)) × Y) →
      PMF (Option (Transcript R κ m r n s k 0 × Y)) := fun o => U.map fun uΦ => o.map (G uΦ)
  have hswap : U.bind (fun uΦ => (FS.firstD (pa.idealD.map β) T).map (Option.map (G uΦ))) =
      (FS.firstD (pa.idealD.map β) T).bind K := by
    simp only [← PMF.bind_pure_comp, K]
    rw [PMF.bind_comm]
    rfl
  rw [hswap, ← firstD_bind_kernel _ K (by simp only [K, Option.map_none]; exact map_fun_const _ _)
    (fun v o ho => by
      simp only [K, PMF.support_map, Set.mem_image] at ho
      obtain ⟨_, _, rfl⟩ := ho
      rfl)]
  congr 1
  -- the ideal attempt with `u_Φ` absorbed is the simulator's attempt
  have hs0 : ∀ y₂ zz, p + sOf Rg cns x mu (chal3 pa.dc cns.mi ![y₀, y₁, y₂]) zz =
      p + s0 Rg pa cns x mu y₀ := fun y₂ zz => by
    rw [s0, sOf_congr Rg cns x mu (chal3 pa.dc cns.mi ![y₀, y₁, y₂])
      (chal3 pa.dc cns.mi ![y₀, default, default]) zz default rfl]
  rw [CPParams.idealD, PMF.map_bind, PMF.bind_bind, simLaw, CPParams.simAttD, PMF.map_bind]
  congr 1; funext cz
  simp only [PMF.map_bind, PMF.map_comp, PMF.bind_map]
  rcases hz : zOf cz with _ | zz
  · simp only [Function.comp_def, β, hz, Option.map_none, K, map_fun_const, PMF.bind_const]
  · trans (PMF.uniformOfFintype Y).bind fun y₂ => (PMF.uniformOfFintype R).map fun tΦ =>
      (some (cmpl Rg cns (chal3 pa.dc cns.mi ![y₀, y₁, y₂]) tA tB (up + p) zz.1
        (p + s0 Rg pa cns x mu y₀) tΦ (ofIntCoef Rg zz.2.1) (ofIntCoef Rg zz.2.2), y₂) :
        Option (Transcript R κ m r n s k 0 × Y))
    swap
    · simp only [Function.comp_def, hz, Option.map_some, ← PMF.bind_pure_comp]
      exact (PMF.bind_comm _ _ _).symm
    simp only [Function.comp_def, β, hz, Option.map_some, K]
    congr 1; funext y₂
    have hsh : (fun uΦ : R => some (G uΦ (zz, y₂))) = (fun tΦ : R => some (cmpl Rg cns
        (chal3 pa.dc cns.mi ![y₀, y₁, y₂]) tA tB (up + p) zz.1 (p + s0 Rg pa cns x mu y₀) tΦ
        (ofIntCoef Rg zz.2.1) (ofIntCoef Rg zz.2.2), y₂)) ∘
        (Equiv.addRight (phi1U Rg cns x mu (chal3 pa.dc cns.mi ![y₀, y₁, y₂]) p zz
          (tB - Sum.elim mu 0) up)) := by
      funext uΦ
      simp only [G, trV, Function.comp_apply, Equiv.coe_addRight, hs0]
    rw [hsh, ← PMF.map_comp, uniform_map_equiv]

/-- The simulator's tape law (`cpSim`'s). -/
noncomputable def CPParams.simTapeD (T : ℕ) : PMF (CPSimTape R Y m r d k T) :=
  (PMF.uniformOfFintype (Fin k → R)).bind fun tp => pa.padD.bind fun ph =>
    (pmfPi fun _ : Fin T => pa.simAttD).map fun att => ⟨tp, ph, att⟩

/-- **Hop 6a**: with uniform `u_p`, `u_Φ`, the hybrid's laws of `(t_p, p̂, outcome)` are the
simulator's, at every pair of answers. -/
theorem uStrat_law_eq (cns : Stmt R d κ m r n s k N M 0) (x : Fin m → R) (mu : Fin n → R)
    (tA : Fin κ → R) (tB : L n s → R) (hw : ExactRel Rg cns x mu)
    (hpad : ∀ s : Fin k → R, (∀ i, Rg.ct (s i) = 0) → pa.padD.map (· + s) = pa.padD)
    (T : ℕ) (y₀ y₁ : Y) :
    (pa.uTapeD T).map (fun rt => ((uStrat Rg pa cns x mu tA tB rt).tp,
        (uStrat Rg pa cns x mu tA tB rt).ph y₀, (uStrat Rg pa cns x mu tA tB rt).out y₀ y₁)) =
      (pa.simTapeD T).map fun st => (st.tp, st.ph, simOut Rg pa cns tA tB st y₀ y₁) := by
  set s₀ := s0 Rg pa cns x mu y₀
  set Φ : (Fin k → R) → (Fin k → R) → PMF ((Fin k → R) × (Fin k → R) ×
      Option (Transcript R κ m r n s k 0 × Y)) := fun tp ph =>
    (FS.firstD (simLaw Rg pa cns tA tB tp ph y₀ y₁) T).map fun o => (tp, ph, o)
  have hs₀ : ∀ i, Rg.ct (s₀ i) = 0 := ct_sOf Rg cns x mu hw _ _
  calc _ = (PMF.uniformOfFintype (Fin k → R)).bind fun up => (PMF.uniformOfFintype R).bind
          fun uΦ => pa.padD.bind fun p => (FS.firstD (pa.idealD.map fun a =>
            (zOf a.1).map fun zz => (trV Rg cns x mu tA tB (tB - Sum.elim mu 0) up uΦ
              (chal3 pa.dc cns.mi ![y₀, y₁, a.2]) p zz, a.2)) T).map fun o => (up + p, p + s₀, o) := by
        simp only [CPParams.uTapeD, PMF.map_bind]
        refine congrArg _ (funext fun up => congrArg _ (funext fun uΦ =>
          congrArg _ (funext fun p => ?_)))
        rw [PMF.map_comp, ← FS.firstOf_law, PMF.map_comp]
        rfl
    _ = (PMF.uniformOfFintype (Fin k → R)).bind fun up => pa.padD.bind fun p => Φ (up + p) (p + s₀) := by
        refine congrArg _ (funext fun up => ?_)
        rw [PMF.bind_comm]
        refine congrArg _ (funext fun p => ?_)
        simp only [Φ]
        rw [← unif_uΦ_eq Rg pa cns x mu tA tB up p y₀ y₁ T, PMF.map_bind]
    _ = pa.padD.bind fun p => (PMF.uniformOfFintype (Fin k → R)).bind fun tp => Φ tp (p + s₀) := by
        rw [PMF.bind_comm]
        refine congrArg _ (funext fun p => ?_)
        exact uniform_bind_equiv (Equiv.addRight p) fun tp => Φ tp (p + s₀)
    _ = (PMF.uniformOfFintype (Fin k → R)).bind fun tp => pa.padD.bind fun ph => Φ tp ph := by
        rw [PMF.bind_comm]
        refine congrArg _ (funext fun tp => ?_)
        rw [show (fun p => Φ tp (p + s₀)) = Φ tp ∘ (· + s₀) from rfl, ← PMF.bind_map,
          hpad s₀ hs₀]
    _ = _ := by
        simp only [CPParams.simTapeD, PMF.map_bind]
        refine congrArg _ (funext fun tp => congrArg _ (funext fun ph => ?_))
        simp only [Φ, simLaw]
        rw [PMF.map_comp, ← FS.firstOf_law, PMF.map_comp]
        rfl

end Hop6

end CALLA.LNP22
