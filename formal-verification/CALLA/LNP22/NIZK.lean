import CALLA.LNP22.NISim
import CALLA.LNP22.NIComplete
import CALLA.FS.ZKProof
import CALLA.FS.ZKRows

/-! # Zero-knowledge of the non-interactive LNP22 argument

`ni_zk` instantiates `FS.fs_zk_chain` for `niArg` and `niSim`. It leaves `T` HVZK advantages of one
attempt (`FS.hvzkAdv`), and `attempt_zk_adaptive` bounds each of them (`hvzk_le`).

- **The chooser factors through the rows `M`** (`chooserOf_eq`). If `Setup` draws `M` uniformly,
  then the rest (`probT setup = U.bind G`), then Core's chooser (`Setup`, then the adversary's
  `choose`) is `U.bind chooserM`. On `Setup`'s support, the family's statements have the shape
  `stOf (stAd st₀ A f F) M` (`hfam`), the form of `attempt_zk_adaptive`.
- **Both views have the interactive form** (`realView_eq_attempt`, `simCoinD_map_eq`): the
  interactive attempt, or `simAtt`, then `withSeeds`. So the HVZK game of `FS/` is
  `attempt_zk_adaptive`'s game, with the mixture `mixOf chooserM` and the distinguisher composed
  with `withSeeds` (`seedDist`).
- **The bound** is `(T·Q₁ + C(T,2) + T·Q₂)·q^{−(d−1)k}` from `fs_zk_chain`, the first message's
  guessing probability being that of the pads (`padD_le`). On top come `T` copies of
  `Σ_i ε_i + ε_RS + ε_B` and the `MLWE` advantages of `T` explicit reductions (`niRed`). -/

open ENNReal Matrix OracleComp OracleSpec

namespace CALLA.LNP22

section ZK

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M K : ℕ} (pa : NIParams Y R q d κ m r n s k N M K) [Fintype R] [Fintype Y]
  [Nonempty Y]

/-- A chooser's outcomes with the witness pulled out, as `attempt_zk_adaptive`'s mixture
(`FS.mixOf`). -/
noncomputable abbrev mixOf {PP E A' : Type}
    (χM : Matrix (Rows κ n s k) (Fin r) R →
      PMF (E ⊕ ((PP × Stmt R d κ m r n s k N M K × ((Fin m → R) × (Fin n → R))) × A')))
    (Mt : Matrix (Rows κ n s k) (Fin r) R) :
    PMF (E ⊕ (((Fin m → R) × (Fin n → R)) ×
      ((PP × Stmt R d κ m r n s k N M K × ((Fin m → R) × (Fin n → R))) × A'))) :=
  FS.mixOf χM Mt

omit [CommRing R] [NeZero d] [Fintype R] [Fintype Y] [Nonempty Y] in
theorem mem_support_mixOf {PP E A' : Type}
    {χM : Matrix (Rows κ n s k) (Fin r) R →
      PMF (E ⊕ ((PP × Stmt R d κ m r n s k N M K × ((Fin m → R) × (Fin n → R))) × A'))}
    {Mt : Matrix (Rows κ n s k) (Fin r) R} {wa}
    (h : Sum.inr wa ∈ (mixOf χM Mt).support) :
    Sum.inr wa.2 ∈ (χM Mt).support ∧ wa.1 = wa.2.1.2.2 :=
  FS.mem_support_mixOf h

/-- A distinguisher of `FS/` (on the transcript and the answers), as one of
`attempt_zk_adaptive` (on the interactive view): the answers redrawn by `withSeeds`. -/
noncomputable def seedDist {A : Type}
    (D : A → Option (Transcript R κ m r n s k K × (Fin 4 → Y)) → PMF Bool)
    (_Mt : Matrix (Rows κ n s k) (Fin r) R) (a : A) (v : View q pa.st₀) : PMF Bool :=
  (withSeeds pa.dc pa.st₀.mi v).bind (D a)

/-- **The HVZK advantage of one attempt** (`FS.hvzkAdv`) for a chooser that draws the rows `M`
uniformly, then the rest. On every attempted outcome, the statement has the shape
`stOf (stAd st₀ A f F) M`, the witness is in `R_LNP22(1)` and `‖c·x‖ ≤ T`. It is
`attempt_zk_adaptive`'s game: `Σ_i ε_i + ε_RS + Adv^MLWE + ε_B`. -/
theorem hvzk_le [NeZero q] [DecidableEq R] {PP E A' : Type}
    (χM : Matrix (Rows κ n s k) (Fin r) R →
      PMF (E ⊕ ((PP × Stmt R d κ m r n s k N M K × ((Fin m → R) × (Fin n → R))) × A')))
    (hχ : ∀ Mt a, Sum.inr a ∈ (χM Mt).support →
      a.1.2.1 = stOf (stAd pa.st₀ a.1.2.1.pp.A a.1.2.1.f a.1.2.1.F) Mt ∧
        Rel Rg 1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 ∧
        ∀ y, inorm (liftCoef Rg (pa.dc.c y • a.1.2.2.1)) ≤ pa.Tz)
    (hR : ∀ y i j l, |pa.dc.Rs pa.st₀.mi y i j l| ≤ 1)
    (hBo : ∀ i, pa.st₀.mi i * d * q ≤ 2 * pa.Bo) {l : ℕ} (e : Fin l ⊕ Rows κ n s k ≃ Fin r)
    (εi : Fin K → ℝ) (hεi : ∀ i, 0 ≤ εi i)
    (hproj : ∀ i, ProjectionUpper q ((PMF.uniformOfFintype Y).map fun y => pa.dc.Rs pa.st₀.mi y i)
      (ENNReal.ofReal (εi i)))
    (hTρ : ∀ ρ ∈ pa.psiD.support, ∀ y, inorm (liftCoef Rg (pa.dc.c y • ρ)) ≤ pa.Tρ)
    (hch : ∀ y, Rg.star (pa.dc.c y) = pa.dc.c y)
    (hpad : ∀ s : Fin k → R, (∀ i, Rg.ct (s i) = 0) → pa.padD.map (· + s) = pa.padD)
    (D₀ : E → PMF Bool)
    (D : (PP × Stmt R d κ m r n s k N M K × ((Fin m → R) × (Fin n → R))) × A' →
      Option (Transcript R κ m r n s k K × (Fin 4 → Y)) → PMF Bool) :
    FS.hvzkAdv (fsProt Rg pa) (simCoinD pa) (simAttF Rg pa)
        ((PMF.uniformOfFintype (Matrix (Rows κ n s k) (Fin r) R)).bind χM) D₀ D ≤
      ∑ i, εi i + epsRS pa.st₀ pa.lam (fun i => Real.sqrt 337 * pa.st₀.bound i) pa.Tz pa.Tρ +
        mlweAdv (pa.psiD.map (· ∘ e)) (mlweRed e (knapRedAd Rg pa.st₀ (mixOf χM)
          (fun a => a.1.2.1.pp.A) (fun a => a.1.2.1.f) (fun a => a.1.2.1.F) pa.padD
          (chDOf pa.dc pa.st₀.mi) pa.hσ pa.hσρ pa.hσi pa.Ms pa.Mz pa.Mρ (fun _ => D₀)
          (seedDist pa D))) +
        epsB R e := by
  set chD := chDOf pa.dc pa.st₀.mi
  have hchD : ∀ ch ∈ chD.support, Rg.star ch.c = ch.c := fun ch h => by
    obtain ⟨ys, rfl⟩ := mem_support_chDOf h
    exact hch (ys 3)
  have hprojD : ∀ i, ProjectionUpper q (chD.map fun ch => ch.Ri i) (ENNReal.ofReal (εi i)) :=
    fun i => by rw [chDOf_map_Ri]; exact hproj i
  have hadapt := attempt_zk_adaptive Rg pa.st₀ (mixOf χM) (fun a => a.1.2.1.pp.A)
    (fun a => a.1.2.1.f) (fun a => a.1.2.1.F) pa.psiD pa.padD chD pa.hσ pa.hσρ pa.hσi pa.lam e
    (fun Mt wa hwa => by
      obtain ⟨ha, hw⟩ := mem_support_mixOf hwa
      obtain ⟨hst, hrel, -⟩ := hχ Mt wa.2 ha
      rw [hw]
      exact (congrArg (fun st => Rel Rg 1 st wa.2.1.2.2.1 wa.2.1.2.2.2) hst).mp hrel)
    εi hεi hprojD pa.Tz pa.Tρ
    (fun Mt wa hwa ch hch' => by
      obtain ⟨ha, hw⟩ := mem_support_mixOf hwa
      obtain ⟨ys, rfl⟩ := mem_support_chDOf hch'
      rw [hw]
      exact (hχ Mt wa.2 ha).2.2 (ys 3))
    (fun ρ hρ ch hch' => by
      obtain ⟨ys, rfl⟩ := mem_support_chDOf hch'
      exact hTρ ρ hρ (ys 3))
    hchD hpad (fun _ => D₀) (seedDist pa D)
  have hreal : ((PMF.uniformOfFintype (Matrix (Rows κ n s k) (Fin r) R)).bind χM).bind
      (Sum.elim D₀ fun o => ((fsProt Rg pa).realView o.1.1 o.1.2.1 o.1.2.2).bind (D o)) =
      zkRealAd Rg pa.st₀ (mixOf χM) (fun a => a.1.2.1.pp.A) (fun a => a.1.2.1.f)
        (fun a => a.1.2.1.F) pa.psiD pa.padD chD pa.hσ pa.hσρ pa.hσi pa.Ms pa.Mz pa.Mρ
        (fun _ => D₀) (seedDist pa D) := by
    rw [PMF.bind_bind, zkRealAd]
    congr 1; funext Mt
    rw [mixOf, FS.mixOf, PMF.bind_map]
    refine bind_congr_support _ fun o ho => ?_
    rcases o with e0 | a
    · rfl
    · obtain ⟨hst, -, -⟩ := hχ Mt a ho
      simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr]
      rw [show (fsProt Rg pa).realView a.1.1 a.1.2.1 a.1.2.2 =
          (fsProt Rg pa).realView a.1.1
            (stOf (stAd pa.st₀ a.1.2.1.pp.A a.1.2.1.f a.1.2.1.F) Mt) a.1.2.2 by rw [← hst],
        realView_eq_attempt Rg pa hR hBo, PMF.bind_bind, PMF.bind_bind]
      rfl
  have hsim : ((PMF.uniformOfFintype (Matrix (Rows κ n s k) (Fin r) R)).bind χM).bind
      (Sum.elim D₀ fun o => ((simCoinD pa).map (simAttF Rg pa o.1.1 o.1.2.1)).bind (D o)) =
      zkSimAd Rg pa.st₀ (fun a => a.1.2.1.pp.A) (fun a => a.1.2.1.f) (fun a => a.1.2.1.F) pa.padD
        chD pa.hσ pa.hσρ pa.hσi pa.Ms pa.Mz pa.Mρ
        (fun Mt => (mixOf χM Mt).map (Sum.map id Prod.snd)) (fun _ => D₀) (seedDist pa D) := by
    rw [PMF.bind_bind, zkSimAd]
    congr 1; funext Mt
    have hm : (mixOf χM Mt).map (Sum.map id Prod.snd) = χM Mt := by
      rw [mixOf, FS.mixOf, PMF.map_comp]
      refine Eq.trans ?_ (PMF.map_id (χM Mt))
      congr 1; funext o; rcases o with _ | _ <;> rfl
    rw [hm]
    refine bind_congr_support _ fun o ho => ?_
    rcases o with e0 | a
    · rfl
    · obtain ⟨hst, -, -⟩ := hχ Mt a ho
      simp only [Sum.elim_inr]
      rw [show (simCoinD pa).map (simAttF Rg pa a.1.1 a.1.2.1) =
          (simCoinD pa).map (simAttF Rg pa a.1.1
            (stOf (stAd pa.st₀ a.1.2.1.pp.A a.1.2.1.f a.1.2.1.F) Mt)) by rw [← hst],
        simCoinD_map_eq Rg pa, PMF.bind_bind]
      rfl
  unfold FS.hvzkAdv
  rw [hreal, hsim, ← tvDist_bool]
  exact hadapt

/-- Core's chooser at the rows `M`: the rest of `Setup` (`G M`), then the adversary's `choose`
from the empty cache, classified as in `FS.chooserOf` (`FS.chooserM`). -/
noncomputable abbrev chooserM [SampleableType Y] [DecidableEq Y] {PP : Type}
    (G : Matrix (Rows κ n s k) (Fin r) R → PMF (Option PP))
    (Rh : PP → Stmt R d κ m r n s k N M K → (Fin m → R) × (Fin n → R) → Prop)
    (B : ZKAdv PP (Stmt R d κ m r n s k N M K) ((Fin m → R) × (Fin n → R))
      (NIProof R κ m r n s k K Y) (NIDom R d κ m r n s k N M K Y) Y)
    (Mt : Matrix (Rows κ n s k) (Fin r) R) :
    PMF (Unit ⊕ ((PP × Stmt R d κ m r n s k N M K × ((Fin m → R) × (Fin n → R))) ×
      FS.ChData (Wit := (Fin m → R) × (Fin n → R)) (r := 4) B)) :=
  FS.chooserM G Rh B Mt

omit [NeZero d] [Fintype R] [Fintype Y] [Nonempty Y] in
/-- **Core's chooser factors through the rows**, when `Setup` draws them uniformly first. -/
theorem chooserOf_eq [SampleableType Y] [DecidableEq Y] {PP : Type} (setup : ProbComp PP)
    (G : Matrix (Rows κ n s k) (Fin r) R → PMF (Option PP)) [Fintype R]
    (hG : probT setup = (PMF.uniformOfFintype (Matrix (Rows κ n s k) (Fin r) R)).bind G)
    (Rh : PP → Stmt R d κ m r n s k N M K → (Fin m → R) × (Fin n → R) → Prop)
    (B : ZKAdv PP (Stmt R d κ m r n s k N M K) ((Fin m → R) × (Fin n → R))
      (NIProof R κ m r n s k K Y) (NIDom R d κ m r n s k N M K Y) Y) :
    FS.chooserOf setup Rh B =
      (PMF.uniformOfFintype (Matrix (Rows κ n s k) (Fin r) R)).bind (chooserM G Rh B) :=
  FS.chooserOf_eq_bind setup G hG Rh B

omit [CommRing R] [NeZero d] [Fintype R] [Fintype Y] [Nonempty Y] in
/-- An attempted outcome of `chooserM M` has its public parameters from `G M` and an honest
pair. -/
theorem mem_support_chooserM [SampleableType Y] [DecidableEq Y] {PP : Type}
    {G : Matrix (Rows κ n s k) (Fin r) R → PMF (Option PP)}
    {Rh : PP → Stmt R d κ m r n s k N M K → (Fin m → R) × (Fin n → R) → Prop}
    {B : ZKAdv PP (Stmt R d κ m r n s k N M K) ((Fin m → R) × (Fin n → R))
      (NIProof R κ m r n s k K Y) (NIDom R d κ m r n s k N M K Y) Y}
    {Mt : Matrix (Rows κ n s k) (Fin r) R} {a} (h : Sum.inr a ∈ (chooserM G Rh B Mt).support) :
    some a.1.1 ∈ (G Mt).support ∧ Rh a.1.1 a.1.2.1 a.1.2.2 :=
  FS.mem_support_chooserM h

omit [NeZero d] [Algebra (ZMod q) R] [Fintype Y] [Nonempty Y] in
/-- **`ni_complete`'s shape hypothesis follows from `ni_zk`'s**: a point of `Setup`'s support is in
the support of some `G M`. -/
theorem shape_of_rows {PP : Type} (setup : ProbComp PP)
    (fam : PP → Stmt R d κ m r n s k N M K → Prop)
    (G : Matrix (Rows κ n s k) (Fin r) R → PMF (Option PP))
    (hG : probT setup = (PMF.uniformOfFintype (Matrix (Rows κ n s k) (Fin r) R)).bind G)
    (hfam : ∀ Mt pp, some pp ∈ (G Mt).support → ∀ st, fam pp st →
      st = stOf (stAd pa.st₀ st.pp.A st.f st.F) Mt) :
    ∀ pp ∈ support setup, ∀ st, fam pp st → ∃ A f F Mt, st = stOf (stAd pa.st₀ A f F) Mt := by
  intro pp hpp st hst
  obtain ⟨Mt, hMt⟩ := FS.exists_rows_of_mem_support hG hpp
  exact ⟨_, _, _, Mt, hfam Mt pp hMt st hst⟩

/-- **The `MLWE` reduction of hybrid `j`**: `knapRedAd` for the mixture `chooserM`, with the
distinguisher `hybD j` of the chained protocol, composed with `FS.chainView`, then `withSeeds`. -/
noncomputable def niRed [DecidableEq R] [SampleableType Y] [DecidableEq Y] {PP : Type}
    (G : Matrix (Rows κ n s k) (Fin r) R → PMF (Option PP))
    (Rh : PP → Stmt R d κ m r n s k N M K → (Fin m → R) × (Fin n → R) → Prop)
    (B : ZKAdv PP (Stmt R d κ m r n s k N M K) ((Fin m → R) × (Fin n → R))
      (NIProof R κ m r n s k K Y) (NIDom R d κ m r n s k N M K Y) Y)
    (T : ℕ) {l : ℕ} (e : Fin l ⊕ Rows κ n s k ≃ Fin r) (j : ℕ) :
    Matrix (Rows κ n s k) (Fin l) R → (Rows κ n s k → R) → PMF Bool :=
  mlweRed e (knapRedAd Rg pa.st₀ (mixOf (chooserM G Rh B)) (fun a => a.1.2.1.pp.A)
    (fun a => a.1.2.1.f) (fun a => a.1.2.1.F) pa.padD (chDOf pa.dc pa.st₀.mi) pa.hσ pa.hσρ pa.hσi
    pa.Ms pa.Mz pa.Mρ (fun _ _ => PMF.pure false)
    (seedDist pa fun a v =>
      (fsProt Rg pa).chain.hybD (simCoinD pa) (FS.chainSim (simAttF Rg pa)) B T j a (FS.chainView v)))

/-- **Zero-knowledge of the non-interactive LNP22 argument** (`thm:lnp22`, `app:def-nizk`,
`def:zero-knowledge`, under `MLWE`), for Fiat–Shamir with `T` restarts and the simulator
`niSim`. For an adversary with at most `Q₁` and `Q₂` queries to `H` in its two phases,
`Adv^ZK ≤ (T·Q₁ + C(T,2) + T·Q₂)·q^{−(d−1)k} + T·(Σ_i ε_i + ε_RS + ε_B) +
Σ_{j<T} Adv^MLWE(niRed j)`.
- `Setup` draws the rows `M = [A_ρ; B; B_p; B_Φ]` uniformly, then the rest (`hG`), and the
  family's statements have the shape `stOf (stAd st₀ A f F) M` under it (`hfam`).
- The other hypotheses are `ni_complete`'s, with `ε_i ≥ 0`. -/
theorem ni_zk [NeZero q] [DecidableEq R] [SampleableType Y] [DecidableEq Y] [Inhabited Y] {PP : Type}
    (setup : ProbComp PP) (fam : PP → Stmt R d κ m r n s k N M K → Prop) (γ : ℝ) (hγ : 1 ≤ γ)
    (T : ℕ) (G : Matrix (Rows κ n s k) (Fin r) R → PMF (Option PP))
    (hG : probT setup = (PMF.uniformOfFintype (Matrix (Rows κ n s k) (Fin r) R)).bind G)
    (hfam : ∀ Mt pp, some pp ∈ (G Mt).support → ∀ st, fam pp st →
      st = stOf (stAd pa.st₀ st.pp.A st.f st.F) Mt)
    (B : ZKAdv PP (Stmt R d κ m r n s k N M K) ((Fin m → R) × (Fin n → R))
      (NIProof R κ m r n s k K Y) (NIDom R d κ m r n s k N M K Y) Y)
    (Q₁ Q₂ : ℕ) (hQ₁ : ∀ pp, IsQueryBoundP (B.choose pp) IsHQuery Q₁)
    (hQ₂ : ∀ st π, IsQueryBoundP (B.guess st π) IsHQuery Q₂) {l : ℕ}
    (e : Fin l ⊕ Rows κ n s k ≃ Fin r) (hR : ∀ y i j l, |pa.dc.Rs pa.st₀.mi y i j l| ≤ 1)
    (hBo : ∀ i, pa.st₀.mi i * d * q ≤ 2 * pa.Bo) (εi : Fin K → ℝ) (hεi : ∀ i, 0 ≤ εi i)
    (hproj : ∀ i, ProjectionUpper q ((PMF.uniformOfFintype Y).map fun y => pa.dc.Rs pa.st₀.mi y i)
      (ENNReal.ofReal (εi i)))
    (hT : ∀ Mt pp, some pp ∈ (G Mt).support → ∀ st (w : (Fin m → R) × (Fin n → R)), fam pp st →
      Rel Rg 1 st w.1 w.2 → ∀ y,
      inorm (liftCoef Rg (pa.dc.c y • w.1)) ≤ pa.Tz)
    (hTρ : ∀ ρ ∈ pa.psiD.support, ∀ y, inorm (liftCoef Rg (pa.dc.c y • ρ)) ≤ pa.Tρ)
    (hch : ∀ y, Rg.star (pa.dc.c y) = pa.dc.c y)
    (hpad0 : ∀ p ∈ pa.padD.support, ∀ i, Rg.ct (p i) = 0)
    (hpad : ∀ s : Fin k → R, (∀ i, Rg.ct (s i) = 0) → pa.padD.map (· + s) = pa.padD) :
    zkAdvT setup (niArg Rg pa fam γ hγ T) (pmfPi fun _ => simCoinD pa) (niSim Rg pa T) B ≤
      (((T * Q₁ + T.choose 2 + T * Q₂ : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) ^ ((d - 1) * k))⁻¹).toReal +
        T * (∑ i, εi i + epsRS pa.st₀ pa.lam (fun i => Real.sqrt 337 * pa.st₀.bound i) pa.Tz
          pa.Tρ + epsB R e) +
        ∑ j ∈ Finset.range T, mlweAdv (pa.psiD.map (· ∘ e))
          (niRed Rg pa G (fun pp st w => fam pp st ∧ Rel Rg 1 st w.1 w.2) B T e j) := by
  set Rh : PP → Stmt R d κ m r n s k N M K → (Fin m → R) × (Fin n → R) → Prop :=
    fun pp st w => fam pp st ∧ Rel Rg 1 st w.1 w.2
  have hγt : ((q : ℝ≥0∞) ^ ((d - 1) * k))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q)))
  have h := FS.fs_zk_chain (fsProt Rg pa) setup (fun _ st w => Rel Rg γ st w.1 w.2) Rh
    (fun _ _ _ h => h.2.of_one Rg hγ) T B (simCoinD pa) (simAttF Rg pa) Q₁ Q₂ _ hγt hQ₁ hQ₂
    (fun pp _ z _ _ c => coinD_first_le Rg pa _ (padD_le Rg pa.padD hpad0 hpad) pp _ _ c)
  have hk : ∀ j ∈ Finset.range T,
      FS.hvzkAdv (fsProt Rg pa) (simCoinD pa) (simAttF Rg pa) (FS.chooserOf setup Rh B)
        (fun _ => PMF.pure false) (fun a v => (fsProt Rg pa).chain.hybD (simCoinD pa)
          (FS.chainSim (simAttF Rg pa)) B T j a (FS.chainView v)) ≤
      (∑ i, εi i + epsRS pa.st₀ pa.lam (fun i => Real.sqrt 337 * pa.st₀.bound i) pa.Tz pa.Tρ +
        epsB R e) + mlweAdv (pa.psiD.map (· ∘ e)) (niRed Rg pa G Rh B T e j) := by
    intro j _
    rw [chooserOf_eq setup G hG]
    refine (hvzk_le Rg pa (chooserM G Rh B) (fun Mt a ha => ?_) hR hBo e εi hεi hproj hTρ hch hpad
      _ _).trans (le_of_eq (by unfold niRed; ring))
    obtain ⟨hpp, hfam', hrel⟩ := mem_support_chooserM ha
    exact ⟨hfam Mt a.1.1 hpp a.1.2.1 hfam', hrel, hT Mt a.1.1 hpp a.1.2.1 a.1.2.2 hfam' hrel⟩
  have hsum : ∑ j ∈ Finset.range T, FS.hvzkAdv (fsProt Rg pa) (simCoinD pa) (simAttF Rg pa)
        (FS.chooserOf setup Rh B) (fun _ => PMF.pure false)
        (fun a v => (fsProt Rg pa).chain.hybD (simCoinD pa) (FS.chainSim (simAttF Rg pa)) B T j a
          (FS.chainView v)) ≤
      T * (∑ i, εi i + epsRS pa.st₀ pa.lam (fun i => Real.sqrt 337 * pa.st₀.bound i) pa.Tz pa.Tρ +
        epsB R e) +
        ∑ j ∈ Finset.range T, mlweAdv (pa.psiD.map (· ∘ e)) (niRed Rg pa G Rh B T e j) := by
    refine (Finset.sum_le_sum hk).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact (h.trans (add_le_add le_rfl hsum)).trans (le_of_eq (add_assoc _ _ _).symm)

end ZK

end CALLA.LNP22
