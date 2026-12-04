import CALLA.LNP22.ZK

/-! # Zero-knowledge of one LNP22 attempt with inserted rounds (hop 1 of `app:lookup-zk`)

In HyperLNP22, rounds run inside `fig:lnp22`, after the commitment and the
`z_i`. Their challenges and messages (the "mid data" `a`) fix the last constraints of the
statement, and the verifier sees them. The earlier messages (`msg1`, `msg2`) read neither `f` nor
`F`, so sampling `a` before the attempt gives the same joint law.
- **The real game** (`zkRealMid`).
  1. The rows `M` are uniform.
  2. The witness and the mid data come from `mixD`, independent of `M` and `ρ`. The witness
     cannot depend on `M`, unlike piece 3's `zkReal`.
  3. `ρ ← psiD`, then one honest attempt on the statement `st₀` with the constraints of `a`.
  4. The distinguisher sees `M`, `a` and the attempt's output.
- **The simulator of this hop** (`zkSimMid`) draws only `a`, from `aD`, and runs piece 3's
  `simAtt`. At the mid data's real law `aD = mixD.map Prod.snd` it is `Game₁` of
  `app:lookup-zk`: the law of `a` may still depend on the witness, and the later hops replace
  it.
- **The theorem** (`attempt_zk_mid`). With `aD` the mid data's law, the distance is piece 3's bound,
  `Σ ε_i + ε_RS + Adv^MLWE + ε_B`. Its `MLWE` adversary is one explicit reduction (`knapRedMid`),
  which draws `(w, a)` itself.
- **The proof.** The samples are independent, so the mixture over `(w, a)` moves outermost
  (`zkRealMid_eq`, `zkSimMid_eq`, `mknapGame_mid`). Then piece 3's lemmas apply for each `(w, a)`:
  - `real_tv_le` bounds the real game against the knapsack game;
  - `unif_eq_sim` equates the knapsack game's uniform side with the simulator.

Every statement of the family is `stF st₀ f F`, which differs from `st₀` only in its constraints.
Its views, challenges and `ε_RS` are therefore `st₀`'s by definition. -/

open ENNReal Matrix

namespace CALLA.LNP22

variable {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M K : ℕ}

/-- The statement `st₀` with the constraints `f` and `F`. Reducible, so that its views and
challenges are `st₀`'s for every tactic. -/
abbrev stF (st₀ : Stmt R d κ m r n s k N M K) (f : Fin N → Quad (Wu m n) R)
    (F : Fin M → Quad (Wu m n) R) : Stmt R d κ m r n s k N M K :=
  { st₀ with f := f, F := F }

section Mid

variable [Fintype R] (st₀ : Stmt R d κ m r n s k N M K) {A : Type}
  (mixD : PMF (((Fin m → R) × (Fin n → R)) × A))
  (fA : A → Fin N → Quad (Wu m n) R) (FA : A → Fin M → Quad (Wu m n) R)
  (psiD : PMF (Fin r → R)) (padD : PMF (Fin k → R)) (chD : PMF (Chal R q d k N M K st₀.mi))
  (hσ : 0 < st₀.σ) (hσρ : 0 < st₀.σρ) (hσi : ∀ i, 0 < st₀.σi i) (Ms : Fin K → ℝ≥0∞) (Mz Mρ : ℝ≥0∞)

/-- **Real**: uniform rows `M`, then the witness and the mid data `(w, a) ← mixD`, then `ρ ← psiD`
and one honest attempt on `st₀` with `a`'s constraints. The distinguisher sees `M`, `a` and the
attempt's output. -/
noncomputable def zkRealMid (D : Matrix (Rows κ n s k) (Fin r) R → A → View q st₀ → PMF Bool) :
    PMF Bool :=
  (PMF.uniformOfFintype (Matrix (Rows κ n s k) (Fin r) R)).bind fun Mt => mixD.bind fun wa =>
    psiD.bind fun ρ =>
      (attempt Rg (stOf (stF st₀ (fA wa.2) (FA wa.2)) Mt) ⟨wa.1.1, wa.1.2, ρ⟩ hσ hσρ hσi padD chD
        Ms Mz Mρ).bind (D Mt wa.2)

/-- **Sim of this hop**: uniform rows `M`, the mid data `a ← aD`, then the simulator's attempt on
`st₀` with `a`'s constraints. The attempt uses no witness; `aD` may (`Game₁` of
`app:lookup-zk`). -/
noncomputable def zkSimMid (aD : PMF A)
    (D : Matrix (Rows κ n s k) (Fin r) R → A → View q st₀ → PMF Bool) : PMF Bool :=
  (PMF.uniformOfFintype (Matrix (Rows κ n s k) (Fin r) R)).bind fun Mt => aD.bind fun a =>
    (simAtt Rg (stF st₀ (fA a) (FA a)) padD chD hσ hσρ hσi Ms Mz Mρ Mt).bind (D Mt a)

/-- **The reduction** to the module knapsack game: it draws `(w, a) ← mixD` and runs piece 3's
reduction on `st₀` with `a`'s constraints. -/
noncomputable def knapRedMid (D : Matrix (Rows κ n s k) (Fin r) R → A → View q st₀ → PMF Bool)
    (Mt : Matrix (Rows κ n s k) (Fin r) R) (u : Rows κ n s k → R) : PMF Bool :=
  mixD.bind fun wa => zkKnapRed Rg (stF st₀ (fA wa.2) (FA wa.2)) (fun _ => wa.1.1)
    (fun _ => wa.1.2) padD chD hσ hσρ hσi Ms Mz Mρ (fun Mt => D Mt wa.2) Mt u

/-- The real game is the mixture over `(w, a)` of piece 3's real games. -/
theorem zkRealMid_eq (D : Matrix (Rows κ n s k) (Fin r) R → A → View q st₀ → PMF Bool) :
    zkRealMid Rg st₀ mixD fA FA psiD padD chD hσ hσρ hσi Ms Mz Mρ D = mixD.bind fun wa =>
      zkReal Rg (stF st₀ (fA wa.2) (FA wa.2)) (fun _ => wa.1.1) (fun _ => wa.1.2) psiD padD chD
        hσ hσρ hσi Ms Mz Mρ (fun Mt => D Mt wa.2) := by
  rw [zkRealMid, PMF.bind_comm]
  rfl

/-- The simulator at the mid data's law is the mixture over `(w, a)` of piece 3's simulators. -/
theorem zkSimMid_eq (D : Matrix (Rows κ n s k) (Fin r) R → A → View q st₀ → PMF Bool) :
    zkSimMid Rg st₀ fA FA padD chD hσ hσρ hσi Ms Mz Mρ (mixD.map Prod.snd) D = mixD.bind fun wa =>
      zkSim Rg (stF st₀ (fA wa.2) (FA wa.2)) padD chD hσ hσρ hσi Ms Mz Mρ (fun Mt => D Mt wa.2) := by
  simp only [zkSimMid, PMF.bind_map]
  rw [PMF.bind_comm]
  rfl

/-- The knapsack game of the mixed reduction is the mixture of piece 3's knapsack games. -/
theorem mknapGame_mid [DecidableEq R]
    (D : Matrix (Rows κ n s k) (Fin r) R → A → View q st₀ → PMF Bool) (b : Bool) :
    mknapGame psiD (knapRedMid Rg st₀ mixD fA FA padD chD hσ hσρ hσi Ms Mz Mρ D) b =
      mixD.bind fun wa => mknapGame psiD (zkKnapRed Rg (stF st₀ (fA wa.2) (FA wa.2))
        (fun _ => wa.1.1) (fun _ => wa.1.2) padD chD hσ hσρ hσi Ms Mz Mρ (fun Mt => D Mt wa.2)) b := by
  unfold mknapGame knapRedMid
  simp_rw [PMF.bind_comm _ mixD]

/-- **Zero-knowledge of one attempt with inserted rounds** (hop 1 of `app:lookup-zk`, under
`MLWE`).
- **The hypotheses** are `attempt_zk_mlwe`'s, for every `(w, a)` in the support of `mixD`:
  `R_LNP22(1)` for `w` on `st₀` with `a`'s constraints, and `T` bounding `c x`.
- **The simulator of this hop** runs no witness, but draws the mid data from its real law
  `mixD.map Prod.snd`, which may depend on the witness (`Game₁` of `app:lookup-zk`).
- **The bound** is `Σ ε_i + ε_RS + Adv^MLWE + ε_B`, with one explicit reduction
  `mlweRed e (knapRedMid D)`. -/
theorem attempt_zk_mid [NeZero q] [DecidableEq R] (lam : ℕ) {l : ℕ}
    (e : Fin l ⊕ Rows κ n s k ≃ Fin r)
    (hrel : ∀ wa ∈ mixD.support, Rel Rg 1 (stF st₀ (fA wa.2) (FA wa.2)) wa.1.1 wa.1.2)
    (εi : Fin K → ℝ) (hεi : ∀ i, 0 ≤ εi i)
    (hproj : ∀ i, ProjectionUpper q (chD.map fun ch => ch.Ri i) (ENNReal.ofReal (εi i)))
    (T Tρ : ℝ) (hT : ∀ wa ∈ mixD.support, ∀ ch ∈ chD.support, inorm (liftCoef Rg (ch.c • wa.1.1)) ≤ T)
    (hTρ : ∀ ρ ∈ psiD.support, ∀ ch ∈ chD.support, inorm (liftCoef Rg (ch.c • ρ)) ≤ Tρ)
    (hch : ∀ ch ∈ chD.support, Rg.star ch.c = ch.c)
    (hpad : ∀ s : Fin k → R, (∀ i, Rg.ct (s i) = 0) → padD.map (· + s) = padD)
    (D : Matrix (Rows κ n s k) (Fin r) R → A → View q st₀ → PMF Bool) :
    (zkRealMid Rg st₀ mixD fA FA psiD padD chD hσ hσρ hσi
        (fun i => ENNReal.ofReal (rejM (st₀.σi i) (Real.sqrt 337 * st₀.bound i) lam))
        (ENNReal.ofReal (rejM st₀.σ T lam)) (ENNReal.ofReal (rejM st₀.σρ Tρ lam)) D).tvDist
      (zkSimMid Rg st₀ fA FA padD chD hσ hσρ hσi
        (fun i => ENNReal.ofReal (rejM (st₀.σi i) (Real.sqrt 337 * st₀.bound i) lam))
        (ENNReal.ofReal (rejM st₀.σ T lam)) (ENNReal.ofReal (rejM st₀.σρ Tρ lam))
        (mixD.map Prod.snd) D) ≤
      ∑ i, εi i + epsRS st₀ lam (fun i => Real.sqrt 337 * st₀.bound i) T Tρ +
        mlweAdv (psiD.map (· ∘ e)) (mlweRed e (knapRedMid Rg st₀ mixD fA FA padD chD hσ hσρ hσi
          (fun i => ENNReal.ofReal (rejM (st₀.σi i) (Real.sqrt 337 * st₀.bound i) lam))
          (ENNReal.ofReal (rejM st₀.σ T lam)) (ENNReal.ofReal (rejM st₀.σρ Tρ lam)) D)) +
        epsB R e := by
  set Ms : Fin K → ℝ≥0∞ := fun i => ENNReal.ofReal (rejM (st₀.σi i) (Real.sqrt 337 * st₀.bound i) lam)
  set Mz := ENNReal.ofReal (rejM st₀.σ T lam)
  set Mρ := ENNReal.ofReal (rejM st₀.σρ Tρ lam)
  set Red := knapRedMid Rg st₀ mixD fA FA padD chD hσ hσρ hσi Ms Mz Mρ D
  have hδ0 : 0 ≤ ∑ i, εi i := Finset.sum_nonneg fun i _ => hεi i
  have hε := epsRS_nonneg st₀ lam (fun i => Real.sqrt 337 * st₀.bound i) T Tρ
  -- The knapsack game's uniform side is the simulator.
  have hsim : mknapGame psiD Red false =
      zkSimMid Rg st₀ fA FA padD chD hσ hσρ hσi Ms Mz Mρ (mixD.map Prod.snd) D := by
    rw [mknapGame_mid, zkSimMid_eq]
    exact bind_congr_support mixD fun wa hwa =>
      unif_eq_sim Rg (stF st₀ (fA wa.2) (FA wa.2)) (fun _ => wa.1.1) (fun _ => wa.1.2) psiD padD chD
        hσ hσρ hσi Ms Mz Mρ (fun _ => (hrel wa hwa).exact) hpad (fun Mt => D Mt wa.2)
  -- The real game is close to the knapsack game's `M ρ` side.
  have hreal : (zkRealMid Rg st₀ mixD fA FA psiD padD chD hσ hσρ hσi Ms Mz Mρ D).etvDist
      (mknapGame psiD Red true) ≤
        ENNReal.ofReal (∑ i, εi i + epsRS st₀ lam (fun i => Real.sqrt 337 * st₀.bound i) T Tρ) := by
    rw [zkRealMid_eq, mknapGame_mid]
    refine etvDist_bind_le_of_le_on _ _ _ _ fun wa hwa => ?_
    exact real_tv_le Rg (stF st₀ (fA wa.2) (FA wa.2)) (fun _ => wa.1.1) (fun _ => wa.1.2) psiD
      padD chD hσ hσρ hσi lam (fun i => Real.sqrt 337 * st₀.bound i) T Tρ (∑ i, εi i) hδ0
      (fun _ => (hrel wa hwa).exact) hch
      (fun _ ρ hρ => (offLong_le_proj Rg (stF st₀ (fA wa.2) (FA wa.2)) ⟨wa.1.1, wa.1.2, ρ⟩ chD
        (hrel wa hwa) _ hproj T Tρ (hT wa hwa) (hTρ ρ hρ)).trans
          (ENNReal.ofReal_sum_of_nonneg fun i _ => hεi i).ge)
      (fun Mt => D Mt wa.2)
  have h1 : (zkRealMid Rg st₀ mixD fA FA psiD padD chD hσ hσρ hσi Ms Mz Mρ D).tvDist
      (mknapGame psiD Red true) ≤
        ∑ i, εi i + epsRS st₀ lam (fun i => Real.sqrt 337 * st₀.bound i) T Tρ := by
    rw [PMF.tvDist]
    calc _ ≤ (ENNReal.ofReal (∑ i, εi i +
          epsRS st₀ lam (fun i => Real.sqrt 337 * st₀.bound i) T Tρ)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hreal
      _ = _ := ENNReal.toReal_ofReal (add_nonneg hδ0 hε)
  have h2 := mknapAdv_le_mlweAdv e psiD Red
  rw [← hsim]
  refine (PMF.tvDist_triangle _ (mknapGame psiD Red true) _).trans ?_
  have h3 : (mknapGame psiD Red true).tvDist (mknapGame psiD Red false) = mknapAdv psiD Red := rfl
  linarith

/-- **The simulator of this hop is a post-processing of the mid data's law**: changing `aD` moves
it by at most the distance of the laws. -/
theorem zkSimMid_etv_le (aD aD' : PMF A)
    (D : Matrix (Rows κ n s k) (Fin r) R → A → View q st₀ → PMF Bool) :
    (zkSimMid Rg st₀ fA FA padD chD hσ hσρ hσi Ms Mz Mρ aD D).etvDist
      (zkSimMid Rg st₀ fA FA padD chD hσ hσρ hσi Ms Mz Mρ aD' D) ≤ aD.etvDist aD' := by
  unfold zkSimMid
  rw [PMF.bind_comm _ aD, PMF.bind_comm _ aD']
  exact PMF.etvDist_bind_right_le _ _ _

end Mid

end CALLA.LNP22
