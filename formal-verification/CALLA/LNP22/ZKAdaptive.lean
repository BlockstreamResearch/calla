import CALLA.LNP22.ZKMid

/-! # Adaptive zero-knowledge of one LNP22 attempt

In the ZK game of `def:zero-knowledge` the adversary picks the statement and the witness after
seeing the public parameters, which contain the ABDLOP rows `M`. Piece 3's `zkReal` fixes the
statement, and Z2's `zkRealMid` draws the witness independently of `M`. Here both depend on `M`.

- **The statements** are `stAd st₀ Ax f F`: `st₀` with the commitment matrix `A`, which is not
  among the rows `M`, and the constraints `f, F` replaced. The family is a structure update, so
  its views, challenges and `ε_RS` are `st₀`'s by definition.
- **The real game** (`zkRealAd`).
  1. The rows `M` are uniform.
  2. `o ← mixD M`. On `inl e` no attempt runs, and the distinguisher `D₀` sees `M` and `e`: a
     non-honest pair, for instance, or another branch the caller needs.
  3. On `inr (w, a)`: `ρ ← psiD`, one honest attempt with the witness `w` on the statement of `a`,
     then `D` sees `M`, `a` and the attempt's output.
- **The simulated game** (`zkSimAd`) draws `o` from the marginal of `mixD M` that forgets the
  witness: this draw is the game's, the adversary's own choice, and `a` (and `e`) may still contain
  or depend on the witness, as in Z2. The simulator proper is piece 3's `simAtt`. It reads `M` and
  the statement of `a` (`AxA a`, `fA a`, `FA a`), and no witness. It is a simulator of Core's game
  when these factor through the public parameters and the statement, which the instance checks.
- **The theorem** (`attempt_zk_adaptive`). The bound is piece 3's,
  `Σ ε_i + ε_RS + Adv^MLWE + ε_B`. The `MLWE` adversary is one explicit reduction (`knapRedAd`): it
  receives `(M, u)` and draws `mixD M` itself.
- **The proof.** Per `M` and per outcome, these are piece 3's two steps, `attempt_knap_etv_le`
  and `unif_bind_redAtt`. The draws of `ρ` and `u` commute with `mixD M`, which reads neither. -/

open ENNReal Matrix

namespace CALLA.LNP22

variable {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M K : ℕ}

/-- The statement `st₀` with the commitment matrix `A` and the constraints `f` and `F` replaced.
Reducible, so that its views and challenges are `st₀`'s for every tactic. -/
abbrev stAd (st₀ : Stmt R d κ m r n s k N M K) (Ax : Matrix (Fin κ) (Fin m) R)
    (f : Fin N → Quad (Wu m n) R) (F : Fin M → Quad (Wu m n) R) : Stmt R d κ m r n s k N M K :=
  { st₀ with pp := { st₀.pp with A := Ax }, f := f, F := F }

section Adaptive

variable [Fintype R] (st₀ : Stmt R d κ m r n s k N M K) {E A : Type}
  (mixD : Matrix (Rows κ n s k) (Fin r) R → PMF (E ⊕ (((Fin m → R) × (Fin n → R)) × A)))
  (AxA : A → Matrix (Fin κ) (Fin m) R) (fA : A → Fin N → Quad (Wu m n) R)
  (FA : A → Fin M → Quad (Wu m n) R)
  (psiD : PMF (Fin r → R)) (padD : PMF (Fin k → R)) (chD : PMF (Chal R q d k N M K st₀.mi))
  (hσ : 0 < st₀.σ) (hσρ : 0 < st₀.σρ) (hσi : ∀ i, 0 < st₀.σi i) (Ms : Fin K → ℝ≥0∞) (Mz Mρ : ℝ≥0∞)

/-- **Real**: uniform rows `M`, then `o ← mixD M`. On `inr (w, a)`, `ρ ← psiD` and one honest
attempt with the witness `w` on the statement of `a`, seen by `D` with `M` and `a`. On `inl e`,
`D₀ M e`. -/
noncomputable def zkRealAd (D₀ : Matrix (Rows κ n s k) (Fin r) R → E → PMF Bool)
    (D : Matrix (Rows κ n s k) (Fin r) R → A → View q st₀ → PMF Bool) : PMF Bool :=
  (PMF.uniformOfFintype (Matrix (Rows κ n s k) (Fin r) R)).bind fun Mt => (mixD Mt).bind
    (Sum.elim (D₀ Mt) fun wa => psiD.bind fun ρ =>
      (attempt Rg (stOf (stAd st₀ (AxA wa.2) (fA wa.2) (FA wa.2)) Mt) ⟨wa.1.1, wa.1.2, ρ⟩ hσ hσρ
        hσi padD chD Ms Mz Mρ).bind (D Mt wa.2))

/-- **Sim**: uniform rows `M`, then `o ← aD M`. On `inr a`, the simulator's attempt on the
statement of `a`, which uses no witness. On `inl e`, `D₀ M e`. -/
noncomputable def zkSimAd (aD : Matrix (Rows κ n s k) (Fin r) R → PMF (E ⊕ A))
    (D₀ : Matrix (Rows κ n s k) (Fin r) R → E → PMF Bool)
    (D : Matrix (Rows κ n s k) (Fin r) R → A → View q st₀ → PMF Bool) : PMF Bool :=
  (PMF.uniformOfFintype (Matrix (Rows κ n s k) (Fin r) R)).bind fun Mt => (aD Mt).bind
    (Sum.elim (D₀ Mt) fun a =>
      (simAtt Rg (stAd st₀ (AxA a) (fA a) (FA a)) padD chD hσ hσρ hσi Ms Mz Mρ Mt).bind (D Mt a))

/-- **The reduction** to the module knapsack game: on `(M, u)`, it draws `o ← mixD M`; on
`inr (w, a)` it runs piece 3's reduction for the statement of `a`, and on `inl e` it outputs
`D₀ M e`. -/
noncomputable def knapRedAd (D₀ : Matrix (Rows κ n s k) (Fin r) R → E → PMF Bool)
    (D : Matrix (Rows κ n s k) (Fin r) R → A → View q st₀ → PMF Bool)
    (Mt : Matrix (Rows κ n s k) (Fin r) R) (u : Rows κ n s k → R) : PMF Bool :=
  (mixD Mt).bind (Sum.elim (D₀ Mt) fun wa =>
    zkKnapRed Rg (stAd st₀ (AxA wa.2) (fA wa.2) (FA wa.2)) (fun _ => wa.1.1) (fun _ => wa.1.2)
      padD chD hσ hσρ hσi Ms Mz Mρ (fun Mt => D Mt wa.2) Mt u)

/-- **Adaptive zero-knowledge of one attempt** (`thm:lnp22`, non-abort honest-verifier,
under `MLWE`), when the statement and the witness depend on the rows `M`.
- **The hypotheses** are `attempt_zk_mid`'s, for every `M` and every outcome `inr (w, a)` in the
  support of `mixD M`: `R_LNP22(1)` for `w` on the statement of `a`, and `T` bounding `c x`.
- **The simulated game** draws the outcome from the marginal of `mixD M` that forgets the witness
  (the adversary's own draw), then runs `simAtt`, which reads `M` and the statement of `a`, and no
  witness.
- **The bound** is `Σ ε_i + ε_RS + Adv^MLWE + ε_B`, with one explicit reduction
  `mlweRed e (knapRedAd D₀ D)`. -/
theorem attempt_zk_adaptive [NeZero q] [DecidableEq R] (lam : ℕ) {l : ℕ}
    (e : Fin l ⊕ Rows κ n s k ≃ Fin r)
    (hrel : ∀ Mt wa, Sum.inr wa ∈ (mixD Mt).support →
      Rel Rg 1 (stAd st₀ (AxA wa.2) (fA wa.2) (FA wa.2)) wa.1.1 wa.1.2)
    (εi : Fin K → ℝ) (hεi : ∀ i, 0 ≤ εi i)
    (hproj : ∀ i, ProjectionUpper q (chD.map fun ch => ch.Ri i) (ENNReal.ofReal (εi i)))
    (T Tρ : ℝ)
    (hT : ∀ Mt wa, Sum.inr wa ∈ (mixD Mt).support →
      ∀ ch ∈ chD.support, inorm (liftCoef Rg (ch.c • wa.1.1)) ≤ T)
    (hTρ : ∀ ρ ∈ psiD.support, ∀ ch ∈ chD.support, inorm (liftCoef Rg (ch.c • ρ)) ≤ Tρ)
    (hch : ∀ ch ∈ chD.support, Rg.star ch.c = ch.c)
    (hpad : ∀ s : Fin k → R, (∀ i, Rg.ct (s i) = 0) → padD.map (· + s) = padD)
    (D₀ : Matrix (Rows κ n s k) (Fin r) R → E → PMF Bool)
    (D : Matrix (Rows κ n s k) (Fin r) R → A → View q st₀ → PMF Bool) :
    (zkRealAd Rg st₀ mixD AxA fA FA psiD padD chD hσ hσρ hσi
        (fun i => ENNReal.ofReal (rejM (st₀.σi i) (Real.sqrt 337 * st₀.bound i) lam))
        (ENNReal.ofReal (rejM st₀.σ T lam)) (ENNReal.ofReal (rejM st₀.σρ Tρ lam)) D₀ D).tvDist
      (zkSimAd Rg st₀ AxA fA FA padD chD hσ hσρ hσi
        (fun i => ENNReal.ofReal (rejM (st₀.σi i) (Real.sqrt 337 * st₀.bound i) lam))
        (ENNReal.ofReal (rejM st₀.σ T lam)) (ENNReal.ofReal (rejM st₀.σρ Tρ lam))
        (fun Mt => (mixD Mt).map (Sum.map id Prod.snd)) D₀ D) ≤
      ∑ i, εi i + epsRS st₀ lam (fun i => Real.sqrt 337 * st₀.bound i) T Tρ +
        mlweAdv (psiD.map (· ∘ e)) (mlweRed e (knapRedAd Rg st₀ mixD AxA fA FA padD chD hσ hσρ hσi
          (fun i => ENNReal.ofReal (rejM (st₀.σi i) (Real.sqrt 337 * st₀.bound i) lam))
          (ENNReal.ofReal (rejM st₀.σ T lam)) (ENNReal.ofReal (rejM st₀.σρ Tρ lam)) D₀ D)) +
        epsB R e := by
  set Ms : Fin K → ℝ≥0∞ := fun i => ENNReal.ofReal (rejM (st₀.σi i) (Real.sqrt 337 * st₀.bound i) lam)
  set Mz := ENNReal.ofReal (rejM st₀.σ T lam)
  set Mρ := ENNReal.ofReal (rejM st₀.σρ Tρ lam)
  set Red := knapRedAd Rg st₀ mixD AxA fA FA padD chD hσ hσρ hσi Ms Mz Mρ D₀ D
  have hδ0 : 0 ≤ ∑ i, εi i := Finset.sum_nonneg fun i _ => hεi i
  have hε := epsRS_nonneg st₀ lam (fun i => Real.sqrt 337 * st₀.bound i) T Tρ
  -- The knapsack game's uniform side is the simulator.
  have hsim : mknapGame psiD Red false = zkSimAd Rg st₀ AxA fA FA padD chD hσ hσρ hσi Ms Mz Mρ
      (fun Mt => (mixD Mt).map (Sum.map id Prod.snd)) D₀ D := by
    simp only [mknapGame, zkSimAd, Bool.false_eq_true, if_false]
    congr 1; funext Mt
    unfold Red knapRedAd
    rw [PMF.bind_comm, PMF.bind_map]
    refine bind_congr_support _ fun o ho => ?_
    rcases o with e₀ | wa
    · simp only [Sum.elim_inl, PMF.bind_const, Function.comp_apply, Sum.map_inl, id]
    · simp only [Sum.elim_inr, Function.comp_apply, Sum.map_inr]
      rw [show (fun u => zkKnapRed Rg (stAd st₀ (AxA wa.2) (fA wa.2) (FA wa.2)) (fun _ => wa.1.1)
          (fun _ => wa.1.2) padD chD hσ hσρ hσi Ms Mz Mρ (fun Mt => D Mt wa.2) Mt u) = fun u =>
          (redAtt Rg (stAd st₀ (AxA wa.2) (fA wa.2) (FA wa.2)) (fun _ => wa.1.1) (fun _ => wa.1.2)
            padD chD hσ hσρ hσi Ms Mz Mρ Mt u).bind (D Mt wa.2) from rfl,
        ← PMF.bind_bind, unif_bind_redAtt Rg (stAd st₀ (AxA wa.2) (fA wa.2) (FA wa.2))
          (fun _ => wa.1.1) (fun _ => wa.1.2) padD chD hσ hσρ hσi Ms Mz Mρ
          (fun _ => (hrel Mt wa ho).exact) hpad Mt]
  -- The real game is close to the knapsack game's `M ρ` side.
  have hreal : (zkRealAd Rg st₀ mixD AxA fA FA psiD padD chD hσ hσρ hσi Ms Mz Mρ D₀ D).etvDist
      (mknapGame psiD Red true) ≤
        ENNReal.ofReal (∑ i, εi i + epsRS st₀ lam (fun i => Real.sqrt 337 * st₀.bound i) T Tρ) := by
    simp only [zkRealAd, mknapGame, if_true]
    refine etvDist_bind_le_of_le _ _ _ _ fun Mt => ?_
    rw [PMF.bind_map]
    unfold Red knapRedAd
    simp only [Function.comp_def]
    rw [PMF.bind_comm psiD]
    refine etvDist_bind_le_of_le_on _ _ _ _ fun o ho => ?_
    rcases o with e₀ | wa
    · simp only [Sum.elim_inl, PMF.bind_const, PMF.etvDist_self]
      exact zero_le
    · simp only [Sum.elim_inr]
      refine etvDist_bind_le_of_le_on _ _ _ _ fun ρ hρ => ?_
      exact attempt_knap_etv_le Rg (stAd st₀ (AxA wa.2) (fA wa.2) (FA wa.2)) (fun _ => wa.1.1)
        (fun _ => wa.1.2) padD chD hσ hσρ hσi lam (fun i => Real.sqrt 337 * st₀.bound i) T Tρ
        (∑ i, εi i) hδ0 (fun _ => (hrel Mt wa ho).exact) hch Mt ρ
        ((offLong_le_proj Rg (stAd st₀ (AxA wa.2) (fA wa.2) (FA wa.2)) ⟨wa.1.1, wa.1.2, ρ⟩ chD
          (hrel Mt wa ho) _ hproj T Tρ (hT Mt wa ho) (hTρ ρ hρ)).trans
            (ENNReal.ofReal_sum_of_nonneg fun i _ => hεi i).ge)
        (fun Mt => D Mt wa.2)
  have h1 : (zkRealAd Rg st₀ mixD AxA fA FA psiD padD chD hσ hσρ hσi Ms Mz Mρ D₀ D).tvDist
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

/-- **The simulated game is as close as its mixtures**: mixtures within `δ` at every `M` give
simulated games within `δ`. -/
theorem zkSimAd_etv_le (aD aD' : Matrix (Rows κ n s k) (Fin r) R → PMF (E ⊕ A))
    (δ : ℝ≥0∞) (h : ∀ Mt, (aD Mt).etvDist (aD' Mt) ≤ δ)
    (D₀ : Matrix (Rows κ n s k) (Fin r) R → E → PMF Bool)
    (D : Matrix (Rows κ n s k) (Fin r) R → A → View q st₀ → PMF Bool) :
    (zkSimAd Rg st₀ AxA fA FA padD chD hσ hσρ hσi Ms Mz Mρ aD D₀ D).etvDist
      (zkSimAd Rg st₀ AxA fA FA padD chD hσ hσρ hσi Ms Mz Mρ aD' D₀ D) ≤ δ :=
  etvDist_bind_le_of_le _ _ _ _ fun Mt => (PMF.etvDist_bind_right_le _ _ _).trans (h Mt)

end Adaptive

end CALLA.LNP22
