import CALLA.LNP22.Attempt
import CALLA.LNP22.MLWE

/-! # Zero-knowledge of one LNP22 attempt: total variation and rejection sampling

The first step of the zero-knowledge proof replaces the `K + 2` rejection-sampled components of an
attempt by Lyubashevsky's Ideal.

* **Total variation.** `etvDist_prod3_le`: independent triples, where the distances add up. The
  generic lemmas (binds, maps, `pmfPi`) are in `Core/PMF.lean`.
* **One component, read as its response `z = y + v`.**
  - `subZ` is the real component (`subAtt`, shifted by its offset `v`).
  - `idealZ` is the Ideal: `z ← D_σ`, kept with probability `1/M`.
  - `subZ_tv`: they are within `2^{−λ}/M` when `‖v‖ ≤ T` (`lemma:rejection-sampling` with
    `p = δ_v`).
* **All components.**
  - `compsZ` is the shifted `attComp` (`attComp_map_shift`), and `compsIdeal` its Ideal, which does
    not depend on the challenges or the witness.
  - `compsZ_tv`: when every offset is short (`OffShort`), they are within
    `ε_RS = Σ_j 2^{−λ}/M_j`. -/

open ENNReal Matrix

namespace CALLA.LNP22

/-! ## Total variation -/

theorem prod3_map {α β γ α' β' γ' : Type} (A : PMF α) (B : PMF β) (C : PMF γ) (f : α → α')
    (g : β → β') (h : γ → γ') :
    (prod3 A B C).map (fun x => (f x.1, g x.2.1, h x.2.2)) = prod3 (A.map f) (B.map g) (C.map h) := by
  simp only [prod3, PMF.map_bind, PMF.bind_map, PMF.map_comp]
  rfl

/-- The distances of independent factors add up. -/
theorem etvDist_prod3_le {α β γ : Type} (A A' : PMF α) (B B' : PMF β) (C C' : PMF γ) :
    (prod3 A B C).etvDist (prod3 A' B' C') ≤ A.etvDist A' + B.etvDist B' + C.etvDist C' := by
  calc _ ≤ (prod3 A B C).etvDist (prod3 A' B C) + (prod3 A' B C).etvDist (prod3 A' B' C') :=
        PMF.etvDist_triangle _ _ _
    _ ≤ A.etvDist A' + (B.etvDist B' + C.etvDist C') := by
        refine add_le_add (PMF.etvDist_bind_right_le _ _ _) ?_
        refine etvDist_bind_le_of_le _ _ _ _ fun a => ?_
        calc _ ≤ (B.bind fun b => C.map fun c => (a, b, c)).etvDist
              (B'.bind fun b => C.map fun c => (a, b, c)) +
              (B'.bind fun b => C.map fun c => (a, b, c)).etvDist
              (B'.bind fun b => C'.map fun c => (a, b, c)) := PMF.etvDist_triangle _ _ _
          _ ≤ _ := add_le_add (PMF.etvDist_bind_right_le _ _ _)
              (etvDist_bind_le_of_le _ _ _ _ fun b => etvDist_map_le' _ _ _)
    _ = _ := (add_assoc _ _ _).symm

/-! ## One component, read as its response -/

section Sub

variable (σ : ℝ) (hσ : 0 < σ)

/-- A component of an attempt read as its response `z = y + v`: `some z` if `Rej` accepts. -/
noncomputable def subZ {n : ℕ} (M : ℝ≥0∞) (v : Fin n → ℤ) : PMF (Option (Fin n → ℤ)) :=
  (subAtt σ hσ M v).map (Option.map (· + v))

/-- Lyubashevsky's Ideal for one component: `z ← D^n_σ`, kept with probability `1/M`. -/
noncomputable def idealZ (M : ℝ≥0∞) (n : ℕ) : PMF (Option (Fin n → ℤ)) :=
  (dgauss σ hσ n 0).bind fun z => (coin M⁻¹).map fun b => if b then some z else none

theorem subZ_eq {n : ℕ} (T : ℝ) (lam : ℕ) (v : Fin n → ℤ) :
    subZ σ hσ (ENNReal.ofReal (rejM σ T lam)) v =
      (rsReal σ hσ n T lam (PMF.pure v)).map (Option.map Prod.snd) := by
  rw [subZ, subAtt, rsReal, PMF.pure_bind, PMF.map_bind, PMF.map_bind]
  congr 1; ext1 y
  rw [PMF.map_comp, PMF.map_comp]
  congr 1; funext b; cases b <;> rfl

theorem idealZ_eq {n : ℕ} (T : ℝ) (lam : ℕ) (v : Fin n → ℤ) :
    idealZ σ hσ (ENNReal.ofReal (rejM σ T lam)) n =
      (rsIdeal σ hσ n T lam (PMF.pure v)).map (Option.map Prod.snd) := by
  rw [idealZ, rsIdeal, PMF.pure_bind, PMF.map_bind]
  congr 1; ext1 z
  rw [PMF.map_comp]
  congr 1; funext b; cases b <;> rfl

/-- **One component** (`lemma:rejection-sampling`): when `‖v‖ ≤ T`, the response of a component
is within `2^{−λ}/M` of the Ideal. -/
theorem subZ_tv {n : ℕ} (v : Fin n → ℤ) (T : ℝ) (lam : ℕ) (hv : normZ v ≤ T) :
    (subZ σ hσ (ENNReal.ofReal (rejM σ T lam)) v).etvDist
        (idealZ σ hσ (ENNReal.ofReal (rejM σ T lam)) n) ≤
      ENNReal.ofReal ((2⁻¹ : ℝ) ^ lam / rejM σ T lam) := by
  rw [subZ_eq, idealZ_eq σ hσ T lam v]
  exact (etvDist_map_le' _ _ _).trans
    (rejection_sampling σ hσ n T lam (PMF.pure v) (by simpa using hv))

end Sub

/-! ## All components -/

section Comps

variable {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M K : ℕ} (st : Stmt R d κ m r n s k N M K) (wt : Wit R m n r)
  (hσ : 0 < st.σ) (hσρ : 0 < st.σρ) (hσi : ∀ i, 0 < st.σi i)

/-- The components of an attempt shifted by their offsets: the responses `z_i`, `z_ℤ`, `z_ρℤ`. -/
def shiftC (ch : Chal R q d k N M K st.mi)
    (x : (Fin K → Option (Fin 256 → ℤ)) × Option (Fin (m * d) → ℤ) × Option (Fin (r * d) → ℤ)) :
    (Fin K → Option (Fin 256 → ℤ)) × Option (Fin (m * d) → ℤ) × Option (Fin (r * d) → ℤ) :=
  (fun i => (x.1 i).map (· + offI Rg st wt ch i), x.2.1.map (· + liftCoef Rg (ch.c • wt.x)),
    x.2.2.map (· + liftCoef Rg (ch.c • wt.ρ)))

/-- The responses of an attempt's components, independent given the challenges. -/
noncomputable def compsZ (ch : Chal R q d k N M K st.mi) (Ms : Fin K → ℝ≥0∞) (Mz Mρ : ℝ≥0∞) :
    PMF ((Fin K → Option (Fin 256 → ℤ)) × Option (Fin (m * d) → ℤ) × Option (Fin (r * d) → ℤ)) :=
  prod3 (pmfPi fun i => subZ (st.σi i) (hσi i) (Ms i) (offI Rg st wt ch i))
    (subZ st.σ hσ Mz (liftCoef Rg (ch.c • wt.x))) (subZ st.σρ hσρ Mρ (liftCoef Rg (ch.c • wt.ρ)))

/-- Their Ideal: it depends on neither the challenges nor the witness. -/
noncomputable def compsIdeal (Ms : Fin K → ℝ≥0∞) (Mz Mρ : ℝ≥0∞) :
    PMF ((Fin K → Option (Fin 256 → ℤ)) × Option (Fin (m * d) → ℤ) × Option (Fin (r * d) → ℤ)) :=
  prod3 (pmfPi fun i => idealZ (st.σi i) (hσi i) (Ms i) 256) (idealZ st.σ hσ Mz (m * d))
    (idealZ st.σρ hσρ Mρ (r * d))

theorem attComp_map_shift (ch : Chal R q d k N M K st.mi) (Ms : Fin K → ℝ≥0∞) (Mz Mρ : ℝ≥0∞) :
    (attComp Rg st wt hσ hσρ hσi ch Ms Mz Mρ).map (shiftC Rg st wt ch) =
      compsZ Rg st wt hσ hσρ hσi ch Ms Mz Mρ := by
  have hs : shiftC Rg st wt ch = fun x =>
      ((fun ys i => (ys i).map (· + offI Rg st wt ch i)) x.1,
        Option.map (· + liftCoef Rg (ch.c • wt.x)) x.2.1,
        Option.map (· + liftCoef Rg (ch.c • wt.ρ)) x.2.2) := rfl
  rw [show attComp Rg st wt hσ hσρ hσi ch Ms Mz Mρ = prod3 _ _ _ from rfl, hs]
  exact (prod3_map (pmfPi fun i => subAtt (st.σi i) (hσi i) (Ms i) (offI Rg st wt ch i))
    (subAtt st.σ hσ Mz (liftCoef Rg (ch.c • wt.x))) (subAtt st.σρ hσρ Mρ (liftCoef Rg (ch.c • wt.ρ)))
    (fun (ys : Fin K → Option (Fin 256 → ℤ)) i => (ys i).map (· + offI Rg st wt ch i))
    (Option.map (· + liftCoef Rg (ch.c • wt.x))) (Option.map (· + liftCoef Rg (ch.c • wt.ρ)))).trans
    (by rw [pmfPi_map]; rfl)

/-- `ε_RS = Σ_i 2^{−λ}/M_i + 2^{−λ}/M + 2^{−λ}/M_ρ`, the loss of rejection sampling. -/
noncomputable def epsRS (lam : ℕ) (Ti : Fin K → ℝ) (T Tρ : ℝ) : ℝ :=
  ∑ i, (2⁻¹ : ℝ) ^ lam / rejM (st.σi i) (Ti i) lam + (2⁻¹ : ℝ) ^ lam / rejM st.σ T lam +
    (2⁻¹ : ℝ) ^ lam / rejM st.σρ Tρ lam

omit [CommRing R] [NeZero d] in
theorem epsRS_nonneg (lam : ℕ) (Ti : Fin K → ℝ) (T Tρ : ℝ) : 0 ≤ epsRS st lam Ti T Tρ := by
  unfold epsRS rejM
  positivity

/-- **All components**: when every offset is short, the responses are within `ε_RS` of the
Ideal. -/
theorem compsZ_tv (ch : Chal R q d k N M K st.mi) (lam : ℕ) (Ti : Fin K → ℝ) (T Tρ : ℝ)
    (hsh : OffShort Rg st wt ch Ti T Tρ) :
    (compsZ Rg st wt hσ hσρ hσi ch (fun i => ENNReal.ofReal (rejM (st.σi i) (Ti i) lam))
        (ENNReal.ofReal (rejM st.σ T lam)) (ENNReal.ofReal (rejM st.σρ Tρ lam))).etvDist
      (compsIdeal st hσ hσρ hσi (fun i => ENNReal.ofReal (rejM (st.σi i) (Ti i) lam))
        (ENNReal.ofReal (rejM st.σ T lam)) (ENNReal.ofReal (rejM st.σρ Tρ lam))) ≤
      ENNReal.ofReal (epsRS st lam Ti T Tρ) := by
  refine (etvDist_prod3_le _ _ _ _ _ _).trans ?_
  have hpos : ∀ σ' T' : ℝ, 0 ≤ (2⁻¹ : ℝ) ^ lam / rejM σ' T' lam := fun σ' T' => by
    unfold rejM; positivity
  calc _ ≤ ∑ i, ENNReal.ofReal ((2⁻¹ : ℝ) ^ lam / rejM (st.σi i) (Ti i) lam) +
        ENNReal.ofReal ((2⁻¹ : ℝ) ^ lam / rejM st.σ T lam) +
        ENNReal.ofReal ((2⁻¹ : ℝ) ^ lam / rejM st.σρ Tρ lam) := by
        refine add_le_add (add_le_add ((etvDist_pmfPi_le _ _).trans
          (Finset.sum_le_sum fun i _ => subZ_tv _ (hσi i) _ (Ti i) lam (hsh.1 i))) ?_) ?_
        · exact subZ_tv _ hσ _ T lam hsh.2.1
        · exact subZ_tv _ hσρ _ Tρ lam hsh.2.2
    _ = _ := by
        rw [epsRS, ENNReal.ofReal_add (add_nonneg (Finset.sum_nonneg fun i _ => hpos _ _)
            (hpos _ _)) (hpos _ _), ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => hpos _ _)
            (hpos _ _), ENNReal.ofReal_sum_of_nonneg fun i _ => hpos _ _]

end Comps

end CALLA.LNP22
