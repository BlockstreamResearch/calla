import CALLA.LNP22.NIBridge
import CALLA.FS.ZK

/-! # The Fiat–Shamir simulator for LNP22

`niSim` is `FS.fsSim` of the chained protocol, with one simulated attempt per coin (`simAttF`, through
`FS.chainSim`). The coin (`SCoin`) holds:
- **fresh hash answers** `ys`, whose decodings are the challenges;
- **the Ideal components** of rejection sampling (`compsIdeal`, at `st₀`'s widths);
- **a uniform `t`** for `(t_A, t_B, t_p, t_Φ)`;
- **`p̂ ← padD`.**

Its law (`simCoinD`) reads only `NIParams`. The simulated transcript (`simTr`) is piece 3's `trS`,
with the rows read off the statement. So the simulator reads the statement and no witness, and it
factors through `(pp, x)`.

`simCoinD_map_eq` is the bridge. For a statement `stOf (stAd st₀ A f F) M`, the simulated view is
the interactive simulator's attempt `simAtt` at the rows `M`, followed by `withSeeds`. That is the
real side's form (`realView_eq_attempt`), so `attempt_zk_adaptive` compares the two. -/

open ENNReal Matrix

namespace CALLA.LNP22

section Sim

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M K : ℕ}

/-- The outcomes of the Ideal components. -/
abbrev CompOut (m r d K : ℕ) :=
  (Fin K → Option (Fin 256 → ℤ)) × Option (Fin (m * d) → ℤ) × Option (Fin (r * d) → ℤ)

/-- The simulator's coin: the hash answers, the Ideal components, `t` and `p̂`. -/
abbrev SCoin (Y R : Type) (κ m r n s k K d : ℕ) :=
  (Fin 4 → Y) × CompOut m r d K × (Rows κ n s k → R) × (Fin k → R)

/-- The simulated transcript, with the rows of the statement: `trS` without `stOf`. -/
noncomputable def simTr (st : Stmt R d κ m r n s k N M K) (ch : Chal R q d k N M K st.mi)
    (t : Rows κ n s k → R) (ph : Fin k → R)
    (zz : (Fin K → Fin 256 → ℤ) × (Fin (m * d) → ℤ) × (Fin (r * d) → ℤ)) :
    Transcript R κ m r n s k K :=
  cmpl Rg st ch (t ∘ Sum.inl) (t ∘ Sum.inr ∘ Sum.inl) (t ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) zz.1 ph
    (t (Sum.inr (Sum.inr (Sum.inr ())))) (ofIntCoef Rg zz.2.1) (ofIntCoef Rg zz.2.2)

theorem simTr_stOf (st : Stmt R d κ m r n s k N M K) (Mt : Matrix (Rows κ n s k) (Fin r) R) :
    simTr Rg (stOf st Mt) = trS Rg st Mt := rfl

variable (pa : NIParams Y R q d κ m r n s k N M K)

/-- **The law of the simulator's coin.** It reads only `pa`. -/
noncomputable def simCoinD [Fintype R] [Fintype Y] [Nonempty Y] :
    PMF (SCoin Y R κ m r n s k K d) :=
  FS.ansD.bind fun ys => (compsIdeal pa.st₀ pa.hσ pa.hσρ pa.hσi pa.Ms pa.Mz pa.Mρ).bind fun cz =>
    (PMF.uniformOfFintype (Rows κ n s k → R)).bind fun t => pa.padD.map fun ph => (ys, cz, t, ph)

/-- **One simulated attempt**: the transcript at the decoded challenges if every Ideal component
is kept, with the answers. It reads the statement, and neither the public parameters nor a
witness. -/
noncomputable def simAttF {PP : Type} (_pp : PP) (st : Stmt R d κ m r n s k N M K)
    (sc : SCoin Y R κ m r n s k K d) : Option (Transcript R κ m r n s k K × (Fin 4 → Y)) :=
  (zOf sc.2.1).map fun zz => (simTr Rg st (pa.dc.chal st.mi sc.1) sc.2.2.1 sc.2.2.2 zz, sc.1)

/-- **The Fiat–Shamir simulator for LNP22**, of the chained protocol. -/
noncomputable def niSim [Fintype R] [Inhabited Y] [DecidableEq Y] {PP : Type} (T : ℕ) :
    TSimulator PP (Stmt R d κ m r n s k N M K) (NIProof R κ m r n s k K Y)
      (NIDom R d κ m r n s k N M K Y) Y (Fin T → SCoin Y R κ m r n s k K d) :=
  FS.fsSim (fsProt Rg pa).chain (FS.chainSim (simAttF Rg pa)) T

variable [Fintype Y] [Nonempty Y]

omit [CommRing R] [NeZero d] [Algebra (ZMod q) R] in
/-- Attaching answers from the fibre of `ch` to views at `ch` is `withSeeds`. -/
theorem bind_fiberD_attach (dc : Dec Y R q d k N M K) (mi : Fin K → ℕ)
    (ν : PMF (Option (Transcript R κ m r n s k K))) (ch : Chal R q d k N M K mi) :
    (fiberD FS.ansD (dc.chal mi) ch).bind (fun ys => ν.map fun o => o.map (·, ys)) =
      (ν.map (Option.map (ch, ·))).bind (withSeeds dc mi) := by
  rw [PMF.bind_map]
  simp only [PMF.map]
  rw [PMF.bind_comm]
  congr 1; funext o
  rcases o with _ | tr
  · exact map_fun_const _ _
  · rfl

/-- **The simulated view** is the interactive simulator's attempt at the rows `M`, then the answers
redrawn from the decoder's fibre. -/
theorem simCoinD_map_eq [Fintype R] {PP : Type} (A : Matrix (Fin κ) (Fin m) R)
    (f : Fin N → Quad (Wu m n) R) (F : Fin M → Quad (Wu m n) R)
    (Mt : Matrix (Rows κ n s k) (Fin r) R) (pp : PP) :
    (simCoinD pa).map (simAttF Rg pa pp (stOf (stAd pa.st₀ A f F) Mt)) =
      (simAtt Rg (stAd pa.st₀ A f F) pa.padD (chDOf pa.dc pa.st₀.mi) pa.hσ pa.hσρ pa.hσi pa.Ms
        pa.Mz pa.Mρ Mt).bind (withSeeds pa.dc pa.st₀.mi) := by
  set st' := stAd pa.st₀ A f F
  -- the simulated transcripts at the challenges `ch`, without the answers
  set Hc : Chal R q d k N M K pa.st₀.mi → PMF (Option (Transcript R κ m r n s k K)) := fun ch =>
    (compsIdeal pa.st₀ pa.hσ pa.hσρ pa.hσi pa.Ms pa.Mz pa.Mρ).bind fun cz =>
      (PMF.uniformOfFintype (Rows κ n s k → R)).bind fun t =>
        pa.padD.map fun ph => (zOf cz).map fun zz => trS Rg st' Mt ch t ph zz with hHc
  have hL : (simCoinD pa).map (simAttF Rg pa pp (stOf st' Mt)) =
      FS.ansD.bind fun ys => (Hc (pa.dc.chal pa.st₀.mi ys)).map fun o => o.map (·, ys) := by
    rw [simCoinD, PMF.map_bind]
    congr 1; funext ys
    simp only [hHc, PMF.map_bind, PMF.map_comp]
    congr 1; funext cz
    congr 1; funext t
    congr 1; funext ph
    simp only [Function.comp_apply, simAttF, Option.map_map]
    rfl
  have hR : simAtt Rg st' pa.padD (chDOf pa.dc pa.st₀.mi) pa.hσ pa.hσρ pa.hσi pa.Ms pa.Mz pa.Mρ Mt =
      (chDOf pa.dc pa.st₀.mi).bind fun ch => (Hc ch).map (Option.map (ch, ·)) := by
    rw [simAtt]
    congr 1; funext ch
    simp only [hHc, PMF.map_bind, PMF.map_comp]
    congr 1; funext cz
    congr 1; funext t
    congr 1; funext ph
    simp only [Function.comp_apply, Option.map_map]
    rfl
  rw [hL, hR, PMF.bind_bind]
  conv_lhs => rw [← map_bind_fiberD (FS.ansD : PMF (Fin 4 → Y)) (pa.dc.chal pa.st₀.mi)]
  rw [PMF.bind_bind]
  refine bind_congr_support _ fun ch hch => ?_
  rw [← bind_fiberD_attach]
  refine bind_congr_support _ fun ys hys => ?_
  rw [eq_of_mem_support_fiberD hch hys]

end Sim

end CALLA.LNP22
