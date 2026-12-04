import CALLA.LNP22.NIProt
import CALLA.FS.Views

/-! # The bridge: the Fiat–Shamir attempts are the interactive ones

For a statement of the family, `stOf (stAd st₀ A f F) M`, one attempt of `fsProt` with fresh
answers is exactly one interactive `attempt`. Its challenges are decoded from the answers
(`chDOf`), and `ρ` is drawn from `psiD`.

- **The core identity** (`coinD_bind_attCh`). The coins are drawn before the challenges, so the
  challenges move first. For fixed challenges, the components read at their offsets have the law
  of `attComp` (`comps_map_reads`).
- **The offsets of `z_i` lie in the box** (`abs_offI_le`) when the decoder's `R_i` has entries in
  `[−1, 1]` and `mi·d·q ≤ 2·Bo`, for every witness. Reading an offset's index then gives back the
  offset (`offOf_idxI`).
- **For completeness** (`idealAtt_map_eq`), the attempts map to the interactive view.
- **For zero-knowledge** (`realView_eq_attempt`), the real view of `FS/` keeps the hash answers.
  It is the interactive view followed by `withSeeds`, which redraws the answers from the decoder's
  fibre over the challenges (`fiberD`, a disintegration of `ansD`). -/

open ENNReal Matrix

namespace CALLA.LNP22

section Bridge

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M K : ℕ}

/-- **Offsets are bounded**: with `R_i`'s entries in `[−1, 1]`, `2·|R_i coef(Π_i x)|_j ≤ m_i d q`,
for every witness. -/
theorem abs_offI_le [NeZero q] (st : Stmt R d κ m r n s k N M K) (wt : Wit R m n r)
    (ch : Chal R q d k N M K st.mi) (hRi : ∀ i j l, |ch.Ri i j l| ≤ 1) (i : Fin K)
    (j : Fin 256) : 2 * |offI Rg st wt ch i j| ≤ st.mi i * d * q := by
  have hv : ∀ l, 2 * |ZMod.valMinAbs (coefPi Rg st wt.x i l)| ≤ (q : ℤ) := fun l => by
    have h := ZMod.natAbs_valMinAbs_le (coefPi Rg st wt.x i l)
    rw [Int.abs_eq_natAbs]
    have : 2 * (q / 2) ≤ q := Nat.mul_div_le q 2
    omega
  unfold offI
  simp only [mulVec, dotProduct]
  calc 2 * |∑ l, ch.Ri i j l * ZMod.valMinAbs (coefPi Rg st wt.x i l)|
      ≤ 2 * ∑ l, |ch.Ri i j l * ZMod.valMinAbs (coefPi Rg st wt.x i l)| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin (st.mi i) × Fin d, (q : ℤ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ => ?_
        rw [abs_mul]
        have h1 := hRi i j l
        have h2 := hv l
        have h0 : 0 ≤ |ZMod.valMinAbs (coefPi Rg st wt.x i l)| := abs_nonneg _
        nlinarith [abs_nonneg (ch.Ri i j l)]
    _ = st.mi i * d * q := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- An offset within `Bo` is recovered from its index. -/
theorem offOf_idxI {Bo : ℕ} (o : Fin 256 → ℤ) (h : ∀ j, 2 * |o j| ≤ 2 * Bo) :
    offOf Bo (idxI Bo o) = o := by
  funext j
  refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, ?_⟩
  have h1 : |o j| ≤ Bo := by linarith [h j]
  obtain ⟨h2, h3⟩ := abs_le.mp h1
  simp only [Set.mem_Ioc]
  push_cast
  constructor <;> omega

variable [Fintype Y] [Nonempty Y]

omit [CommRing R] [NeZero d] [Algebra (ZMod q) R] in
/-- The decoded challenges are decodings. -/
theorem mem_support_chDOf {dc : Dec Y R q d k N M K} {mi : Fin K → ℕ}
    {ch : Chal R q d k N M K mi} (h : ch ∈ (chDOf dc mi).support) : ∃ ys, ch = dc.chal mi ys := by
  rw [chDOf, PMF.support_map] at h
  obtain ⟨ys, -, rfl⟩ := h
  exact ⟨ys, rfl⟩

omit [CommRing R] [NeZero d] [Algebra (ZMod q) R] in
/-- The law of `R_i` is the decoder's on a uniform answer. -/
theorem chDOf_map_Ri (dc : Dec Y R q d k N M K) (mi : Fin K → ℕ) (i : Fin K) :
    (chDOf dc mi).map (fun ch => ch.Ri i) =
      (PMF.uniformOfFintype Y).map fun y => dc.Rs mi y i := by
  rw [chDOf, PMF.map_comp,
    show (fun ch : Chal R q d k N M K mi => ch.Ri i) ∘ dc.chal mi =
      (fun y => dc.Rs mi y i) ∘ fun ys : Fin 4 → Y => ys 0 from rfl,
    ← PMF.map_comp, FS.ansD, pmfPi_map_eval]

variable (pa : NIParams Y R q d κ m r n s k N M K) [Fintype R]

omit [Fintype Y] [Nonempty Y] in
/-- **For fixed challenges, the components read at their offsets are `attComp`.** -/
theorem comps_map_reads [NeZero q] (hBo : ∀ i, pa.st₀.mi i * d * q ≤ 2 * pa.Bo)
    (A : Matrix (Fin κ) (Fin m) R) (f : Fin N → Quad (Wu m n) R) (F : Fin M → Quad (Wu m n) R)
    (Mt : Matrix (Rows κ n s k) (Fin r) R) (w : (Fin m → R) × (Fin n → R)) (ρ : Fin r → R)
    (p : Fin k → R) (ch : Chal R q d k N M K pa.st₀.mi) (hRi : ∀ i j l, |ch.Ri i j l| ≤ 1) :
    (pa.comps Rg).map (fun cc => reads Rg (stOf (stAd pa.st₀ A f F) Mt) w
        (⟨ρ, p, cc.1, cc.2.1, cc.2.2⟩ : NICoin R d m r k K pa.Bo) ch) =
      attComp Rg (stOf (stAd pa.st₀ A f F) Mt) ⟨w.1, w.2, ρ⟩ pa.hσ pa.hσρ pa.hσi ch pa.Ms pa.Mz
        pa.Mρ := by
  set st := stOf (stAd pa.st₀ A f F) Mt
  set wt : Wit R m n r := ⟨w.1, w.2, ρ⟩
  have hbox : ∀ i j, 2 * |offI Rg st wt ch i j| ≤ 2 * pa.Bo := fun i j =>
    (abs_offI_le Rg st wt ch hRi i j).trans (by exact_mod_cast hBo i)
  rw [NIParams.comps]
  refine (prod3_map _ _ _
    (fun (a : Fin K → (Fin 256 → ℤ) × (OffIdx pa.Bo → Bool)) i =>
      readRej (a i) (idxI pa.Bo (offI Rg st wt ch i)))
    (fun b => readRej b (ch.c • w.1)) (fun b => readRej b (ch.c • ρ))).trans ?_
  rw [pmfPi_map (fun i => rejCoin (pa.st₀.σi i) (pa.hσi i) (pa.Ms i) (offOf pa.Bo))
    (fun i x => readRej x (idxI pa.Bo (offI Rg st wt ch i)))]
  simp only [rejCoin_map_readRej, offOf_idxI _ (hbox _)]
  rfl

/-- **The core identity**: one attempt's coins, then the challenges, is the interactive attempt
with `ρ ← psiD`. -/
theorem coinD_bind_attCh [NeZero q] (hR : ∀ y i j l, |pa.dc.Rs pa.st₀.mi y i j l| ≤ 1)
    (hBo : ∀ i, pa.st₀.mi i * d * q ≤ 2 * pa.Bo) (A : Matrix (Fin κ) (Fin m) R)
    (f : Fin N → Quad (Wu m n) R) (F : Fin M → Quad (Wu m n) R)
    (Mt : Matrix (Rows κ n s k) (Fin r) R) (w : (Fin m → R) × (Fin n → R)) :
    (pa.coinD Rg).bind (fun c => (chDOf pa.dc pa.st₀.mi).map
        (attCh Rg (stOf (stAd pa.st₀ A f F) Mt) w c)) =
      pa.psiD.bind fun ρ => attempt Rg (stOf (stAd pa.st₀ A f F) Mt) ⟨w.1, w.2, ρ⟩ pa.hσ pa.hσρ
        pa.hσi pa.padD (chDOf pa.dc pa.st₀.mi) pa.Ms pa.Mz pa.Mρ := by
  rw [NIParams.coinD, PMF.bind_bind]
  congr 1; funext ρ
  rw [PMF.bind_bind, attempt, PMF.bind_comm _ pa.padD]
  congr 1; funext p
  rw [PMF.bind_map]
  calc (pa.comps Rg).bind (fun cc => (chDOf pa.dc pa.st₀.mi).bind fun ch =>
        PMF.pure (attCh Rg (stOf (stAd pa.st₀ A f F) Mt) w
          (⟨ρ, p, cc.1, cc.2.1, cc.2.2⟩ : NICoin R d m r k K pa.Bo) ch))
      = (chDOf pa.dc pa.st₀.mi).bind fun ch => (pa.comps Rg).bind fun cc =>
        PMF.pure (attCh Rg (stOf (stAd pa.st₀ A f F) Mt) w
          (⟨ρ, p, cc.1, cc.2.1, cc.2.2⟩ : NICoin R d m r k K pa.Bo) ch) := PMF.bind_comm _ _ _
    _ = _ := by
        refine bind_congr_support _ fun ch hch => ?_
        obtain ⟨ys, rfl⟩ := mem_support_chDOf hch
        rw [← comps_map_reads Rg pa hBo A f F Mt w ρ p _ (hR (ys 0)), PMF.map_comp]
        rfl

omit [Fintype R] in
/-- An attempt that does not abort carries its own challenges. -/
theorem attCh_map_snd_map {Bo : ℕ} (st : Stmt R d κ m r n s k N M K)
    (w : (Fin m → R) × (Fin n → R)) (c : NICoin R d m r k K Bo) (ch : Chal R q d k N M K st.mi) :
    ((attCh Rg st w c ch).map Prod.snd).map (ch, ·) = attCh Rg st w c ch := by
  rcases h : attCh Rg st w c ch with _ | o
  · rfl
  · rw [attCh_eq_some Rg h]
    rfl

/-- **For completeness**: the attempts with fresh answers, mapped to the interactive view, are the
interactive attempt. -/
theorem idealAtt_map_eq [NeZero q] {PP : Type} (hR : ∀ y i j l, |pa.dc.Rs pa.st₀.mi y i j l| ≤ 1)
    (hBo : ∀ i, pa.st₀.mi i * d * q ≤ 2 * pa.Bo) (A : Matrix (Fin κ) (Fin m) R)
    (f : Fin N → Quad (Wu m n) R) (F : Fin M → Quad (Wu m n) R)
    (Mt : Matrix (Rows κ n s k) (Fin r) R) (pp : PP) (w : (Fin m → R) × (Fin n → R)) :
    ((fsProt Rg pa (PP := PP)).idealAtt pp (stOf (stAd pa.st₀ A f F) Mt) w).map
        (fun o => o.1.map ((pa.dc.chal pa.st₀.mi o.2), ·)) =
      pa.psiD.bind fun ρ => attempt Rg (stOf (stAd pa.st₀ A f F) Mt) ⟨w.1, w.2, ρ⟩ pa.hσ pa.hσρ
        pa.hσi pa.padD (chDOf pa.dc pa.st₀.mi) pa.Ms pa.Mz pa.Mρ := by
  rw [← coinD_bind_attCh Rg pa hR hBo, FS.FSProt.idealAtt, PMF.map_bind]
  congr 1; funext c
  rw [PMF.map_comp]
  refine Eq.trans ?_ (PMF.map_comp (pa.dc.chal pa.st₀.mi) FS.ansD
    (attCh Rg (stOf (stAd pa.st₀ A f F) Mt) w c)).symm
  congr 1; funext ys
  simp only [Function.comp_apply]
  exact attCh_map_snd_map Rg (stOf (stAd pa.st₀ A f F) Mt) w c (pa.dc.chal pa.st₀.mi ys)

/-- The answers redrawn from the decoder's fibre over the challenges; `none` stays `none`. -/
noncomputable def withSeeds (dc : Dec Y R q d k N M K) (mi : Fin K → ℕ) :
    Option (Chal R q d k N M K mi × Transcript R κ m r n s k K) →
      PMF (Option (Transcript R κ m r n s k K × (Fin 4 → Y)))
  | none => PMF.pure none
  | some (ch, tr) => (fiberD FS.ansD (dc.chal mi) ch).map fun ys => some (tr, ys)

/-- **For zero-knowledge**: the real view of `FS/` (the transcript and the answers) is the
interactive attempt, then the answers redrawn from the decoder's fibre. -/
theorem realView_eq_attempt [NeZero q] {PP : Type}
    (hR : ∀ y i j l, |pa.dc.Rs pa.st₀.mi y i j l| ≤ 1)
    (hBo : ∀ i, pa.st₀.mi i * d * q ≤ 2 * pa.Bo) (A : Matrix (Fin κ) (Fin m) R)
    (f : Fin N → Quad (Wu m n) R) (F : Fin M → Quad (Wu m n) R)
    (Mt : Matrix (Rows κ n s k) (Fin r) R) (pp : PP) (w : (Fin m → R) × (Fin n → R)) :
    (fsProt Rg pa (PP := PP)).realView pp (stOf (stAd pa.st₀ A f F) Mt) w =
      (pa.psiD.bind fun ρ => attempt Rg (stOf (stAd pa.st₀ A f F) Mt) ⟨w.1, w.2, ρ⟩ pa.hσ pa.hσρ
        pa.hσi pa.padD (chDOf pa.dc pa.st₀.mi) pa.Ms pa.Mz pa.Mρ).bind
        (withSeeds pa.dc pa.st₀.mi) := by
  rw [← coinD_bind_attCh Rg pa hR hBo, FS.FSProt.realView_eq, PMF.bind_bind]
  congr 1; funext c
  rw [PMF.bind_map]
  conv_lhs => rw [← map_bind_fiberD (FS.ansD : PMF (Fin 4 → Y)) (pa.dc.chal pa.st₀.mi)]
  rw [PMF.map_bind]
  refine bind_congr_support _ fun ch hch => ?_
  have hfib : ∀ ys ∈ (fiberD FS.ansD (pa.dc.chal pa.st₀.mi) ch).support,
      pa.dc.chal pa.st₀.mi ys = ch := fun ys hys => eq_of_mem_support_fiberD hch hys
  simp only [Function.comp_apply]
  rcases h : attCh Rg (stOf (stAd pa.st₀ A f F) Mt) w c ch with _ | o
  · refine (map_congr_support _ fun ys hys => ?_).trans (map_fun_const _ none)
    show ((attCh Rg (stOf (stAd pa.st₀ A f F) Mt) w c (pa.dc.chal pa.st₀.mi ys)).map
      Prod.snd).map (·, ys) = none
    rw [hfib ys hys, h]
    rfl
  · obtain rfl := attCh_eq_some Rg h
    refine map_congr_support _ fun ys hys => ?_
    show ((attCh Rg (stOf (stAd pa.st₀ A f F) Mt) w c (pa.dc.chal pa.st₀.mi ys)).map
      Prod.snd).map (·, ys) = _
    rw [hfib ys hys, h]
    rfl

end Bridge

end CALLA.LNP22
