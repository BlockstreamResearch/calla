import CALLA.LNP22.CP.Complete
import CALLA.FS.KS

/-! # Knowledge soundness of the commit-then-prove LNP22 (`fig:lnp22`, `section:lnp22`)

`cp_ks`: the commit-then-prove LNP22 `cpArg` is knowledge-sound with the replay extractor of the
Fiat–Shamir layer (`FS.fsExt`) for its verifier side `cpFS` (`FS.fs_ks_real`), since knowledge
soundness never runs the honest prover.

- **Its knowledge record** (`cpRec`): trees at the last round `c`; a tree's interpretation is the
  kernel vector of LNP22's extraction (an MSIS solution) or the opening `(x̄, ρ̄)` (`interpTs`,
  through a four-round view `ts4` of three-round proofs, `K = 0`); the witness is the relaxed
  opening with the tree's short parts `c̄ = c₁ − c₀`, `z̄ = z₁ − z₀`, `z̄_ρ = z_{ρ,1} − z_{ρ,0}`
  (`cpWitOf`); two trees with one root and different openings give an MSIS solution
  (`twoTs_isMSIS`); the bad answers are `ψBad` and `ϑBad` (`cpBad`).
- Every statement is good: the check pins the constraints, so a valid tree's are pinned. -/

open ENNReal Matrix OracleComp OracleSpec

namespace CALLA.LNP22

/-! ## Three rounds as four -/

section Adapter

variable {Y R : Type} [CommRing R] {q d κ m r n s k N M : ℕ} [Inhabited Y]

/-- Three answers as four, with a dummy projection answer first (`K = 0`). -/
def pad4 (ys : Fin 3 → Y) : Fin 4 → Y := Fin.cons default ys

/-- Three-round proofs in LNP22's four-round form. -/
def ts4 (ts : Fin 3 → Transcript R κ m r n s k 0 × (Fin 3 → Y)) :
    Fin 3 → Transcript R κ m r n s k 0 × (Fin 4 → Y) :=
  fun i => ((ts i).1, pad4 (ts i).2)

omit [CommRing R] in
theorem chal_pad4 (dc : Dec Y R q d k N M 0) (mi : Fin 0 → ℕ) (ys : Fin 3 → Y) :
    dc.chal mi (pad4 ys) = chal3 dc mi ys := by
  show (⟨_, _, _, _⟩ : Chal R q d k N M 0 mi) = ⟨_, _, _, _⟩
  congr 1
  exact Subsingleton.elim _ _

end Adapter

/-! ## The knowledge record -/

section Rec

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M : ℕ} (pa : CPParams Y R q d κ m r n s k N M) {PP : Type}
  (keyOf : PP → CALLA.LNP22.PP R κ m r n s k) (Xo : Type) [Inhabited Y]

/-- **The bad answers** of LNP22's rounds `ψ` and `ϑ` for an opening (`ψBad`, `ϑBad`); none at the
outer points or at the last round. -/
def cpBad (o : (Fin m → R) × (Fin r → R)) (z : Fin 3 × CPXc Xo R Y d κ m r n s k N M) (y : Y) :
    Prop :=
  match z with
  | (i, (Sum.inr (st, ((_, tB, tp), rest)), b)) =>
    if i = 0 then ψBad Rg st ⟨o.1, o.2⟩ tB tp (fun j => j.elim0) (fun j => j.elim0) (pa.dc.ψ y)
    else if i = 1 then
      match rest, b 0 with
      | some (phat, _), some y₀ =>
        ϑBad Rg st ⟨o.1, o.2⟩ tB tp (fun j => j.elim0) (fun j => j.elim0) (pa.dc.ψ y₀) phat
          (pa.dc.ϑ y)
      | _, _ => False
    else False
  | (_, (Sum.inl _, _)) => False

/-- **The witness of a tree's opening**: `(x̄, ρ̄)`, the message `t_B − B ρ̄`, and the tree's short
parts `z̄ = z₁ − z₀`, `z̄_ρ = z_{ρ,1} − z_{ρ,0}`, `c̄ = c₁ − c₀`. -/
def cpWitOf (x : CPStmt R d κ m r n s k N M) (ts : Fin 3 → Transcript R κ m r n s k 0 × (Fin 3 → Y))
    (o : (Fin m → R) × (Fin r → R)) : CPWit R m r n s :=
  ⟨o.1, o.2, x.2.1 - x.2.2.pp.B *ᵥ o.2, (ts 1).1.z - (ts 0).1.z, (ts 1).1.zρ - (ts 0).1.zρ,
    pa.dc.c ((ts 1).2 2) - pa.dc.c ((ts 0).2 2)⟩

instance : Inhabited (CPWit R m r n s) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

variable [Fintype R] [DecidableEq R] [Fintype Y] [Nonempty Y] [SampleableType Y]

omit [DecidableEq R] [Fintype Y] [Nonempty Y] [Inhabited Y] [Fintype R] [SampleableType Y] in
/-- **A valid tree's proofs pass the check**: the constraints are pinned, each transcript's `cm` is
the statement's, and `LNP22.verify` holds at its challenges. -/
theorem cpValid_check {C Z : Type} (eY : Y ≃ C × Z) (pp : PP) (x : CPStmt R d κ m r n s k N M)
    (ts : Fin 3 → Transcript R κ m r n s k 0 × (Fin 3 → Y))
    (hv : FS.ValidTree (cpFS Rg pa keyOf Xo) 2 eY pp x ts) (i : Fin 3) :
    Pinned pa (keyOf pp) x.2.2 ∧ (ts i).1.tA = x.1 ∧ (ts i).1.tB = x.2.1 ∧
      verify Rg x.2.2 (chal3 pa.dc x.2.2.mi (ts i).2) (ts i).1 := by
  classical
  have h := ((FS.FSProt.chain_check_iff (cpFS Rg pa keyOf Xo) pp x _ (ts i)).mp (hv.1 i)).2
  simpa [cpFS] using h

omit [DecidableEq R] [Fintype Y] [Nonempty Y] [Inhabited Y] [Fintype R] [SampleableType Y] in
/-- **A valid tree's proofs share the messages and the earlier answers.** -/
theorem cpValid_pre {C Z : Type} (eY : Y ≃ C × Z) (pp : PP) (x : CPStmt R d κ m r n s k N M)
    (ts : Fin 3 → Transcript R κ m r n s k 0 × (Fin 3 → Y))
    (hv : FS.ValidTree (cpFS Rg pa keyOf Xo) 2 eY pp x ts) (i : Fin 3) :
    (ts i).1.tp = (ts 0).1.tp ∧ (ts i).1.phat = (ts 0).1.phat ∧ (ts i).1.ty = (ts 0).1.ty ∧
      (ts i).1.tΦ = (ts 0).1.tΦ ∧ (ts i).1.v = (ts 0).1.v ∧ (ts i).2 0 = (ts 0).2 0 ∧
      (ts i).2 1 = (ts 0).2 1 := by
  have h := hv.2.1 i 0
  simp only [FS.FSProt.chain, cpFS, cpfx, Prod.mk.injEq, Sum.inr.injEq] at h
  obtain ⟨h1, hb⟩ := h
  simp at h1
  have e := congrArg (fun p => (p : Stmt R d κ m r n s k N M 0 × CPfx R κ n s k).2) h1
  simp only [Prod.mk.injEq, Option.some.injEq, true_and] at e
  have hb0 := congrFun hb 0
  have hb1 := congrFun hb 1
  simp [FS.before] at hb0 hb1
  exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2, hb0, hb1⟩

omit [DecidableEq R] [Fintype Y] [Nonempty Y] [Fintype R] [SampleableType Y] in
/-- **A valid tree, in four-round form, is an accepted tree** with checked norms. -/
theorem cpValid_accepts {C Z : Type} (eY : Y ≃ C × Z) (pp : PP) (x : CPStmt R d κ m r n s k N M)
    (ts : Fin 3 → Transcript R κ m r n s k 0 × (Fin 3 → Y))
    (hv : FS.ValidTree (cpFS Rg pa keyOf Xo) 2 eY pp x ts) :
    Tree.Accepts (st := x.2.2) Rg (treeOfTs pa.toNIParams x.2.2 (ts4 ts)) ∧
      ∀ i, normsOK Rg x.2.2 ((treeOfTs pa.toNIParams x.2.2 (ts4 ts)).tr i) := by
  refine treeOfTs_accepts_core Rg pa.toNIParams x.2.2 (ts4 ts) (fun i => ?_) (fun i j hj => ?_)
    (fun i => ?_)
  · obtain ⟨-, htA, htB, -⟩ := cpValid_check Rg pa keyOf Xo eY pp x ts hv i
    obtain ⟨-, htA0, htB0, -⟩ := cpValid_check Rg pa keyOf Xo eY pp x ts hv 0
    obtain ⟨htp, hph, hty, htΦ, hv', -, -⟩ := cpValid_pre Rg pa keyOf Xo eY pp x ts hv i
    exact ⟨htA.trans htA0.symm, htB.trans htB0.symm, htp, Subsingleton.elim _ _, hph, hty, htΦ,
      hv'⟩
  · obtain ⟨-, -, -, -, -, h0, h1⟩ := cpValid_pre Rg pa keyOf Xo eY pp x ts hv i
    fin_cases j
    · rfl
    · exact h0
    · exact h1
    · exact absurd hj (by decide)
  · show verify Rg x.2.2 (pa.dc.chal x.2.2.mi (pad4 (ts i).2)) (ts i).1
    rw [chal_pad4]
    exact (cpValid_check Rg pa keyOf Xo eY pp x ts hv i).2.2.2

omit [DecidableEq R] [Fintype Y] [Nonempty Y] [Fintype R] [SampleableType Y] in
theorem cpValid_c {Z : Type} (Cs : Finset R) (eY : Y ≃ ↥Cs × Z)
    (hdec : ∀ y, pa.dc.c y = ((eY y).1 : R)) (pp : PP) (x : CPStmt R d κ m r n s k N M)
    (ts : Fin 3 → Transcript R κ m r n s k 0 × (Fin 3 → Y))
    (hv : FS.ValidTree (cpFS Rg pa keyOf Xo) 2 eY pp x ts) :
    (∀ i, (treeOfTs (q := q) pa.toNIParams x.2.2 (ts4 ts)).c i ∈ Cs) ∧
      Function.Injective (treeOfTs (q := q) pa.toNIParams x.2.2 (ts4 ts)).c :=
  treeOfTs_c pa.toNIParams Cs eY hdec x.2.2 (ts4 ts) hv.2.2

variable [NeZero q] {Z : Type} (Cs : Finset R) (eY : Y ≃ ↥Cs × Z)
  (hdec : ∀ y, pa.dc.c y = ((eY y).1 : R)) (hstar : ∀ c ∈ Cs, Rg.star c = c)
  (hunit : ∀ c ∈ Cs, ∀ c' ∈ Cs, c ≠ c' → IsUnit (c - c'))
  (hshort : ∀ c ∈ Cs, ∀ c' ∈ Cs, ShortMul Rg pa.η (c - c')) (hη : 0 ≤ pa.η)

include hdec hη hshort in
omit [DecidableEq R] [Fintype Y] [Nonempty Y] [NeZero q] [Fintype R] [SampleableType Y] in
/-- **A tree's kernel vector is an MSIS solution** (`interpTs_inl`). -/
theorem cpRec_in (pp : PP) (x : CPStmt R d κ m r n s k N M)
    (ts : Fin 3 → Transcript R κ m r n s k 0 × (Fin 3 → Y))
    (hv : FS.ValidTree (cpFS Rg pa keyOf Xo) 2 eY pp x ts) (u : Fin m ⊕ Fin r → R)
    (he : interpTs (q := q) pa.toNIParams x.2.2 (ts4 ts) = Sum.inl u) :
    IsMSIS Rg (βks pa.st₀ pa.η) (fromCols (keyOf pp).A (keyOf pp).Aρ) u := by
  obtain ⟨tA, tB, cns⟩ := x
  obtain ⟨f, F, rfl⟩ : ∃ f F, cns = stK pa.st₀ (keyOf pp) f F :=
    ⟨_, _, (cpValid_check Rg pa keyOf Xo eY pp _ ts hv 0).1⟩
  obtain ⟨hT, hN⟩ := cpValid_accepts Rg pa keyOf Xo eY pp _ ts hv
  obtain ⟨hc, -⟩ := cpValid_c Rg pa keyOf Xo Cs eY hdec pp _ ts hv
  exact interpTs_inl Rg pa.toNIParams pa.st₀ (keyOf pp) f F hη hshort hT hN hc he

include hdec hη hunit hshort in
omit [DecidableEq R] [Fintype Y] [Nonempty Y] [NeZero q] [Fintype R] [SampleableType Y] in
/-- **Two trees with one root and different openings give an MSIS solution** (`twoTs_isMSIS`):
the root carries the statements' `t_A`, which the transcripts' `t_A` are. -/
theorem cpRec_two (pp : PP) (x x' : CPStmt R d κ m r n s k N M)
    (ts ts' : Fin 3 → Transcript R κ m r n s k 0 × (Fin 3 → Y))
    (hv : FS.ValidTree (cpFS Rg pa keyOf Xo) 2 eY pp x ts)
    (hv' : FS.ValidTree (cpFS Rg pa keyOf Xo) 2 eY pp x' ts')
    (hroot : (cpFS Rg pa keyOf Xo).root ((cpFS Rg pa keyOf Xo).chain.preOf pp x (ts 0) 2).1 =
      (cpFS Rg pa keyOf Xo).root ((cpFS Rg pa keyOf Xo).chain.preOf pp x' (ts' 0) 2).1)
    (o o' : (Fin m → R) × (Fin r → R))
    (he : interpTs (q := q) pa.toNIParams x.2.2 (ts4 ts) = Sum.inr o)
    (he' : interpTs (q := q) pa.toNIParams x'.2.2 (ts4 ts') = Sum.inr o') (hne : o ≠ o') :
    IsMSIS Rg (βks pa.st₀ pa.η) (fromCols (keyOf pp).A (keyOf pp).Aρ)
      (twoTs (q := q) pa.toNIParams x.2.2 x'.2.2 (Subsingleton.elim _ _) (ts4 ts) (ts4 ts')) := by
  obtain ⟨tA, tB, cns⟩ := x
  obtain ⟨tA', tB', cns'⟩ := x'
  have hA : tA = tA' := congrArg Prod.fst hroot
  obtain ⟨-, htA, -⟩ := cpValid_check Rg pa keyOf Xo eY pp _ ts hv 0
  obtain ⟨-, htA', -⟩ := cpValid_check Rg pa keyOf Xo eY pp _ ts' hv' 0
  obtain ⟨f, F, rfl⟩ : ∃ f F, cns = stK pa.st₀ (keyOf pp) f F :=
    ⟨_, _, (cpValid_check Rg pa keyOf Xo eY pp _ ts hv 0).1⟩
  obtain ⟨f', F', rfl⟩ : ∃ f F, cns' = stK pa.st₀ (keyOf pp) f F :=
    ⟨_, _, (cpValid_check Rg pa keyOf Xo eY pp _ ts' hv' 0).1⟩
  obtain ⟨hT, hN⟩ := cpValid_accepts Rg pa keyOf Xo eY pp _ ts hv
  obtain ⟨hT', hN'⟩ := cpValid_accepts Rg pa keyOf Xo eY pp _ ts' hv'
  obtain ⟨hc, hinj⟩ := cpValid_c Rg pa keyOf Xo Cs eY hdec pp _ ts hv
  obtain ⟨hc', hinj'⟩ := cpValid_c Rg pa keyOf Xo Cs eY hdec pp _ ts' hv'
  exact twoTs_isMSIS Rg pa.toNIParams pa.st₀ (keyOf pp) f f' F F' hη hunit hshort hT hN hT' hN'
    hc hc' hinj hinj' (show (ts' 0).1.tA = (ts 0).1.tA by rw [htA, htA', hA]) he he' hne

include hdec hstar hunit hshort in
omit [DecidableEq R] [Fintype Y] [Nonempty Y] [Fintype R] [SampleableType Y] in
/-- **An opening outside the bad sets is a witness**: the tree's `(x̄, ρ̄)` opens `t_A` (two
accepted transcripts and `c̄` invertible), `z̄ = c̄ x̄` and `z̄_ρ = c̄ ρ̄` are short, and `relTs`
gives the constraints with slack `γ`. -/
theorem cpRec_wit (pp : PP) (x : CPStmt R d κ m r n s k N M)
    (ts : Fin 3 → Transcript R κ m r n s k 0 × (Fin 3 → Y))
    (hv : FS.ValidTree (cpFS Rg pa keyOf Xo) 2 eY pp x ts) (o : (Fin m → R) × (Fin r → R))
    (he : interpTs (q := q) pa.toNIParams x.2.2 (ts4 ts) = Sum.inr o)
    (hnb : ∀ i : Fin 3, i < 2 →
      ¬ cpBad Rg pa Xo o (i, (cpFS Rg pa keyOf Xo).chain.preOf pp x (ts 0) i) ((ts 0).2 i)) :
    CPRel Rg pa (keyOf pp) x (cpWitOf pa x ts o) := by
  obtain ⟨tA, tB, cns⟩ := x
  obtain ⟨hpin, htA, htB, -⟩ := cpValid_check Rg pa keyOf Xo eY pp _ ts hv 0
  obtain ⟨f, F, rfl⟩ : ∃ f F, cns = stK pa.st₀ (keyOf pp) f F := ⟨_, _, hpin⟩
  obtain ⟨hT, hN⟩ := cpValid_accepts Rg pa keyOf Xo eY pp _ ts hv
  obtain ⟨hc, hinj⟩ := cpValid_c Rg pa keyOf Xo Cs eY hdec pp _ ts hv
  set T := treeOfTs (q := q) pa.toNIParams (stK pa.st₀ (keyOf pp) f F) (ts4 ts) with hTdef
  obtain ⟨-, rfl⟩ := interpTs_inr pa.toNIParams he
  have h01 : IsUnit (T.c 1 - T.c 0) :=
    hunit _ (hc 1) _ (hc 0) fun h => absurd (hinj h) (by decide)
  have hl : ∀ i, (keyOf pp).A *ᵥ T.z i + (keyOf pp).Aρ *ᵥ T.zρ i = T.c i • T.tA + T.ty :=
    fun i => (hT i).2.1
  have h0 := hnb 0 (by decide)
  have h1 := hnb 1 (by decide)
  have hψ : ¬ ψBad Rg (stK pa.st₀ (keyOf pp) f F) ⟨T.xbar, T.ρbar⟩ (ts4 ts 0).1.tB
      (ts4 ts 0).1.tp (pa.dc.Rs (stK pa.st₀ (keyOf pp) f F).mi ((ts4 ts 0).2 0))
      (ts4 ts 0).1.zs (pa.dc.ψ ((ts4 ts 0).2 1)) := by
    rw [show (ts4 ts 0).1.tB = tB from htB,
      show pa.dc.Rs (stK pa.st₀ (keyOf pp) f F).mi ((ts4 ts 0).2 0) = (fun j => j.elim0) from
        Subsingleton.elim _ _,
      show (ts4 ts 0).1.zs = (fun j => j.elim0) from Subsingleton.elim _ _]
    exact h0
  have hϑ : ¬ ϑBad Rg (stK pa.st₀ (keyOf pp) f F) ⟨T.xbar, T.ρbar⟩ (ts4 ts 0).1.tB
      (ts4 ts 0).1.tp (pa.dc.Rs (stK pa.st₀ (keyOf pp) f F).mi ((ts4 ts 0).2 0))
      (ts4 ts 0).1.zs (pa.dc.ψ ((ts4 ts 0).2 1)) (ts4 ts 0).1.phat
      (pa.dc.ϑ ((ts4 ts 0).2 2)) := by
    rw [show (ts4 ts 0).1.tB = tB from htB,
      show pa.dc.Rs (stK pa.st₀ (keyOf pp) f F).mi ((ts4 ts 0).2 0) = (fun j => j.elim0) from
        Subsingleton.elim _ _,
      show (ts4 ts 0).1.zs = (fun j => j.elim0) from Subsingleton.elim _ _]
    exact h1
  have hrel := relTs Rg pa.toNIParams (stK pa.st₀ (keyOf pp) f F) pa.γ hstar hunit hT hN hc hinj
    he (fun ⟨i, _⟩ => i.elim0) hψ hϑ
  refine ⟨hpin, ?_, ?_, Tree.smul_xbar h01, Tree.smul_ρbar h01, h01, hshort _ (hc 1) _ (hc 0),
    cnorm_sub_le Rg (hN 1).2.1 (hN 0).2.1, cnorm_sub_le Rg (hN 1).2.2 (hN 0).2.2, ?_⟩
  · show (keyOf pp).A *ᵥ T.xbar + (keyOf pp).Aρ *ᵥ T.ρbar = tA
    refine h01.smul_left_cancel.mp ?_
    rw [smul_add, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, Tree.smul_xbar h01,
      Tree.smul_ρbar h01,
      Matrix.mulVec_sub, Matrix.mulVec_sub]
    calc (keyOf pp).A *ᵥ T.z 1 - (keyOf pp).A *ᵥ T.z 0 +
          ((keyOf pp).Aρ *ᵥ T.zρ 1 - (keyOf pp).Aρ *ᵥ T.zρ 0) =
          ((keyOf pp).A *ᵥ T.z 1 + (keyOf pp).Aρ *ᵥ T.zρ 1) -
            ((keyOf pp).A *ᵥ T.z 0 + (keyOf pp).Aρ *ᵥ T.zρ 0) := by abel
      _ = (T.c 1 • T.tA + T.ty) - (T.c 0 • T.tA + T.ty) := by rw [hl 1, hl 0]
      _ = (T.c 1 - T.c 0) • tA := by
          rw [show T.tA = tA from htA, sub_smul]; abel
  · show tB = (keyOf pp).B *ᵥ T.ρbar + (tB - (keyOf pp).B *ᵥ T.ρbar)
    abel
  · have htB4 : (ts4 ts 0).1.tB = tB := htB
    simpa [cpWitOf, htB4, mOf] using hrel

omit [DecidableEq R] [Inhabited Y] in
/-- **The bad sets' bound**: at every point and opening, a uniform answer is bad with probability
at most `max (q^{−k}) (B/#R)` (`prob_ψBad_le`, `prob_ϑBad_le`; no projection round). -/
theorem cpBad_le [DecidableEq R] [Fact q.Prime] [SampleableType R] (B : ℕ)
    (hB : ∀ a : R, a ≠ 0 → ∀ b : R, (Finset.univ.filter fun x : R => x * a = b).card ≤ B)
    (hψU : 𝒟[pa.dc.ψ <$> ($ᵗ Y)] = 𝒟[$ᵗ (Fin k → Fin M ⊕ Fin 0 × Fin 256 → ZMod q)])
    (hϑU : 𝒟[pa.dc.ϑ <$> ($ᵗ Y)] = 𝒟[$ᵗ (Fin N ⊕ Fin k → R)])
    (o : (Fin m → R) × (Fin r → R)) (z : Fin 3 × CPXc Xo R Y d κ m r n s k N M) :
    (PMF.uniformOfFintype Y).toOuterMeasure {y | cpBad Rg pa Xo o z y} ≤
      max ((q : ℝ≥0∞) ^ k)⁻¹ (B / Fintype.card R) := by
  have hempty : (PMF.uniformOfFintype Y).toOuterMeasure {y : Y | False} = 0 := by simp
  obtain ⟨i, xin, b⟩ := z
  rcases xin with xo | ⟨st, ⟨⟨tA, tB, tp⟩, rest⟩⟩
  · simp [cpBad]
  by_cases h0 : i = 0
  · subst h0
    refine le_trans ?_ (le_max_left _ _)
    simp only [cpBad, if_true]
    rw [toOuterMeasure_uniform_comp pa.dc.ψ, probEvent_def, hψU, ← probEvent_def]
    exact prob_ψBad_le Rg st _ tB tp _ _
  by_cases h1 : i = 1
  · subst h1
    refine le_trans ?_ (le_max_right _ _)
    simp only [cpBad, h0, if_false, if_true]
    rcases rest with _ | ⟨phat, _⟩ <;> cases hb : b 0 <;> simp only [hempty, zero_le]
    rw [toOuterMeasure_uniform_comp pa.dc.ϑ, probEvent_def, hϑU, ← probEvent_def]
    exact prob_ϑBad_le Rg B hB st _ tB tp _ _ _ phat
  simp only [cpBad, h0, h1, if_false, hempty, zero_le]

include hdec hstar hunit hshort hη in
/-- **The knowledge record of the commit-then-prove LNP22**: trees at the round `c`, LNP22's
extraction (`interpTs`) on their four-round view, the two-tree MSIS solution (`twoTs`), the
witness of an opening with the tree's short parts, and the bad answers `cpBad`. -/
noncomputable def cpRec (ε : ℝ≥0∞)
    (hBad : ∀ o z, (PMF.uniformOfFintype Y).toOuterMeasure {y | cpBad Rg pa Xo o z y} ≤ ε) :
    FS.KSRec (cpFS Rg pa keyOf Xo) (fun pp st w => CPRel Rg pa (keyOf pp) st w) (↥Cs) Z
      ((Fin m → R) × (Fin r → R)) (Fin m ⊕ Fin r → R) where
  ℓ := 2
  eY := eY
  Good _ _ := True
  root_preOf _ _ _ _ := rfl
  stmt_bind _ x x' t t' h := by
    have h2 := Sum.inr.inj (congrArg (fun p => p.1) h)
    exact Prod.ext (congrArg (fun p => p.2.1.1) h2)
      (Prod.ext (congrArg (fun p => p.2.1.2.1) h2) (congrArg Prod.fst h2))
  extract _ x ts := interpTs (q := q) pa.toNIParams x.2.2 (ts4 ts)
  two _ x ts x' ts' :=
    twoTs (q := q) pa.toNIParams x.2.2 x'.2.2 (Subsingleton.elim _ _) (ts4 ts) (ts4 ts')
  wit _ x ts o := cpWitOf pa x ts o
  Bad _ o z y := cpBad Rg pa Xo o z y
  IsSol pp u := IsMSIS Rg (βks pa.st₀ pa.η) (fromCols (keyOf pp).A (keyOf pp).Aρ) u
  ε := ε
  hBad _ o z := hBad o z
  h_in pp x ts u _ hv he := cpRec_in Rg pa keyOf Xo Cs eY hdec hshort hη pp x ts hv u he
  h_two pp x ts x' ts' o o' _ _ hv hv' hroot he he' hne :=
    cpRec_two Rg pa keyOf Xo Cs eY hdec hunit hshort hη pp x x' ts ts' hv hv' hroot o o' he he' hne
  h_wit pp x ts o _ hv he hnb :=
    cpRec_wit Rg pa keyOf Xo Cs eY hdec hstar hunit hshort pp x ts hv o he hnb

variable [DecidableEq Xo] [DecidableEq Y] (ε : ℝ≥0∞)
  (hBad : ∀ o z, (PMF.uniformOfFintype Y).toOuterMeasure {y | cpBad Rg pa Xo o z y} ≤ ε)
  [Fintype Z] [Nonempty Z] [SampleableType Z]

/-- **The extractor of the commit-then-prove LNP22**: Fiat–Shamir's replay extractor for `cpFS`
with the record `cpRec`. -/
noncomputable def cpExt :
    Extractor PP (CPStmt R d κ m r n s k N M) (CPWit R m r n s) (CPProof R Y κ m r n s k)
      (CPX Xo R Y d κ m r n s k N M) Y :=
  FS.fsExt (cpFS Rg pa keyOf Xo) (cpRec Rg pa keyOf Xo Cs eY hdec hstar hunit hshort hη ε hBad)

/-- **Knowledge soundness of the commit-then-prove LNP22** (`thm:lnp22`, `section:lnp22`): for a
prover with at most `Q` queries, the knowledge error is at most
`3/#Y + (Q + 3)·2/#𝒞 + (Q + 3)·ε + Adv^MSIS(𝓑₁) + √((Q + 3)·Adv^MSIS(𝓑₂))`, with `𝓑₁`, `𝓑₂` the
reductions of `FS.fs_ks_real` run on the rest of a `Setup` that draws `[A ‖ A_ρ]` first. -/
theorem cp_ks (T Q : ℕ) (setup : ProbComp PP)
    (S : Matrix (Fin κ) (Fin m ⊕ Fin r) R → ProbComp PP)
    (hS : FS.lawP setup = (PMF.uniformOfFintype _).bind fun Mt => FS.lawP (S Mt))
    (hA : ∀ Mt, ∀ pp ∈ support (S Mt), fromCols (keyOf pp).A (keyOf pp).Aρ = Mt)
    (P : Prover PP (CPStmt R d κ m r n s k N M) (CPProof R Y κ m r n s k)
      (CPX Xo R Y d κ m r n s k N M) Y)
    (hQ : ∀ pp, IsQueryBoundP (P pp) IsHQuery Q) :
    (cpArg Rg pa keyOf Xo T).ksAdv setup
        (cpExt Rg pa keyOf Xo Cs eY hdec hstar hunit hshort hη ε hBad) P ≤
      3 * (Fintype.card Y : ℝ≥0∞)⁻¹ + (Q + 3) * (2 / Cs.card) + (Q + 3) * ε +
        msisAdv Rg (βks pa.st₀ pa.η) (fun Mt => FS.lawP (S Mt >>= FS.red₁ (cpFS Rg pa keyOf Xo)
          (cpRec Rg pa keyOf Xo Cs eY hdec hstar hunit hshort hη ε hBad) P)) +
        ENNReal.ofReal (Real.sqrt ((Q + 3 : ℝ) * (msisAdv Rg (βks pa.st₀ pa.η)
          (fun Mt => FS.lawP (S Mt >>= FS.red₂ (cpFS Rg pa keyOf Xo)
            (cpRec Rg pa keyOf Xo Cs eY hdec hstar hunit hshort hη ε hBad) P))).toReal)) := by
  haveI : Nonempty ↥Cs := ⟨(eY (Classical.arbitrary Y)).1⟩
  set K := cpRec Rg pa keyOf Xo Cs eY hdec hstar hunit hshort hη ε hBad
  have hk : (cpArg Rg pa keyOf Xo T).ksAdv setup (cpExt Rg pa keyOf Xo Cs eY hdec hstar hunit
      hshort hη ε hBad) P = ksAdvT setup (FS.fsArg (cpFS Rg pa keyOf Xo).chain
        (fun pp st w => CPRel Rg pa (keyOf pp) st w) (fun _ _ _ => False) (fun _ _ _ h => h.elim)
        T) (FS.fsExt (cpFS Rg pa keyOf Xo) K) P := rfl
  have h := FS.fs_ks_real (cpFS Rg pa keyOf Xo) K P setup (fun _ _ _ => False)
    (fun _ _ _ h => h.elim) T Q hQ fun _ _ _ _ => trivial
  have h1 : FS.solAdv (cpFS Rg pa keyOf Xo) K setup (FS.red₁ (cpFS Rg pa keyOf Xo) K P) ≤
      msisAdv Rg (βks pa.st₀ pa.η)
        (fun Mt => FS.lawP (S Mt >>= FS.red₁ (cpFS Rg pa keyOf Xo) K P)) :=
    probEvent_sol_le_msis Rg _ (fun pp => ((keyOf pp).A, (keyOf pp).Aρ)) setup S hS hA _
  have h2 : FS.solAdv (cpFS Rg pa keyOf Xo) K setup (FS.red₂ (cpFS Rg pa keyOf Xo) K P) ≤
      msisAdv Rg (βks pa.st₀ pa.η)
        (fun Mt => FS.lawP (S Mt >>= FS.red₂ (cpFS Rg pa keyOf Xo) K P)) :=
    probEvent_sol_le_msis Rg _ (fun pp => ((keyOf pp).A, (keyOf pp).Aρ)) setup S hS hA _
  rw [hk]
  refine h.trans ?_
  rw [Fintype.card_coe]
  push_cast
  gcongr
  all_goals first | exact le_rfl | exact h1 | exact h2 | exact PMF.apply_ne_top _ _

end Rec

end CALLA.LNP22
