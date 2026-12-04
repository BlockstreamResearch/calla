import CALLA.LNP22.NIProt
import CALLA.LNP22.KS
import CALLA.FS.Runs

/-! # Knowledge soundness of non-interactive LNP22

The LNP22 instance of the generic Fiat–Shamir knowledge soundness `FS.fs_ks_real`: a knowledge
record (`FS.KSRec`) for the chained protocol `(fsProt Rg pa).chain`.

- **Good statements** (`stK`): `st₀`'s widths and norms with the public key and their own
  constraints. The statements of `ni_complete` and `ni_zk` have this form (`stOf_stAd_eq_stK`).
- **The tree of three chained proofs** (`treeOfTs`). A valid tree (`FS.ValidTree`) has one last
  input: the statement, the messages up to the last round and the earlier answers. So its three
  proofs are the transcripts of one `Tree` (`treeOfTs_tr_ch`), accepted (`treeOfTs_accepts`).
- **Its interpretation** (`interpTs`): the kernel vector if nonzero, an MSIS solution
  (`interpTs_inl`); otherwise the opening `(x̄, ρ̄)`. Two trees with one first message and
  different openings give an MSIS solution (`twoTs_isMSIS`); an opening outside the bad sets is a
  witness (`relTs`).
- **The bad sets** (`niBad`, `niBad_le`): `R`, `ψ` or `ϑ` bad at a round's point, bounded from the
  decoder's laws.
- **The record** (`niRec`, `NIKSData.record`), **MSIS** (`probEvent_sol_le_msis`: `Setup` draws
  `[A ‖ A_ρ]` first) and **knowledge soundness** (`ni_ks`). -/

open ENNReal Matrix OracleComp

namespace CALLA.LNP22

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M K : ℕ} (pa : NIParams Y R q d κ m r n s k N M K)

/-- **The tree of three chained proofs**: the messages and the earlier answers of the first, the
last challenge and the responses of each. -/
def treeOfTs (st : Stmt R d κ m r n s k N M K)
    (ts : Fin 3 → Transcript R κ m r n s k K × (Fin 4 → Y)) :
    Tree R q d κ m r n s k N M K st.mi :=
  ⟨(ts 0).1.tA, (ts 0).1.tB, (ts 0).1.tp, (ts 0).1.zs, (ts 0).1.phat, (ts 0).1.ty, (ts 0).1.tΦ,
    (ts 0).1.v, pa.dc.Rs st.mi ((ts 0).2 0), pa.dc.ψ ((ts 0).2 1), pa.dc.ϑ ((ts 0).2 2),
    fun i => pa.dc.c ((ts i).2 3), fun i => (ts i).1.z, fun i => (ts i).1.zρ⟩

/-- **A statement with a public key**: `st₀`'s widths and norm data, the key `key` and the
constraints `f`, `F`. -/
def stK (st₀ : Stmt R d κ m r n s k N M K) (key : CALLA.LNP22.PP R κ m r n s k)
    (f : Fin N → Quad (Wu m n) R) (F : Fin M → Quad (Wu m n) R) : Stmt R d κ m r n s k N M K :=
  { st₀ with pp := key, f := f, F := F }

omit [CommRing R] [NeZero d] [Algebra (ZMod q) R] in
/-- A statement with the reference statement's projections, norm data and slots is the reference
statement with its own key and constraints. -/
theorem eq_stK {st st₀ : Stmt R d κ m r n s k N M K}
    (hmi : st.mi = st₀.mi) (hPm : HEq st.Pm st₀.Pm) (hb : st.bound = st₀.bound)
    (hpos : st.pos = st₀.pos) (hσ : st.σ = st₀.σ) (hσρ : st.σρ = st₀.σρ) (hσi : st.σi = st₀.σi) :
    st = stK st₀ st.pp st.f st.F := by
  obtain ⟨pp, f, F, mi, Pm, bound, pos, σ, σρ, σi⟩ := st
  obtain ⟨pp₀, f₀, F₀, mi₀, Pm₀, bound₀, pos₀, σ₀, σρ₀, σi₀⟩ := st₀
  dsimp only at hmi hPm hb hpos hσ hσρ hσi
  subst hmi hb hpos hσ hσρ hσi
  cases hPm
  rfl

/-- The public key of the zero-knowledge statements: `A`, and the rows of `Mt`. -/
def keyOf (A : Matrix (Fin κ) (Fin m) R) (Mt : Matrix (Rows κ n s k) (Fin r) R) :
    CALLA.LNP22.PP R κ m r n s k :=
  ⟨A, Mt.submatrix Sum.inl id, Mt.submatrix (Sum.inr ∘ Sum.inl) id,
    Mt.submatrix (Sum.inr ∘ Sum.inr ∘ Sum.inl) id, Mt (Sum.inr (Sum.inr (Sum.inr ())))⟩

omit [CommRing R] [NeZero d] in
/-- **The zero-knowledge and completeness statements have the good form**: `stOf (stAd st₀ A f F)
Mt` is `st₀` with the key `keyOf A Mt` and the constraints `f`, `F`. So one family can meet the
hypotheses of `ni_complete`, `ni_zk` and `ni_ks`: `fam pp st := ∃ f F, st = stK pa.st₀ (ppK pp) f F`
with `D.st₀ := pa.st₀`, for a `Setup` whose key is `keyOf A Mt` with the public `A` and rows. -/
theorem stOf_stAd_eq_stK (st₀ : Stmt R d κ m r n s k N M K) (A : Matrix (Fin κ) (Fin m) R)
    (f : Fin N → Quad (Wu m n) R) (F : Fin M → Quad (Wu m n) R)
    (Mt : Matrix (Rows κ n s k) (Fin r) R) : stOf (stAd st₀ A f F) Mt = stK st₀ (keyOf A Mt) f F :=
  rfl

section Tree

variable [Fintype R] {PP : Type}

omit [NeZero d] [Algebra (ZMod q) R] [Fintype R] in
/-- **The tree's transcripts and challenges**, from the proofs' messages and first three answers
agreeing with proof `0`'s. -/
theorem treeOfTs_core (st : Stmt R d κ m r n s k N M K)
    (ts : Fin 3 → Transcript R κ m r n s k K × (Fin 4 → Y)) (i : Fin 3)
    (hm : (ts i).1.tA = (ts 0).1.tA ∧ (ts i).1.tB = (ts 0).1.tB ∧ (ts i).1.tp = (ts 0).1.tp ∧
      (ts i).1.zs = (ts 0).1.zs ∧ (ts i).1.phat = (ts 0).1.phat ∧ (ts i).1.ty = (ts 0).1.ty ∧
      (ts i).1.tΦ = (ts 0).1.tΦ ∧ (ts i).1.v = (ts 0).1.v)
    (hy : ∀ j : Fin 4, j < 3 → (ts i).2 j = (ts 0).2 j) :
    (treeOfTs pa st ts).tr i = (ts i).1 ∧
      (treeOfTs pa st ts).ch i = pa.dc.chal st.mi (ts i).2 := by
  obtain ⟨htA, htB, htp, hzs, hphat, hty, htΦ, hv⟩ := hm
  refine ⟨?_, ?_⟩
  · simp only [Tree.tr, treeOfTs]
    rw [← htA, ← htB, ← htp, ← hzs, ← hphat, ← hty, ← htΦ, ← hv]
  · simp only [Tree.ch, treeOfTs, Dec.chal]
    rw [hy 0 (by decide), hy 1 (by decide), hy 2 (by decide)]

omit [Fintype R] in
/-- **A tree of accepted proofs is accepted**: with the messages and first three answers of proof
`0`, and every proof accepted at its own challenges, the tree passes the equality checks and its
transcripts' norms. -/
theorem treeOfTs_accepts_core (st : Stmt R d κ m r n s k N M K)
    (ts : Fin 3 → Transcript R κ m r n s k K × (Fin 4 → Y))
    (hm : ∀ i, (ts i).1.tA = (ts 0).1.tA ∧ (ts i).1.tB = (ts 0).1.tB ∧ (ts i).1.tp = (ts 0).1.tp ∧
      (ts i).1.zs = (ts 0).1.zs ∧ (ts i).1.phat = (ts 0).1.phat ∧ (ts i).1.ty = (ts 0).1.ty ∧
      (ts i).1.tΦ = (ts 0).1.tΦ ∧ (ts i).1.v = (ts 0).1.v)
    (hy : ∀ i (j : Fin 4), j < 3 → (ts i).2 j = (ts 0).2 j)
    (hver : ∀ i, verify Rg st (pa.dc.chal st.mi (ts i).2) (ts i).1) :
    Tree.Accepts (st := st) Rg (treeOfTs pa st ts) ∧
      ∀ i, normsOK Rg st ((treeOfTs pa st ts).tr i) := by
  have htc := fun i => treeOfTs_core pa st ts i (hm i) (hy i)
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [(htc i).1, (htc i).2]
    exact (hver i).2
  · rw [(htc i).1]
    exact (hver i).1

/-- **One last input, one tree**: proofs with the same last input are the tree's transcripts. -/
theorem treeOfTs_tr_ch (pp : PP) (st : Stmt R d κ m r n s k N M K)
    (ts : Fin 3 → Transcript R κ m r n s k K × (Fin 4 → Y))
    (hpre : ∀ i, (fsProt (PP := PP) Rg pa).chain.preOf pp st (ts i) 3 =
      (fsProt (PP := PP) Rg pa).chain.preOf pp st (ts 0) 3) (i : Fin 3) :
    (treeOfTs pa st ts).tr i = (ts i).1 ∧
      (treeOfTs pa st ts).ch i = pa.dc.chal st.mi (ts i).2 := by
  have h := hpre i
  have hm : pfx 3 (ts i).1 = pfx 3 (ts 0).1 := by
    have := congrArg (fun p => p.1.2) h
    simpa [FS.FSProt.chain, fsProt] using this
  have hy : ∀ j : Fin 4, j < 3 → (ts i).2 j = (ts 0).2 j :=
    FS.FSProt.chain_preOf_eq (fsProt (PP := PP) Rg pa) h
  simp [pfx] at hm
  obtain ⟨⟨htA, htB, htp⟩, hzs, hphat, hty, htΦ, hv⟩ := hm
  exact treeOfTs_core pa st ts i ⟨htA, htB, htp, hzs, hphat, hty, htΦ, hv⟩ hy

/-- **A valid tree's proofs are accepted**: the tree passes the equality checks, and its
transcripts' norms are checked. -/
theorem treeOfTs_accepts {C Z : Type} (eY : Y ≃ C × Z) (pp : PP) (st : Stmt R d κ m r n s k N M K)
    (ts : Fin 3 → Transcript R κ m r n s k K × (Fin 4 → Y))
    (hv : FS.ValidTree (fsProt (PP := PP) Rg pa) 3 eY pp st ts) :
    Tree.Accepts (st := st) Rg (treeOfTs pa st ts) ∧
      ∀ i, normsOK Rg st ((treeOfTs pa st ts).tr i) := by
  obtain ⟨hck, hpre, -⟩ := hv
  have hver : ∀ i, verify Rg st (pa.dc.chal st.mi (ts i).2) (ts i).1 := fun i => by
    have h := ((FS.FSProt.chain_check_iff (fsProt (PP := PP) Rg pa) pp st _ (ts i)).mp (hck i)).2
    simpa [fsProt] using h
  have htc := treeOfTs_tr_ch Rg pa pp st ts fun i => hpre i 0
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [(htc i).1, (htc i).2]
    exact (hver i).2
  · rw [(htc i).1]
    exact (hver i).1

omit [Fintype R] [NeZero d] [Algebra (ZMod q) R] in
/-- **The tree's challenges** are in the challenge set, and distinct. -/
theorem treeOfTs_c {Z : Type} (Cs : Finset R) (eY : Y ≃ ↥Cs × Z)
    (hdec : ∀ y, pa.dc.c y = ((eY y).1 : R)) (st : Stmt R d κ m r n s k N M K)
    (ts : Fin 3 → Transcript R κ m r n s k K × (Fin 4 → Y))
    (hinj : Function.Injective fun i => (eY ((ts i).2 3)).1) :
    (∀ i, (treeOfTs pa st ts).c i ∈ Cs) ∧ Function.Injective (treeOfTs pa st ts).c := by
  refine ⟨fun i => ?_, fun i j h => hinj (Subtype.val_injective ?_)⟩
  · show pa.dc.c ((ts i).2 3) ∈ Cs
    rw [hdec]
    exact (eY ((ts i).2 3)).1.2
  · have h' : pa.dc.c ((ts i).2 3) = pa.dc.c ((ts j).2 3) := h
    rwa [hdec, hdec] at h'

end Tree

/-! ## The interpretation -/

section Interp

open scoped Classical in
/-- The tree's kernel vector if it is nonzero, else its opening `(x̄, ρ̄)`. -/
noncomputable def interpTs (st : Stmt R d κ m r n s k N M K)
    (ts : Fin 3 → Transcript R κ m r n s k K × (Fin 4 → Y)) :
    (Fin m ⊕ Fin r → R) ⊕ ((Fin m → R) × (Fin r → R)) :=
  if (treeOfTs (q := q) pa st ts).ker = 0 then
    Sum.inr ((treeOfTs (q := q) pa st ts).xbar, (treeOfTs (q := q) pa st ts).ρbar)
  else Sum.inl (Sum.elim (treeOfTs (q := q) pa st ts).ker.1 (treeOfTs (q := q) pa st ts).ker.2)

omit [NeZero d] [Algebra (ZMod q) R] in
/-- An opening of the interpretation is the tree's, and its kernel vector is zero. -/
theorem interpTs_inr {st : Stmt R d κ m r n s k N M K}
    {ts : Fin 3 → Transcript R κ m r n s k K × (Fin 4 → Y)} {o : (Fin m → R) × (Fin r → R)}
    (h : interpTs (q := q) pa st ts = Sum.inr o) :
    (treeOfTs (q := q) pa st ts).ker = 0 ∧
      o = ((treeOfTs (q := q) pa st ts).xbar, (treeOfTs (q := q) pa st ts).ρbar) := by
  classical
  unfold interpTs at h
  split_ifs at h with hk
  exact ⟨hk, ((Sum.inr.injEq _ _).mp h).symm⟩

/-- **The tree's kernel vector is an MSIS solution**, for a good statement. -/
theorem interpTs_inl (st₀ : Stmt R d κ m r n s k N M K)
    (key : CALLA.LNP22.PP R κ m r n s k) (f : Fin N → Quad (Wu m n) R)
    (F : Fin M → Quad (Wu m n) R) {η : ℝ} (hη : 0 ≤ η) {Cs : Finset R}
    (hshort : ∀ c ∈ Cs, ∀ c' ∈ Cs, ShortMul Rg η (c - c'))
    {ts : Fin 3 → Transcript R κ m r n s k K × (Fin 4 → Y)}
    (hT : Tree.Accepts (st := stK st₀ key f F) Rg (treeOfTs pa (stK st₀ key f F) ts))
    (hN : ∀ i, normsOK Rg (stK st₀ key f F) ((treeOfTs pa (stK st₀ key f F) ts).tr i))
    (hc : ∀ i, (treeOfTs (q := q) pa (stK st₀ key f F) ts).c i ∈ Cs) {u : Fin m ⊕ Fin r → R}
    (h : interpTs (q := q) pa (stK st₀ key f F) ts = Sum.inl u) :
    IsMSIS Rg (βks st₀ η) (fromCols key.A key.Aρ) u := by
  classical
  unfold interpTs at h
  split_ifs at h with hk
  obtain rfl := (Sum.inl.injEq _ _).mp h |>.symm
  have hb := Tree.cnorm_ker_le Rg hη hN fun i j => hshort _ (hc i) _ (hc j)
  exact isMSIS_of_cnorm Rg _ _ _ hk (Tree.ker_mem (st := stK st₀ key f F) (Rg := Rg) hT) hb.1 hb.2

/-- The kernel vector of two trees. -/
def twoTs (st st' : Stmt R d κ m r n s k N M K) (hmi : st'.mi = st.mi)
    (ts ts' : Fin 3 → Transcript R κ m r n s k K × (Fin 4 → Y)) : Fin m ⊕ Fin r → R :=
  Sum.elim (Tree.ker2 (treeOfTs (q := q) pa st ts) (hmi ▸ treeOfTs (q := q) pa st' ts')).1
    (Tree.ker2 (treeOfTs (q := q) pa st ts) (hmi ▸ treeOfTs (q := q) pa st' ts')).2

/-- **Two trees at good statements with the same first message and different openings give an
MSIS solution.** -/
theorem twoTs_isMSIS (st₀ : Stmt R d κ m r n s k N M K)
    (key : CALLA.LNP22.PP R κ m r n s k) (f f' : Fin N → Quad (Wu m n) R)
    (F F' : Fin M → Quad (Wu m n) R) {η : ℝ} (hη : 0 ≤ η) {Cs : Finset R}
    (hunit : ∀ c ∈ Cs, ∀ c' ∈ Cs, c ≠ c' → IsUnit (c - c'))
    (hshort : ∀ c ∈ Cs, ∀ c' ∈ Cs, ShortMul Rg η (c - c'))
    {ts ts' : Fin 3 → Transcript R κ m r n s k K × (Fin 4 → Y)} {o o' : (Fin m → R) × (Fin r → R)}
    (hT : Tree.Accepts (st := stK st₀ key f F) Rg (treeOfTs pa (stK st₀ key f F) ts))
    (hN : ∀ i, normsOK Rg (stK st₀ key f F) ((treeOfTs pa (stK st₀ key f F) ts).tr i))
    (hT' : Tree.Accepts (st := stK st₀ key f' F') Rg (treeOfTs pa (stK st₀ key f' F') ts'))
    (hN' : ∀ i, normsOK Rg (stK st₀ key f' F') ((treeOfTs pa (stK st₀ key f' F') ts').tr i))
    (hc : ∀ i, (treeOfTs (q := q) pa (stK st₀ key f F) ts).c i ∈ Cs)
    (hc' : ∀ i, (treeOfTs (q := q) pa (stK st₀ key f' F') ts').c i ∈ Cs)
    (hinj : Function.Injective (treeOfTs (q := q) pa (stK st₀ key f F) ts).c)
    (hinj' : Function.Injective (treeOfTs (q := q) pa (stK st₀ key f' F') ts').c)
    (htA : (ts' 0).1.tA = (ts 0).1.tA)
    (hi : interpTs (q := q) pa (stK st₀ key f F) ts = Sum.inr o)
    (hi' : interpTs (q := q) pa (stK st₀ key f' F') ts' = Sum.inr o') (hne : o ≠ o') :
    IsMSIS Rg (βks st₀ η) (fromCols key.A key.Aρ)
      (twoTs (q := q) pa (stK st₀ key f F) (stK st₀ key f' F') rfl ts ts') := by
  set T := treeOfTs (q := q) pa (stK st₀ key f F) ts
  set T' : Tree R q d κ m r n s k N M K st₀.mi := treeOfTs (q := q) pa (stK st₀ key f' F') ts'
  obtain ⟨-, rfl⟩ := interpTs_inr pa hi
  obtain ⟨-, rfl⟩ := interpTs_inr pa hi'
  have h01 : IsUnit (T.c 1 - T.c 0) := hunit _ (hc 1) _ (hc 0) fun h => absurd (hinj h) (by decide)
  have h01' : IsUnit (T'.c 1 - T'.c 0) :=
    hunit _ (hc' 1) _ (hc' 0) fun h => absurd (hinj' h) (by decide)
  have h0 : Tree.ker2 T T' ≠ 0 := by
    intro h
    have hd := (Tree.ker2_eq_zero_iff h01').mp h
    obtain ⟨hx, hρ⟩ := Tree.extracted_eq h01 hd
    exact hne (Prod.ext hx hρ)
  have hk2 := ker2_mem_of_linear (st := stK st₀ key f F) key.A key.Aρ T T'
    (fun i => (hT i).2.1) (fun i => (hT' i).2.1) htA
  have hb := Tree.cnorm_ker2_le (st := stK st₀ key f F) Rg hη hN hN'
    (hshort _ (hc 1) _ (hc 0)) (hshort _ (hc' 1) _ (hc' 0))
  exact isMSIS_of_cnorm Rg _ _ _ h0 hk2 hb.1 hb.2

/-- `twoTs_isMSIS` for statements equal to good ones, with any proof that their projections agree:
the comparison of the statements happens here, on free constraints. -/
theorem twoTs_isMSIS_of_eq (st₀ : Stmt R d κ m r n s k N M K)
    (key : CALLA.LNP22.PP R κ m r n s k) {st st' : Stmt R d κ m r n s k N M K}
    {f f' : Fin N → Quad (Wu m n) R} {F F' : Fin M → Quad (Wu m n) R}
    (hst : st = stK st₀ key f F) (hst' : st' = stK st₀ key f' F') (hmi : st'.mi = st.mi) {η : ℝ}
    (hη : 0 ≤ η) {Cs : Finset R} (hunit : ∀ c ∈ Cs, ∀ c' ∈ Cs, c ≠ c' → IsUnit (c - c'))
    (hshort : ∀ c ∈ Cs, ∀ c' ∈ Cs, ShortMul Rg η (c - c'))
    {ts ts' : Fin 3 → Transcript R κ m r n s k K × (Fin 4 → Y)} {o o' : (Fin m → R) × (Fin r → R)}
    (hT : Tree.Accepts (st := st) Rg (treeOfTs pa st ts))
    (hN : ∀ i, normsOK Rg st ((treeOfTs pa st ts).tr i))
    (hT' : Tree.Accepts (st := st') Rg (treeOfTs pa st' ts'))
    (hN' : ∀ i, normsOK Rg st' ((treeOfTs pa st' ts').tr i))
    (hc : ∀ i, (treeOfTs (q := q) pa st ts).c i ∈ Cs)
    (hc' : ∀ i, (treeOfTs (q := q) pa st' ts').c i ∈ Cs)
    (hinj : Function.Injective (treeOfTs (q := q) pa st ts).c)
    (hinj' : Function.Injective (treeOfTs (q := q) pa st' ts').c)
    (htA : (ts' 0).1.tA = (ts 0).1.tA) (hi : interpTs (q := q) pa st ts = Sum.inr o)
    (hi' : interpTs (q := q) pa st' ts' = Sum.inr o') (hne : o ≠ o') :
    IsMSIS Rg (βks st₀ η) (fromCols key.A key.Aρ) (twoTs (q := q) pa st st' hmi ts ts') := by
  subst hst hst'
  exact twoTs_isMSIS Rg pa st₀ key f f' F F' hη hunit hshort hT hN hT' hN' hc hc' hinj hinj' htA hi
    hi' hne

/-- **An opening outside the bad sets is a witness** of `R_LNP22(γ)`, at a good statement. -/
theorem relTs [NeZero q] (st : Stmt R d κ m r n s k N M K) (γ : ℝ) {Cs : Finset R}
    (hstar : ∀ c ∈ Cs, Rg.star c = c) (hunit : ∀ c ∈ Cs, ∀ c' ∈ Cs, c ≠ c' → IsUnit (c - c'))
    {ts : Fin 3 → Transcript R κ m r n s k K × (Fin 4 → Y)} {o : (Fin m → R) × (Fin r → R)}
    (hT : Tree.Accepts (st := st) Rg (treeOfTs pa st ts))
    (hN : ∀ i, normsOK Rg st ((treeOfTs pa st ts).tr i))
    (hc : ∀ i, (treeOfTs (q := q) pa st ts).c i ∈ Cs)
    (hinj : Function.Injective (treeOfTs (q := q) pa st ts).c)
    (hi : interpTs (q := q) pa st ts = Sum.inr o)
    (hR : ¬ RBad Rg st ⟨o.1, o.2⟩ (ts 0).1.tB γ (pa.dc.Rs st.mi ((ts 0).2 0)))
    (hψ : ¬ ψBad Rg st ⟨o.1, o.2⟩ (ts 0).1.tB (ts 0).1.tp (pa.dc.Rs st.mi ((ts 0).2 0))
      (ts 0).1.zs (pa.dc.ψ ((ts 0).2 1)))
    (hϑ : ¬ ϑBad Rg st ⟨o.1, o.2⟩ (ts 0).1.tB (ts 0).1.tp (pa.dc.Rs st.mi ((ts 0).2 0))
      (ts 0).1.zs (pa.dc.ψ ((ts 0).2 1)) (ts 0).1.phat (pa.dc.ϑ ((ts 0).2 2))) :
    Rel Rg γ st o.1 (mOf st ⟨o.1, o.2⟩ (ts 0).1.tB ∘ Sum.inl) := by
  set T := treeOfTs (q := q) pa st ts
  obtain ⟨hk, ho⟩ := interpTs_inr pa hi
  have hu : ∀ i j, i ≠ j → IsUnit (T.c i - T.c j) :=
    fun i j hij => hunit _ (hc i) _ (hc j) fun h => hij (hinj h)
  have hd : T.diffKer ⟨o.1, o.2⟩ = 0 := by
    rw [ho]; exact diffKer_opening _ (hu 1 0 (by decide))
  exact Tree.rel_of_tree (st := st) (O := ⟨o.1, o.2⟩) (Rg := Rg) γ hT (hN 0)
    (hu 1 0 (by decide)) (hu 2 0 (by decide)) (hu 2 1 (by decide)) (fun i => hstar _ (hc i)) hk hd
    hR hψ hϑ

end Interp

/-! ## The bad sets -/

section Bad

/-- An opening with the `t_B` it opens: `(x̄, ρ̄)`, `t_B`. -/
abbrev NIOp (R : Type) (m r n s : ℕ) := ((Fin m → R) × (Fin r → R)) × (L n s → R)

/-- **The bad answers of a round's point**, for an opening: `R` bad (`RBad`, read at `st₀` with
the point's public key, which agrees with every good statement), `ψ` bad (`ψBad`) or `ϑ` bad
(`ϑBad`), with the messages and earlier answers the point carries. -/
def niBad (st₀ : Stmt R d κ m r n s k N M K) (γ : ℝ) (o : NIOp R m r n s)
    (z : Fin 4 × (HIn R d κ m r n s k N M K × (Fin 4 → Option Y))) (y : Y) : Prop :=
  match z with
  | (i, ((st, ((_, tB, tp), rest)), b)) =>
    if i = 0 then RBad Rg (stK st₀ st.pp st₀.f st₀.F) ⟨o.1.1, o.1.2⟩ tB γ (pa.dc.Rs st₀.mi y)
    else if i = 1 then
      match rest, b 0 with
      | some (zs, _), some y₀ =>
        ψBad Rg st ⟨o.1.1, o.1.2⟩ tB tp (pa.dc.Rs st.mi y₀) zs (pa.dc.ψ y)
      | _, _ => False
    else if i = 2 then
      match rest, b 0, b 1 with
      | some (zs, some (phat, _)), some y₀, some y₁ =>
        ϑBad Rg st ⟨o.1.1, o.1.2⟩ tB tp (pa.dc.Rs st.mi y₀) zs (pa.dc.ψ y₁) phat (pa.dc.ϑ y)
      | _, _, _ => False
    else False

variable [Fintype Y] [Nonempty Y] [SampleableType Y]

/-- A uniform answer's event, read through a decoder, is an event of the decoded law. -/
theorem toOuterMeasure_uniform_comp {α : Type} (f : Y → α) (p : α → Prop) :
    (PMF.uniformOfFintype Y).toOuterMeasure {y | p (f y)} = Pr[p | f <$> ($ᵗ Y)] := by
  rw [probEvent_map, probEvent_uniform]
  rfl

/-- **The bad sets' bound**: at every point and opening, a uniform answer is bad with probability
at most `max (K·ε) (max (q^{−k}) (B/#R))`. -/
theorem niBad_le [Fintype R] [DecidableEq R] [NeZero q] [Fact q.Prime] [SampleableType R]
    (st₀ : Stmt R d κ m r n s k N M K) (γ : ℝ) (εp : ℝ≥0∞)
    (hRproj : ∀ i, Projection q ((fun Rc => Rc i) <$> (pa.dc.Rs st₀.mi <$> ($ᵗ Y))) εp)
    (hγ : ∀ i, 2 * st₀.σi i * Real.sqrt (512 / 26) ≤ γ * st₀.bound i)
    (hq : ∀ i, γ * st₀.bound i < q / (41 * (st₀.mi i * d))) (B : ℕ)
    (hB : ∀ a : R, a ≠ 0 → ∀ b : R, (Finset.univ.filter fun x : R => x * a = b).card ≤ B)
    (hψU : 𝒟[pa.dc.ψ <$> ($ᵗ Y)] = 𝒟[$ᵗ (Fin k → Fin M ⊕ Fin K × Fin 256 → ZMod q)])
    (hϑU : 𝒟[pa.dc.ϑ <$> ($ᵗ Y)] = 𝒟[$ᵗ (Fin N ⊕ Fin k → R)])
    (o : NIOp R m r n s) (z : Fin 4 × (HIn R d κ m r n s k N M K × (Fin 4 → Option Y))) :
    (PMF.uniformOfFintype Y).toOuterMeasure {y | niBad Rg pa st₀ γ o z y} ≤
      max (K * εp) (max ((q : ℝ≥0∞) ^ k)⁻¹ (B / Fintype.card R)) := by
  obtain ⟨i, ⟨st, ⟨⟨tA, tB, tp⟩, rest⟩⟩, b⟩ := z
  have hempty : (PMF.uniformOfFintype Y).toOuterMeasure {y : Y | False} = 0 := by simp
  by_cases h0 : i = 0
  · subst h0
    refine le_trans ?_ (le_max_left _ _)
    simp only [niBad, if_true]
    rw [toOuterMeasure_uniform_comp (pa.dc.Rs st₀.mi)
      (fun Rc => RBad Rg (stK st₀ st.pp st₀.f st₀.F) ⟨o.1.1, o.1.2⟩ tB γ Rc)]
    exact prob_RBad_le Rg (stK st₀ st.pp st₀.f st₀.F) _ tB γ εp _ hRproj hγ hq
  by_cases h1 : i = 1
  · subst h1
    refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
    simp only [niBad, h0, if_false, if_true]
    rcases rest with _ | ⟨zs, _⟩ <;> cases hb : b 0 <;> simp only [hempty, zero_le]
    rw [toOuterMeasure_uniform_comp pa.dc.ψ, probEvent_def, hψU, ← probEvent_def]
    exact prob_ψBad_le Rg st _ tB tp _ zs
  by_cases h2 : i = 2
  · subst h2
    refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
    simp only [niBad, h0, h1, if_false, if_true]
    rcases rest with _ | ⟨zs, _ | ⟨phat, _⟩⟩ <;> cases hb : b 0 <;> cases hb' : b 1 <;>
      simp only [hempty, zero_le]
    rw [toOuterMeasure_uniform_comp pa.dc.ϑ, probEvent_def, hϑU, ← probEvent_def]
    exact prob_ϑBad_le Rg B hB st _ tB tp _ zs _ phat
  simp only [niBad, h0, h1, h2, if_false, hempty, zero_le]

end Bad

/-! ## The knowledge record -/

section Rec

variable [Fintype R] [DecidableEq R] [Fintype Y] [Nonempty Y] {PP : Type}

omit [NeZero d] [Algebra (ZMod q) R] [Fintype R] [DecidableEq R] [Fintype Y] [Nonempty Y] in
theorem extract_inr {st : Stmt R d κ m r n s k N M K}
    {ts : Fin 3 → Transcript R κ m r n s k K × (Fin 4 → Y)} {o : NIOp R m r n s}
    (h : (interpTs (q := q) pa st ts).map id (fun o => (o, (ts 0).1.tB)) = Sum.inr o) :
    interpTs (q := q) pa st ts = Sum.inr o.1 ∧ o.2 = (ts 0).1.tB := by
  cases hi : interpTs (q := q) pa st ts with
  | inl u => rw [hi] at h; simp at h
  | inr o' =>
    rw [hi] at h
    simp only [Sum.map_inr, Sum.inr.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩

/-- **LNP22's knowledge record** for the chained protocol:
- the last round `3`, and the decoder of its challenge;
- good statements: `st₀`'s widths and norms, the public key `(A, A_ρ, B, B_p, B_Φ)`, and their own
  constraints;
- the tree's interpretation, the two-tree MSIS solution, the witness of an opening;
- the bad sets, with their bound `ε` as a hypothesis. -/
noncomputable def niRec [NeZero q] (st₀ : Stmt R d κ m r n s k N M K)
    (ppK : PP → CALLA.LNP22.PP R κ m r n s k) {Z : Type} (Cs : Finset R)
    (eY : Y ≃ ↥Cs × Z) (hdec : ∀ y, pa.dc.c y = ((eY y).1 : R)) (γ η : ℝ) (hη : 0 ≤ η)
    (hstar : ∀ c ∈ Cs, Rg.star c = c) (hunit : ∀ c ∈ Cs, ∀ c' ∈ Cs, c ≠ c' → IsUnit (c - c'))
    (hshort : ∀ c ∈ Cs, ∀ c' ∈ Cs, ShortMul Rg η (c - c')) (ε : ℝ≥0∞)
    (hBad : ∀ o z, (PMF.uniformOfFintype Y).toOuterMeasure {y | niBad Rg pa st₀ γ o z y} ≤ ε) :
    FS.KSRec (fsProt (PP := PP) Rg pa) (fun _ st w => Rel Rg γ st w.1 w.2) (↥Cs) Z
      (NIOp R m r n s) (Fin m ⊕ Fin r → R) where
  ℓ := 3
  eY := eY
  Good pp st := ∃ f F, st = stK st₀ (ppK pp) f F
  root_preOf _ _ _ _ := rfl
  stmt_bind _ _ _ _ _ h := congrArg (fun p => p.1.1) h
  extract _ st ts := (interpTs (q := q) pa st ts).map id fun o => (o, (ts 0).1.tB)
  two _ st ts st' ts' := if h : st'.mi = st.mi then twoTs (q := q) pa st st' h ts ts' else 0
  wit _ st _ o := (o.1.1, mOf st ⟨o.1.1, o.1.2⟩ o.2 ∘ Sum.inl)
  Bad _ o z y := niBad Rg pa st₀ γ o z y
  IsSol pp u := IsMSIS Rg (βks st₀ η) (fromCols (ppK pp).A (ppK pp).Aρ) u
  ε := ε
  hBad _ o z := hBad o z
  h_in pp x ts u hG hv he := by
    obtain ⟨f, F, rfl⟩ := hG
    obtain ⟨hT, hN⟩ := treeOfTs_accepts Rg pa eY pp _ ts hv
    obtain ⟨hc, -⟩ := treeOfTs_c pa Cs eY hdec _ ts hv.2.2
    have hi : interpTs (q := q) pa (stK st₀ (ppK pp) f F) ts = Sum.inl u := by
      cases hi : interpTs (q := q) pa (stK st₀ (ppK pp) f F) ts with
      | inl u' => rw [hi] at he; simpa using he
      | inr o => rw [hi] at he; simp at he
    exact interpTs_inl Rg pa st₀ (ppK pp) f F hη hshort hT hN hc hi
  h_two pp x ts x' ts' o o' hG hG' hv hv' hroot he he' hne := by
    obtain ⟨f, F, rfl⟩ := hG
    obtain ⟨f', F', rfl⟩ := hG'
    obtain ⟨hT, hN⟩ := treeOfTs_accepts Rg pa eY pp _ ts hv
    obtain ⟨hT', hN'⟩ := treeOfTs_accepts Rg pa eY pp _ ts' hv'
    obtain ⟨hc, hinj⟩ := treeOfTs_c pa Cs eY hdec _ ts hv.2.2
    obtain ⟨hc', hinj'⟩ := treeOfTs_c pa Cs eY hdec _ ts' hv'.2.2
    obtain ⟨hi, ho⟩ := extract_inr pa he
    obtain ⟨hi', ho'⟩ := extract_inr pa he'
    simp only [FS.FSProt.chain, fsProt, pfx] at hroot
    simp only [Prod.mk.injEq] at hroot
    obtain ⟨htA, htB, -⟩ := hroot
    have hne1 : o.1 ≠ o'.1 := fun h => hne (Prod.ext h (by rw [ho, ho', htB]))
    show IsMSIS Rg _ _ (if h : _ then _ else _)
    split_ifs with hmi
    · exact twoTs_isMSIS Rg pa st₀ (ppK pp) f f' F F' hη hunit hshort hT hN hT' hN' hc hc' hinj
        hinj' htA.symm hi hi' hne1
    · exact absurd rfl hmi
  h_wit pp x ts o hG hv he hnb := by
    obtain ⟨f, F, rfl⟩ := hG
    obtain ⟨hT, hN⟩ := treeOfTs_accepts Rg pa eY pp _ ts hv
    obtain ⟨hc, hinj⟩ := treeOfTs_c pa Cs eY hdec _ ts hv.2.2
    obtain ⟨hi, ho⟩ := extract_inr pa he
    have h0 := hnb 0 (by decide)
    have h1 := hnb 1 (by decide)
    have h2 := hnb 2 (by decide)
    simp only [niBad, FS.FSProt.chain, fsProt, pfx, FS.before] at h0 h1 h2
    simp at h0 h1 h2
    have hrel := relTs Rg pa (stK st₀ (ppK pp) f F) γ hstar hunit hT hN hc hinj hi h0 h1 h2
    show Rel Rg γ _ o.1.1 (mOf _ ⟨o.1.1, o.1.2⟩ o.2 ∘ Sum.inl)
    rw [ho]
    exact hrel

end Rec

/-! ## MSIS -/

section MSIS

variable [Fintype R] [DecidableEq R] {PP : Type}

open scoped Classical in
/-- **A reduction's advantage is an MSIS advantage** when `Setup` draws `[A ‖ A_ρ]` uniformly
first: the reduction, run on the rest of `Setup`, is an MSIS adversary. -/
theorem probEvent_sol_le_msis (β : ℝ)
    (ppA : PP → Matrix (Fin κ) (Fin m) R × Matrix (Fin κ) (Fin r) R) (setup : ProbComp PP)
    (S : Matrix (Fin κ) (Fin m ⊕ Fin r) R → ProbComp PP)
    (hS : FS.lawP setup = (PMF.uniformOfFintype _).bind fun Mt => FS.lawP (S Mt))
    (hA : ∀ Mt, ∀ pp ∈ support (S Mt), fromCols (ppA pp).1 (ppA pp).2 = Mt)
    (B : PP → ProbComp (Option (Fin m ⊕ Fin r → R))) :
    Pr[fun w => ∃ s, w.2 = some s ∧ IsMSIS Rg β (fromCols (ppA w.1).1 (ppA w.1).2) s | do
      let pp ← setup
      let os ← B pp
      pure (pp, os)] ≤ msisAdv Rg β fun Mt => FS.lawP (S Mt >>= B) := by
  rw [FS.probEvent_eq_lawP, FS.lawP_bind, hS, PMF.bind_bind, msisAdv, PMF.bind_apply,
    PMF.toOuterMeasure_bind_apply]
  refine ENNReal.tsum_le_tsum fun Mt => mul_le_mul' le_rfl ?_
  rw [map_decide_true, FS.lawP_bind, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  refine ENNReal.tsum_le_tsum fun pp => ?_
  by_cases hpp : pp ∈ support (S Mt)
  · refine mul_le_mul' le_rfl (le_of_eq ?_)
    rw [show (B pp >>= fun os => pure (pp, os)) = (fun os => (pp, os)) <$> B pp by
      rw [map_eq_bind_pure_comp]; rfl, FS.lawP_map, PMF.toOuterMeasure_map_apply]
    congr 1
    ext os
    simp only [Set.mem_preimage, Set.mem_setOf_eq, hA Mt pp hpp]
  · rw [FS.lawP_apply, probOutput_eq_zero_of_not_mem_support hpp, zero_mul, zero_mul]

end MSIS

/-! ## Knowledge soundness -/

section NIKS

variable [Fintype R] [DecidableEq R] [SampleableType R] [Fintype Y] [Nonempty Y]
  [SampleableType Y] [NeZero q]

/-- **The data of LNP22's knowledge record**, with the hypotheses it needs:
- the reference statement `st₀` (widths, norms) and the public key `ppK pp`;
- the challenge set `Cs`, and a decoder of the last answer whose first component is the challenge;
- the challenges' algebra (`hstar`, `hunit`, `hshort`) and the bad sets' parameters, with the
  decoder's laws: `R` meets the projection lemma, `ψ` and `ϑ` are uniform. -/
structure NIKSData (PP Z : Type) where
  /-- The reference statement: the widths and norm bounds. -/
  st₀ : Stmt R d κ m r n s k N M K
  /-- The public key in the public parameters. -/
  ppK : PP → CALLA.LNP22.PP R κ m r n s k
  /-- The challenge set. -/
  Cs : Finset R
  /-- The last hash answer is a uniform challenge and a rest `Z`. -/
  eY : Y ≃ ↥Cs × Z
  /-- The decoder reads the challenge off that answer. -/
  hdec : ∀ y, pa.dc.c y = ((eY y).1 : R)
  /-- The norm slack of the extracted witness, in `R_LNP22(γ)`. -/
  γ : ℝ
  /-- The norm bound of multiplication by a difference of challenges. -/
  η : ℝ
  hη : 0 ≤ η
  /-- The challenges are self-conjugate. -/
  hstar : ∀ c ∈ Cs, Rg.star c = c
  /-- **Assumption**: differences of distinct challenges are invertible in `R_q`. -/
  hunit : ∀ c ∈ Cs, ∀ c' ∈ Cs, c ≠ c' → IsUnit (c - c')
  /-- Multiplication by a difference of challenges stretches norms by at most `η`. -/
  hshort : ∀ c ∈ Cs, ∀ c' ∈ Cs, ShortMul Rg η (c - c')
  /-- The error of the projection lemma. -/
  εp : ℝ≥0∞
  /-- **Assumption**: the projection lemma (LNP22, Lemma 2.9, whose proof rests on a heuristic). It is
  vacuous for `K = 0` norm constraints, as in the lookup arguments. -/
  hRproj : ∀ i, Projection q ((fun Rc => Rc i) <$> (pa.dc.Rs st₀.mi <$> ($ᵗ Y))) εp
  /-- The slack covers the projections' norm bounds. -/
  hγ : ∀ i, 2 * st₀.σi i * Real.sqrt (512 / 26) ≤ γ * st₀.bound i
  /-- The bounds do not wrap modulo `q`. -/
  hq : ∀ i, γ * st₀.bound i < q / (41 * (st₀.mi i * d))
  /-- The number of solutions below. -/
  B : ℕ
  /-- **Assumption**: `x·a = b` has at most `B` solutions `x` for `a ≠ 0`. `B/#R` stands for the
  paper's `q^{−d/2}` (`thm:lnp22`). -/
  hB : ∀ a : R, a ≠ 0 → ∀ b : R, (Finset.univ.filter fun x : R => x * a = b).card ≤ B
  /-- The decoder of `ψ` is uniform. -/
  hψU : 𝒟[pa.dc.ψ <$> ($ᵗ Y)] = 𝒟[$ᵗ (Fin k → Fin M ⊕ Fin K × Fin 256 → ZMod q)]
  /-- The decoder of `ϑ` is uniform. -/
  hϑU : 𝒟[pa.dc.ϑ <$> ($ᵗ Y)] = 𝒟[$ᵗ (Fin N ⊕ Fin k → R)]

variable {Rg pa} {PP Z : Type}

/-- The bad sets' bound of the data. -/
noncomputable def NIKSData.ε (D : NIKSData Rg pa PP Z) : ℝ≥0∞ :=
  max (K * D.εp) (max ((q : ℝ≥0∞) ^ k)⁻¹ (D.B / Fintype.card R))

/-- **LNP22's knowledge record, from its data.** -/
noncomputable def NIKSData.record [Fact q.Prime] (D : NIKSData Rg pa PP Z) :
    FS.KSRec (fsProt (PP := PP) Rg pa) (fun _ st w => Rel Rg D.γ st w.1 w.2) (↥D.Cs) Z
      (NIOp R m r n s) (Fin m ⊕ Fin r → R) :=
  niRec Rg pa D.st₀ D.ppK D.Cs D.eY D.hdec D.γ D.η D.hη D.hstar D.hunit D.hshort D.ε
    fun o z => niBad_le Rg pa D.st₀ D.γ D.εp D.hRproj D.hγ D.hq D.B D.hB D.hψU D.hϑU o z

/-- **Knowledge soundness of non-interactive LNP22** (`app:def-nizk` with `thm:lnp22`).
The chained Fiat–Shamir argument with the replay extractor, against a prover with at most `Q`
queries to `H` whose statements are good (`st₀` with the public key `(A, A_ρ, B, B_p, B_Φ)`) on
`Setup`'s support, where `Setup` draws `[A ‖ A_ρ]` uniformly first. With `Q' = Q + 4`:
`ksAdvT ≤ 4/#Y + Q'·2/#C + Q'·ε + Adv^MSIS(B₁) + √(Q'·Adv^MSIS(B₂))`, for the explicit MSIS
adversaries `B₁`, `B₂` (the reductions `FS.red₁`, `FS.red₂` run on the rest of `Setup`). -/
theorem ni_ks [Inhabited Y] [DecidableEq Y] [Inhabited R] [Fact q.Prime] [Fintype Z] [Nonempty Z]
    [SampleableType Z] (D : NIKSData Rg pa PP Z) (fam : PP → Stmt R d κ m r n s k N M K → Prop)
    (hγ1 : 1 ≤ D.γ) (T Q : ℕ) (setup : ProbComp PP)
    (S : Matrix (Fin κ) (Fin m ⊕ Fin r) R → ProbComp PP)
    (hS : FS.lawP setup = (PMF.uniformOfFintype _).bind fun Mt => FS.lawP (S Mt))
    (hA : ∀ Mt, ∀ pp ∈ support (S Mt), fromCols (D.ppK pp).A (D.ppK pp).Aρ = Mt)
    (Pv : Prover PP (Stmt R d κ m r n s k N M K) (NIProof R κ m r n s k K Y)
      (NIDom R d κ m r n s k N M K Y) Y)
    (hQ : ∀ pp, IsQueryBoundP (Pv pp) IsHQuery Q)
    (hGood : ∀ pp ∈ support setup, ∀ o ∈ support (Pv pp),
      ∃ f F, o.1 = stK D.st₀ (D.ppK pp) f F) :
    ksAdvT setup (niArg Rg pa fam D.γ hγ1 T) (FS.fsExt (fsProt Rg pa) D.record) Pv ≤
      4 * (Fintype.card Y : ℝ≥0∞)⁻¹ + (Q + 4) * (2 / D.Cs.card) + (Q + 4) * D.ε +
        msisAdv Rg (βks D.st₀ D.η)
          (fun Mt => FS.lawP (S Mt >>= FS.red₁ (fsProt Rg pa) D.record Pv)) +
        ENNReal.ofReal (Real.sqrt ((Q + 4 : ℝ) * (msisAdv Rg (βks D.st₀ D.η)
          (fun Mt => FS.lawP (S Mt >>= FS.red₂ (fsProt Rg pa) D.record Pv))).toReal)) := by
  haveI : Nonempty ↥D.Cs := ⟨(D.eY (Classical.arbitrary Y)).1⟩
  have h := FS.fs_ks_real (fsProt Rg pa) D.record Pv setup
    (fun pp st w => fam pp st ∧ Rel Rg 1 st w.1 w.2) (fun _ _ _ h => h.2.of_one Rg hγ1) T Q hQ
    hGood
  have h1 : FS.solAdv (fsProt Rg pa) D.record setup (FS.red₁ (fsProt Rg pa) D.record Pv) ≤
      msisAdv Rg (βks D.st₀ D.η)
        (fun Mt => FS.lawP (S Mt >>= FS.red₁ (fsProt Rg pa) D.record Pv)) :=
    probEvent_sol_le_msis Rg _ (fun pp => ((D.ppK pp).A, (D.ppK pp).Aρ)) setup S hS hA _
  have h2 : FS.solAdv (fsProt Rg pa) D.record setup (FS.red₂ (fsProt Rg pa) D.record Pv) ≤
      msisAdv Rg (βks D.st₀ D.η)
        (fun Mt => FS.lawP (S Mt >>= FS.red₂ (fsProt Rg pa) D.record Pv)) :=
    probEvent_sol_le_msis Rg _ (fun pp => ((D.ppK pp).A, (D.ppK pp).Aρ)) setup S hS hA _
  refine h.trans ?_
  rw [Fintype.card_coe]
  push_cast
  gcongr
  all_goals first | exact le_rfl | exact h1 | exact h2 | exact PMF.apply_ne_top _ _

end NIKS

end CALLA.LNP22
