import CALLA.LNP22.NIKS
import CALLA.CP.Argument

/-! # The commit-then-prove LNP22 (`fig:lnp22`, `section:lnp22`)

LNP22 as the commit-then-prove black box `CP.CPArg` that the lookup and CA arguments use
(`CP.LuCP`, `CP.CaCP`): the prover commits to `x` (`t_A`), then to `m` (`t_B`), and proves
constraints chosen after `cm = (t_A, t_B)`.

- **No projection round** (`K = 0`): `fig:lnp22` has three challenges, `ψ`, `ϑ` and `c`
  (`chal3`), each hashed from the statement, the messages so far and the earlier answers.
- **One hash domain** (`CPX`): Fiat–Shamir's chained domain (`FS.FSProt.chain`) over the outer
  points `Xo` and LNP22's inputs (`CPIn`: the constraints and the messages so far). The outer
  protocol queries `inl` points, LNP22 `inr` ones (`cpArg_off`).
- **The verifier** is Fiat–Shamir's (`FS.fsVerify`) for the three rounds (`cpFS`): it checks that
  the constraints carry `pp`'s key and the reference statement's norm data (`Pinned`), that the
  transcript's `cm` is the statement's, and `LNP22.verify` at the hashed challenges. `cpFS` is the
  verifier side of `fig:lnp22`: its honest attempt is never run (the prover below is not
  Fiat–Shamir's `fsLoop`, which restarts whole attempts).
- **The prover** (`cpProve`) sends `t_p` and gets `ψ`, sends `p̂` and gets `ϑ`, once; then at most
  `T` attempts of steps 5–7 (`t_y`, `t_Φ`, `v`; `c`; `z`, `z_ρ` and `Rej`), each with its own masks
  and rejection coins from the tape (`cpLoop`); `none` after `T` rejections.
- **The relation** (`CPRel`): a relaxed opening of `cm` that satisfies the constraints: `x̄`, `ρ̄`
  and the message `m̄` open `(t_A, t_B)`, and the short `z̄ = c̄ x̄`, `z̄_ρ = c̄ ρ̄` with an
  invertible short `c̄`, the parts of a tree of transcripts that MSIS reads.
- **Binding** (`cp_binding`, `cp_bindingA`): two relaxed openings of one `t_A` with different
  `(x̄, ρ̄)` give `c̄' z̄ − c̄ z̄'`, an MSIS solution for `[A ‖ A_ρ]` (`cpSol`). -/

open ENNReal Matrix OracleComp OracleSpec

namespace CALLA.LNP22

/-! ## Parameters and the three rounds -/

/-- The parameters of the commit-then-prove LNP22: those of the non-interactive LNP22 without
projections (`K = 0`), the slack `γ` of the extracted witness and the shortness `η` of the
differences of challenges. -/
structure CPParams (Y R : Type) [CommRing R] (q d κ m r n s k N M : ℕ) extends
    NIParams Y R q d κ m r n s k N M 0 where
  γ : ℝ
  η : ℝ

section Rounds

variable {Y R : Type} [CommRing R] {q d κ m r n s k N M : ℕ}

/-- The challenges `(ψ, ϑ, c)` decoded from the three answers. -/
def chal3 (dc : Dec Y R q d k N M 0) (mi : Fin 0 → ℕ) (ys : Fin 3 → Y) : Chal R q d k N M 0 mi :=
  ⟨fun i => i.elim0, dc.ψ (ys 0), dc.ϑ (ys 1), dc.c (ys 2)⟩

/-- The messages before a round: `msg1`, then `p̂`, then `(t_y, t_Φ, v)`. -/
abbrev CPfx (R : Type) (κ n s k : ℕ) :=
  Msg1 R κ n s k × Option ((Fin k → R) × Option ((Fin κ → R) × R × R))

/-- The messages of a transcript before round `i`. -/
def cpfx (i : Fin 3) (tr : Transcript R κ m r n s k 0) : CPfx R κ n s k :=
  ((tr.tA, tr.tB, tr.tp),
    if (i : ℕ) = 0 then none else some (tr.phat,
      if (i : ℕ) = 1 then none else some (tr.ty, tr.tΦ, tr.v)))

/-- LNP22's hash input: the constraints and the messages so far. -/
def CPIn (R : Type) [CommRing R] (d κ m r n s k N M : ℕ) : Type :=
  Stmt R d κ m r n s k N M 0 × CPfx R κ n s k

noncomputable instance : DecidableEq (CPIn R d κ m r n s k N M) := Classical.decEq _

/-- The chained hash input: the outer points `Xo` or LNP22's inputs, and the earlier answers. -/
abbrev CPXc (Xo R Y : Type) [CommRing R] (d κ m r n s k N M : ℕ) :=
  (Xo ⊕ CPIn R d κ m r n s k N M) × (Fin 3 → Option Y)

/-- **The hash domain**: the round and a chained hash input (Fiat–Shamir's chained domain). -/
abbrev CPX (Xo R Y : Type) [CommRing R] (d κ m r n s k N M : ℕ) :=
  Fin 3 × CPXc Xo R Y d κ m r n s k N M

/-- The statements: `cm = (t_A, t_B)` and the constraints. -/
abbrev CPStmt (R : Type) [CommRing R] (d κ m r n s k N M : ℕ) :=
  (Fin κ → R) × (L n s → R) × Stmt R d κ m r n s k N M 0

/-- The proofs: the transcript and the three answers, or `none`. -/
abbrev CPProof (R Y : Type) (κ m r n s k : ℕ) :=
  Option (Transcript R κ m r n s k 0 × (Fin 3 → Y))

end Rounds

/-! ## The witness and the relation -/

/-- A relaxed opening of `cm`: `x̄`, `ρ̄`, the message `m̄`, and `z̄ = c̄ x̄`, `z̄_ρ = c̄ ρ̄`. -/
structure CPWit (R : Type) (m r n s : ℕ) where
  x : Fin m → R
  ρ : Fin r → R
  mm : L n s → R
  z : Fin m → R
  zρ : Fin r → R
  c : R

section Rel

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M : ℕ} (pa : CPParams Y R q d κ m r n s k N M)

/-- **The constraints are pinned**: they carry the key `key` and the reference statement's widths
and norm data. -/
def Pinned (key : PP R κ m r n s k) (cns : Stmt R d κ m r n s k N M 0) : Prop :=
  cns = stK pa.st₀ key cns.f cns.F

/-- **The knowledge relation**: pinned constraints, and a relaxed opening of `(t_A, t_B)` with
`z̄ = c̄ x̄`, `z̄_ρ = c̄ ρ̄` short and `c̄` invertible and short, whose `(x̄, m̄_u)` satisfies the
constraints with slack `γ`. -/
def CPRel (key : PP R κ m r n s k) (st : CPStmt R d κ m r n s k N M) (w : CPWit R m r n s) :
    Prop :=
  Pinned pa key st.2.2 ∧ key.A *ᵥ w.x + key.Aρ *ᵥ w.ρ = st.1 ∧ st.2.1 = key.B *ᵥ w.ρ + w.mm ∧
    w.c • w.x = w.z ∧ w.c • w.ρ = w.zρ ∧ IsUnit w.c ∧ ShortMul Rg pa.η w.c ∧
    cnorm Rg w.z ≤ 2 * (pa.st₀.σ * Real.sqrt (2 * m * d)) ∧
    cnorm Rg w.zρ ≤ 2 * (pa.st₀.σρ * Real.sqrt (2 * r * d)) ∧
    Rel Rg pa.γ st.2.2 w.x (w.mm ∘ Sum.inl)

/-- **The honest triples**: pinned constraints satisfied exactly by `(x, m_u)`, and every
challenge's offset `c x` short (`T_z`). -/
def CPRh (key : PP R κ m r n s k) (x : Fin m → R) (mu : Fin n → R)
    (cns : Stmt R d κ m r n s k N M 0) : Prop :=
  Pinned pa key cns ∧ Rel Rg 1 cns x mu ∧ ∀ y, inorm (liftCoef Rg (pa.dc.c y • x)) ≤ pa.Tz

/-- **The MSIS solution of two relaxed openings**: `(c̄' z̄ − c̄ z̄', c̄' z̄_ρ − c̄ z̄_ρ')`. -/
def cpSol {PP : Type} (_pp : PP) (w w' : CPWit R m r n s) : Option (Fin m ⊕ Fin r → R) :=
  some (Sum.elim (w'.c • w.z - w.c • w'.z) (w'.c • w.zρ - w.c • w'.zρ))

end Rel

/-! ## The tape -/

/-- One attempt's rejection components (`NIParams.comps` without projections): the masks `y`,
`y_ρ` and their rejection coins. -/
abbrev CPComps (R : Type) (d m r Bo : ℕ) :=
  (Fin 0 → (Fin 256 → ℤ) × (OffIdx Bo → Bool)) × ((Fin (m * d) → ℤ) × ((Fin m → R) → Bool)) ×
    ((Fin (r * d) → ℤ) × ((Fin r → R) → Bool))

/-- **The prover's tape**: `ρ`, the pads, and `T` attempts' components. -/
structure CPTape (R : Type) (d m r k Bo T : ℕ) where
  ρ : Fin r → R
  p : Fin k → R
  att : Fin T → CPComps R d m r Bo

/-- The coins of an attempt with the components `a`: the tape's `ρ` and pads. -/
def CPTape.coin {R : Type} {d m r k Bo T : ℕ} (t : CPTape R d m r k Bo T)
    (a : CPComps R d m r Bo) : NICoin R d m r k 0 Bo :=
  ⟨t.ρ, t.p, a.1, a.2.1, a.2.2⟩

section Tape

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M : ℕ} (pa : CPParams Y R q d κ m r n s k N M) [Fintype R]

/-- **The tape's law**: `ρ ← psiD`, the pads, and `T` independent attempts' components. For each
attempt, its coins have the law of one attempt of the non-interactive LNP22
(`NIParams.coinD`). -/
noncomputable def CPParams.tapeD (T : ℕ) : PMF (CPTape R d m r k pa.Bo T) :=
  pa.psiD.bind fun ρ => pa.padD.bind fun p =>
    (pmfPi fun _ : Fin T => pa.comps Rg).map fun a => ⟨ρ, p, a⟩

end Tape

/-! ## The protocol -/

section Prot

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M : ℕ} (pa : CPParams Y R q d κ m r n s k N M) {PP : Type}
  (keyOf : PP → CALLA.LNP22.PP R κ m r n s k) (Xo : Type)

open Classical in
/-- **The verifier side of `fig:lnp22`** as a staged protocol of three rounds: round `i` hashes
the constraints and the messages before it (`cpfx`), with the statement's `cm` (so a hash input
binds the statement); the check is `Pinned`, that the transcript's `cm` is the statement's, and
`LNP22.verify` at `(ψ, ϑ, c)`. The root of a hash input is its `msg1 = (t_A, t_B, t_p)`. The
honest attempt is never run (`attempt` is `none`; the prover is `cpProve`). -/
noncomputable def cpFS :
    FS.FSProt PP (CPStmt R d κ m r n s k N M) (CPWit R m r n s) Unit (Transcript R κ m r n s k 0)
      (Xo ⊕ CPIn R d κ m r n s k N M) (Msg1 R κ n s k) Y 3 where
  coinD := PMF.pure ()
  pre _ x _ _ _ _ := Sum.inr (x.2.2, ((x.1, x.2.1, 0), none))
  pre_causal _ _ _ _ _ _ _ _ := rfl
  attempt _ _ _ _ _ := none
  preOf _ x tr i := Sum.inr (x.2.2, cpfx i { tr with tA := x.1, tB := x.2.1 })
  preOf_attempt _ _ _ _ _ _ h := by simp at h
  check pp x ys tr := decide (Pinned pa (keyOf pp) x.2.2 ∧ tr.tA = x.1 ∧ tr.tB = x.2.1 ∧
    verify Rg x.2.2 (chal3 pa.dc x.2.2.mi ys) tr)
  root := Sum.elim (fun _ => (0, 0, 0)) fun z => z.2.1
  first _ x _ _ := (x.1, x.2.1, 0)
  root_pre _ _ _ _ _ _ := rfl

/-- Round `i`'s hash input of an attempt with the coins `c` at the answers `ys`: the constraints
and the honest messages before round `i` (they read only the answers before it). -/
noncomputable def cpPre (cns : Stmt R d κ m r n s k N M 0) (w : (Fin m → R) × (Fin n → R))
    (c : NICoin R d m r k 0 pa.Bo) (i : Fin 3) (ys : Fin 3 → Y) :
    CPX Xo R Y d κ m r n s k N M :=
  (i, (Sum.inr (cns, cpfx i (prove Rg cns (witOf w c) (coinsOf Rg c) (chal3 pa.dc cns.mi ys))),
    FS.before i ys))

variable [Inhabited Y]

/-- **The attempts of steps 5–7**: with the components `a 0`, hash `(t_y, t_Φ, v)` for `c`, then
`Rej`; the first accepted attempt gives the proof, `none` after all reject. `ψ` and `ϑ` (the answers
`y₀`, `y₁`) are fixed. -/
noncomputable def cpLoop (cns : Stmt R d κ m r n s k N M 0) (w : (Fin m → R) × (Fin n → R))
    {T₀ : ℕ} (t : CPTape R d m r k pa.Bo T₀) (y₀ y₁ : Y) :
    (T : ℕ) → (Fin T → CPComps R d m r pa.Bo) →
      OracleComp (spec (CPX Xo R Y d κ m r n s k N M) Y) (CPProof R Y κ m r n s k)
  | 0, _ => pure none
  | T + 1, a => do
    let y₂ ← FS.hashQ (cpPre Rg pa Xo cns w (t.coin (a 0)) 2 ![y₀, y₁, default])
    (attCh Rg cns w (t.coin (a 0)) (chal3 pa.dc cns.mi ![y₀, y₁, y₂])).elim
      (cpLoop cns w t y₀ y₁ T (Fin.tail a)) fun o => pure (some (o.2, ![y₀, y₁, y₂]))

/-- **The honest prover**: `t_p` for `ψ`, `p̂` for `ϑ` (both from the tape's `ρ` and pads), then
at most `T` attempts of steps 5–7. -/
noncomputable def cpProve (cns : Stmt R d κ m r n s k N M 0) (w : (Fin m → R) × (Fin n → R))
    {T : ℕ} (t : CPTape R d m r k pa.Bo T) :
    OracleComp (spec (CPX Xo R Y d κ m r n s k N M) Y) (CPProof R Y κ m r n s k) := do
  let y₀ ← FS.hashQ (cpPre Rg pa Xo cns w (t.coin default) 0 default)
  let y₁ ← FS.hashQ (cpPre Rg pa Xo cns w (t.coin default) 1 ![y₀, default, default])
  cpLoop Rg pa Xo cns w t y₀ y₁ T t.att

variable [Fintype R]

/-- **The commit-then-prove LNP22** with at most `T` attempts of steps 5–7, generic in the public
parameters `PP` with the key `keyOf pp`: `t_A = A x + A_ρ ρ` and `t_B = B ρ + (m_u, 0)` from the
tape's `ρ`; the prover `cpProve`; Fiat–Shamir's verifier of `cpFS`. -/
noncomputable def cpArg (T : ℕ) :
    CP.CPArg PP (Fin m → R) (Fin n → R) (Stmt R d κ m r n s k N M 0) (CPWit R m r n s)
      (Fin κ → R) (L n s → R) (CPProof R Y κ m r n s k) (CPX Xo R Y d κ m r n s k N M) Y
      (CPTape R d m r k pa.Bo T) ((Fin m → R) × CPTape R d m r k pa.Bo T)
      ((Fin m → R) × (Fin n → R) × CPTape R d m r k pa.Bo T) where
  R pp st w := CPRel Rg pa (keyOf pp) st w
  Rh pp x mu cns := CPRh Rg pa (keyOf pp) x mu cns
  openA w := w.x
  openB w := w.mm ∘ Sum.inl
  tapeD := pa.tapeD Rg T
  commitA pp x t := ((keyOf pp).A *ᵥ x + (keyOf pp).Aρ *ᵥ t.ρ, (x, t))
  commitB pp s mu := ((keyOf pp).B *ᵥ s.2.ρ + Sum.elim mu 0, (s.1, mu, s.2))
  prove _ s cns := cpProve Rg pa Xo cns (s.1, s.2.1) s.2.2
  verify pp st π := FS.fsVerify (cpFS Rg pa keyOf Xo).chain pp st π

omit [Fintype R] in
/-- Without projections (`K = 0`) the message `m_y` of the masks is `0`. -/
theorem placeY_eq_zero (st : Stmt R d κ m r n s k N M 0) (yi : Fin 0 → Fin 256 → ℤ) :
    placeY Rg st yi = 0 := by
  funext t
  have h : ∀ e : Fin d, ¬ ∃ ij : Fin 0 × Fin 256, st.pos ij = (t, e) :=
    fun _ ⟨ij, _⟩ => ij.1.elim0
  simp only [placeY, h, dite_false, Pi.zero_apply]
  exact map_zero Rg.coef.symm

/-- **The honest first message is the commitment**: at pinned constraints, `msg1` of an attempt is
`(t_A, t_B)` of `commitA`, `commitB` and `t_p = B_p ρ + p`. -/
theorem msg1_commit (pp : PP) (x : Fin m → R) (mu : Fin n → R) {T : ℕ}
    (t : CPTape R d m r k pa.Bo T) (a : CPComps R d m r pa.Bo) (cns : Stmt R d κ m r n s k N M 0)
    (hpin : Pinned pa (keyOf pp) cns) :
    msg1 Rg cns (witOf (x, mu) (t.coin a)) (coinsOf Rg (t.coin a)) =
      (((cpArg Rg pa keyOf Xo T).commitA pp x t).1,
        ((cpArg Rg pa keyOf Xo T).commitB pp ((cpArg Rg pa keyOf Xo T).commitA pp x t).2 mu).1,
        cns.pp.Bp *ᵥ t.ρ + t.p) := by
  have hk : cns.pp = keyOf pp := by rw [hpin]; rfl
  simp only [msg1, com, longMsg, placeY_eq_zero, cpArg, witOf, coinsOf, CPTape.coin, hk]

end Prot

/-! ## Binding -/

section Binding

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M : ℕ} (pa : CPParams Y R q d κ m r n s k N M)

/-- **Two relaxed openings of one `t_A` with different `(x̄, ρ̄)` give an MSIS solution** for
`[A ‖ A_ρ]`: `(c̄' z̄ − c̄ z̄', c̄' z̄_ρ − c̄ z̄_ρ')` is in the kernel (both open `t_A`), nonzero
(`c̄ c̄'` is invertible) and short (`βks`). -/
theorem cpSol_isMSIS (hη : 0 ≤ pa.η) (key : CALLA.LNP22.PP R κ m r n s k)
    {st st' : CPStmt R d κ m r n s k N M} (htA : st'.1 = st.1) {w w' : CPWit R m r n s}
    (h : CPRel Rg pa key st w) (h' : CPRel Rg pa key st' w') (hne : (w.x, w.ρ) ≠ (w'.x, w'.ρ)) :
    IsMSIS Rg (βks pa.st₀ pa.η) (fromCols key.A key.Aρ)
      (Sum.elim (w'.c • w.z - w.c • w'.z) (w'.c • w.zρ - w.c • w'.zρ)) := by
  obtain ⟨-, hA, -, hz, hzρ, hu, hs, hn, hnρ, -⟩ := h
  obtain ⟨-, hA', -, hz', hzρ', hu', hs', hn', hnρ', -⟩ := h'
  have hb : ∀ {ι : Type} [Fintype ι] {u u' : ι → R} {β : ℝ}, cnorm Rg u ≤ 2 * β →
      cnorm Rg u' ≤ 2 * β → cnorm Rg (w'.c • u - w.c • u') ≤ 4 * pa.η * β := by
    intro ι _ u u' β hu hu'
    have h1 := (cnorm_smul_le Rg hη hs' u).trans (mul_le_mul_of_nonneg_left hu hη)
    have h2 := (cnorm_smul_le Rg hη hs u').trans (mul_le_mul_of_nonneg_left hu' hη)
    calc _ ≤ 2 * (pa.η * (2 * β)) := cnorm_sub_le Rg h1 h2
      _ = 4 * pa.η * β := by ring
  refine isMSIS_of_cnorm Rg key.A key.Aρ (w'.c • w.z - w.c • w'.z, w'.c • w.zρ - w.c • w'.zρ)
    ?_ ?_ (hb hn hn') (hb hnρ hnρ')
  · intro h0
    have hcc : IsUnit (w'.c * w.c) := hu'.mul hu
    apply hne
    rw [← hz, ← hz', ← hzρ, ← hzρ'] at h0
    have e1 := congrArg Prod.fst h0
    have e2 := congrArg Prod.snd h0
    simp only [Prod.fst_zero, Prod.snd_zero, smul_smul, sub_eq_zero] at e1 e2
    rw [mul_comm w.c w'.c] at e1 e2
    exact Prod.ext (hcc.smul_left_cancel.mp e1) (hcc.smul_left_cancel.mp e2)
  · simp only
    rw [← hz, ← hz', ← hzρ, ← hzρ']
    have e : key.A *ᵥ (w'.c • w.c • w.x - w.c • w'.c • w'.x) +
        key.Aρ *ᵥ (w'.c • w.c • w.ρ - w.c • w'.c • w'.ρ) =
        (w'.c * w.c) • (key.A *ᵥ w.x + key.Aρ *ᵥ w.ρ) -
          (w'.c * w.c) • (key.A *ᵥ w'.x + key.Aρ *ᵥ w'.ρ) := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, smul_smul, smul_add, mul_comm w.c w'.c]
      abel
    rw [e, hA, hA', htA, sub_self]

variable [Inhabited Y] [Fintype R] {PP : Type}
  (keyOf : PP → CALLA.LNP22.PP R κ m r n s k) (Xo : Type) (T : ℕ)

/-- **Binding of `t_A`** (`CPArg.BindingA`): two witnesses for one `t_A` with different `x̄` give
an MSIS solution for `[A ‖ A_ρ]` of `pp`'s key. -/
theorem cp_bindingA (hη : 0 ≤ pa.η) :
    (cpArg Rg pa keyOf Xo T).BindingA cpSol fun pp u =>
      IsMSIS Rg (βks pa.st₀ pa.η) (fromCols (keyOf pp).A (keyOf pp).Aρ) u := by
  intro pp tA tB tB' cns cns' w w' h h' hne
  exact ⟨_, rfl, cpSol_isMSIS Rg pa hη (keyOf pp) (st := (tA, tB, cns)) (st' := (tA, tB', cns'))
    rfl h h' fun e => hne (congrArg Prod.fst e)⟩

/-- **Binding of `cm`** (`CPArg.Binding`): two witnesses for one `(t_A, t_B)` with different
openings give an MSIS solution for `[A ‖ A_ρ]` of `pp`'s key (equal `x̄` and different `m̄` force
different `ρ̄`, since both open `t_B`). -/
theorem cp_binding (hη : 0 ≤ pa.η) :
    (cpArg Rg pa keyOf Xo T).Binding cpSol fun pp u =>
      IsMSIS Rg (βks pa.st₀ pa.η) (fromCols (keyOf pp).A (keyOf pp).Aρ) u := by
  intro pp tA tB cns cns' w w' h h' hne
  refine ⟨_, rfl, cpSol_isMSIS Rg pa hη (keyOf pp) (st := (tA, tB, cns)) (st' := (tA, tB, cns'))
    rfl h h' fun e => hne ?_⟩
  have hx : w.x = w'.x := congrArg Prod.fst e
  have hρ : w.ρ = w'.ρ := congrArg Prod.snd e
  have hm : w.mm = w'.mm := by
    have hB := h.2.2.1.symm.trans h'.2.2.1
    rw [hρ] at hB
    exact add_left_cancel hB
  simp only [cpArg, hx, hm]

/-- **A witness satisfies the constraints** with slack `γ` (the lookup and CA arguments' `hRel`). -/
theorem cpArg_rel (pp : PP) (st : CPStmt R d κ m r n s k N M) (w : CPWit R m r n s)
    (h : (cpArg Rg pa keyOf Xo T).R pp st w) :
    Rel Rg pa.γ st.2.2 ((cpArg Rg pa keyOf Xo T).openA w) ((cpArg Rg pa keyOf Xo T).openB w) :=
  h.2.2.2.2.2.2.2.2.2

end Binding

/-! ## LNP22 queries no outer point -/

section Off

variable {X Y : Type} [DecidableEq X] [SampleableType Y]

omit [DecidableEq X] [SampleableType Y] in
open Classical in
theorem avoids_pure {α : Type} (a : α) (D : Set X) :
    CP.Avoids (pure a : OracleComp (spec X Y) α) D :=
  isQueryBoundP_pure _ _ _

omit [DecidableEq X] [SampleableType Y] in
open Classical in
theorem avoids_bind {α β : Type} {D : Set X} {oa : OracleComp (spec X Y) α}
    {f : α → OracleComp (spec X Y) β} (h : CP.Avoids oa D) (hf : ∀ a, CP.Avoids (f a) D) :
    CP.Avoids (oa >>= f) D :=
  isQueryBoundP_bind (n := 0) (m := 0) h fun a _ => hf a

omit [DecidableEq X] [SampleableType Y] in
open Classical in
theorem avoids_hashQ_bind {α : Type} {D : Set X} {z : X} (hz : z ∉ D)
    {f : Y → OracleComp (spec X Y) α} (hf : ∀ y, CP.Avoids (f y) D) :
    CP.Avoids (FS.hashQ z >>= f) D := by
  have hp : ¬ ∃ x ∈ D, (Sum.inr z : ℕ ⊕ X) = Sum.inr x := by
    rintro ⟨x, hx, he⟩
    exact hz (Sum.inr_injective he ▸ hx)
  refine (isQueryBoundP_query_bind_iff (spec := spec X Y) _ (Sum.inr z) f 0).mpr
    ⟨Or.inl hp, fun y => ?_⟩
  rw [if_neg hp]
  exact hf y

omit [SampleableType Y] in
/-- Fiat–Shamir's verifier rounds query only the points `(i, g i ys)`. -/
theorem avoids_askRounds {r : ℕ} [Inhabited Y] {X' : Type} [DecidableEq (Fin r × X')]
    {D : Set (Fin r × X')} (g : Fin r → (Fin r → Y) → X') (hg : ∀ i ys, (i, g i ys) ∉ D) :
    ∀ k, CP.Avoids (FS.askRounds g k) D
  | 0 => avoids_pure _ _
  | k + 1 => by
    simp only [FS.askRounds]
    refine avoids_bind (avoids_askRounds g hg k) fun ys => ?_
    split_ifs with h
    · exact avoids_hashQ_bind (hg _ _) fun _ => avoids_pure _ _
    · exact avoids_pure _ _

end Off

section OffArg

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M : ℕ} (pa : CPParams Y R q d κ m r n s k N M) {PP : Type}
  (keyOf : PP → CALLA.LNP22.PP R κ m r n s k) (Xo : Type)

/-- The outer points: those whose input is an `Xo`. -/
def OuterPts : Set (CPX Xo R Y d κ m r n s k N M) := {p | ∃ xo, p.2.1 = Sum.inl xo}

omit [NeZero d] in
theorem notMem_outerPts {p : CPX Xo R Y d κ m r n s k N M} {z : CPIn R d κ m r n s k N M}
    (h : p.2.1 = Sum.inr z) : p ∉ OuterPts Xo := by
  rintro ⟨xo, hxo⟩
  rw [h] at hxo
  exact Sum.inr_ne_inl hxo

variable [SampleableType Y] [Inhabited Y] [DecidableEq (CPXc Xo R Y d κ m r n s k N M)]

omit [SampleableType Y] [DecidableEq (CPXc Xo R Y d κ m r n s k N M)] in
theorem avoids_cpLoop (cns : Stmt R d κ m r n s k N M 0) (w : (Fin m → R) × (Fin n → R))
    {T₀ : ℕ} (t : CPTape R d m r k pa.Bo T₀) (y₀ y₁ : Y) :
    ∀ (T : ℕ) (a : Fin T → CPComps R d m r pa.Bo),
      CP.Avoids (cpLoop Rg pa Xo cns w t y₀ y₁ T a) (OuterPts Xo)
  | 0, _ => avoids_pure _ _
  | T + 1, a => by
    simp only [cpLoop]
    refine avoids_hashQ_bind (notMem_outerPts Xo rfl) fun y₂ => ?_
    rcases attCh Rg cns w (t.coin (a 0)) (chal3 pa.dc cns.mi ![y₀, y₁, y₂]) with _ | o
    · exact avoids_cpLoop cns w t y₀ y₁ T (Fin.tail a)
    · exact avoids_pure _ _

variable [Fintype R]

omit [SampleableType Y] in
/-- **LNP22 queries no outer point** (`CPArg.Off`): its prover and verifier query only `inr`
inputs. So the lookup and CA arguments may hash their own points as `inl` inputs (`hoff`). -/
theorem cpArg_off (T : ℕ) : (cpArg Rg pa keyOf Xo T).Off (OuterPts Xo) := by
  refine ⟨fun pp s cns => ?_, fun pp st π => ?_⟩
  · simp only [cpArg, cpProve]
    refine avoids_hashQ_bind (notMem_outerPts Xo rfl) fun y₀ => ?_
    refine avoids_hashQ_bind (notMem_outerPts Xo rfl) fun y₁ => ?_
    exact avoids_cpLoop Rg pa Xo _ _ _ y₀ y₁ T _
  · rcases π with _ | tr
    · exact avoids_pure _ _
    · simp only [cpArg, FS.fsVerify]
      exact avoids_bind (avoids_askRounds (fun i _ => (cpFS Rg pa keyOf Xo).chain.preOf pp st tr i)
        (fun i ys => notMem_outerPts Xo rfl) 3) fun _ => avoids_pure _ _

end OffArg

end CALLA.LNP22
