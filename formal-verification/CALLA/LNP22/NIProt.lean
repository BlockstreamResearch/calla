import CALLA.LNP22.ZKAdaptive
import CALLA.FS.Chain

/-! # The staged LNP22 protocol and its Fiat–Shamir argument

One attempt of `fig:lnp22` as a staged public-coin protocol (`FS.FSProt`), for the transform with
restarts of `FS/`. Each part is fixed by `NIParams`, which reads no public parameters, statement or
witness.

- **The challenges.** Round `i` hashes once, and a decoder (`Dec`) turns the four answers into
  `R`, `ψ`, `ϑ` and `c` (`Dec.chal`). Their law is `chDOf`, the decoded uniform answers.
- **The coin tape.** One attempt's coins (`NICoin`) are drawn before any challenge:
  - `ρ ← psiD` and the pads `p ← padD`;
  - for each response, a Gaussian mask and one rejection coin per offset index (`rejCoin`). The
    prover reads the coin at its offset (`readRej`), so the coin's bias is the one `Rej` uses.
- **The offset indices.** For `z` and `z_ρ` they are `c·x ∈ R^m` and `c·ρ ∈ R^r`. For `z_i` the
  index is the offset `R_i coef(Π_i x)` mod `2·Bo + 1` (`idxI`). This is exact when the offset
  lies within `Bo` (`NIBridge.lean`).
- **The hash input** (`HIn`) is the statement and the messages so far (`pfx`). Its root is the
  first message `msg1`.
- **The argument** (`niArg`) is `FS.fsArg` of the chained protocol (`FS.FSProt.chain`): each
  round hashes the transcript so far, earlier answers included, as `app:lnp22` says. It is
  for `R_LNP22(γ)`, with honest pairs `R_LNP22(1)` on the statements of a family `fam`. -/

open ENNReal Matrix

namespace CALLA.LNP22

/-! ## Challenge decoders -/

/-- Decoders of the four challenges from the hash answers, one per round. `Rs` takes the row
counts `mi` of the projections. -/
structure Dec (Y R : Type) (q d k N M K : ℕ) where
  Rs : (mi : Fin K → ℕ) → Y → (i : Fin K) → Matrix (Fin 256) (Fin (mi i) × Fin d) ℤ
  ψ : Y → Fin k → Fin M ⊕ Fin K × Fin 256 → ZMod q
  ϑ : Y → Fin N ⊕ Fin k → R
  c : Y → R

section Dec

variable {Y R : Type} {q d k N M K : ℕ}

/-- The challenges decoded from the four answers. -/
def Dec.chal (dc : Dec Y R q d k N M K) (mi : Fin K → ℕ) (ys : Fin 4 → Y) :
    Chal R q d k N M K mi :=
  ⟨dc.Rs mi (ys 0), dc.ψ (ys 1), dc.ϑ (ys 2), dc.c (ys 3)⟩

/-- The challenges' law: decoded independent uniform answers. -/
noncomputable def chDOf [Fintype Y] [Nonempty Y] (dc : Dec Y R q d k N M K) (mi : Fin K → ℕ) :
    PMF (Chal R q d k N M K mi) :=
  FS.ansD.map (dc.chal mi)

end Dec

/-! ## Parameters -/

/-- The fixed parameters of the non-interactive argument. The reference statement `st₀` fixes the
widths and the norm bounds. `lam`, `Tz`, `Tρ` fix the rejection constants. `Bo` bounds the
offsets of `z_i`. -/
structure NIParams (Y R : Type) [CommRing R] (q d κ m r n s k N M K : ℕ) where
  st₀ : Stmt R d κ m r n s k N M K
  hσ : 0 < st₀.σ
  hσρ : 0 < st₀.σρ
  hσi : ∀ i, 0 < st₀.σi i
  lam : ℕ
  Tz : ℝ
  Tρ : ℝ
  Bo : ℕ
  psiD : PMF (Fin r → R)
  padD : PMF (Fin k → R)
  dc : Dec Y R q d k N M K

section Params

variable {Y R : Type} [CommRing R] {q d κ m r n s k N M K : ℕ}
  (pa : NIParams Y R q d κ m r n s k N M K)

/-- `M_i = rejM(σ_i, √337·B_i, λ)`. -/
noncomputable def NIParams.Ms : Fin K → ℝ≥0∞ :=
  fun i => ENNReal.ofReal (rejM (pa.st₀.σi i) (Real.sqrt 337 * pa.st₀.bound i) pa.lam)

/-- `M = rejM(σ, T, λ)`. -/
noncomputable def NIParams.Mz : ℝ≥0∞ := ENNReal.ofReal (rejM pa.st₀.σ pa.Tz pa.lam)

/-- `M_ρ = rejM(σ_ρ, T_ρ, λ)`. -/
noncomputable def NIParams.Mρ : ℝ≥0∞ := ENNReal.ofReal (rejM pa.st₀.σρ pa.Tρ pa.lam)

end Params

/-! ## Rejection components with one coin per offset -/

section Rej

variable (σ : ℝ) (hσ : 0 < σ)

/-- A Gaussian mask `y`, and for each offset index `v` a rejection coin with `Rej`'s bias at the
offset `off v`. -/
noncomputable def rejCoin {n : ℕ} {V : Type} [Fintype V] (M : ℝ≥0∞) (off : V → Fin n → ℤ) :
    PMF ((Fin n → ℤ) × (V → Bool)) :=
  (dgauss σ hσ n 0).bind fun y =>
    (pmfPiF fun v => coin (rejAcc σ hσ M (y + off v) (off v))).map (y, ·)

/-- The component read at the offset index `v`: the mask if its coin accepts. -/
def readRej {n : ℕ} {V : Type} (o : (Fin n → ℤ) × (V → Bool)) (v : V) : Option (Fin n → ℤ) :=
  if o.2 v then some o.1 else none

/-- **Read at one index, it is `Rej`'s component** at that index's offset. -/
theorem rejCoin_map_readRej {n : ℕ} {V : Type} [Fintype V] (M : ℝ≥0∞) (off : V → Fin n → ℤ)
    (v : V) : (rejCoin σ hσ M off).map (readRej · v) = subAtt σ hσ M (off v) := by
  rw [rejCoin, subAtt, PMF.map_bind]
  congr 1; funext y
  rw [PMF.map_comp, ← pmfPiF_map_eval (fun v => coin (rejAcc σ hσ M (y + off v) (off v))) v,
    PMF.map_comp]
  rfl

end Rej

/-- The indices of the `z_i` coins: offsets mod `2·Bo + 1`. -/
abbrev OffIdx (Bo : ℕ) := Fin 256 → ZMod (2 * Bo + 1)

/-- The offset of an index, by the centred lift. -/
def offOf (Bo : ℕ) (v : OffIdx Bo) : Fin 256 → ℤ := fun j => (v j).valMinAbs

/-- The index of an offset. -/
def idxI (Bo : ℕ) (o : Fin 256 → ℤ) : OffIdx Bo := fun j => (o j : ZMod (2 * Bo + 1))

/-- One attempt's coins: `ρ`, the pads, and the three kinds of rejection components. -/
structure NICoin (R : Type) (d m r k K Bo : ℕ) where
  ρ : Fin r → R
  p : Fin k → R
  ci : Fin K → (Fin 256 → ℤ) × (OffIdx Bo → Bool)
  cz : (Fin (m * d) → ℤ) × ((Fin m → R) → Bool)
  cρ : (Fin (r * d) → ℤ) × ((Fin r → R) → Bool)

section Coins

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M K : ℕ} (pa : NIParams Y R q d κ m r n s k N M K)

/-- The rejection components of one attempt, independent. -/
noncomputable def NIParams.comps [Fintype R] :
    PMF ((Fin K → (Fin 256 → ℤ) × (OffIdx pa.Bo → Bool)) ×
      ((Fin (m * d) → ℤ) × ((Fin m → R) → Bool)) × ((Fin (r * d) → ℤ) × ((Fin r → R) → Bool))) :=
  prod3 (pmfPi fun i => rejCoin (pa.st₀.σi i) (pa.hσi i) (pa.Ms i) (offOf pa.Bo))
    (rejCoin pa.st₀.σ pa.hσ pa.Mz (liftCoef Rg)) (rejCoin pa.st₀.σρ pa.hσρ pa.Mρ (liftCoef Rg))

/-- **The law of one attempt's coins.** It reads only `pa`. -/
noncomputable def NIParams.coinD [Fintype R] : PMF (NICoin R d m r k K pa.Bo) :=
  pa.psiD.bind fun ρ => pa.padD.bind fun p =>
    (pa.comps Rg).map fun cc => ⟨ρ, p, cc.1, cc.2.1, cc.2.2⟩

variable {Bo : ℕ}

/-- The interactive witness of an attempt: the witness and the coins' `ρ`. -/
def witOf (w : (Fin m → R) × (Fin n → R)) (c : NICoin R d m r k K Bo) : Wit R m n r :=
  ⟨w.1, w.2, c.ρ⟩

/-- The prover's random values of an attempt: the masks of the coins, and the pads. -/
noncomputable def coinsOf (c : NICoin R d m r k K Bo) : Coins R m r k K :=
  ⟨fun i => (c.ci i).1, c.p, ofIntCoef Rg c.cz.1, ofIntCoef Rg c.cρ.1⟩

/-- The three kinds of components, read at the challenges' offsets. -/
def reads (st : Stmt R d κ m r n s k N M K) (w : (Fin m → R) × (Fin n → R))
    (c : NICoin R d m r k K Bo) (ch : Chal R q d k N M K st.mi) :
    (Fin K → Option (Fin 256 → ℤ)) × Option (Fin (m * d) → ℤ) × Option (Fin (r * d) → ℤ) :=
  (fun i => readRej (c.ci i) (idxI Bo (offI Rg st (witOf w c) ch i)),
    readRej c.cz (ch.c • w.1), readRej c.cρ (ch.c • c.ρ))

/-- **One attempt** at the challenges `ch`: the interactive output (`attOut`) of the components
read at their offsets. -/
noncomputable def attCh (st : Stmt R d κ m r n s k N M K) (w : (Fin m → R) × (Fin n → R))
    (c : NICoin R d m r k K Bo) (ch : Chal R q d k N M K st.mi) : View q st :=
  attOut Rg st (witOf w c) ch c.p (reads Rg st w c ch)

/-- An attempt outputs the honest transcript at its challenges, or aborts. -/
theorem attCh_eq_some {st : Stmt R d κ m r n s k N M K} {w : (Fin m → R) × (Fin n → R)}
    {c : NICoin R d m r k K Bo} {ch : Chal R q d k N M K st.mi}
    {o : Chal R q d k N M K st.mi × Transcript R κ m r n s k K} (h : attCh Rg st w c ch = some o) :
    o = (ch, prove Rg st (witOf w c) (coinsOf Rg c) ch) := by
  unfold attCh attOut at h
  obtain ⟨yi, hyi, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨yρ, hyρ, h⟩ := Option.map_eq_some_iff.mp h
  have h1 : yi = fun i => (c.ci i).1 := by
    funext i
    have := optPi_eq_some hyi i
    simp only [reads, readRej] at this
    split_ifs at this
    exact (Option.some_injective _ this).symm
  have h2 : y = c.cz.1 := by
    simp only [reads, readRej] at hy
    split_ifs at hy
    exact (Option.some_injective _ hy).symm
  have h3 : yρ = c.cρ.1 := by
    simp only [reads, readRej] at hyρ
    split_ifs at hyρ
    exact (Option.some_injective _ hyρ).symm
  subst h1 h2 h3
  exact h.symm

end Coins

/-! ## The hash input -/

/-- The first message `cm = (t_A, t_B)` and `t_p`. -/
abbrev Msg1 (R : Type) (κ n s k : ℕ) := (Fin κ → R) × (L n s → R) × (Fin k → R)

/-- The messages up to a round: `msg1`, then `z_i`, `p̂` and `(t_y, t_Φ, v)`. -/
abbrev Pfx (R : Type) (κ n s k K : ℕ) :=
  Msg1 R κ n s k ×
    Option ((Fin K → Fin 256 → ℤ) × Option ((Fin k → R) × Option ((Fin κ → R) × R × R)))

/-- The messages of a transcript up to round `i`: the hash input of round `i` without the
statement. -/
def pfx {R : Type} {κ m r n s k K : ℕ} (i : Fin 4) (tr : Transcript R κ m r n s k K) :
    Pfx R κ n s k K :=
  ((tr.tA, tr.tB, tr.tp),
    if (i : ℕ) = 0 then none else some (tr.zs,
      if (i : ℕ) = 1 then none else some (tr.phat,
        if (i : ℕ) = 2 then none else some (tr.ty, tr.tΦ, tr.v))))

/-- The hash input: the statement and the messages so far. -/
def HIn (R : Type) (d κ m r n s k N M K : ℕ) : Type :=
  Stmt R d κ m r n s k N M K × Pfx R κ n s k K

noncomputable instance {R : Type} {d κ m r n s k N M K : ℕ} :
    DecidableEq (HIn R d κ m r n s k N M K) :=
  Classical.decEq _

/-- A proof of the chained argument: the transcript and the four hash answers, or `none`. -/
abbrev NIProof (R : Type) (κ m r n s k K : ℕ) (Y : Type) :=
  Option (Transcript R κ m r n s k K × (Fin 4 → Y))

/-- The chained hash domain: the round, the input of `fsProt` and the earlier answers. -/
abbrev NIDom (R : Type) (d κ m r n s k N M K : ℕ) (Y : Type) :=
  Fin 4 × (HIn R d κ m r n s k N M K × (Fin 4 → Option Y))

/-! ## The staged protocol and the argument -/

section Prot

variable {Y R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M K : ℕ} (pa : NIParams Y R q d κ m r n s k N M K)

/-- The messages before round `i` read only the challenges before it. -/
theorem pfx_prove_causal (st : Stmt R d κ m r n s k N M K) (wt : Wit R m n r)
    (co : Coins R m r k K) (dc : Dec Y R q d k N M K) :
    FS.Causal fun i ys => pfx i (prove Rg st wt co (dc.chal st.mi ys)) := by
  intro i ys ys' h
  rcases i with ⟨_ | _ | _ | _ | i, hi⟩
  · rfl
  · have e0 : ys 0 = ys' 0 := h 0 (Fin.lt_def.mpr (by norm_num))
    show (_, some (msg2 Rg st wt co (dc.Rs st.mi (ys 0)), none)) =
      (_, some (msg2 Rg st wt co (dc.Rs st.mi (ys' 0)), none))
    rw [e0]
    rfl
  · have e0 : ys 0 = ys' 0 := h 0 (Fin.lt_def.mpr (by norm_num))
    have e1 : ys 1 = ys' 1 := h 1 (Fin.lt_def.mpr (by norm_num))
    show (_, some (msg2 Rg st wt co (dc.Rs st.mi (ys 0)),
        some (msg3 Rg st wt co (dc.Rs st.mi (ys 0)) (dc.ψ (ys 1)), none))) =
      (_, some (msg2 Rg st wt co (dc.Rs st.mi (ys' 0)),
        some (msg3 Rg st wt co (dc.Rs st.mi (ys' 0)) (dc.ψ (ys' 1)), none)))
    rw [e0, e1]
    rfl
  · have e0 : ys 0 = ys' 0 := h 0 (Fin.lt_def.mpr (by norm_num))
    have e1 : ys 1 = ys' 1 := h 1 (Fin.lt_def.mpr (by norm_num))
    have e2 : ys 2 = ys' 2 := h 2 (Fin.lt_def.mpr (by norm_num))
    show (_, some (msg2 Rg st wt co (dc.Rs st.mi (ys 0)),
        some (msg3 Rg st wt co (dc.Rs st.mi (ys 0)) (dc.ψ (ys 1)),
          some ((msg4 Rg st wt co (dc.Rs st.mi (ys 0)) (dc.ψ (ys 1)) (dc.ϑ (ys 2))).1,
            (msg4 Rg st wt co (dc.Rs st.mi (ys 0)) (dc.ψ (ys 1)) (dc.ϑ (ys 2))).2.1,
            (msg4 Rg st wt co (dc.Rs st.mi (ys 0)) (dc.ψ (ys 1)) (dc.ϑ (ys 2))).2.2)))) =
      (_, some (msg2 Rg st wt co (dc.Rs st.mi (ys' 0)),
        some (msg3 Rg st wt co (dc.Rs st.mi (ys' 0)) (dc.ψ (ys' 1)),
          some ((msg4 Rg st wt co (dc.Rs st.mi (ys' 0)) (dc.ψ (ys' 1)) (dc.ϑ (ys' 2))).1,
            (msg4 Rg st wt co (dc.Rs st.mi (ys' 0)) (dc.ψ (ys' 1)) (dc.ϑ (ys' 2))).2.1,
            (msg4 Rg st wt co (dc.Rs st.mi (ys' 0)) (dc.ψ (ys' 1)) (dc.ϑ (ys' 2))).2.2))))
    rw [e0, e1, e2]
    rfl
  · omega

variable [Fintype R]

open Classical in
/-- **The staged LNP22 protocol**: one attempt of `fig:lnp22` with the challenges decoded from
four hash answers. -/
noncomputable def fsProt {PP : Type} :
    FS.FSProt PP (Stmt R d κ m r n s k N M K) ((Fin m → R) × (Fin n → R))
      (NICoin R d m r k K pa.Bo) (Transcript R κ m r n s k K) (HIn R d κ m r n s k N M K)
      (Msg1 R κ n s k) Y 4 where
  coinD := pa.coinD Rg
  pre _ st w c i ys := (st, pfx i (prove Rg st (witOf w c) (coinsOf Rg c) (pa.dc.chal st.mi ys)))
  pre_causal _ st w c i ys ys' h :=
    congrArg (Prod.mk st) (pfx_prove_causal Rg st (witOf w c) (coinsOf Rg c) pa.dc i ys ys' h)
  attempt _ st w c ys := (attCh Rg st w c (pa.dc.chal st.mi ys)).map Prod.snd
  preOf _ st tr i := (st, pfx i tr)
  preOf_attempt _ st w c ys tr h i := by
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [attCh_eq_some Rg ho]
  check _ st ys tr := decide (verify Rg st (pa.dc.chal st.mi ys) tr)
  root x := x.2.1
  first _ st w c := msg1 Rg st (witOf w c) (coinsOf Rg c)
  root_pre _ _ _ _ _ _ := rfl

/-- **The non-interactive LNP22 argument**: Fiat–Shamir with `T` restarts of the chained protocol
(each round hashes the transcript so far), for `R_LNP22(γ)`, with honest pairs `R_LNP22(1)` on the
statements of the family `fam`. -/
noncomputable def niArg [Inhabited Y] {PP : Type} (fam : PP → Stmt R d κ m r n s k N M K → Prop)
    (γ : ℝ) (hγ : 1 ≤ γ) (T : ℕ) :
    TArgument PP (Stmt R d κ m r n s k N M K) ((Fin m → R) × (Fin n → R))
      (NIProof R κ m r n s k K Y) (NIDom R d κ m r n s k N M K Y) Y
      (Fin T → NICoin R d m r k K pa.Bo) :=
  FS.fsArg (fsProt Rg pa).chain (fun _ st w => Rel Rg γ st w.1 w.2)
    (fun pp st w => fam pp st ∧ Rel Rg 1 st w.1 w.2) (fun _ _ _ h => h.2.of_one Rg hγ) T

end Prot

end CALLA.LNP22
