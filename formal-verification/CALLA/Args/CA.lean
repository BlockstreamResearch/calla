import CALLA.Args.CTHyper
import CALLA.CP.CA.ZK
import CALLA.CP.CA.Complete

/-! # The argument for `R_CA` (`app:ca-security`)

`thm:ca-protocol` proves the argument for `R^LU_CA`, and `lemma:arith-composition` with
`thm:ca-arithmetization` carries it over to `R_CA`. Here that argument is `composeT` of the CA
argument `CP.caArg` over the commit-then-prove LNP22 `LNP22.cpArg` with `caArith`, for
transactions of exactly `n ≤ ν` entries (`caToNI`), on CALLA's `Setup`.

- **The parameters** are `CP.CaPP`: `caLUStmt`'s `HLParams` with the key `pp''` of `x_0''`.
  `HLParams.abd` is never read: `x_0''` takes its key from `pp''`. The argument's own parameters
  (`CAParams`) are the CA argument's (`ca`) and LNP22's (`pa`).
- **One hash.** The CA rounds and LNP22 query one random oracle: the CA's inputs (`CAIn`) are its
  outer points (`caEnc`, `inl`), LNP22's never query them.
- **The `Setup`** (`caSetup`) draws `V`, `pp''` and `abd` uniformly; `σ` and `σ_ρ` are LNP22's
  (`pa.st₀`'s). The CA lookup statements have no norm constraints (`K = 0`), so their `x_0` fits
  `st₀` with no hypothesis (`cfits_mkCA`), and on the `Setup`'s support every `x_0''` is pinned to
  `st₀` with the key `pp''` (`caPinned`): LNP22's honest triples contain the CA's (`caRh`).
- **Honest witnesses are short** (`caT`): every coefficient of `encodeCA w` is a digit of `w`, below
  `2^ℓ` by the range check, or `0`.
- **The bounds** are `CP.caprot_*`'s with LNP22's plugged in (`LNP22.cp_complete`, `LNP22.cp_ks`,
  `LNP22.cp_zk`, `LNP22.cp_hide_mlwe`); each module knapsack step is at most `Adv^MLWE + ε_B`.
-/

open OracleComp OracleSpec ENNReal Matrix Finset CALLA.LNP22 CALLA.Arith CALLA.Hyper

namespace CALLA.Args

variable {q d : ℕ} [NeZero d] [Fact q.Prime] {h : ℕ} {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽]
  {Y : Type} {n m L ℓ μ' μ'' κ n' nη kF κA r s k ν : ℕ}

/-- **The arithmetic conditions of `thm:ca-arithmetization`**, with `β = 2^ℓ`: `ν ≥ 1`, `ℓ` divides
`L` and `d`, `L ≤ d`, `d` divides `256`, and `q > 2νβ²`. -/
structure CAArith (q d L ℓ ν : ℕ) : Prop where
  hν : 0 < ν
  hℓ : 0 < ℓ
  hℓL : ℓ ∣ L
  hℓd : ℓ ∣ d
  hL : L ≤ d
  hd : d ∣ 256
  hq : 2 * ν * (2 ^ ℓ) ^ 2 < q

/-! ## The arithmetization -/

section Map

/-- **`R_CA` into the CA argument's relation `R^LU_CA`**: `caArith`, with the number of entries
`x.length = n` carried on both sides (`map` is the identity). -/
noncomputable def caToNI {P' : Type} (hℓ : 0 < ℓ) (hℓL : ℓ ∣ L) (hℓd : ℓ ∣ d) (hL : L ≤ d)
    (hd : d ∣ 256) (hq : 2 * ν * (2 ^ ℓ) ^ 2 < q) :
    Arithmetization
      (fun (pp : FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d P') x w =>
        x.length = n ∧ RCAν ν L m pp x w)
      (fun pp x w => x.length = n ∧ RCAhν ν L m pp x w)
      (fun pp x (w : List (EntryCA q d m ℓ (L / ℓ))) => x.length = n ∧ RCALU ν L m ℓ pp x w)
      (fun pp x w => x.length = n ∧ RCALU ν L m ℓ pp x w) where
  map _ x := x
  wit pp x w := (caArith (q := q) (d := d) (h := h) (P' := P') hℓ hℓL hℓd hL hd hq).wit pp x w
  lift pp x w := (caArith (q := q) (d := d) (h := h) (P' := P') hℓ hℓL hℓd hL hd hq).lift pp x w
  complete pp x w hw :=
    ⟨hw.1, (caArith (q := q) (d := d) (h := h) (P' := P') hℓ hℓL hℓd hL hd hq).complete pp x w hw.2⟩
  sound pp x w hw :=
    ⟨hw.1, (caArith (q := q) (d := d) (h := h) (P' := P') hℓ hℓL hℓd hL hd hq).sound pp x w hw.2⟩

end Map

/-! ## The argument's parameters, CALLA's `Setup` and the statements -/

/-- `V`'s type for CA: the opening of `amount ‖ identifier ‖ blinder`. -/
abbrev VCA (q h m d : ℕ) : Type := Matrix (Fin h) (Option (Fin (256 / d) ⊕ Fin m) × Fin d) (ZMod q)

/-- **The parameters of the CA argument**: the CA argument's (`ca`: the basis of `𝔽`, the layout,
the placement of the weights and the hash decoders) and the commit-then-prove LNP22's for the
statements `x_0''` (`pa`). -/
structure CAParams (Y 𝔽 : Type) [Field 𝔽] (q : ℕ) [NeZero q] [Algebra (ZMod q) 𝔽] (d : ℕ)
    [NeZero d] (n m L ℓ h μ' μ'' κ n' nη kF κA r s k : ℕ) where
  ca : CP.CaParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF
  pa : LNP22.CPParams Y (Rq q d) q d κA (mWCA n m d) r (0 + n' + nη) s k 0 (0 + (kF + kF) + kF)

/-- The key `pp''` of the parameters. -/
abbrev keyC (pp : CP.CaPP q h d m n κA r s k n' nη) :
    LNP22.PP (Rq q d) κA (mWCA n m d) r (0 + n' + nη) s k :=
  pp.2.key

/-- **CALLA's ledger commitment for assets**: `TCom` of the amount, the identifier and the
blinder. -/
noncomputable abbrev caLedger [NeZero q]
    (_prm : CAParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF κA r s k) :=
  caCom (q := q) (d := d) h L m (CKParams q d κA (mWCA n m d) r s k n' nη)

section Setup

variable [NeZero q] (prm : CAParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF κA r s k)

/-- The parameters with `V`, `caLUStmt`'s key `abd`, LNP22's `σ` and `σ_ρ`, and the key `pp''`. -/
def mkCA (key : LNP22.PP (Rq q d) κA (mWCA n m d) r (0 + n' + nη) s k)
    (o : VCA q h m d × LNP22.PP (Rq q d) κA (mWCA n m d) r 0 s k) :
    CP.CaPP q h d m n κA r s k n' nη :=
  (o.1, ⟨⟨o.2, prm.pa.st₀.σ, prm.pa.st₀.σρ⟩, key⟩)

variable [SampleableType (Rq q d)]

/-- The rest of the `Setup`: `V` and `abd`, uniform. -/
noncomputable def otherCA :
    ProbComp (VCA q h m d × LNP22.PP (Rq q d) κA (mWCA n m d) r 0 s k) := do
  let V ← $ᵗ VCA q h m d
  let A₀ ← $ᵗ Matrix (Fin κA) (Fin (mWCA n m d)) (Rq q d)
  let M₀ ← $ᵗ Matrix (Rows κA 0 s k) (Fin r) (Rq q d)
  return (V, keyOf A₀ M₀)

/-- **CALLA's `Setup` for the CA argument**: `pp''` (`keySetup`), `V` and `abd`, uniform. -/
noncomputable def caSetup : ProbComp (CP.CaPP q h d m n κA r s k n' nη) :=
  keySetup (mkCA prm) otherCA

omit [SampleableType (Rq q d)] in
/-- **The `x_0` of a CA lookup statement fits `st₀`**: its projections, norm data and slots are
functions on the empty `Fin 0`, and `σ`, `σ_ρ` are the `Setup`'s. -/
theorem cfits_mkCA (key : LNP22.PP (Rq q d) κA (mWCA n m d) r (0 + n' + nη) s k)
    (o : VCA q h m d × LNP22.PP (Rq q d) κA (mWCA n m d) r 0 s k)
    (x : CALLA.Stmt (Fin h → ZMod q)) : Fits prm.pa.st₀ (prm.ca.cLU (mkCA prm key o) x).x0 :=
  ⟨funext fun i => i.elim0, Function.hfunext rfl fun i => i.elim0, funext fun i => i.elim0,
    DFunLike.ext _ _ fun p => p.1.elim0, rfl, rfl, funext fun i => i.elim0⟩

/-- **On CALLA's `Setup`, every `x_0''(ζ, v, g, v_η)` is pinned** (`LNP22.Pinned`): it is LNP22's
reference statement `st₀` with the key `pp''` and its own constraints. -/
theorem caPinned : ∀ pp ∈ support (caSetup prm), ∀ (x : CALLA.Stmt (Fin h → ZMod q))
    (ζ : Fin (μ' + μ'') → 𝔽) (v g vη : 𝔽), Pinned prm.pa (keyC pp) (prm.ca.cx0 pp x ζ v g vη) := by
  intro pp hpp x ζ v g vη
  obtain ⟨key, o, rfl⟩ := mem_keySetup hpp
  have hfit := cfits_mkCA prm key o x
  unfold Pinned
  exact eq_stK (st := prm.ca.cx0 (mkCA prm key o) x ζ v g vη) hfit.1 hfit.2.1 hfit.2.2.1
    hfit.2.2.2.1 hfit.2.2.2.2.1 hfit.2.2.2.2.2.1 hfit.2.2.2.2.2.2

end Setup

/-! ## Honest witnesses are short -/

section Short

/-- Every digit of an entry is below `2^ℓ`: `R^LU_CA`'s range check of one entry. -/
def DigitsLt {L' : ℕ} (e : EntryCA q d m ℓ L') : Prop :=
  (∀ j, (e.1 j).val < 2 ^ ℓ) ∧ (∀ j, (e.2.1 j).val < 2 ^ ℓ) ∧
    (∀ k j, (e.2.2.1 k j).val < 2 ^ ℓ) ∧ ∀ j, (e.2.2.2 j).val < 2 ^ ℓ

/-- The coefficients of `ofDigits v` are digits of `v` or `0`. -/
theorem coefs_ofDigits_lt {k : ℕ} (v : Fin k → ZMod q) (hv : ∀ j, (v j).val < 2 ^ ℓ)
    (c : Fin d) : (coefs (ofDigits (d := d) v) c).val < 2 ^ ℓ := by
  rw [ofDigits, coefs_ofCoefs]
  split_ifs
  · exact hv _
  · simp

/-- **Every coefficient of `encodeCA w` is below `2^ℓ`** when every entry's digits are, the
padding entries `w.getD i 0` included. -/
theorem coefs_encodeCA_lt {L' : ℕ} (w : List (EntryCA q d m ℓ L'))
    (hw : ∀ i, DigitsLt (w.getD i 0)) (t : Fin (mWCA n m d)) (c : Fin d) :
    (coefs (encodeCA n m ℓ L' w t) c).val < 2 ^ ℓ := by
  obtain ⟨h1, h2, h3, h4⟩ := hw (finProdFinEquiv.symm t).1
  unfold encodeCA
  dsimp only
  split_ifs
  · exact coefs_ofDigits_lt _ h1 c
  · exact coefs_ofDigits_lt _ h4 c
  · refine coefs_ofDigits_lt _ (fun j => ?_) c
    split_ifs
    · exact h2 _
    · simp
  · exact coefs_ofDigits_lt _ (h3 _) c
  · simp [coefs]

/-- **`R^LU_CA`'s range check covers every entry**, the padding entries included. -/
theorem digits_of_rcalu {P' : Type} {pp : FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d P'}
    {x : CALLA.Stmt (Fin h → ZMod q)} {w : List (EntryCA q d m ℓ (L / ℓ))}
    (hR : RCALU ν L m ℓ pp x w) (i : ℕ) : DigitsLt (w.getD i 0) := by
  by_cases hi : i < w.length
  · have hx : i < x.length := hR.1 ▸ hi
    have hmem : (x[i], w[i]) ∈ x.zip w :=
      List.mem_iff_getElem.mpr ⟨i, by simp [hx, hi], List.getElem_zip ..⟩
    rw [List.getD_eq_getElem _ _ hi]
    exact hR.2.2.2.1 _ hmem
  · rw [List.getD_eq_default _ _ (not_lt.mp hi)]
    exact ⟨fun _ => by simp, fun _ => by simp, fun _ _ => by simp, fun _ => by simp⟩

/-- The norm bound of every honest CA witness. -/
noncomputable def βCA (ℓ n m d : ℕ) : ℝ := (2 ^ ℓ - 1) * Real.sqrt (mWCA n m d * d)

/-- **An honest CA witness has `cnorm ≤ βCA`.** -/
theorem cnorm_le_βCA {L' : ℕ} {w : List (EntryCA q d m ℓ L')}
    (hw : ∀ i, DigitsLt (w.getD i 0)) :
    cnorm (negacyclic q d) (encodeCA n m ℓ L' w) ≤ βCA ℓ n m d := by
  have hb : ∀ t c, |(lift (encodeCA n m ℓ L' w t) c : ℝ)| ≤ 2 ^ ℓ - 1 := fun t c => by
    have h := coefs_encodeCA_lt w hw t c
    have h3 : ((((coefs (encodeCA n m ℓ L' w t) c).val + 1 : ℕ)) : ℝ) ≤ ((2 ^ ℓ : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h3
    exact (abs_valMinAbs_le_val _).trans (by linarith)
  have h := cnorm_le_of_coef (encodeCA n m ℓ L' w) (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) hb
  simpa [βCA] using h

variable [NeZero q] (prm : CAParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF κA r s k)

/-- **The `T_z` part of LNP22's honest triples**: a challenge with `ShortMul η_c` keeps an honest
witness within `T_z`, when `η_c · βCA ≤ T_z`. -/
theorem caT {ηc : ℝ} (hη : 0 ≤ ηc) (hc : ∀ y, ShortMul (negacyclic q d) ηc (prm.pa.dc.c y))
    (hTz : ηc * βCA ℓ n m d ≤ prm.pa.Tz) :
    ∀ (pp : CP.CaPP q h d m n κA r s k n' nη) (x : CALLA.Stmt (Fin h → ZMod q))
      (w : List (EntryCA q d m ℓ (L / ℓ))), x.length = n ∧ RCALU ν L m ℓ pp x w →
      ∀ y, inorm (liftCoef (negacyclic q d) (prm.pa.dc.c y • encodeCA n m ℓ (L / ℓ) w)) ≤
        prm.pa.Tz := by
  intro pp x w hw y
  rw [inorm_liftCoef]
  exact (LNP22.cnorm_smul_le _ hη (hc y) _).trans
    ((mul_le_mul_of_nonneg_left (cnorm_le_βCA (digits_of_rcalu hw.2)) hη).trans hTz)

end Short

/-! ## One hash for the CA rounds and LNP22 -/

/-- A classical decidability on the CA argument's hash inputs: the hash domain needs one. -/
noncomputable instance {S TA TB 𝔽 Pre Ch : Type} {μ D : ℕ} :
    DecidableEq (CP.CaIn S TA TB 𝔽 Pre Ch μ D) := Classical.decEq _

section HashCA

variable [NeZero q] (prm : CAParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF κA r s k)

/-- **The CA argument's hash inputs** (`CP.CaIn`): the statement and `t_A`; then `(θ, τ, ψ)`,
`t_B`, `σ_G`; then the challenge and the rounds so far. -/
abbrev CAIn (_prm : CAParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF κA r s k) :=
  CP.CaIn (CALLA.Stmt (Fin h → ZMod q)) (Fin κA → Rq q d) (LNP22.L (0 + n' + nη) s → Rq q d) 𝔽
    (CAPre 𝔽 (256 / ℓ)) (CP.CaCh 𝔽 n h μ' μ'') (μ' + μ'') (CP.DCA q ℓ)

/-- **The hash domain**: LNP22's chained domain over the CA argument's inputs. -/
abbrev CAX :=
  CPX (CAIn prm) (Rq q d) Y d κA (mWCA n m d) r (0 + n' + nη) s k 0 (0 + (kF + kF) + kF)

/-- **The CA argument's hash points**: its inputs as LNP22's outer points (`inl`). -/
def caEnc (xo : CAIn prm) : CAX prm := ((0 : Fin 3), (Sum.inl xo, fun _ => none))

theorem caEnc_injective : Function.Injective (caEnc prm) := by
  intro a b h
  simpa [caEnc] using h

/-- The CA argument's hash points are LNP22's outer points. -/
theorem range_caEnc_sub : Set.range (caEnc prm) ⊆ OuterPts (CAIn prm) := by
  rintro _ ⟨xo, rfl⟩
  exact ⟨xo, rfl⟩

end HashCA

/-! ## The argument and its three properties -/

section Arg

variable [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽] [Fintype Y] [Nonempty Y]
  [SampleableType Y] [Inhabited Y] [DecidableEq Y] [SampleableType (Rq q d)] [NeZero q]
  (prm : CAParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF κA r s k)

/-- `caToNI` at the parameters' type. -/
noncomputable abbrev arCA (H : CAArith q d L ℓ ν) :=
  caToNI (n := n) (m := m) (h := h) (P' := CKParams q d κA (mWCA n m d) r s k n' nη) H.hℓ H.hℓL
    H.hℓd H.hL H.hd H.hq

/-- **The commit-then-prove LNP22 of the CA argument**, with at most `T` attempts of steps 5–7,
under the key `pp''`. -/
noncomputable abbrev caCP (T : ℕ) :=
  LNP22.cpArg (negacyclic q d) prm.pa (keyC (q := q) (h := h) (d := d) (m := m) (n := n) (κA := κA)
    (r := r) (s := s) (k := k) (n' := n') (nη := nη)) (CAIn prm) T

/-- **The CA argument for `R^LU_CA`** (`thm:ca-protocol`, `CP.caArg`) over `caCP`, with at most `T`
restarts on an undefined weight. -/
noncomputable abbrev caProt (ν T : ℕ) := CP.caArg prm.ca (caCP prm T) (caEnc prm) ν T

/-- **The argument for `R_CA`** (`app:ca-security`), for transactions of exactly `n ≤ ν` entries:
the CA argument composed with `caArith`. -/
noncomputable def caArg (H : CAArith q d L ℓ ν) (T : ℕ) :=
  composeT (caProt prm ν T) (arCA H) (fun pp x w hw => ⟨hw.1, rcah_rca pp x w hw.2⟩)

/-! ### What the theorems assume -/

/-- **The parameters are those of the CA protocol**: the layout is the CA layout, and the hash
decodes the early challenge `(θ, τ, ψ)` with its law. -/
structure CALayout : Prop where
  /-- The sizes of the CA layout fit: three inequalities. -/
  S : CAShape n m (L / ℓ) (256 / ℓ) (d / ℓ) μ' μ'' κ
  /-- The layout is the CA layout. -/
  hL' : prm.ca.hp.L = caLayout S
  /-- The hash decodes `(θ, τ, ψ)` with the law `preP`. -/
  hpre : (PMF.uniformOfFintype Y).map prm.ca.pre = preP 𝔽 (256 / ℓ)

/-- **An honest run fits the parameters**, with challenges that stretch norms by at most `ηc`:
the CA layout, the padding digit, the challenges' norm, and the pads. -/
structure CAParamsFit (ηc : ℝ) : Prop extends CALayout prm where
  /-- The padding digit lies in the table. -/
  hα₀ : prm.ca.hp.α₀ ∈ tabCA q ℓ
  /-- `ηc` is not negative. -/
  hη : 0 ≤ ηc
  /-- A challenge stretches norms by at most `ηc`. -/
  hc : ∀ y, ShortMul (negacyclic q d) ηc (prm.pa.dc.c y)
  /-- A challenge keeps an honest witness (`βCA`) within `T_z`. -/
  hTz : ηc * βCA ℓ n m d ≤ prm.pa.Tz
  /-- A challenge keeps an honest blinder within `T_ρ`. -/
  hTρ : ∀ ρ ∈ prm.pa.psiD.support, ∀ y,
    inorm (liftCoef (negacyclic q d) (prm.pa.dc.c y • ρ)) ≤ prm.pa.Tρ
  /-- The challenges are self-conjugate. -/
  hch : ∀ y, (negacyclic q d).star (prm.pa.dc.c y) = prm.pa.dc.c y
  /-- The pads are uniform with zero constant term. -/
  hpadD : prm.pa.padD = padD0 (negacyclic q d) k

/-! ### The types of the games -/

/-- A proof: the CA argument's messages and LNP22's proof, or `⊥`. -/
abbrev CAProof (_prm : CAParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF κA r s k) :=
  Option (CP.CaPf (Fin κA → Rq q d) (LNP22.L (0 + n' + nη) s → Rq q d) 𝔽
    (CPProof (Rq q d) Y κA (mWCA n m d) r (0 + n' + nη) s k) q n h ℓ μ' μ'')

/-- A witness: the openings `((u, id), ρ)` of the entries. -/
abbrev CAWit (q d m : ℕ) [NeZero d] := CALLA.Wit (Fin 256 → Bool) (Fin m → Rq q d)

/-- A malicious prover. -/
abbrev CAProver :=
  Prover (CP.CaPP q h d m n κA r s k n' nη) (LedgerStmt q h) (CAProof prm) (CAX prm) Y

/-- A zero-knowledge adversary. -/
abbrev CAZKAdv :=
  ZKAdv (CP.CaPP q h d m n κA r s k n' nη) (LedgerStmt q h) (CAWit q d m) (CAProof prm) (CAX prm) Y

omit [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽] [Fintype Y] [Nonempty Y] [SampleableType Y]
  [DecidableEq Y] in
/-- **LNP22's honest triples contain the CA argument's** on CALLA's `Setup`
(`CP.caprot_*`'s `hRh`): `x_0''` is pinned (`caPinned`), the opening satisfies it exactly, and
every challenge keeps the witness within `T_z` (`caT`). -/
theorem caRh {ηc : ℝ} (hη : 0 ≤ ηc) (hc : ∀ y, ShortMul (negacyclic q d) ηc (prm.pa.dc.c y))
    (hTz : ηc * βCA ℓ n m d ≤ prm.pa.Tz) (T : ℕ) :
    ∀ pp ∈ support (caSetup prm), ∀ x (w : List (EntryCA q d m ℓ (L / ℓ)))
      (mb : Fin (0 + n' + nη) → Rq q d) (ζ : Fin (μ' + μ'') → 𝔽) (v g vη : 𝔽), x.length = n →
      RCALU ν L m ℓ pp x w →
      LNP22.Rel (negacyclic q d) 1 (prm.ca.cx0 pp x ζ v g vη) (encodeCA n m ℓ (L / ℓ) w) mb →
      (caCP prm T).Rh pp (encodeCA n m ℓ (L / ℓ) w) mb (prm.ca.cx0 pp x ζ v g vη) := by
  intro pp hpp x w mb ζ v g vη hx hR hrel
  exact ⟨caPinned prm pp hpp x ζ v g vη, hrel, caT prm hη hc hTz pp x w ⟨hx, hR⟩⟩

/-! ### Completeness -/

/-- **The completeness error**: `(1 − accB)^T + T·ε_c + C(T,2)·collY`, LNP22's at `pp''`'s
`[A ‖ A_ρ]` averaged over CALLA's `Setup`, plus `n/#𝔽` for an undefined weight in the first
attempt. -/
noncomputable def caCompErr (T : ℕ) : ℝ≥0∞ :=
  (1 - accB prm.pa.toNIParams) ^ T + T * ENNReal.ofReal (epsC (mWCA n m d) r d 0) +
    T.choose 2 * collY (negacyclic q d) prm.pa (caSetup prm)
      (fun pp => fromCols (keyC pp).A (keyC pp).Aρ) + (n : ℝ≥0∞) / Fintype.card 𝔽

/-- **Completeness of the argument for `R_CA`**, on average over CALLA's `Setup`
(`def:completeness`). -/
theorem ca_arg_complete (H : CAArith q d L ℓ ν) (T : ℕ) {ηc : ℝ} (hfit : CAParamsFit prm ηc) :
    (caArg prm H T).CompletenessErrorAvg (caSetup prm) (caCompErr prm T) := by
  classical
  have hcp := LNP22.cp_complete (negacyclic q d) prm.pa (keyC (h := h)) (CAIn prm) (caSetup prm) T
    (Set.range (caEnc prm)) (range_caEnc_sub prm) hfit.hTρ hfit.hch
    (by rw [hfit.hpadD]; exact padD0_ct _ k)
  exact composeT_completeAvg _ _ _ _ _ (CP.caprot_complete prm.ca (caCP prm T) (caEnc prm)
    (caSetup prm) ν T hfit.S H.hℓd H.hd H.hL hfit.hL' hfit.hα₀ (two_ne_zero_of_hq H.hν H.hq)
    hfit.hpre _ hcp (caRh prm hfit.hη hfit.hc hfit.hTz T))

/-! ### Knowledge soundness: the extractor, the reductions and the error -/

/-- **What knowledge extraction needs**, beyond the CA layout: LNP22's challenge set `𝒞` with its
algebra (the differences are invertible and short), the bound `B` on the solutions of `x·a = b`,
the laws of the hash decoders, `n ≤ ν` and `μ' + μ'' ≥ 1`. -/
structure CAKnowledge [DecidableEq (Rq q d)] (_H : CAArith q d L ℓ ν) (Z : Type)
    extends CALayout prm where
  /-- The challenge set. -/
  Cs : Finset (Rq q d)
  /-- The hash answers: a challenge and the rest. -/
  eY : Y ≃ ↥Cs × Z
  hdec : ∀ y, prm.pa.dc.c y = ((eY y).1 : Rq q d)
  hstar : ∀ c ∈ Cs, (negacyclic q d).star c = c
  hunit : ∀ c ∈ Cs, ∀ c' ∈ Cs, c ≠ c' → IsUnit (c - c')
  hshort : ∀ c ∈ Cs, ∀ c' ∈ Cs, ShortMul (negacyclic q d) prm.pa.η (c - c')
  hη : 0 ≤ prm.pa.η
  /-- `x·a = b` has at most `B` solutions for `a ≠ 0`. -/
  B : ℕ
  hB : ∀ a : Rq q d, a ≠ 0 → ∀ b : Rq q d, (univ.filter fun x : Rq q d => x * a = b).card ≤ B
  hψU : 𝒟[prm.pa.dc.ψ <$> ($ᵗ Y)] =
    𝒟[$ᵗ (Fin k → Fin (0 + (kF + kF) + kF) ⊕ Fin 0 × Fin 256 → ZMod q)]
  hϑU : 𝒟[prm.pa.dc.ϑ <$> ($ᵗ Y)] = 𝒟[$ᵗ (Fin 0 ⊕ Fin k → Rq q d)]
  /-- The statements have at most `ν` entries. -/
  hn : n ≤ ν
  /-- The hash decodes the challenge uniformly. -/
  hlkU : (PMF.uniformOfFintype Y).map prm.ca.lk = PMF.uniformOfFintype (CP.CaCh 𝔽 n h μ' μ'')
  /-- The hash decodes each `ζ_j` uniformly. -/
  hζU : (PMF.uniformOfFintype Y).map prm.ca.ζ = PMF.uniformOfFintype 𝔽
  /-- At least one round. -/
  hμ : 1 ≤ μ' + μ''

section Knowledge

variable {prm} [DecidableEq (Rq q d)] {Z : Type} [Fintype Z] [Nonempty Z] [SampleableType Z]
  {H : CAArith q d L ℓ ν} (K : CAKnowledge prm H Z)

/-- A uniform answer is bad for an opening with probability at most this (`LNP22.cpBad_le`). -/
noncomputable def CAKnowledge.ε : ℝ≥0∞ :=
  max ((q : ℝ≥0∞) ^ k)⁻¹ (K.B / Fintype.card (Rq q d))

omit [Inhabited Y] [DecidableEq Y] [Fintype Z] [Nonempty Z] [SampleableType Z] in
/-- `K.ε` bounds LNP22's bad answers. -/
theorem CAKnowledge.hBad : ∀ o z, (PMF.uniformOfFintype Y).toOuterMeasure
    {y | cpBad (negacyclic q d) prm.pa (CAIn prm) o z y} ≤ K.ε :=
  fun o z => cpBad_le (negacyclic q d) prm.pa (CAIn prm) K.B K.hB K.hψU K.hϑU o z

/-- LNP22's knowledge record (`LNP22.cpRec`). -/
noncomputable def CAKnowledge.record :=
  cpRec (negacyclic q d) prm.pa (keyC (h := h)) (CAIn prm) K.Cs K.eY K.hdec K.hstar K.hunit
    K.hshort K.hη K.ε K.hBad

/-- LNP22's extractor (`LNP22.cpExt`). -/
noncomputable def CAKnowledge.E :=
  cpExt (negacyclic q d) prm.pa (keyC (h := h)) (CAIn prm) K.Cs K.eY K.hdec K.hstar K.hunit
    K.hshort K.hη K.ε K.hBad

/-- **The knowledge extractor**: the CA argument's extractor (`CP.caExt`) around LNP22's, lifted
to `R_CA`. -/
noncomputable def CAKnowledge.extractor (T : ℕ) :=
  liftExt (arCA H) (CP.caExt prm.ca (caCP prm T) K.E)

/-- The rest of CALLA's `Setup` once `[A ‖ A_ρ]` of `pp''` is drawn. -/
noncomputable abbrev caSetupKS :=
  keySetupKS (mkCA prm) (otherCA (q := q) (h := h) (d := d) (m := m) (n := n) (κA := κA) (r := r)
    (s := s) (k := k))

/-- LNP22's MSIS reduction `𝓑₁` (a tree that is not an opening), against the CA argument's inner
prover. -/
noncomputable def CAKnowledge.msis₁ (P : CAProver prm) :=
  msisAdv (negacyclic q d) (βks prm.pa.st₀ prm.pa.η)
    (fun Mt => FS.lawP (caSetupKS (prm := prm) Mt >>=
      FS.red₁ (cpFS (negacyclic q d) prm.pa (keyC (h := h)) (CAIn prm)) K.record
        (CP.caInner prm.ca (mapProver (arCA H) P))))

/-- LNP22's MSIS reduction `𝓑₂` (two trees with different openings). -/
noncomputable def CAKnowledge.msis₂ (P : CAProver prm) :=
  msisAdv (negacyclic q d) (βks prm.pa.st₀ prm.pa.η)
    (fun Mt => FS.lawP (caSetupKS (prm := prm) Mt >>=
      FS.red₂ (cpFS (negacyclic q d) prm.pa (keyC (h := h)) (CAIn prm)) K.record
        (CP.caInner prm.ca (mapProver (arCA H) P))))

/-- **The first `ε_bind`** of `thm:ca-protocol`: the MSIS advantage of the binding adversary at
the first query with `t_A` (`CP.caBindA`). -/
noncomputable def CAKnowledge.bindA (T : ℕ) (P : CAProver prm) :=
  msisAdv (negacyclic q d) (βks prm.pa.st₀ prm.pa.η)
    (CP.caBindA prm.ca (caCP prm T) (caEnc prm) K.E (mapProver (arCA H) P)
      (caSetupKS (prm := prm)) cpSol)

/-- **The second `ε_bind`** of `thm:ca-protocol`: the MSIS advantage of the binding adversary at
the first query with `(t_A, t_B)` (`CP.caBindAB`). -/
noncomputable def CAKnowledge.bindAB (T : ℕ) (P : CAProver prm) :=
  msisAdv (negacyclic q d) (βks prm.pa.st₀ prm.pa.η)
    (CP.caBindAB prm.ca (caCP prm T) (caEnc prm) K.E (mapProver (arCA H) P)
      (caSetupKS (prm := prm)) cpSol)

/-- **`ε^FS_LNP22`** of `thm:ca-protocol`: LNP22's knowledge error (`LNP22.cp_ks`) against the CA
argument's inner prover, `3/#𝒴 + (Q+3)·2/#𝒞 + (Q+3)·ε + Adv^MSIS(𝓑₁) + √((Q+3)·Adv^MSIS(𝓑₂))`. -/
noncomputable def CAKnowledge.errLNP22 (Q : ℕ) (P : CAProver prm) : ℝ≥0∞ :=
  knowledgeErr Y 3 K.Cs.card Q K.ε (K.msis₁ P) (K.msis₂ P)

/-- **The knowledge error** against `P` with at most `Q` queries, in the form of
`thm:ca-protocol`: `ε^FS_LNP22 + (Q + 1)·(ε_CA + ε_LU + (μ'+1)/#𝔽) + 2ε_bind`, the two `ε_bind`
being `K.bindA` and `K.bindAB`. -/
noncomputable def CAKnowledge.err (T Q : ℕ) (P : CAProver prm) : ℝ≥0∞ :=
  K.errLNP22 Q P +
    (Q + 1) * (CP.εCA ν (L / ℓ) 𝔽 + CP.εLU (μ' + μ'') (tabCA q ℓ).card 𝔽 +
      ((μ' + 1 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽) + K.bindA T P + K.bindAB T P

end Knowledge

/-- **Knowledge soundness of the argument for `R_CA`** (under `MSIS`), on CALLA's `Setup`: the
extractor fails against `P` with probability at most `K.err`. -/
theorem ca_arg_ks [DecidableEq (Rq q d)] {Z : Type} [Fintype Z] [Nonempty Z] [SampleableType Z]
    {H : CAArith q d L ℓ ν} (K : CAKnowledge prm H Z) (T Q : ℕ) (P : CAProver prm)
    (hQ : ∀ pp, IsQueryBoundP (P pp) IsHQuery Q) :
    ksAdvT (caSetup prm) (caArg prm H T) (K.extractor T) P ≤ K.err T Q P := by
  classical
  have hA : ∀ Mt, ∀ pp ∈ support (caSetupKS (prm := prm) Mt),
      fromCols (keyC pp).A (keyC pp).Aρ = Mt := by
    intro Mt pp hpp
    obtain ⟨B, Bp, BΦ, o, rfl⟩ := mem_keySetupKS hpp
    exact fromCols_keyKS Mt B Bp BΦ
  have hP := isQueryBoundP_mapProver (arCA H) P hQ
  have h1 := CP.caprot_ks prm.ca (caCP prm T) (caEnc prm) (caSetup prm) ν T K.S H.hℓd H.hd H.hL
    K.hn K.hL' (two_ne_zero_of_hq H.hν H.hq) prm.pa.γ (caEnc_injective prm)
    (fun pp st π => avoids_mono
      ((cpArg_off (negacyclic q d) prm.pa (keyC (h := h)) (CAIn prm) T).2 pp st π)
      (range_caEnc_sub prm))
    (fun pp c w hw => cpArg_rel (negacyclic q d) prm.pa (keyC (h := h)) (CAIn prm) T pp c w hw)
    (βks prm.pa.st₀ prm.pa.η) (fun pp => fromCols (keyC pp).A (keyC pp).Aρ) cpSol
    (cp_bindingA (negacyclic q d) prm.pa (keyC (h := h)) (CAIn prm) T K.hη)
    (cp_binding (negacyclic q d) prm.pa (keyC (h := h)) (CAIn prm) T K.hη)
    (caSetupKS (prm := prm)) (lawP_keySetup _ _) hA K.hpre K.hlkU K.hζU K.hμ K.E
    (mapProver (arCA H) P) Q hP
  have h2 := LNP22.cp_ks (negacyclic q d) prm.pa (keyC (h := h)) (CAIn prm) K.Cs K.eY K.hdec
    K.hstar K.hunit K.hshort K.hη K.ε K.hBad T Q (caSetup prm) (caSetupKS (prm := prm))
    (lawP_keySetup _ _) hA (CP.caInner prm.ca (mapProver (arCA H) P))
    (fun pp => by simpa only [CP.caInner, isQueryBoundP_map_iff] using hP pp)
  refine (composeT_ks _ _ _ _ _ P).trans (h1.trans ?_)
  have h2' : (caCP prm T).ksAdv (caSetup prm) K.E (CP.caInner prm.ca (mapProver (arCA H) P)) ≤
      K.errLNP22 Q P := by
    refine h2.trans (le_of_eq ?_)
    simp only [CAKnowledge.errLNP22, knowledgeErr, Nat.cast_ofNat]
    rfl
  exact add_le_add (add_le_add (add_le_add h2' le_rfl) le_rfl) le_rfl

/-! ### Zero-knowledge: the simulator and the error -/

/-- The rest of CALLA's `Setup` once the rows `[A_ρ; B; B_p; B_Φ]` of `pp''` are drawn. -/
noncomputable abbrev caSetupZK :=
  keySetupZK (mkCA prm) (otherCA (q := q) (h := h) (d := d) (m := m) (n := n) (κA := κA) (r := r)
    (s := s) (k := k))

/-- LNP22's simulator (`LNP22.cpSim`), with at most `T` ideal attempts. -/
noncomputable abbrev caCPSim (T : ℕ) :=
  cpSim (negacyclic q d) prm.pa (PP := CP.CaPP q h d m n κA r s k n' nη) (CAIn prm) T

/-- The law of the simulator's tape. -/
noncomputable abbrev caSimD (T : ℕ) := (caCPSim prm T).tapeD

/-- **The simulator**: the CA argument's (`CP.caSim`) around LNP22's. -/
noncomputable abbrev caSim (T : ℕ) := CP.caSim prm.ca (caEnc prm) (caCPSim prm T)

/-- The zero-knowledge adversary against LNP22 (`CP.caZKRed`). -/
noncomputable abbrev caZKRed (B : CAZKAdv prm) (H : CAArith q d L ℓ ν) :=
  CP.caZKRed prm.ca (caEnc prm) ν (mapZK (arCA H) B)

/-- The hiding adversary of `Game_1 → Game_2` (`CP.caHideRed`). -/
noncomputable abbrev caHideRed (B : CAZKAdv prm) (H : CAArith q d L ℓ ν) (T : ℕ) :=
  CP.caHideRed prm.ca (caEnc prm) ν (caCPSim prm T) (mapZK (arCA H) B)

/-- The hiding adversary of the undefined weights (`CP.caGoodRed`). -/
noncomputable abbrev caGoodRed (B : CAZKAdv prm) (H : CAArith q d L ℓ ν) :=
  CP.caGoodRed prm.ca (caEnc prm) ν (mapZK (arCA H) B)

/-- **`Adv_LNP22`** of `thm:ca-protocol` for the argument for `R_CA`: LNP22's simulation
advantage against the adversary `caZKRed` that runs `B` around the CA rounds. -/
noncomputable def caAdvLNP22 (H : CAArith q d L ℓ ν) (T : ℕ) (B : CAZKAdv prm) : ℝ :=
  (caCP prm T).zkAdv (caSetup prm) (caCPSim prm T) (caZKRed prm B H)

/-- **The first `Adv_MLWE`** of `thm:ca-protocol`: the hiding advantage of `cm` against
`caHideRed` (`Game_1 → Game_2`). -/
noncomputable def caAdvMLWE₁ (H : CAArith q d L ℓ ν) (T : ℕ) (B : CAZKAdv prm) : ℝ :=
  (caCP prm T).hideAdv (caSetup prm) (caHideRed prm B H T)

/-- **The second `Adv_MLWE`** of `thm:ca-protocol`: the hiding advantage against `caGoodRed`,
which tells whether a weight is undefined at the real `t_A` or at a uniform one. -/
noncomputable def caAdvMLWE₂ (H : CAArith q d L ℓ ν) (T : ℕ) (B : CAZKAdv prm) : ℝ :=
  (caCP prm T).hideAdv (caSetup prm) (caGoodRed prm B H)

/-- **The zero-knowledge error** against `B` with at most `Q₁` queries to `H` before the proof,
in the form of `thm:ca-protocol`: `Adv_LNP22 + 2·Adv_MLWE + ε_mask + (2n + 3Q₁)/#𝔽`, with `n`
entries where the paper has `ν ≥ n`. -/
noncomputable def caZKErr (H : CAArith q d L ℓ ν) (T Q₁ : ℕ) (B : CAZKAdv prm) : ℝ :=
  caAdvLNP22 prm H T B + caAdvMLWE₁ prm H T B + caAdvMLWE₂ prm H T B +
    (CP.εMask (μ' + μ'') κ kF q 𝔽).toReal + (2 * n + 3 * Q₁ : ℕ) / Fintype.card 𝔽

/-- **Zero-knowledge of the argument for `R_CA`** (`thm:ca-protocol`, `app:ca-security`), on
CALLA's `Setup` and the simulator `caSim` (`caToNI` maps a statement to itself): the simulation
advantage against `B` is at most `Adv_LNP22 + 2·Adv_MLWE + ε_mask + (2n + 3Q₁)/#𝔽` (`caZKErr`).
`Q₁` bounds `B`'s queries to `H` before the proof; `#𝔽 ≤ #R_q^κA` (`hF`) makes a uniform `t_A`
take each value with probability at most `1/#𝔽`. `caAdvLNP22_le`, `caAdvMLWE₁_le` and
`caAdvMLWE₂_le` bound the three advantages under `MLWE`, and `ca_arg_zk_mlwe` puts them together. -/
theorem ca_arg_zk (H : CAArith q d L ℓ ν) (T : ℕ) {ηc : ℝ} (hfit : CAParamsFit prm ηc)
    (hζU : (PMF.uniformOfFintype Y).map prm.ca.ζ = PMF.uniformOfFintype 𝔽)
    (hF : Fintype.card 𝔽 ≤ Fintype.card (Fin κA → Rq q d)) (B : CAZKAdv prm) (Q₁ : ℕ)
    (hQ₁ : ∀ pp, IsQueryBoundP (B.choose pp) IsHQuery Q₁) :
    zkAdvT (caSetup prm) (caArg prm H T) (caSimD prm T) (caSim prm T) B ≤
      caZKErr prm H T Q₁ B := by
  classical
  have hTA : ∀ t : Fin κA → Rq q d, Pr[= t | ($ᵗ (Fin κA → Rq q d) : ProbComp _)] ≤
      (Fintype.card 𝔽 : ℝ≥0∞)⁻¹ := fun t => by
    rw [CP.probOutput_uniform_eq, PMF.uniformOfFintype_apply]
    exact ENNReal.inv_le_inv.mpr (by exact_mod_cast hF)
  have h1 := composeT_zk (caSetup prm) (caProt prm ν T) (arCA H)
    (fun pp x w hw => ⟨hw.1, rcah_rca pp x w hw.2⟩) (caSimD prm T) (caSim prm T) B
  exact h1.le.trans (CP.caprot_zk prm.ca (caCP prm T) (caEnc prm) (caSetup prm) ν T hfit.S H.hℓd
    H.hd H.hL hfit.hL' hfit.hα₀ (two_ne_zero_of_hq H.hν H.hq) (caCPSim prm T)
    (caRh prm hfit.hη hfit.hc hfit.hTz T) (caEnc_injective prm) hfit.hpre hζU hTA
    (mapZK (arCA H) B) Q₁ (isQueryBoundP_mapZK_choose _ B hQ₁))

/-- **LNP22's simulation advantage under `MLWE`** (`LNP22.cp_zk`), for the argument for `R_CA`:
- `(Q₁·q^{−(d−1)k} + C(T,2)·collY + T·Q₂·gmax)`: a cached point carries the pads' `t_p`; two
  attempts' `t_y` collide; the guess hits an aborted attempt's point;
- `T·ε_RS`: rejection sampling in each attempt;
- two `Adv^MLWE + ε_B`: LNP22's two module knapsack steps. -/
noncomputable def caLNP22ZKErr [DecidableEq (Rq q d)] (H : CAArith q d L ℓ ν) (T Q₁ Q₂ : ℕ)
    {l : ℕ} (e : Fin l ⊕ Rows κA (0 + n' + nη) s k ≃ Fin r) (B : CAZKAdv prm) : ℝ :=
  ((Q₁ : ℝ≥0∞) * ((q : ℝ≥0∞) ^ ((d - 1) * k))⁻¹ +
      (((T.choose 2 : ℕ) : ℝ≥0∞) * collY (negacyclic q d) prm.pa (caSetup prm)
          (fun pp => fromCols (keyC pp).A (keyC pp).Aρ) +
        (T : ℝ≥0∞) * Q₂ * gmax (negacyclic q d) prm.pa (caSetup prm)
          (fun pp => fromCols (keyC pp).A (keyC pp).Aρ))).toReal +
    T * prm.pa.epsR.toReal +
    (mlweAdv (prm.pa.psiD.map (· ∘ e))
      (mlweRed e (zkRed₁ (negacyclic q d) prm.pa (keyC (h := h)) (CAIn prm) (caZKRed prm B H)
        (caSetupZK prm) T)) + epsB (Rq q d) e) +
    (mlweAdv (prm.pa.psiD.map (· ∘ e))
      (mlweRed e (cpHideRed (keyC (h := h)) (CAIn prm) (caSetupZK prm)
        ((caCP prm T).zkHide (caCPSim prm T) (caZKRed prm B H)))) + epsB (Rq q d) e)

/-- **`Adv_LNP22` under `MLWE`** (`LNP22.cp_zk` at `caZKRed`): `Q₁` and `Q₂` bound `B`'s queries
to `H` before and after the proof. -/
theorem caAdvLNP22_le [DecidableEq (Rq q d)] (H : CAArith q d L ℓ ν) (T : ℕ) {ηc : ℝ}
    (hfit : CAParamsFit prm ηc) (B : CAZKAdv prm) (Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ pp, IsQueryBoundP (B.choose pp) IsHQuery Q₁)
    (hQ₂ : ∀ st π, IsQueryBoundP (B.guess st π) IsHQuery Q₂) {l : ℕ}
    (e : Fin l ⊕ Rows κA (0 + n' + nη) s k ≃ Fin r) :
    caAdvLNP22 prm H T B ≤ caLNP22ZKErr prm H T Q₁ Q₂ e B := by
  classical
  have hS : FS.lawP (caSetup prm) =
      (PMF.uniformOfFintype _).bind fun Mt => FS.lawP (caSetupZK prm Mt) :=
    lawP_keySetupZK _ _
  have hkey : ∀ Mt, ∀ pp ∈ support (caSetupZK prm Mt),
      keyC pp = LNP22.keyOf (keyC pp).A Mt := by
    intro Mt pp hpp
    obtain ⟨A, o, rfl⟩ := mem_keySetupZK hpp
    rfl
  have hpad0 : ∀ p ∈ prm.pa.padD.support, ∀ i, (negacyclic q d).ct (p i) = 0 := by
    rw [hfit.hpadD]; exact padD0_ct _ k
  have hpad : ∀ s' : Fin k → Rq q d, (∀ i, (negacyclic q d).ct (s' i) = 0) →
      prm.pa.padD.map (· + s') = prm.pa.padD := by
    rw [hfit.hpadD]; exact padD0_map_add _ k
  have h3 := LNP22.cp_zk (negacyclic q d) prm.pa (keyC (h := h)) (CAIn prm) (caZKRed prm B H) T
    (caSetup prm) (caSetupZK prm) hS hkey hfit.hTρ hfit.hch hpad0 hpad Q₁ 0 0 Q₂
    (fun pp => by
      simpa only [caZKRed, CP.caZKRed, bind_pure_comp, isQueryBoundP_map_iff] using
        nonOuter_of_hQuery (O := OuterPts (CAIn prm))
          (isQueryBoundP_mapZK_choose (arCA H) B hQ₁ pp))
    (fun σ tA => by
      have hW : CP.Within (CP.caChB prm.ca (caEnc prm) (X := CAX prm) (Y := Y) σ.2.1 tA)
          (Set.range (caEnc prm)) :=
        CP.within_bind (CP.within_hashQ (Set.mem_range_self _)) fun _ =>
          CP.within_bind (CP.within_liftComp _ _) fun _ => CP.within_pure _ _
      simpa only [caZKRed, CP.caZKRed, bind_pure_comp, isQueryBoundP_map_iff] using
        nonOuter_of_within (range_caEnc_sub prm) hW)
    (fun σ tB => by
      have hW : CP.Within (CP.caChC prm.ca (caEnc prm) σ.1 σ.2.1 σ.2.2.2 tB)
          (Set.range (caEnc prm)) :=
        CP.within_bind (CP.within_hashQ (Set.mem_range_self _)) fun _ =>
          CP.within_bind (CP.within_scProve _ _ _ (fun _ => Set.mem_range_self _) _) fun _ =>
            CP.within_pure _ _
      simpa only [caZKRed, CP.caZKRed, bind_pure_comp, isQueryBoundP_map_iff] using
        nonOuter_of_within (range_caEnc_sub prm) hW)
    (fun σ π => by
      simp only [caZKRed, CP.caZKRed]
      split_ifs
      · exact nonOuter_of_hQuery (isQueryBoundP_mapZK_guess (arCA H) B hQ₂ _ _)
      · exact isQueryBoundP_pure _ _ _)
  have h5 := mknapAdv_le_mlweAdv e prm.pa.psiD
    (zkRed₁ (negacyclic q d) prm.pa (keyC (h := h)) (CAIn prm) (caZKRed prm B H) (caSetupZK prm)
      T)
  have h6 := mknapAdv_le_mlweAdv e prm.pa.psiD
    (cpHideRed (keyC (h := h)) (CAIn prm) (caSetupZK prm)
      ((caCP prm T).zkHide (caCPSim prm T) (caZKRed prm B H)))
  simp only [Nat.add_zero] at h3
  unfold caAdvLNP22 caLNP22ZKErr
  linarith

omit [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽] [Fintype Y] [Nonempty Y] [SampleableType Y]
  [DecidableEq Y] in
/-- **The two `Adv_MLWE` under `MLWE`** (`LNP22.cp_hide_mlwe` at a hiding adversary). -/
theorem caAdvMLWE_le [DecidableEq (Rq q d)] (T : ℕ)
    (A : CP.HideAdv (CP.CaPP q h d m n κA r s k n' nη) (Fin (mWCA n m d) → Rq q d)
      (Fin (0 + n' + nη) → Rq q d) (Fin κA → Rq q d) (LNP22.L (0 + n' + nη) s → Rq q d)
      (CAX prm) Y) {l : ℕ} (e : Fin l ⊕ Rows κA (0 + n' + nη) s k ≃ Fin r) :
    (caCP prm T).hideAdv (caSetup prm) A ≤
      mlweAdv (prm.pa.psiD.map (· ∘ e))
        (mlweRed e (cpHideRed (keyC (h := h)) (CAIn prm) (caSetupZK prm) A)) + epsB (Rq q d) e := by
  classical
  refine LNP22.cp_hide_mlwe (negacyclic q d) prm.pa (keyC (h := h)) (CAIn prm) T (caSetup prm)
    (caSetupZK prm) (lawP_keySetupZK _ _) (fun Mt pp hpp => ?_) A e
  obtain ⟨A, o, rfl⟩ := mem_keySetupZK hpp
  rfl

/-- **The zero-knowledge error under `MLWE`**: `caZKErr` with `Adv_LNP22` bounded by
`caLNP22ZKErr` and each `Adv_MLWE` by `Adv^MLWE + ε_B`. -/
noncomputable def caZKErrMLWE [DecidableEq (Rq q d)] (H : CAArith q d L ℓ ν) (T Q₁ Q₂ : ℕ)
    {l : ℕ} (e : Fin l ⊕ Rows κA (0 + n' + nη) s k ≃ Fin r) (B : CAZKAdv prm) : ℝ :=
  caLNP22ZKErr prm H T Q₁ Q₂ e B +
    (mlweAdv (prm.pa.psiD.map (· ∘ e)) (mlweRed e (cpHideRed (keyC (h := h)) (CAIn prm)
      (caSetupZK prm) (caHideRed prm B H T))) + epsB (Rq q d) e) +
    (mlweAdv (prm.pa.psiD.map (· ∘ e)) (mlweRed e (cpHideRed (keyC (h := h)) (CAIn prm)
      (caSetupZK prm) (caGoodRed prm B H))) + epsB (Rq q d) e) +
    (CP.εMask (μ' + μ'') κ kF q 𝔽).toReal + (2 * n + 3 * Q₁ : ℕ) / Fintype.card 𝔽

/-- **Zero-knowledge of the argument for `R_CA` under `MLWE`**: `ca_arg_zk` with
`caAdvLNP22_le` and `caAdvMLWE_le` (twice). `Q₁`, `Q₂` bound `B`'s queries to `H` before and after
the proof. -/
theorem ca_arg_zk_mlwe [DecidableEq (Rq q d)] (H : CAArith q d L ℓ ν) (T : ℕ) {ηc : ℝ}
    (hfit : CAParamsFit prm ηc)
    (hζU : (PMF.uniformOfFintype Y).map prm.ca.ζ = PMF.uniformOfFintype 𝔽)
    (hF : Fintype.card 𝔽 ≤ Fintype.card (Fin κA → Rq q d)) (B : CAZKAdv prm) (Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ pp, IsQueryBoundP (B.choose pp) IsHQuery Q₁)
    (hQ₂ : ∀ st π, IsQueryBoundP (B.guess st π) IsHQuery Q₂) {l : ℕ}
    (e : Fin l ⊕ Rows κA (0 + n' + nη) s k ≃ Fin r) :
    zkAdvT (caSetup prm) (caArg prm H T) (caSimD prm T) (caSim prm T) B ≤
      caZKErrMLWE prm H T Q₁ Q₂ e B := by
  have h1 := ca_arg_zk prm H T hfit hζU hF B Q₁ hQ₁
  have h2 := caAdvLNP22_le prm H T hfit B Q₁ Q₂ hQ₁ hQ₂ e
  have h3 := caAdvMLWE_le prm T (caHideRed prm B H T) e
  have h4 := caAdvMLWE_le prm T (caGoodRed prm B H) e
  refine h1.trans ?_
  unfold caZKErr caZKErrMLWE caAdvMLWE₁ caAdvMLWE₂
  linarith

end Arg

end CALLA.Args
