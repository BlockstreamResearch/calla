import CALLA.Args.Common
import CALLA.LNP22.NIComplete
import CALLA.LNP22.NIZK
import CALLA.Arith.CT.LNP22
import Mathlib.Data.FinEnum.Option

/-! # The argument for `R_CT` from LNP22

By `lemma:arith-composition` and the arithmetization of `R_CT` without lookups, LNP22 gives an
argument for `R_CT`. This is the plain-LNP22 mode that `subsec:plain-lnp22` compares the lookup
argument
against; the paper does not state it. Here that argument is
`composeT` of the non-interactive LNP22 argument with `Arith.ctToLNP22`, for transactions of
exactly `n ≤ ν` entries, on CALLA's `Setup`.

- **The `Setup`** (`ctSetup`) draws `TCom`'s matrix `V` and the LNP22 key uniformly. The placement
  of the norm masks and the widths `σ, σ_ρ, σ_i` are the parameters' (`pa.st₀`'s), as LNP22 fixes
  them for the statements it proves.
- **The statements** of the honest family `famCT` are the images of `ctMap`. At a point of the
  `Setup`, each is `pa.st₀` with the point's key and its own constraints (`ctMap_mkCT`), in both
  branches of `ctMap`. This gives `ni_ks`'s good statements (`ctGood`) and `ni_zk`'s shape
  (`ctFam`).
- **Honest witnesses are short.** The three norm constraints of a CT statement select the `u_i`,
  the `ρ_{i,k}` and `ω`, every slot once. So a witness of `R_LNP22(1)` has
  `cnorm ≤ βCT = √(νL + νmd + ν²L)` (`cnorm_le_βCT`), and a challenge with `ShortMul η_c` keeps
  `c·x` within `T_z` when `η_c · βCT ≤ T_z` (`ctT`).
-/

open OracleComp OracleSpec ENNReal Matrix CALLA.LNP22 CALLA.Arith

namespace CALLA.Args

/-- `TCom`'s matrix `V`, with a column per coefficient of the amount and of each blinder. -/
abbrev VCT (q h m d : ℕ) : Type := Matrix (Fin h) (Option (Fin m) × Fin d) (ZMod q)

/-- The public parameters of the CT argument: `V` and LNP22's parameters. -/
abbrev PPCT (q h m d κ n r s k : ℕ) : Type :=
  FPP q h (Option (Fin m)) d (LParams q d κ (mL n m) r s k)

variable {q d : ℕ} [NeZero d] [Fact (1 < q)] {Y : Type} {n m h κ r s k ν L : ℕ}

/-- The uniform draw of `V`. -/
noncomputable def ctV : ProbComp (VCT q h m d) := $ᵗ VCT q h m d

/-! ## CALLA's `Setup` and the honest statements -/

/-- **CALLA's ledger commitment for amounts**, at the parameters of the argument from LNP22: `TCom`
of the amount and the blinder. -/
noncomputable abbrev ctLNP22Ledger (_pa : NIParams Y (Rq q d) q d κ (mL n m) r 0 s k 1
    (n * h + 3) 3) (L : ℕ) :=
  ctCom (q := q) (d := d) h L m (LParams q d κ (mL n m) r s k)

section Setup

variable (pa : NIParams Y (Rq q d) q d κ (mL n m) r 0 s k 1 (n * h + 3) 3)

/-- The public parameters with `TCom`'s matrix `V`, the LNP22 key `key`, and the placement of the
masks and the widths of `pa.st₀`. -/
def mkCT (key : LNP22.PP (Rq q d) κ (mL n m) r 0 s k)
    (V : VCT q h m d) :
    PPCT q h m d κ n r s k :=
  (V, ⟨key, pa.st₀.pos, pa.st₀.σ, pa.st₀.σρ, pa.st₀.σi⟩)

/-- **CALLA's `Setup` for the CT argument**: the LNP22 key (`keySetup`) and `V`, uniform. -/
noncomputable def ctSetup [SampleableType (Rq q d)] :
    ProbComp (PPCT q h m d κ n r s k) :=
  keySetup (mkCT pa) ctV

/-- **The honest family**: the LNP22 statements of CT statements, the honest side of
`ctToLNP22.onImage`. -/
def famCT (n ν L : ℕ) (pp : PPCT q h m d κ n r s k)
    (st : LNP22.Stmt (Rq q d) d κ (mL n m) r 0 s k 1 (n * h + 3) 3) : Prop :=
  ∃ x, st = ctMap n ν L pp x

theorem ctMap_pp (pp : PPCT q h m d κ n r s k)
    (x : CALLA.Stmt (Fin h → ZMod q)) : (ctMap n ν L pp x).pp = pp.2.abd := by
  unfold ctMap
  split_ifs <;> rfl

/-- **A CT statement at a point of the `Setup` is `pa.st₀` with the point's key** and its own
constraints, in both branches of `ctMap`, when `pa` is built for CT statements (`hst₀`). -/
theorem ctMap_mkCT (hst₀ : ∃ pp x, pa.st₀ = ctStmt ν L pp x)
    (key : LNP22.PP (Rq q d) κ (mL n m) r 0 s k)
    (V : VCT q h m d) (x : CALLA.Stmt (Fin h → ZMod q)) :
    ctMap n ν L (mkCT pa key V) x =
      stK pa.st₀ key (ctMap n ν L (mkCT pa key V) x).f (ctMap n ν L (mkCT pa key V) x).F := by
  obtain ⟨pp₀, x₀, h₀⟩ := hst₀
  unfold ctMap mkCT
  generalize pa.st₀ = st at h₀ ⊢
  subst h₀
  split_ifs <;> rfl

/-- **`ni_ks`'s good statements**: on the `Setup`'s support, every CT statement is `pa.st₀` with
the key and its own constraints. -/
theorem ctGood [SampleableType (Rq q d)] (hst₀ : ∃ pp x, pa.st₀ = ctStmt ν L pp x) :
    ∀ pp ∈ support (ctSetup (h := h) pa), ∀ x,
      ∃ f F, ctMap n ν L pp x = stK pa.st₀ pp.2.abd f F := by
  intro pp hpp x
  obtain ⟨key, V, rfl⟩ := mem_keySetup hpp
  exact ⟨_, _, ctMap_mkCT pa hst₀ key V x⟩

/-- **`ni_zk`'s shape**: at a point drawn after the rows `Mt`, the family's statements are
`stOf (stAd pa.st₀ A f F) Mt`. -/
theorem ctFam [SampleableType (Rq q d)] (hst₀ : ∃ pp x, pa.st₀ = ctStmt ν L pp x) :
    ∀ Mt pp, some pp ∈ (keyG (mkCT pa) ctV Mt).support →
      ∀ st, famCT n ν L pp st → st = stOf (stAd pa.st₀ st.pp.A st.f st.F) Mt := by
  rintro Mt pp hpp st ⟨x, rfl⟩
  obtain ⟨A, V, rfl⟩ := mem_keyG hpp
  rw [stOf_stAd_eq_stK, ctMap_pp]
  exact ctMap_mkCT pa hst₀ (keyOf A Mt) V x

end Setup

/-! ## Honest witnesses are short -/

section Short

/-- The norm constraints of a CT statement hold for a witness of `R_LNP22(1)` at its image. -/
theorem norms_ctMap {pp : PPCT q h m d κ n r s k}
    {x : CALLA.Stmt (Fin h → ZMod q)} {xL : Fin (mL n m) → Rq q d} {mu : Fin 0 → Rq q d}
    (hr : LNP22.Rel (negacyclic q d) 1 (ctMap n ν L pp x) xL mu) (i : Fin 3) :
    cnorm (negacyclic q d) ((ctStmt ν L pp x).Pm i *ᵥ xL) ≤ (ctStmt ν L pp x).bound i := by
  have hc : ctMap n ν L pp x = ctStmt ν L pp x ∨
      ctMap n ν L pp x = { ctStmt ν L pp x with f := fun _ => linX 0 1 } := by
    unfold ctMap
    split_ifs
    exacts [Or.inl rfl, Or.inr rfl]
  rcases hc with hc | hc <;> rw [hc] at hr <;> simpa only [one_mul] using hr.2.2 i

/-- The norm bound of every short witness of a CT statement. -/
noncomputable def βCT (ν L m d : ℕ) : ℝ := Real.sqrt (ν * L + ν * m * d + ν ^ 2 * L)

/-- **A witness of `R_LNP22(1)` at a CT statement has `cnorm ≤ βCT`**: the three norm constraints
bound the `u_i`, the `ρ_{i,k}` and `ω`, which are all the slots. -/
theorem cnorm_le_βCT {pp : PPCT q h m d κ n r s k}
    {x : CALLA.Stmt (Fin h → ZMod q)} {xL : Fin (mL n m) → Rq q d} {mu : Fin 0 → Rq q d}
    (hr : LNP22.Rel (negacyclic q d) 1 (ctMap n ν L pp x) xL mu) :
    cnorm (negacyclic q d) xL ≤ βCT ν L m d := by
  have h0 := norms_ctMap hr 0
  have h1 := norms_ctMap hr 1
  have h2 := norms_ctMap hr 2
  obtain ⟨b0, b1, b2⟩ := bound_ctStmt ν L pp x
  rw [cnorm_Pm0, b0, Real.sqrt_le_iff] at h0
  rw [cnorm_Pm1, b1, Real.sqrt_le_iff] at h1
  rw [cnorm_Pm2, b2, Real.sqrt_le_iff] at h2
  rw [Real.sq_sqrt (by positivity)] at h0 h1
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
  rw [cnorm_eq, βCT]
  refine Real.sqrt_le_sqrt ?_
  rw [sum_mL]
  simp only [Fin.sum_univ_succ, Finset.sum_add_distrib]
  simp only [Uof, Pof, ωof] at h0 h1 h2
  linarith [h0.2, h1.2, h2.2]

/-- **`ni_complete`'s and `ni_zk`'s `hT`**: a challenge with `ShortMul η_c` keeps an honest
witness within `T_z`, when `η_c · βCT ≤ T_z`. -/
theorem ctT (pa : NIParams Y (Rq q d) q d κ (mL n m) r 0 s k 1 (n * h + 3) 3) {ηc : ℝ}
    (hη : 0 ≤ ηc) (hc : ∀ y, ShortMul (negacyclic q d) ηc (pa.dc.c y))
    (hTz : ηc * βCT ν L m d ≤ pa.Tz) :
    ∀ (pp : PPCT q h m d κ n r s k) st
      (w : (Fin (mL n m) → Rq q d) × (Fin 0 → Rq q d)), famCT n ν L pp st →
      LNP22.Rel (negacyclic q d) 1 st w.1 w.2 → ∀ y,
      inorm (liftCoef (negacyclic q d) (pa.dc.c y • w.1)) ≤ pa.Tz := by
  rintro pp st w ⟨x, rfl⟩ hw y
  rw [inorm_liftCoef]
  exact (LNP22.cnorm_smul_le _ hη (hc y) w.1).trans
    ((mul_le_mul_of_nonneg_left (cnorm_le_βCT hw) hη).trans hTz)

end Short

/-! ## The argument and its three properties -/

section Arg

/-- **The arithmetic conditions of the arithmetization without lookups**, with slack `γ`: `1 ≤ γ`,
`L ≤ d`, `m ≥ 1`, `q > γ²νmd + γνmd` and `q > 3γν√L + ν`, and the statements have `n ≤ ν` entries. -/
structure CTLNP22Arith (_pa : NIParams Y (Rq q d) q d κ (mL n m) r 0 s k 1 (n * h + 3) 3) (ν L : ℕ)
    (γ : ℝ) : Prop where
  hγ : 1 ≤ γ
  hL : L ≤ d
  hm : 1 ≤ m
  hq₁ : γ ^ 2 * ν * m * d + γ * ν * m * d < q
  hq₂ : 3 * (γ * ν * Real.sqrt L) + ν < q
  hn : n ≤ ν

variable [Fintype Y] [Nonempty Y] [SampleableType Y] [Inhabited Y] [DecidableEq Y]
  [SampleableType (Rq q d)] {γ : ℝ}

/-- `ctToLNP22` with the honest side restricted to its image, the arithmetization composed with
the non-interactive LNP22 argument. -/
noncomputable def arCT {pa : NIParams Y (Rq q d) q d κ (mL n m) r 0 s k 1 (n * h + 3) 3}
    (H : CTLNP22Arith pa ν L γ) :=
  (ctToLNP22 (κ := κ) (r := r) (s := s) (k := k) (h := h) n H.hn H.hγ H.hL H.hm H.hq₁ H.hq₂).onImage

/-- **The argument for `R_CT` from LNP22**, for transactions of `n ≤ ν` entries:
the non-interactive LNP22 argument for `R_LNP22(γ)` with honest pairs `R_LNP22(1)` on
`famCT`, composed with `ctToLNP22`. -/
noncomputable def ctLNP22Arg (pa : NIParams Y (Rq q d) q d κ (mL n m) r 0 s k 1 (n * h + 3) 3)
    (H : CTLNP22Arith pa ν L γ) (T : ℕ) :=
  composeT (niArg (negacyclic q d) pa (famCT n ν L) γ H.hγ T) (arCT H)
    (fun pp x w hw => ⟨hw.1, rcth_rct pp x w hw.2⟩)

variable (pa : NIParams Y (Rq q d) q d κ (mL n m) r 0 s k 1 (n * h + 3) 3)

/-! ### The types of the games -/

/-- A witness: the openings `(u, ρ)` of the entries. -/
abbrev CTWit (q d m : ℕ) [NeZero d] := CALLA.Wit Unit (Fin m → Rq q d)

/-- A proof: a transcript with LNP22's four answers of the hash, or `⊥`. -/
abbrev CTLNP22Proof (_pa : NIParams Y (Rq q d) q d κ (mL n m) r 0 s k 1 (n * h + 3) 3) :=
  NIProof (Rq q d) κ (mL n m) r 0 s k 3 Y

/-- The hash's input: the round, the messages so far and the earlier answers. -/
abbrev CTLNP22Hash (_pa : NIParams Y (Rq q d) q d κ (mL n m) r 0 s k 1 (n * h + 3) 3) :=
  NIDom (Rq q d) d κ (mL n m) r 0 s k 1 (n * h + 3) 3 Y

/-- A malicious prover. -/
abbrev CTLNP22Prover := Prover (PPCT q h m d κ n r s k) (LedgerStmt q h) (CTLNP22Proof pa)
    (CTLNP22Hash pa) Y

/-- A zero-knowledge adversary. -/
abbrev CTLNP22ZKAdv :=
  ZKAdv (PPCT q h m d κ n r s k) (LedgerStmt q h) (CTWit q d m) (CTLNP22Proof pa) (CTLNP22Hash pa) Y

/-! ### What the theorems assume -/

/-- **An honest run fits the parameters**: they are built for CT statements, and the decoder's
matrices, the projections' norm errors (`εi`), the challenges (`ηc`) and the pads are as LNP22
asks. -/
structure CTLNP22ParamsFit (ν L : ℕ) (εi : Fin 3 → ℝ) (ηc : ℝ) : Prop where
  /-- The reference statement is a CT statement. -/
  hst₀ : ∃ pp x, pa.st₀ = ctStmt ν L pp x
  /-- The projection matrices have entries in `{−1, 0, 1}`. -/
  hR : ∀ y i j l, |pa.dc.Rs pa.st₀.mi y i j l| ≤ 1
  /-- `Bo` bounds the offsets of the `z_i`. -/
  hBo : ∀ i, pa.st₀.mi i * d * q ≤ 2 * pa.Bo
  /-- The projection lemma, with error `εi i` for the `i`-th projection. -/
  hproj : ∀ i, ProjectionUpper q ((PMF.uniformOfFintype Y).map fun y => pa.dc.Rs pa.st₀.mi y i)
    (ENNReal.ofReal (εi i))
  /-- `ηc` is not negative. -/
  hη : 0 ≤ ηc
  /-- A challenge stretches norms by at most `ηc`. -/
  hc : ∀ y, ShortMul (negacyclic q d) ηc (pa.dc.c y)
  /-- A challenge keeps an honest witness (`βCT`) within `T_z`. -/
  hTz : ηc * βCT ν L m d ≤ pa.Tz
  /-- A challenge keeps an honest blinder within `T_ρ`. -/
  hTρ : ∀ ρ ∈ pa.psiD.support, ∀ y, inorm (liftCoef (negacyclic q d) (pa.dc.c y • ρ)) ≤ pa.Tρ
  /-- The challenges are self-conjugate. -/
  hch : ∀ y, (negacyclic q d).star (pa.dc.c y) = pa.dc.c y
  /-- The pads are uniform with zero constant term. -/
  hpadD : pa.padD = padD0 (negacyclic q d) k

/-- **What knowledge extraction needs**, for the arithmetic `H`: LNP22's record data `D` at the
reference statement and key
of the parameters, with the slack `γ`. -/
structure CTLNP22Knowledge (_H : CTLNP22Arith pa ν L γ) (Z : Type) where
  /-- LNP22's data: the challenge set, its algebra, the bad sets' bound. -/
  D : NIKSData (negacyclic q d) pa (PPCT q h m d κ n r s k) Z
  /-- The reference statement is a CT statement. -/
  hst₀ : ∃ pp x, pa.st₀ = ctStmt ν L pp x
  /-- `D`'s reference statement is the parameters'. -/
  hDst : D.st₀ = pa.st₀
  /-- `D`'s key is the parameters'. -/
  hDk : D.ppK = fun pp => pp.2.abd
  /-- The slack factor. -/
  hDγ : D.γ = γ

/-! ### Knowledge soundness: the extractor, the reductions and the error -/

section Knowledge

variable {pa} [Fact q.Prime] {Z : Type} [Fintype Z] [Nonempty Z] [SampleableType Z]
  {H : CTLNP22Arith pa ν L γ} (K : CTLNP22Knowledge pa H Z)

/-- **The knowledge extractor**: lift the replay extractor. -/
noncomputable def CTLNP22Knowledge.extractor :=
  liftExt (arCT H) (FS.fsExt (fsProt (negacyclic q d) pa) K.D.record)

/-- The MSIS advantage of the reduction `𝓑₁`: it outputs the solution of a tree that is not an
opening. The `Setup` draws `[A ‖ A_ρ]` first. -/
noncomputable def CTLNP22Knowledge.msis₁ (P : CTLNP22Prover pa) :=
  msisAdv (negacyclic q d) (βks K.D.st₀ K.D.η)
    (fun Mt => FS.lawP (keySetupKS (mkCT pa) ctV Mt >>= FS.red₁ (fsProt (negacyclic q d) pa)
      K.D.record (mapProver (arCT H) P)))

/-- The MSIS advantage of the reduction `𝓑₂`: it forks the prover at the root and finds two trees
with different openings. -/
noncomputable def CTLNP22Knowledge.msis₂ (P : CTLNP22Prover pa) :=
  msisAdv (negacyclic q d) (βks K.D.st₀ K.D.η)
    (fun Mt => FS.lawP (keySetupKS (mkCT pa) ctV Mt >>= FS.red₂ (fsProt (negacyclic q d) pa)
      K.D.record (mapProver (arCT H) P)))

/-- **The knowledge error** `κ(Q)` against `P`, with four hashes per proof. -/
noncomputable def CTLNP22Knowledge.err (Q : ℕ) (P : CTLNP22Prover pa) : ℝ≥0∞ :=
  knowledgeErr Y 4 K.D.Cs.card Q K.D.ε (K.msis₁ P) (K.msis₂ P)

end Knowledge

/-! ### Zero-knowledge: the simulator and the error -/

/-- The law of the simulator's tape: `T` simulated attempts. -/
noncomputable abbrev ctLNP22SimD (T : ℕ) := pmfPi fun _ : Fin T => simCoinD pa

/-- The simulator: LNP22's, at the statement `ctMap`. -/
noncomputable abbrev ctLNP22Sim (ν L T : ℕ) :=
  fun (pp : PPCT q h m d κ n r s k) x sc => niSim (negacyclic q d) pa T pp (ctMap n ν L pp x) sc

/-- The error of one attempt in zero-knowledge: the projections' norm errors, rejection sampling
(`ε_RS`), and a non-invertible block (`ε_B`). -/
noncomputable def ctLNP22AttemptErr (εi : Fin 3 → ℝ) {l : ℕ}
    (e : Fin l ⊕ Rows κ 0 s k ≃ Fin r) : ℝ :=
  ∑ i, εi i + epsRS pa.st₀ pa.lam (fun i => Real.sqrt 337 * pa.st₀.bound i) pa.Tz pa.Tρ +
    epsB (Rq q d) e

/-- The MLWE advantage of the reduction for attempt `j`. -/
noncomputable def ctLNP22MLWE (H : CTLNP22Arith pa ν L γ) (B : CTLNP22ZKAdv pa) (T : ℕ) {l : ℕ}
    (e : Fin l ⊕ Rows κ 0 s k ≃ Fin r) (j : ℕ) : ℝ :=
  mlweAdv (pa.psiD.map (· ∘ e))
    (niRed (negacyclic q d) pa (keyG (mkCT pa) ctV)
      (fun pp st w => famCT n ν L pp st ∧ LNP22.Rel (negacyclic q d) 1 st w.1 w.2)
      (mapZK (arCT H) B) T e j)

/-- **The zero-knowledge error** against `B` with at most `Q₁` and `Q₂` queries to `H`. -/
noncomputable def ctLNP22ZKErr (H : CTLNP22Arith pa ν L γ) (T Q₁ Q₂ : ℕ) (εi : Fin 3 → ℝ)
    {l : ℕ} (e : Fin l ⊕ Rows κ 0 s k ≃ Fin r) (B : CTLNP22ZKAdv pa) : ℝ :=
  zkErr q d k T Q₁ Q₂ (ctLNP22AttemptErr pa εi e) (ctLNP22MLWE pa H B T e)

/-! ### The three properties -/

/-- **Completeness of the argument for `R_CT` from LNP22**, on CALLA's `Setup`. An attempt succeeds
with probability at least `(1 − Σ_i ε_i)·accB`. -/
theorem ctLNP22_complete (H : CTLNP22Arith pa ν L γ) (T : ℕ) {εi : Fin 3 → ℝ} {ηc : ℝ}
    (hfit : CTLNP22ParamsFit pa ν L εi ηc) :
    (ctLNP22Arg pa H T).CompletenessError (ctSetup (h := h) pa)
      (completenessErr ((1 - ∑ i, ENNReal.ofReal (εi i)) * accB pa) (epsC (mL n m) r d 3) q d k
        T) :=
  composeT_complete _ _ _ _ _ <| ni_complete (negacyclic q d) pa (ctSetup pa) (famCT n ν L) γ H.hγ T
    (shape_of_rows pa (ctSetup pa) (famCT n ν L) _ (probT_keySetup _ _) (ctFam pa hfit.hst₀))
    hfit.hR hfit.hBo εi hfit.hproj (fun pp _ => ctT pa hfit.hη hfit.hc hfit.hTz pp) hfit.hTρ hfit.hch
    (by rw [hfit.hpadD]; exact padD0_ct _ k) (by rw [hfit.hpadD]; exact padD0_map_add _ k)

/-- **Zero-knowledge of the argument for `R_CT` from LNP22** (under `MLWE`), on CALLA's `Setup` and
the simulator `ctLNP22Sim`. The adversary's query bounds `Q₁`, `Q₂` are its own. -/
theorem ctLNP22_zk (H : CTLNP22Arith pa ν L γ) (T : ℕ) {εi : Fin 3 → ℝ} {ηc : ℝ}
    (hfit : CTLNP22ParamsFit pa ν L εi ηc) (hεi : ∀ i, 0 ≤ εi i) (B : CTLNP22ZKAdv pa) (Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ pp, IsQueryBoundP (B.choose pp) IsHQuery Q₁)
    (hQ₂ : ∀ st π, IsQueryBoundP (B.guess st π) IsHQuery Q₂) {l : ℕ}
    (e : Fin l ⊕ Rows κ 0 s k ≃ Fin r) :
    zkAdvT (ctSetup (h := h) pa) (ctLNP22Arg pa H T) (ctLNP22SimD pa T) (ctLNP22Sim pa ν L T) B ≤
      ctLNP22ZKErr pa H T Q₁ Q₂ εi e B := by
  have h1 := composeT_zk (ctSetup (h := h) pa) (niArg (negacyclic q d) pa (famCT n ν L) γ H.hγ T)
    (arCT H) (fun pp x w hw => ⟨hw.1, rcth_rct pp x w hw.2⟩)
    (ctLNP22SimD pa T) (niSim (negacyclic q d) pa T) B
  have h2 := ni_zk (negacyclic q d) pa (ctSetup (h := h) pa) (famCT n ν L) γ H.hγ T _
    (probT_keySetup _ _) (ctFam pa hfit.hst₀) (mapZK (arCT H) B) Q₁ Q₂
    (isQueryBoundP_mapZK_choose _ B hQ₁) (isQueryBoundP_mapZK_guess _ B hQ₂) e hfit.hR hfit.hBo εi hεi
    hfit.hproj (fun _ pp _ => ctT pa hfit.hη hfit.hc hfit.hTz pp) hfit.hTρ hfit.hch
    (by rw [hfit.hpadD]; exact padD0_ct _ k) (by rw [hfit.hpadD]; exact padD0_map_add _ k)
  exact h1.le.trans h2

/-- **Knowledge soundness of the argument for `R_CT` from LNP22** (under `MSIS`), on CALLA's
`Setup`: the extractor fails against `P` with probability at most `K.err`. -/
theorem ctLNP22_ks [Fact q.Prime] {Z : Type} [Fintype Z] [Nonempty Z] [SampleableType Z]
    {H : CTLNP22Arith pa ν L γ} (K : CTLNP22Knowledge pa H Z) (T Q : ℕ) (P : CTLNP22Prover pa)
    (hQ : ∀ pp, IsQueryBoundP (P pp) IsHQuery Q) :
    ksAdvT (ctSetup (h := h) pa) (ctLNP22Arg pa H T) K.extractor P ≤ K.err Q P := by
  obtain ⟨D, hst₀, hDst, hDk, hDγ⟩ := K
  subst hDγ
  refine (composeT_ks _ _ _ _ _ P).trans ?_
  refine (ni_ks D (famCT n ν L) H.hγ T Q (ctSetup pa) _ (lawP_keySetup _ _)
    (fun Mt pp hpp => ?_) _ (isQueryBoundP_mapProver _ P hQ) (fun pp hpp o ho => ?_)).trans_eq ?_
  · obtain ⟨B, Bp, BΦ, V, rfl⟩ := mem_keySetupKS hpp
    rw [hDk]
    exact fromCols_keyKS Mt B Bp BΦ
  · simp only [mapProver, support_map, Set.mem_image] at ho
    obtain ⟨a, -, rfl⟩ := ho
    rw [hDst, hDk]
    exact ctGood pa hst₀ pp hpp a.1
  · simp only [CTLNP22Knowledge.err, CTLNP22Knowledge.msis₁, CTLNP22Knowledge.msis₂, knowledgeErr,
      Nat.cast_ofNat]
    rfl

end Arg

end CALLA.Args
