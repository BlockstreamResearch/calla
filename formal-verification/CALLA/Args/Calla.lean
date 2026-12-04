import CALLA.Args.Bridge
import CALLA.Security.GenericTape
import CALLA.Security.Soundness

/-! # CALLA is secure (`thm:generic` over TCom with CALLA's arguments)

The scheme `Π` (`thm:generic`) with CALLA's commitment and each of its arguments, for
transactions of `n` entries, for every `n`: inputs and outputs together, the signs being part of
the statement. The argument is the one for exactly `n` entries, and the public parameters are those
of that `n`.
- **Correctness** for transactions of `n` entries, with the argument's completeness error. For the
  arguments over the commit-then-prove LNP22 (`ctHyperLNP22`, `ca`) it is on average over `Setup`,
  for transactions chosen after `pp` without queries to `H` (`def:completeness`,
  `CorrectnessErrorAvgAt`).
- **Soundness** against every adversary: the argument's knowledge error, plus one binding term, at
  most TCom's `3^{a+m·d}/q^h`, with `a = L + 256` for CA and `a = L` for CT (`bindAdv_caCom_le`,
  `bindAdv_ctCom_le`). The relation of the argument has exactly `n` entries, so a transaction of
  another size is not accepted except with the knowledge error.
- **Confidentiality** for transactions of `n` entries: `2·(Adv^ZK + n·E_s[2·Adv^LWE + 4/q^h])`. Here
  `Adv^ZK` is the argument's bound against the reduction `zkRed`, and each hiding term is TCom's
  (`hideAdv_caCom_le`, `hideAdv_ctCom_le`). For `ctHyperLNP22` and `ca`, `Adv^ZK` is in the form of
  `thm:lookup` and `thm:ca-protocol`, with `Adv_LNP22` and `Adv_MLWE` as named terms; the `_mlwe`
  theorems bound them under `MLWE` too.

**Reading the statements.** Each theorem takes its assumptions as one structure, and states its
bound by name.

| In the statement | In the paper |
|---|---|
| `H : CAArith …` (`CTLNP22Arith`, `CTHyperLNP22Arith`) | the arithmetic conditions: `ℓ` divides `L` and `d`, `q > 2nβ²`, … |
| `hfit : CAParamsFit prm ηc` (`CTLNP22ParamsFit`, `CTHyperLNP22ParamsFit`) | an honest run fits the parameters, with challenges of norm at most `ηc` |
| `K : CAKnowledge prm H Z` (`CTLNP22Knowledge`, `CTHyperLNP22Knowledge`) | the data of the extractor: the challenge set, its algebra, the hash decoders' laws |
| `T`, `Q`, `Q₁`, `Q₂` | at most `T` attempts of the prover; the adversary's queries to `H` |
| `caCompErr`, `K.err`, `caZKErr` (`ctHyperLNP22CompErr`, …; `completenessErr` for `ctLNP22`) | the completeness, knowledge and zero-knowledge errors |
| `caAdvLNP22`, `caAdvMLWE₁`, `caAdvMLWE₂`, `K.errLNP22`, `K.bindA`, `K.bindAB` (`ctHyperLNP22AdvLNP22`, …) | the paper's `Adv_LNP22`, `Adv_MLWE`, `ε^FS_LNP22` and `ε_bind` |
| `caZKErrMLWE`, `caLNP22ZKErr` (`ctHyperLNP22ZKErrMLWE`, …) | the zero-knowledge error with `Adv_LNP22` and `Adv_MLWE` bounded under `MLWE` |
| `caBindErr`, `caHidingErr` | TCom's binding bound `3^{…}/q^h` and its hiding bound `E_s[2·Adv^LWE + 4/q^h]` |
| `prm : CAParams …` (`CTHyperLNP22Params`) | the parameters: the CA (lookup) argument's and LNP22's |
| `caLedger prm` | the ledger commitment |
| `caArg prm H T` | the argument for transactions of `n` entries |
| `e` | the split of the key's columns into `l` columns and a square block, which the MLWE reduction needs (`ε_B` bounds the block not being invertible) |
| `vS` | the value `v⋆` that the hybrid of confidentiality commits to |
| `Z` | the rest of the last hash answer, besides the challenge |
| `ch` | the transactions of correctness, chosen after `pp` |
| `hF` | `#𝔽 ≤ #R_q^κ`: a uniform `t_A` takes each value with probability at most `1/#𝔽` |
| `t` | a tape of the honest prover; soundness never runs it, so every `t` gives the same game (`soundAdv_toArg_eq`) |
| `hζU` | the hash decodes each `ζ_j` uniformly: zero-knowledge needs it, completeness does not, so it is not in `hfit` |

`Common.lean` defines the three errors once; each argument plugs in its numbers.

**What the bundles assume beyond conditions on the parameters.** Nothing here is proved for a
concrete parameter set; an auditor should check these.
- `K` (`CAKnowledge`, `CTHyperLNP22Knowledge`; `K.D : NIKSData` for `ctLNP22`): challenge
  differences are invertible (`hunit`), `x·a = b` has at most `B` solutions (`hB`), and the hash
  decoders have exact laws. These are in the hypotheses of every `calla_*_soundness`.
- For `ctLNP22` only, the projection lemma of LNP22, whose proof rests on a heuristic: `K.D.hRproj`
  in `calla_ctLNP22_soundness`, and `CTLNP22ParamsFit.hproj` in the other two. The lookup arguments
  have `K = 0` norm constraints, where it is vacuous.

The commitments are TCom on the columns of `V` they use (`Args/Bridge.lean`), and the `Setup`s are
the arguments' (`caSetup`, `ctSetup`, `ctHSetup`).
-/

open OracleComp OracleSpec ENNReal Matrix Finset CALLA.LNP22 CALLA.Arith CALLA.Hyper

namespace CALLA.Args

/-! ## `R_CA` -/

section CA

variable {q d : ℕ} [NeZero d] [Fact q.Prime] {h : ℕ} {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽]
  {Y : Type} {m L ℓ μ' μ'' κ n' nη kF κA r s k n : ℕ}
  [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽] [Fintype Y] [Nonempty Y]
  [SampleableType Y] [Inhabited Y] [DecidableEq Y] [SampleableType (Rq q d)] [NeZero q]
  (prm : CAParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF κA r s k)

/-! ### The scheme and the types of its games -/

omit [Fintype 𝔽] [DecidableEq 𝔽] [Fintype Y] [Nonempty Y] [SampleableType Y] [DecidableEq Y]
  [SampleableType (Rq q d)] in
/-- `caArg`'s honest pairs are `R_CA^χ` at `n` entries. -/
theorem caArg_rh (H : CAArith q d L ℓ n) (T : ℕ) : ∀ pp x w, x.length = n →
    RCAh (caLedger prm) L pp x w → (caArg prm H T).Rh pp x w :=
  fun _ _ _ hx hw => ⟨hx, hx.le, hw⟩

/-- A soundness adversary: a transaction and openings of its inputs. -/
abbrev CASoundAdv :=
  SoundAdv (CP.CaPP q h d m n κA r s k n' nη) (Fin 256 → Bool) (Fin m → Rq q d) (Fin h → ZMod q)
    (CAProof prm) (CAX prm) Y

/-- A confidentiality adversary. -/
abbrev CAConfAdv :=
  ConfAdv (CP.CaPP q h d m n κA r s k n' nη) (Fin 256 → Bool) (Fin h → ZMod q) (CAProof prm)
    (CAX prm) Y (Fin m → Rq q d)

/-- The hiding adversary of confidentiality, for the simulator tape `sc`. -/
noncomputable def caHideAdv (T : ℕ) (𝒜 : CAConfAdv prm) (vS : Val (Fin 256 → Bool))
    (sc : CPSimTape (Rq q d) Y (mWCA n m d) r d k T) :
    HideAdv (CP.CaPP q h d m n κA r s k n' nη) (Val (Fin 256 → Bool)) (Fin h → ZMod q) :=
  hideRed (caLedger prm) L 𝒜 (fun pp x => caSim prm T pp x sc) n vS

/-- **The hiding term of confidentiality**: the `Adv^Hide` of the bound
`Adv^Conf ≤ 2·(Adv^ZK + n·Adv^Hide)` (`thm:generic`, proved in `app:security`), bounded by TCom's
hiding under `LWE` (`prop:tcom` (ii)): `Adv^Hide ≤ 2·Adv^LWE + 4/q^h`, where `4/q^h` bounds the
probability of a rank-deficient matrix in the duality between knapsack and `LWE`. The hiding
adversary (`caHideAdv`) runs the simulator, so the bound is averaged over the simulator's tape:
`E_s[2·Adv^LWE + 4/q^h]`. -/
noncomputable def caHidingErr (H : CAArith q d L ℓ n) (T : ℕ) (𝒜 : CAConfAdv prm)
    (vS : Val (Fin 256 → Bool)) (h2 : 2 * h ≤ m * d) : ℝ :=
  ∑' sc, (caSimD prm T sc).toReal *
    caHideErr H.hL H.hd h2 (caSetup prm) (lawP_caSetup prm) (caHideAdv prm T 𝒜 vS sc)

/-! ### The three properties -/

/-- **CALLA with `R_CA`: correctness** (`thm:generic`, `sec:definitions`), for transactions of `n`
entries chosen after `pp` (`def:completeness`): the correctness error is at most
`(1 − accB)^T + T·ε_c + C(T,2)·collY + n/#𝔽`. -/
theorem calla_ca_correctness (H : CAArith q d L ℓ n) (T : ℕ) {ηc : ℝ}
    (hfit : CAParamsFit prm ηc) :
    CorrectnessErrorAvgAt (caSetup prm) (caLedger prm) L (caArg prm H T) n (caCompErr prm T) :=
  correctnessT_avgAt (caSetup prm) (caLedger prm) L (caArg prm H T) n (caArg_rh prm H T)
    (fun _ h => h) _ (ca_arg_complete prm H T hfit)

/-- **CALLA with `R_CA`: soundness** (`thm:generic`, under `MSIS`):
`Adv^Sound ≤ κ(Q) + 3^{L+256+m·d}/q^h`, with `κ(Q) = K.err T Q (proverOf 𝒜)`: LNP22's knowledge
error, the CA argument's `(Q + 1)·(ε_CA + ε_LU + (μ'+1)/#𝔽)` and its two binding reductions. -/
theorem calla_ca_soundness [DecidableEq (Rq q d)] {Z : Type} [Fintype Z] [Nonempty Z]
    [SampleableType Z] {H : CAArith q d L ℓ n} (K : CAKnowledge prm H Z) (T Q : ℕ)
    (𝒜 : CASoundAdv prm) (hQ : ∀ pp, IsQueryBoundP (𝒜 pp) IsHQuery Q)
    (t : CPTape (Rq q d) d (mWCA n m d) r k prm.pa.Bo T ×
      (Fin T → CPTape (Rq q d) d (mWCA n m d) r k prm.pa.Bo T)) :
    soundAdv (caSetup prm) (caLedger prm) L ((caArg prm H T).toArg t) 𝒜
        (soundExt (K.extractor T)) ≤
      K.err T Q (proverOf 𝒜) + caBindErr q h L m d :=
  (soundness_bound (caSetup prm) (caLedger prm) L ((caArg prm H T).toArg t)
    (fun _ _ _ hw => hw.2.2) 𝒜 (K.extractor T)).trans
    (add_le_add (ca_arg_ks prm K T Q (proverOf 𝒜) fun pp => proverOf_queryBound 𝒜 pp Q (hQ pp))
      (bindAdv_caCom_le H.hL H.hd (caSetup prm) (lawP_caSetup prm) _))

/-- **CALLA with `R_CA`: confidentiality** (`thm:generic`, confidentiality):
`Adv^Conf ≤ 2·(Adv^ZK + n·Adv^Hide)`, with `Adv^ZK = caZKErr` (in the form of `thm:ca-protocol`)
against the reduction `zkRed`, and `Adv^Hide ≤ caHidingErr` under `LWE`. `𝒜` makes at most `Q₁`
queries to `H` before it outputs its transactions, which have `n` entries. -/
theorem calla_ca_confidentiality (H : CAArith q d L ℓ n) (T : ℕ) {ηc : ℝ}
    (hfit : CAParamsFit prm ηc)
    (hζU : (PMF.uniformOfFintype Y).map prm.ca.ζ = PMF.uniformOfFintype 𝔽)
    (hF : Fintype.card 𝔽 ≤ Fintype.card (Fin κA → Rq q d)) (h2 : 2 * h ≤ m * d)
    (𝒜 : CAConfAdv prm) (Q₁ : ℕ) (h₁ : ∀ pp, IsQueryBoundP (𝒜.choose pp) IsHQuery Q₁)
    (h𝒜 : ∀ pp, ∀ r ∈ support (𝒜.choose pp), r.1.length + r.2.1.length = n)
    (vS : Val (Fin 256 → Bool)) (hvS : Valid L vS) :
    confAdvT (caSetup prm) (caLedger prm) L (caArg prm H T) 𝒜 ≤
      2 * (caZKErr prm H T Q₁ (zkRed (caLedger prm) L 𝒜) + n * caHidingErr prm H T 𝒜 vS h2) := by
  have hconf := conf_boundT_on (caSetup prm) (caLedger prm) L (caArg prm H T) 𝒜 n (· = n)
    (caArg_rh prm H T) (fun _ h => h) (caSimD prm T) (caSim prm T) h𝒜
    (fun pp r hr => (h𝒜 pp r hr).le) vS hvS
  have hzk := ca_arg_zk prm H T hfit hζU hF (zkRed (caLedger prm) L 𝒜) Q₁
    (zkRed_choose_queryBound (caLedger prm) L 𝒜 Q₁ h₁)
  refine hconf.trans ?_
  have hqh : (0 : ℝ) ≤ 4 / (q : ℝ) ^ h := by positivity
  have hs₁ := summable_pmf_mul_of_le (caSimD prm T)
    (fun sc => hideAdv (caSetup prm) (caLedger prm) (caHideAdv prm T 𝒜 vS sc)) 1
    fun _ => ⟨abs_nonneg _, boolDistAdvantage_le_one _ _⟩
  have hs₂ := summable_pmf_mul_of_le (caSimD prm T)
    (fun sc => caHideErr H.hL H.hd h2 (caSetup prm) (lawP_caSetup prm) (caHideAdv prm T 𝒜 vS sc))
    (2 + 4 / (q : ℝ) ^ h)
    fun _ => ⟨add_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) hqh,
      add_le_add (mul_le_of_le_one_right zero_le_two (boolDistAdvantage_le_one _ _)) le_rfl⟩
  have hq3 : 3 ≤ q := by
    have hν := H.hν
    have h1 : 1 ≤ (2 ^ ℓ) ^ 2 := Nat.one_le_pow _ _ (Nat.two_pow_pos ℓ)
    have h2' : 2 ≤ 2 * n * (2 ^ ℓ) ^ 2 := by nlinarith
    have := H.hq
    omega
  unfold caHidingErr
  gcongr with sc
  exact hideAdv_caCom_le H.hL H.hd hq3 h2 (caSetup prm) (lawP_caSetup prm) _

/-- **CALLA with `R_CA`: confidentiality under `MLWE` and `LWE`**: `calla_ca_confidentiality`
with `Adv_LNP22` and both `Adv_MLWE` bounded under `MLWE` (`caZKErrMLWE`). `𝒜` makes at most `Q₁`
and `Q₂` queries to `H` in its two phases. -/
theorem calla_ca_confidentiality_mlwe [DecidableEq (Rq q d)] (H : CAArith q d L ℓ n) (T : ℕ)
    {ηc : ℝ} (hfit : CAParamsFit prm ηc)
    (hζU : (PMF.uniformOfFintype Y).map prm.ca.ζ = PMF.uniformOfFintype 𝔽)
    (hF : Fintype.card 𝔽 ≤ Fintype.card (Fin κA → Rq q d)) (h2 : 2 * h ≤ m * d)
    (𝒜 : CAConfAdv prm) (Q₁ Q₂ : ℕ) (h₁ : ∀ pp, IsQueryBoundP (𝒜.choose pp) IsHQuery Q₁)
    (h₂ : ∀ st tx o, IsQueryBoundP (𝒜.guess st tx o) IsHQuery Q₂)
    (h𝒜 : ∀ pp, ∀ r ∈ support (𝒜.choose pp), r.1.length + r.2.1.length = n)
    (vS : Val (Fin 256 → Bool)) (hvS : Valid L vS) {l : ℕ}
    (e : Fin l ⊕ Rows κA (0 + n' + nη) s k ≃ Fin r) :
    confAdvT (caSetup prm) (caLedger prm) L (caArg prm H T) 𝒜 ≤
      2 * (caZKErrMLWE prm H T Q₁ Q₂ e (zkRed (caLedger prm) L 𝒜) +
        n * caHidingErr prm H T 𝒜 vS h2) := by
  obtain ⟨hz₁, hz₂⟩ := zkRed_queryBound (caLedger prm) L 𝒜 Q₁ Q₂ h₁ h₂
  have h1 := calla_ca_confidentiality prm H T hfit hζU hF h2 𝒜 Q₁ h₁ h𝒜 vS hvS
  have h3 := caAdvLNP22_le prm H T hfit (zkRed (caLedger prm) L 𝒜) Q₁ Q₂ hz₁ hz₂ e
  have h4 := caAdvMLWE_le prm T (caHideRed prm (zkRed (caLedger prm) L 𝒜) H T) e
  have h5 := caAdvMLWE_le prm T (caGoodRed prm (zkRed (caLedger prm) L 𝒜) H) e
  refine h1.trans ?_
  unfold caZKErr caZKErrMLWE caAdvMLWE₁ caAdvMLWE₂
  linarith

end CA

/-! ## `R_CT` from the lookup argument -/

section CTHyperLNP22

variable {q d : ℕ} [NeZero d] [Fact q.Prime] {h : ℕ} {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽]
  {m κ r s k n' ℓ L n : ℕ} {Y : Type} {μ κH kF : ℕ} [Fintype 𝔽] [DecidableEq 𝔽]
  [SampleableType 𝔽] [Fintype Y] [Nonempty Y] [SampleableType Y] [Inhabited Y] [DecidableEq Y]
  [SampleableType (Rq q d)] {γ : ℝ} (prm : CTHyperLNP22Params Y 𝔽 q d h n m ℓ L μ κH n' kF κ r s k)

/-! ### The scheme and the types of its games -/

omit [Fintype 𝔽] [DecidableEq 𝔽] [Fintype Y] [Nonempty Y] [SampleableType Y] [DecidableEq Y]
  [SampleableType (Rq q d)] in
/-- `ctHyperLNP22Arg`'s honest pairs are `R_CT^χ` at `n` entries. -/
theorem ctHyperLNP22Arg_rh [NeZero q] (H : CTHyperLNP22Arith prm n γ)
    (T : ℕ) : ∀ pp x w, x.length = n →
    RCAh (ctHyperLNP22Ledger prm) L pp x w → (ctHyperLNP22Arg prm H T).Rh pp x w :=
  fun _ _ _ hx hw => ⟨hx, hx.le, hw⟩

variable [NeZero q]

/-- A soundness adversary: a transaction and openings of its inputs. -/
abbrev CTHyperLNP22SoundAdv :=
  SoundAdv (PPH q h m d κ n r s k n') Unit (Fin m → Rq q d) (Fin h → ZMod q) (CTHyperLNP22Proof prm)
    (CTX prm) Y

/-- A confidentiality adversary. -/
abbrev CTHyperLNP22ConfAdv :=
  ConfAdv (PPH q h m d κ n r s k n') Unit (Fin h → ZMod q) (CTHyperLNP22Proof prm) (CTX prm) Y
    (Fin m → Rq q d)

/-- The hiding adversary of confidentiality, for the simulator tape `sc`. -/
noncomputable def ctHyperLNP22HideAdv (T : ℕ) (𝒜 : CTHyperLNP22ConfAdv prm) (vS : Val Unit)
    (sc : CPSimTape (Rq q d) Y (mW n m) r d k T) :
    HideAdv (PPH q h m d κ n r s k n') (Val Unit) (Fin h → ZMod q) :=
  hideRed (ctHyperLNP22Ledger prm) L 𝒜 (fun pp x => ctHyperLNP22Sim prm T pp x sc) n vS

/-- **The hiding term of confidentiality**: the `Adv^Hide` of the bound
`Adv^Conf ≤ 2·(Adv^ZK + n·Adv^Hide)` (`thm:generic`, proved in `app:security`), bounded by TCom's
hiding under `LWE` (`prop:tcom` (ii)): `Adv^Hide ≤ 2·Adv^LWE + 4/q^h`, where `4/q^h` bounds the
probability of a rank-deficient matrix in the duality between knapsack and `LWE`. The hiding
adversary (`ctHyperLNP22HideAdv`) runs the simulator, so the bound is averaged over the
simulator's tape: `E_s[2·Adv^LWE + 4/q^h]`. -/
noncomputable def ctHyperLNP22HidingErr (T : ℕ) (𝒜 : CTHyperLNP22ConfAdv prm) (vS : Val Unit)
    (hL : L ≤ d) (h2 : 2 * h ≤ m * d) : ℝ :=
  ∑' sc, (ctHyperLNP22SimD prm T sc).toReal *
    ctHideErr hL h2 (ctHSetup prm) (lawP_ctHSetup prm) (ctHyperLNP22HideAdv prm T 𝒜 vS sc)

/-! ### The three properties -/

omit [Fintype 𝔽] [DecidableEq 𝔽] in
/-- **CALLA with `R_CT` from the lookup argument: correctness**, for transactions of `n` entries
chosen after `pp` (`def:completeness`, as `thm:generic` uses it): the correctness error is at most
`(1 − accB)^T + T·ε_c + C(T,2)·collY`. -/
theorem calla_ctHyperLNP22_correctness (H : CTHyperLNP22Arith prm n γ) (T : ℕ) {ηc : ℝ}
    (hfit : CTHyperLNP22ParamsFit prm ηc) :
    CorrectnessErrorAvgAt (ctHSetup prm) (ctHyperLNP22Ledger prm) L (ctHyperLNP22Arg prm H T) n
    (ctHyperLNP22CompErr prm T) :=
  correctnessT_avgAt (ctHSetup prm) (ctHyperLNP22Ledger prm) L (ctHyperLNP22Arg prm H T) n
    (ctHyperLNP22Arg_rh prm H T) (fun _ h => h) _ (ctHyperLNP22_complete prm H T hfit)

/-- **CALLA with `R_CT` from the lookup argument: soundness** (under `MSIS`):
`Adv^Sound ≤ κ(Q) + 3^{L+m·d}/q^h`, with `κ(Q) = K.err T Q (proverOf 𝒜)`: LNP22's knowledge error,
the lookup's `(Q + 1)·ε_LU` and its binding reduction. -/
theorem calla_ctHyperLNP22_soundness [DecidableEq (Rq q d)] {Z : Type} [Fintype Z] [Nonempty Z]
    [SampleableType Z] {H : CTHyperLNP22Arith prm n γ} (K : CTHyperLNP22Knowledge prm H Z) (T Q : ℕ)
    (𝒜 : CTHyperLNP22SoundAdv prm) (hQ : ∀ pp, IsQueryBoundP (𝒜 pp) IsHQuery Q)
    (t : CPTape (Rq q d) d (mW n m) r k prm.pa.Bo T) :
    soundAdv (ctHSetup prm) (ctHyperLNP22Ledger prm) L ((ctHyperLNP22Arg prm H T).toArg t) 𝒜
        (soundExt (K.extractor T)) ≤
      K.err T Q (proverOf 𝒜) + ctBindErr q h L m d :=
  (soundness_bound (ctHSetup prm) (ctHyperLNP22Ledger prm) L ((ctHyperLNP22Arg prm H T).toArg t)
    (fun _ _ _ hw => hw.2.2) 𝒜 (K.extractor T)).trans
    (add_le_add
        (ctHyperLNP22_ks prm K T Q (proverOf 𝒜) fun pp => proverOf_queryBound 𝒜 pp Q (hQ pp))
      (bindAdv_ctCom_le H.hL (ctHSetup prm) (lawP_ctHSetup prm) _))

/-- **CALLA with `R_CT` from the lookup argument: confidentiality** (`thm:generic`,
confidentiality): `Adv^Conf ≤ 2·(Adv^ZK + n·Adv^Hide)`, with `Adv^ZK = ctHyperLNP22ZKErr` (in the
form of `thm:lookup`) against the reduction `zkRed`, and `Adv^Hide ≤ ctHyperLNP22HidingErr` under
`LWE`. `𝒜` makes at most `Q₁` queries to `H` before it outputs its transactions, which have `n`
entries. -/
theorem calla_ctHyperLNP22_confidentiality (H : CTHyperLNP22Arith prm n γ) (T : ℕ) {ηc : ℝ}
    (hfit : CTHyperLNP22ParamsFit prm ηc)
    (hζU : (PMF.uniformOfFintype Y).map prm.lp.ζ = PMF.uniformOfFintype 𝔽)
    (hF : Fintype.card 𝔽 ≤ Fintype.card (Fin κ → Rq q d)) (h2 : 2 * h ≤ m * d)
    (𝒜 : CTHyperLNP22ConfAdv prm) (Q₁ : ℕ) (h₁ : ∀ pp, IsQueryBoundP (𝒜.choose pp) IsHQuery Q₁)
    (h𝒜 : ∀ pp, ∀ r ∈ support (𝒜.choose pp), r.1.length + r.2.1.length = n)
    (vS : Val Unit) (hvS : Valid L vS) :
    confAdvT (ctHSetup prm) (ctHyperLNP22Ledger prm) L (ctHyperLNP22Arg prm H T) 𝒜 ≤
      2 * (ctHyperLNP22ZKErr prm H T Q₁ (zkRed (ctHyperLNP22Ledger prm) L 𝒜) +
        n * ctHyperLNP22HidingErr prm T 𝒜 vS H.hL h2) := by
  have hconf := conf_boundT_on (ctHSetup prm) (ctHyperLNP22Ledger prm) L
    (ctHyperLNP22Arg prm H T) 𝒜 n (· = n)
    (ctHyperLNP22Arg_rh prm H T) (fun _ h => h) (ctHyperLNP22SimD prm T) (ctHyperLNP22Sim prm T) h𝒜
    (fun pp r hr => (h𝒜 pp r hr).le) vS hvS
  have hzk := ctHyperLNP22_zk prm H T hfit hζU hF (zkRed (ctHyperLNP22Ledger prm) L 𝒜) Q₁
    (zkRed_choose_queryBound (ctHyperLNP22Ledger prm) L 𝒜 Q₁ h₁)
  refine hconf.trans ?_
  have hqh : (0 : ℝ) ≤ 4 / (q : ℝ) ^ h := by positivity
  have hs₁ := summable_pmf_mul_of_le (ctHyperLNP22SimD prm T)
    (fun sc => hideAdv (ctHSetup prm) (ctHyperLNP22Ledger prm)
      (ctHyperLNP22HideAdv prm T 𝒜 vS sc)) 1
    fun _ => ⟨abs_nonneg _, boolDistAdvantage_le_one _ _⟩
  have hs₂ := summable_pmf_mul_of_le (ctHyperLNP22SimD prm T)
    (fun sc => ctHideErr H.hL h2 (ctHSetup prm) (lawP_ctHSetup prm)
      (ctHyperLNP22HideAdv prm T 𝒜 vS sc))
    (2 + 4 / (q : ℝ) ^ h)
    fun _ => ⟨add_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) hqh,
      add_le_add (mul_le_of_le_one_right zero_le_two (boolDistAdvantage_le_one _ _)) le_rfl⟩
  have hq3 : 3 ≤ q := by
    have h1 : 1 ≤ (2 ^ ℓ) ^ 2 := Nat.one_le_pow _ _ (Nat.two_pow_pos ℓ)
    have hν := H.hν
    have h2' : 2 ≤ 2 * n * (2 ^ ℓ) ^ 2 := by nlinarith
    have := H.hq
    omega
  unfold ctHyperLNP22HidingErr
  gcongr with sc
  exact hideAdv_ctCom_le H.hL hq3 h2 (ctHSetup prm) (lawP_ctHSetup prm) _

/-- **CALLA with `R_CT` from the lookup argument: confidentiality under `MLWE` and `LWE`**:
`calla_ctHyperLNP22_confidentiality` with `Adv_LNP22` and `Adv_MLWE` bounded under `MLWE`
(`ctHyperLNP22ZKErrMLWE`). `𝒜` makes at most `Q₁` and `Q₂` queries to `H` in its two phases. -/
theorem calla_ctHyperLNP22_confidentiality_mlwe [DecidableEq (Rq q d)]
    (H : CTHyperLNP22Arith prm n γ) (T : ℕ) {ηc : ℝ} (hfit : CTHyperLNP22ParamsFit prm ηc)
    (hζU : (PMF.uniformOfFintype Y).map prm.lp.ζ = PMF.uniformOfFintype 𝔽)
    (hF : Fintype.card 𝔽 ≤ Fintype.card (Fin κ → Rq q d)) (h2 : 2 * h ≤ m * d)
    (𝒜 : CTHyperLNP22ConfAdv prm) (Q₁ Q₂ : ℕ) (h₁ : ∀ pp, IsQueryBoundP (𝒜.choose pp) IsHQuery Q₁)
    (h₂ : ∀ st tx o, IsQueryBoundP (𝒜.guess st tx o) IsHQuery Q₂)
    (h𝒜 : ∀ pp, ∀ r ∈ support (𝒜.choose pp), r.1.length + r.2.1.length = n)
    (vS : Val Unit) (hvS : Valid L vS) {l : ℕ} (e : Fin l ⊕ Rows κ (0 + n') s k ≃ Fin r) :
    confAdvT (ctHSetup prm) (ctHyperLNP22Ledger prm) L (ctHyperLNP22Arg prm H T) 𝒜 ≤
      2 * (ctHyperLNP22ZKErrMLWE prm H T Q₁ Q₂ e (zkRed (ctHyperLNP22Ledger prm) L 𝒜) +
        n * ctHyperLNP22HidingErr prm T 𝒜 vS H.hL h2) := by
  obtain ⟨hz₁, hz₂⟩ := zkRed_queryBound (ctHyperLNP22Ledger prm) L 𝒜 Q₁ Q₂ h₁ h₂
  have h1 := calla_ctHyperLNP22_confidentiality prm H T hfit hζU hF h2 𝒜 Q₁ h₁ h𝒜 vS hvS
  have h3 := ctHyperLNP22AdvLNP22_le prm H T hfit
      (zkRed (ctHyperLNP22Ledger prm) L 𝒜) Q₁ Q₂ hz₁ hz₂ e
  have h4 := ctHyperLNP22AdvMLWE_le prm H T (zkRed (ctHyperLNP22Ledger prm) L 𝒜) e
  refine h1.trans ?_
  unfold ctHyperLNP22ZKErr ctHyperLNP22ZKErrMLWE
  linarith

end CTHyperLNP22

/-! ## `R_CT` from LNP22 -/

section CTLNP22

variable {q d : ℕ} [NeZero d] [Fact q.Prime] {Y : Type} {m h κ r s k n L : ℕ}
  [Fintype Y] [Nonempty Y] [SampleableType Y] [Inhabited Y] [DecidableEq Y]
  [SampleableType (Rq q d)] {γ : ℝ}
  (pa : NIParams Y (Rq q d) q d κ (mL n m) r 0 s k 1 (n * h + 3) 3)

/-! ### The scheme and the types of its games -/

omit [Fintype Y] [Nonempty Y] [SampleableType Y] [DecidableEq Y] [SampleableType (Rq q d)] in
/-- `ctLNP22Arg`'s honest pairs are `R_CT^χ` at `n` entries. -/
theorem ctLNP22Arg_rh (H : CTLNP22Arith pa n L γ) (T : ℕ) : ∀ pp x w, x.length = n →
    RCAh (ctLNP22Ledger pa L) L pp x w → (ctLNP22Arg pa H T).Rh pp x w :=
  fun _ _ _ hx hw => ⟨hx, hx.le, hw⟩

/-- A soundness adversary: a transaction and openings of its inputs. -/
abbrev CTLNP22SoundAdv :=
  SoundAdv (PPCT q h m d κ n r s k) Unit (Fin m → Rq q d) (Fin h → ZMod q) (CTLNP22Proof pa)
    (CTLNP22Hash pa) Y

/-- A confidentiality adversary. -/
abbrev CTLNP22ConfAdv :=
  ConfAdv (PPCT q h m d κ n r s k) Unit (Fin h → ZMod q) (CTLNP22Proof pa) (CTLNP22Hash pa) Y
    (Fin m → Rq q d)

/-- The hiding adversary of confidentiality, for the simulator tape `sc`. -/
noncomputable def ctLNP22HideAdv (L T : ℕ) (𝒜 : CTLNP22ConfAdv pa) (vS : Val Unit)
    (sc : Fin T → SCoin Y (Rq q d) κ (mL n m) r 0 s k 3 d) :
    HideAdv (PPCT q h m d κ n r s k) (Val Unit) (Fin h → ZMod q) :=
  hideRed (ctLNP22Ledger pa L) L 𝒜 (fun pp x => ctLNP22Sim pa n L T pp x sc) n vS

/-- **The hiding term of confidentiality**: the `Adv^Hide` of the bound
`Adv^Conf ≤ 2·(Adv^ZK + n·Adv^Hide)` (`thm:generic`, proved in `app:security`), bounded by TCom's
hiding under `LWE` (`prop:tcom` (ii)): `Adv^Hide ≤ 2·Adv^LWE + 4/q^h`, where `4/q^h` bounds the
probability of a rank-deficient matrix in the duality between knapsack and `LWE`. The hiding
adversary (`ctLNP22HideAdv`) runs the simulator, so the bound is averaged over the simulator's tape:
`E_s[2·Adv^LWE + 4/q^h]`. -/
noncomputable def ctLNP22HidingErr [NeZero q] (H : CTLNP22Arith pa n L γ) (T : ℕ)
    (𝒜 : CTLNP22ConfAdv pa) (vS : Val Unit) (h2 : 2 * h ≤ m * d) : ℝ :=
  ∑' sc, (ctLNP22SimD pa T sc).toReal *
    ctHideErr H.hL h2 (ctSetup (h := h) pa) (lawP_ctSetup pa) (ctLNP22HideAdv pa L T 𝒜 vS sc)

/-! ### The three properties -/

/-- **CALLA with `R_CT` from LNP22: correctness**, for transactions of `n` entries: the
correctness error is at most `(1 − (1 − Σ_i ε_i)·accB)^T + T·ε_c + C(T,2)·q^{−(d−1)k}`. -/
theorem calla_ctLNP22_correctness (H : CTLNP22Arith pa n L γ) (T : ℕ) {εi : Fin 3 → ℝ} {ηc : ℝ}
    (hfit : CTLNP22ParamsFit pa n L εi ηc) :
    CorrectnessErrorAt (ctSetup (h := h) pa) (ctLNP22Ledger pa L) L (ctLNP22Arg pa H T) n
      (completenessErr ((1 - ∑ i, ENNReal.ofReal (εi i)) * accB pa) (epsC (mL n m) r d 3) q d k
        T) :=
  correctnessT_on (ctSetup pa) (ctLNP22Ledger pa L) L (ctLNP22Arg pa H T) (· = n)
    (ctLNP22Arg_rh pa H T) (fun _ h => h) _ (ctLNP22_complete pa H T hfit)

/-- **CALLA with `R_CT` from LNP22: soundness** (under `MSIS`): `Adv^Sound ≤ κ(Q) + 3^{L+m·d}/q^h`.
With `Q' = Q + 4`, `κ(Q)` is `4/#𝒴 + Q'·2/#𝒞 + Q'·ε + Adv^MSIS(𝓑₁) + √(Q'·Adv^MSIS(𝓑₂))`, against
`proverOf 𝒜`. -/
theorem calla_ctLNP22_soundness [NeZero q] {Z : Type} [Fintype Z] [Nonempty Z] [SampleableType Z]
    {H : CTLNP22Arith pa n L γ} (K : CTLNP22Knowledge pa H Z) (T Q : ℕ) (𝒜 : CTLNP22SoundAdv pa)
    (hQ : ∀ pp, IsQueryBoundP (𝒜 pp) IsHQuery Q)
    (t : Fin T → NICoin (Rq q d) d (mL n m) r k 3 pa.Bo) :
    soundAdv (ctSetup (h := h) pa) (ctLNP22Ledger pa L) L ((ctLNP22Arg pa H T).toArg t) 𝒜
        (soundExt K.extractor) ≤
      K.err Q (proverOf 𝒜) + ctBindErr q h L m d :=
  (soundness_bound (ctSetup (h := h) pa) (ctLNP22Ledger pa L) L ((ctLNP22Arg pa H T).toArg t)
    (fun _ _ _ hw => hw.2.2) 𝒜 K.extractor).trans
    (add_le_add (ctLNP22_ks pa K T Q (proverOf 𝒜) fun pp => proverOf_queryBound 𝒜 pp Q (hQ pp))
      (bindAdv_ctCom_le H.hL (ctSetup (h := h) pa) (lawP_ctSetup pa) _))

/-- **CALLA with `R_CT` from LNP22: confidentiality** (`thm:generic`, confidentiality, under `MLWE`
and `LWE`): `Adv^Conf ≤ 2·(Adv^ZK + n·Adv^Hide)`, with `Adv^Hide ≤ ctLNP22HidingErr`. `Adv^ZK` is
`(T·Q₁ + C(T,2) + T·Q₂)·q^{−(d−1)k} + T·δ + Σ_{j<T} Adv^MLWE_j`, against the reduction `zkRed`,
with `δ = Σ_i ε_i + ε_RS + ε_B`. -/
theorem calla_ctLNP22_confidentiality [NeZero q] (H : CTLNP22Arith pa n L γ) (T : ℕ)
    {εi : Fin 3 → ℝ}
    {ηc : ℝ} (hfit : CTLNP22ParamsFit pa n L εi ηc) (hεi : ∀ i, 0 ≤ εi i) (hq3 : 3 ≤ q)
    (h2 : 2 * h ≤ m * d) (𝒜 : CTLNP22ConfAdv pa) (Q₁ Q₂ : ℕ)
    (h₁ : ∀ pp, IsQueryBoundP (𝒜.choose pp) IsHQuery Q₁)
    (h₂ : ∀ st tx o, IsQueryBoundP (𝒜.guess st tx o) IsHQuery Q₂)
    (h𝒜 : ∀ pp, ∀ r ∈ support (𝒜.choose pp), r.1.length + r.2.1.length = n)
    (vS : Val Unit) (hvS : Valid L vS) {l : ℕ} (e : Fin l ⊕ Rows κ 0 s k ≃ Fin r) :
    confAdvT (ctSetup (h := h) pa) (ctLNP22Ledger pa L) L (ctLNP22Arg pa H T) 𝒜 ≤
      2 * (ctLNP22ZKErr pa H T Q₁ Q₂ εi e (zkRed (ctLNP22Ledger pa L) L 𝒜) +
        n * ctLNP22HidingErr pa H T 𝒜 vS h2) := by
  have hconf := conf_boundT_on (ctSetup (h := h) pa) (ctLNP22Ledger pa L) L (ctLNP22Arg pa H T) 𝒜 n
    (· = n) (ctLNP22Arg_rh pa H T) (fun _ h => h) (ctLNP22SimD pa T) (ctLNP22Sim pa n L T) h𝒜
    (fun pp r hr => (h𝒜 pp r hr).le) vS hvS
  obtain ⟨hz₁, hz₂⟩ := zkRed_queryBound (ctLNP22Ledger pa L) L 𝒜 Q₁ Q₂ h₁ h₂
  have hzk := ctLNP22_zk pa H T hfit hεi (zkRed (ctLNP22Ledger pa L) L 𝒜) Q₁ Q₂ hz₁ hz₂ e
  refine hconf.trans ?_
  have hqh : (0 : ℝ) ≤ 4 / (q : ℝ) ^ h := by positivity
  have hs₁ := summable_pmf_mul_of_le (ctLNP22SimD pa T)
    (fun sc => hideAdv (ctSetup (h := h) pa) (ctLNP22Ledger pa L) (ctLNP22HideAdv pa L T 𝒜 vS sc)) 1
    fun _ => ⟨abs_nonneg _, boolDistAdvantage_le_one _ _⟩
  have hs₂ := summable_pmf_mul_of_le (ctLNP22SimD pa T)
    (fun sc => ctHideErr H.hL h2 (ctSetup (h := h) pa) (lawP_ctSetup pa)
      (ctLNP22HideAdv pa L T 𝒜 vS sc)) (2 + 4 / (q : ℝ) ^ h)
    fun _ => ⟨add_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) hqh,
      add_le_add (mul_le_of_le_one_right zero_le_two (boolDistAdvantage_le_one _ _)) le_rfl⟩
  unfold ctLNP22HidingErr
  gcongr with sc
  exact hideAdv_ctCom_le H.hL hq3 h2 (ctSetup (h := h) pa) (lawP_ctSetup pa) _

end CTLNP22

end CALLA.Args
