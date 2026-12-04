# The security of CALLA in Lean 4

This directory machine-checks that CALLA is secure: the scheme `Π` of `thm:generic`, with the
commitment `TCom` and each of the paper's three arguments, is correct, sound and confidential
for transactions of `n` entries, for every `n` (`Args.calla_ca_*`, `Args.calla_ctLNP22_*`, `Args.calla_ctHyperLNP22_*`;
see [The arguments](#the-arguments-args)). The arguments prove `R_CT` with LNP22, `R_CT` with
the lookup argument of `thm:lookup` over the commit-then-prove LNP22, and `R_CA` with the CA
protocol.

Labels such as `thm:generic` refer to the paper; [Paper labels](#paper-labels) gives their numbers.
Results without a label are not stated in the paper:
the plain-LNP22 mode, which the experiments compare against, and the lemmas it needs.
[Correspondence with the paper](#correspondence-with-the-paper) says where the two agree and where
they differ.

The proof formalizes every layer it rests on:

- the generic security theorem `thm:generic` and the arithmetization composition lemma;
- the binding and hiding of the truncated commitment `TCom` (`prop:tcom`);
- the three arithmetizations of `R_CT` and `R_CA` (see [Arithmetization](#arithmetization));
- LNP22: the protocol of `fig:lnp22` (see [LNP22](#lnp22-algebraic-layer)),
  `lemma:rejection-sampling`, `lemma:discrete-gaussian-correctness`, completeness and zero-knowledge under
  `MLWE` (see [LNP22: Gaussians, rejection sampling, completeness,
  zero-knowledge](#lnp22-gaussians-rejection-sampling-completeness-zero-knowledge)), and knowledge
  soundness with an explicit rewinding extractor (see [LNP22 knowledge soundness: the
  extractor](#lnp22-knowledge-soundness-the-extractor));
- HyperLNP22: the sum-check, lookup, asset-weight and CA-protocol layers, with their
  zero-knowledge (including `lemma:masked-eval`) and knowledge soundness (see
  [HyperLNP22](#hyperlnp22-the-sum-check), [lookups](#hyperlnp22-lookups) and [the CA
  protocol](#hyperlnp22-the-ca-protocol));
- Fiat–Shamir with aborts and the non-interactive LNP22 built with it, and the paper's
  commit-then-prove LNP22 with the lookup and CA arguments over it (see
  [Fiat–Shamir](#fiatshamir-fs), [LNP22, non-interactive](#lnp22-non-interactive),
  [Commit-then-prove](#commit-then-prove-cp) and [LNP22,
  commit-then-prove](#lnp22-commit-then-prove-lnp22cp)).

Hardness enters through explicit reductions to MSIS, MLWE and LWE (see [Results](#results)). The
other assumptions are explicit hypotheses of the theorems:

- LNP22's projection lemma, whose proof in LNP22 rests on a heuristic; only `R_CT` from LNP22 needs
  it;
- the algebra of the challenge set in `R_q`;
- hash decoders with exact laws;
- the numeric conditions on the parameters.

[What is open](GRAPH.md#what-is-open) lists them. No concrete parameter set is checked against all
of them yet.

The interactive protocols use no random oracle; their non-interactive versions and the scheme are
in the classical random oracle model. Everything is built on
[VCV-io](https://github.com/Verified-zkEVM/VCV-io) `v4.32.2`.

The library has no `sorry` and no project axioms. Every headline theorem depends only on
`propext`, `Classical.choice` and `Quot.sound`.

## Correspondence with the paper

| Paper | Lean | Agreement |
|---|---|---|
| `thm:generic`: the generic construction is correct, sound and confidential | `generic_correctness`, `generic_soundness`, `generic_confidentiality` | the same bounds, `ε_ks(Q) + Adv^Bind` and `2·(Adv^ZK + ν·Adv^Hide)` |
| `lemma:arith-composition` | `compose_*`, `composeT_*` | the same |
| `prop:tcom` (i), (ii) | `TCom.bindAdv_le`, `TCom.hideAdv_le_lweAdv` | the same claims, with conditions and losses that the paper does not state: (i) binding instead of injectivity on all inputs, at most `3^{a+n}/q^h`; (ii) hiding at most `2·Adv^LWE + 4/q^h`, for `q ≥ 3` and `2h` at most the number of blinder bits |
| `thm:ct-lookup-arithmetization`, `thm:ca-arithmetization`, `prop:limb-balance`, `lemma:quotient-range` | `Arith.ctLUArith`, `Arith.caArith`, `Arith.digit_balance_sound`, `Arith.digit_balance_complete`, `Arith.cq_range_strict` | the same |
| `lemma:sumcheck`, `lemma:sc-mask`, `lemma:lookup-encoding`, `lemma:q-degree`, `lemma:q-brackets`, `lemma:masked-eval`, `lemma:ca-separation`, `prop:ca-reduction` | `Hyper.sumcheck_*`, `Hyper.prob_lookBad1_le`, `Hyper.Layout.prob_not_good_le`, `Hyper.prob_sepBad_le`, `Hyper.prob_reduction_le` | the same; Lean's masked evaluation has `(μ − κ)/#𝔽`, the paper's `μ/#𝔽` |
| `thm:lnp22` (one attempt) | `LNP22.lnp22_ks_real`, `LNP22.attempt_complete`, `LNP22.attempt_zk_mlwe` | the same terms, `2/#𝒞 + q^{−k} + B/#R + Adv^MSIS(𝓑₁) + 2√Adv^MSIS(𝓑₂)`; `B/#R` is the paper's `q^{−d/2}` if `B = q^{d/2}`, which is a hypothesis. Lean also allows `K ≥ 0` norm constraints (`K·ε` more); the paper has `K = 0`. Lean's attempt sends `cm` with `t_p` in its first message (`LNP22.msg1`); in `fig:lnp22`, `cm` is part of the statement (the commit-then-prove interface `CP.CPArg` has it there too) |
| `thm:lookup` | `CP.lookup_complete`, `CP.lookup_ks`, `CP.lookup_zk`; `Args.ctHyperLNP22_*` | the same, for the paper's protocol with LNP22 as the commit-then-prove black box (node `cplnp`): completeness (`CP.lookup_complete`), the knowledge error `ε_LNP22^FS + (Q_H + 1)·ε_LU + ε_bind` (`CP.lookup_ks`, with `ε_LNP22^FS` LNP22's knowledge error for the inner prover and `ε_bind` the MSIS advantage of the rerun adversary of `lemma:sc-unique`), and the simulation advantage `Adv_LNP22 + Adv_MLWE + ε_mask + Q_H/#𝔽` (`CP.lookup_zk`, with `Adv_LNP22 = cp.zkAdv`, `Adv_MLWE = cp.hideAdv` the hiding of `(t_A, t_B)`, and `Q_H` the adversary's queries before the proof). As in Lean's Fiat–Shamir layer, the proof carries the challenges and the verifier checks them against `H`; the verifier hands LNP22 the statement's key `x.pp'`, which the commit-then-prove LNP22 `LNP22.cpArg` checks against `pp`. `Args.ctHyperLNP22_*` instantiate the black box with `LNP22.cpArg`, see [The arguments](#the-arguments-args) |
| `thm:ca-protocol` | `CP.caprot_complete`, `CP.caprot_ks`, `CP.caprot_zk`; `Args.ca_arg_*` | the same, for the paper's protocol with LNP22 as the commit-then-prove black box (`CP.caArg`, node `cplnp`): completeness (`CP.caprot_complete`: LNP22's completeness error plus `n/#𝔽`, the first attempt's undefined weights; the paper restarts without a cap, and the cap's terms are not modelled), the knowledge error `ε_LNP22^FS + (Q_H + 1)·(ε_CA + ε_LU + (μ'+1)/#𝔽) + 2ε_bind` (`CP.caprot_ks`, with `2ε_bind` the MSIS advantages of the rerun adversaries at the first query with `t_A`, `CP.caBindA`, and with `(t_A, t_B)`, `CP.caBindAB`), and the simulation advantage `Adv_LNP22 + 2Adv_MLWE + ε_mask + (2n + 3Q_H)/#𝔽` (`CP.caprot_zk`, with `Adv_LNP22 = cp.zkAdv` of `CP.caZKRed`, the two `Adv_MLWE` the hiding advantages `cp.hideAdv` of `CP.caHideRed` and `CP.caGoodRed`, `Q_H` the adversary's queries before the proof, and the number of entries `n` where the paper has `ν`: `R^LU_CA` has `n ≤ ν`, so for `n > ν` there is no statement and the advantage is `0`). `Args.ca_arg_*` instantiate the black box with `LNP22.cpArg`, see [The arguments](#the-arguments-args) |
| `lemma:sc-unique` | `FS.sc_unique`, `FS.sc_unique_all` | the same, for the law of the rerun adversary (`FS.rerunLaw` at one query, `FS.rerunAdv` at all); its expected number of runs is running time, not modelled. `CP.lookup_ks` uses it, `CP.caprot_ks` twice |

**The paper's protocol.** `CP/` formalizes LNP22 as the commit-then-prove black box of
`section:lnp22` and, on top of it, the lookup argument of `fig:sc-protocol` (`CP.luArg`) and the CA
argument of `fig:ca-protocol` (`CP.caArg`: the early challenge hashed from `(𝕩, t_A)`, a restart
with a fresh tape on an undefined weight), with completeness on average over `Setup` and knowledge
soundness and zero-knowledge in the paper's form (`CP.lookup_*`, `CP.caprot_*`, by `lemma:sc-unique`
at all queries and the games of `fig:zk-hybrids`). As in the paper and LaZer, every challenge hashes
the transcript so far, including the earlier challenges, so `o*_j` at the first query with the
proof's `cm` is fixed before every query of the proof, whatever the order of the queries. The
concrete commit-then-prove LNP22 (`LNP22.cpArg`: `fig:lnp22` with three challenges and restarts
from step 5) has every property these theorems use, and the arguments for `R_CT` and `R_CA` are
built on it (`Args.ctHyperLNP22_*`, `Args.ca_arg_*`). Its bounds refine the paper's black-box terms:
`ε_LNP22^FS` is `LNP22.cp_ks`'s, `Adv_MLWE` is `LNP22.cp_hide`'s (`Adv^MLWE + ε_B`), and
`Adv_LNP22` is `LNP22.cp_zk`'s `Q_H·q^{−(d−1)k} + C(T,2)·collY + T·Q₂·gmax + T·ε_RS` plus two module
knapsack steps (each `Adv^MLWE + ε_B`), where `collY` and `gmax` are the collision probability and
the largest point mass of an attempt's `t_y`, averaged over `Setup`.

**Where Lean's model differs from the paper's.**
1. **Hash inputs.** Every challenge hashes the statement, the messages and the earlier challenges
   (the paper: the transcript so far). Lean never hashes `pp`; the paper hashes `pp` in every
   challenge. For one `Setup` this changes no bound: for a fixed `pp`, `H(pp, ·)` is again a random
   oracle.
2. **Decoders.** The hash answers decode the challenges exactly.
3. **Restarts.** The paper's prover restarts without a cap; Lean's at most `T` times (LNP22's
   responses, and the CA argument's whole attempt on an undefined weight). The cap's terms in the
   completeness errors are a modelling choice, not a gap (`formal-verification/CLAUDE.md`).
4. **Completeness** is on average over `Setup`, for pairs chosen after `pp` without queries to `H`
   (`def:completeness`).
5. **Openings.** The general set `χ̄` of openings is `supp(χ)` for CALLA's commitments, as in the paper.
6. **Baseline.** The plain-LNP22 argument for `R_CT` (`Args.ctLNP22_*`) is not a theorem of the paper; it is the mode
   that `subsec:plain-lnp22` compares the lookup argument against.

**Notation.**

| Paper | Lean |
|---|---|
| limbs `u_i`, `𝒯 = [0, β)`, `β = 2^ℓ` | digits, `tab`, `2 ^ ℓ` |
| `γ` (weight challenge) | `ψ` |
| `y`, `y_η`, `g` | `v`, `v_η`, `g` |
| `ε_ks(Q_H)` (knowledge error) | `κ(Q)`, `K.err`, `knowledgeErr` |
| `ε^FS_LNP22`, `ε_bind` (`thm:lookup`, `thm:ca-protocol`) | `cp.ksAdv` and the MSIS advantage of `CP.luBind` (`CP.caBindA`, `CP.caBindAB`) in `CP/`; `K.errLNP22`, `K.bind` (`K.bindA`, `K.bindAB`) in `Args/` |
| `Adv_LNP22`, `Adv_MLWE` (`thm:lookup`, `thm:ca-protocol`) | `cp.zkAdv`, `cp.hideAdv` in `CP/`; `ctHyperLNP22AdvLNP22`, `ctHyperLNP22AdvMLWE` (`caAdvLNP22`, `caAdvMLWE₁`, `caAdvMLWE₂`) in `Args/` |
| `ε_mask` | `CP.εMask` |
| the lookup argument (`fig:sc-protocol`) | `CP.luArg` (`CP/`); its one-attempt layers are HyperLNP22 (`Hyper/`) |
| the argument for `R_CT` with the lookup argument; the plain-LNP22 baseline (`subsec:plain-lnp22`) | `Args.ctHyperLNP22_*`, `Args.calla_ctHyperLNP22_*` (HyperLNP22 is this formalization's name for the lookup argument over LNP22); `Args.ctLNP22_*`, `Args.calla_ctLNP22_*` |
| mask exponent `κ`, `s` (degree of `𝔽`) | `κ` (CA) or `κH` (lookups), `kF` |
| `k` (rows of `A`) | `κ` in LNP22, `κA` in CA |
| `ε_LU`, `ε_CA` | `CP.εLU`, `CP.εCA` |
| statement `𝕩`, witness `𝕨` | `LedgerStmt`, `CTWit`/`CAWit` |

## Dependency graph

The main results of the paper, each with the Lean theorems that prove it:

- **Arrows.** An arrow from A to B means that the proof of B uses A.
- **Interactive, then non-interactive.** The protocol-specific results are about one attempt of
  the interactive protocols. The scheme rests on the non-interactive arguments, their Fiat–Shamir
  transforms with restarts, so only those feed "CALLA is secure". The generic transform's
  completeness, zero-knowledge and knowledge soundness are proved, and so are those of its LNP22
  instance; the lookup and CA arguments are proved over the commit-then-prove LNP22.
- **Colours.**
  - Green ✓: proved in Lean from the results with arrows into it.
  - Amber ◐: partly proved.
  - Grey ○: not formalized.
  - Dashed ◇: an explicit hypothesis of the Lean theorems that use it.
  - Colours are per node: a green node can rest on amber or grey ones.
- **Not modelled**, and no node is amber for them: running time, proof size and the asymptotic
  clauses; the query bounds of the composition lemma's reductions; the cap on restarts and its
  terms in completeness errors.
- **Abbreviations.**
  - C, KS and ZK are completeness, knowledge soundness and zero-knowledge. For the sum-check,
    KS is soundness.
  - Names are relative to `CALLA`.
  - `generic_*` stands for `generic_correctness`, `generic_soundness` and
    `generic_confidentiality`. `compose_*` and `generic_*T` (the forms with tapes) follow the same
    pattern.

[GRAPH.md](GRAPH.md) has the full graph. It adds the lemmas behind these results and the steps the
paper uses without stating them, and it says what is open in each amber or dashed node.

```mermaid
flowchart LR
  classDef done fill:#d3f9d8,stroke:#2b8a3e,color:#0b3d1a
  classDef part fill:#fff3bf,stroke:#e67700,color:#4a2c00
  classDef todo fill:#e9ecef,stroke:#868e96,color:#495057
  classDef hyp fill:#ffffff,stroke:#868e96,color:#343a40,stroke-dasharray: 5 3
  subgraph COM["Commitments"]
    tbind["prop:tcom (i)<br/>✓ TCom.bindAdv_le"]:::done
    thide["prop:tcom (ii)<br/>✓ TCom.hideAdv_le_lweAdv"]:::done
  end
  subgraph GEN["Generic construction"]
    generic["thm:generic<br/>✓ generic_*,<br/>with tapes: generic_*T,<br/>correctnessT_avgAt,<br/>conf_boundT_on"]:::done
    comp["lemma:arith-composition<br/>✓ compose_*"]:::done
  end
  subgraph ARITH["Arithmetization"]
    ctarith["R_CT without lookups<br/>✓ Arith.ctArith"]:::done
    ctlu["thm:ct-lookup-arithmetization<br/>✓ Arith.ctLUArith"]:::done
    caarith["thm:ca-arithmetization<br/>✓ Arith.caArith"]:::done
  end
  subgraph PS["Proving system"]
    fsr["Fiat–Shamir with restarts<br/>(app:def-nizk)<br/>✓ C: FS.fs_complete<br/>✓ ZK: FS.fs_zk<br/>✓ KS: FS.fs_ks_real"]:::done
    lnp["thm:lnp22<br/>✓ C: LNP22.attempt_complete<br/>✓ KS: LNP22.lnp22_ks_real<br/>✓ ZK: LNP22.attempt_zk_mlwe,<br/>LNP22.attempt_zk_adaptive"]:::done
    sc["lemma:sumcheck<br/>✓ C: Hyper.sumcheck_complete<br/>✓ KS: Hyper.sumcheck_masked_sound,<br/>Hyper.sumcheck_rounds_sound<br/>✓ ZK: Hyper.sumcheck_zk"]:::done
    lu["lookup protocol,<br/>one attempt<br/>(app:lookup-ks, app:lookup-zk)<br/>✓ C: Hyper.hyper_complete<br/>✓ KS: Hyper.hyper_ks<br/>✓ ZK: Hyper.hyper_zk,<br/>Hyper.hyper_zk_adaptive"]:::done
    sep["lemma:ca-separation<br/>✓ Hyper.prob_sepBad_le,<br/>Hyper.separation_cases"]:::done
    red["prop:ca-reduction<br/>✓ Hyper.reduction_complete,<br/>Hyper.prob_reduction_le"]:::done
    cap["the CA protocol,<br/>one attempt<br/>(app:ca-security)<br/>✓ C: Hyper.ca_complete<br/>✓ KS: Hyper.ca_ks<br/>✓ ZK: Hyper.ca_zk_adaptive"]:::done
    nilnp["LNP22,<br/>non-interactive<br/>✓ C: LNP22.ni_complete<br/>✓ ZK: LNP22.ni_zk<br/>✓ KS: LNP22.ni_ks"]:::done
    nilu["thm:lookup<br/>(non-interactive,<br/>LNP22 as a black box)<br/>✓ C: CP.lookup_complete<br/>✓ KS: CP.lookup_ks<br/>✓ ZK: CP.lookup_zk"]:::done
    cplnp["commit-then-prove<br/>LNP22 (section:lnp22)<br/>✓ C: LNP22.cp_complete<br/>✓ KS: LNP22.cp_ks<br/>✓ ZK: LNP22.cp_zk<br/>✓ LNP22.cp_binding,<br/>LNP22.cp_hide"]:::done
    nica["thm:ca-protocol<br/>(non-interactive,<br/>LNP22 as a black box)<br/>✓ C: CP.caprot_complete<br/>✓ KS: CP.caprot_ks<br/>✓ ZK: CP.caprot_zk"]:::done
  end
  calla["CALLA is secure:<br/>thm:generic over<br/>TCom, with CALLA's arguments<br/>for R_CT and R_CA,<br/>n entries<br/>✓ Args.calla_ca_*,<br/>Args.calla_ctLNP22_*,<br/>Args.calla_ctHyperLNP22_*"]:::done
  fsr --> nilnp
  lnp --> lu
  sc --> lu
  lu --> cap
  sep --> cap
  red --> cap
  lnp --> nilnp
  fsr --> cplnp
  lnp --> cplnp
  lu --> nilu
  sc --> nilu
  cap --> nica
  sc --> nica
  tbind --> calla
  thide --> calla
  generic --> calla
  comp --> calla
  ctarith --> calla
  ctlu --> calla
  caarith --> calla
  nilnp --> calla
  nilu --> calla
  cplnp --> calla
  nica --> calla
  style COM fill:none,stroke:#868e96
  style GEN fill:none,stroke:#868e96
  style ARITH fill:none,stroke:#868e96
  style PS fill:none,stroke:#868e96
```

## Results

Each security statement bounds the adversary's advantage by the advantages of explicitly
constructed reductions. None of them assumes a bound for all adversaries, which would make the
statement vacuous for a computationally sound argument.

| Paper | Lean | Statement |
|---|---|---|
| `thm:generic`, correctness | `correctness`, `generic_correctness` | `Pr[Correct_Π(pp) = 0] ≤ ε_c` for every `pp` in the support of `Setup`, honest inputs, and valid, balanced values |
| `thm:generic`, soundness | `soundness_bound`, `generic_soundness` | `Adv^Sound_{𝒜,soundExt 𝓔} ≤ ksAdv 𝓔 (proverOf 𝒜) + Adv^Bind_{bindRed 𝓔 𝒜}` |
| `thm:generic`, confidentiality | `conf_bound`, `generic_confidentiality` | `Adv^Conf_𝒜 ≤ 2·(Adv^ZK_{zkRed 𝒜} + ν·Adv^Hide_{hideRed 𝒜})` |
| "makes at most `Q` queries" | `proverOf_queryBound`, `zkRed_queryBound` (`zkRed_choose_queryBound` for the first phase alone) | `𝒫*` and 𝓑₁ make at most as many `H`-queries as `𝒜` |
| legality of 𝓑₂ | `hideRed_valid` | if `v⋆` is valid, 𝓑₂ submits only valid values (in `ℳ` under `hM`) |
| `lemma:arith-composition` | `compose_complete`, `compose_ks`, `compose_zk` | the same completeness error; `ksAdv` reduces through `lift`; equal ZK advantage |
| binding of the Ajtai commitment | `LNP22.ajtai_binding` | for every binding adversary `𝓑` against the Ajtai commitment (messages in `(S_δ^∞)^n`, general randomness in `(S_η̄^∞)^μ`): `Adv^Bind_𝓑 ≤ Adv^MSIS_{ajtaiRed 𝓑}` for `MSIS_{q, n+μ, κ, 2max(δ, η̄)}`, for `η ≤ η̄` |
| `prop:tcom` | `TCom.probEvent_not_injOn_le`, `TCom.bindAdv_le` | a uniform `V` is injective on the binary inputs that vanish outside `k` positions except with probability `≤ 3^k q^{-h}`; `Adv^Bind ≤ 3^{a+n} q^{-h}` for every adversary, if the encoding is injective on `ℳ` |
| `prop:tcom` | `TCom.hideAdv_eq_two_mul_knapAdv` | `Adv^Hide = 2·Adv^Knap` for the reduction `knapRed`, an equality |
| `prop:tcom` | `TCom.knapAdv_le_lweAdv`, `TCom.dualLoss_le` | `Adv^Knap ≤ Adv^LWE_{dualRed} + 2(δ_A + δ_V)` (Micciancio–Mol duality) and `δ_A + δ_V ≤ q^{-h}` for a prime `q ≥ 3` and `n ≥ 2h` |
| both together | `TCom.hideAdv_le_lweAdv` | `Adv^Hide ≤ 2·Adv^LWE + 4q^{-h}` |
| `thm:generic` over `TCom` | `TCom.tcom_correctness`, `tcom_soundness`, `tcom_confidentiality` | the generic theorem with `TCom` as the commitment: the binding term is `3^{L+ℓ+n} q^{-h}` and the hiding term `2·Adv^LWE + 4q^{-h}` |
| `thm:generic` over `TCom`, for arguments whose honest prover and simulator read coin tapes | `TCom.tcom_correctnessT`, `tcom_soundnessT`, `tcom_confidentialityT` | the same bounds; the hiding term is `E_s[2·Adv^LWE + 4q^{-h}]`, an average over the simulator's tape of the LWE advantages of explicit reductions, one per tape |
| arithmetization of `R_CT` without lookups | `Arith.ctArith` | `(map, wit, lift)` is an arithmetization of `R_CT` (`TCom`, at most `ν` entries) into `(R'_CT(1), R'_CT(γ))`, for `γ ≥ 1`, `L ≤ d`, `m ≥ 1`, `q > γ²νmd + γνmd`, `q > 3γν√L + ν` |
| `thm:ct-lookup-arithmetization` | `Arith.ctLUArith` | the same into `R^LU_CT`, for `β = 2^ℓ`, `ℓ ≥ 1`, `ℓ ∣ L`, `ℓ ∣ d`, `L ≤ d`, `q > 2νβ²` |
| `R'_CT(γ)` as constraints of `R_LNP22` | `Arith.rel_ctStmt_iff`, `ctLNP22Arith`, `ctToLNP22` | for a CT statement with exactly `n ≤ ν` entries, `R_LNP22(γ)` on its LNP22 statement `ctStmt` is `R'_CT(γ)` on the laid-out witness; composed with `ctArith`, an arithmetization of `R_CT` (exactly `n` entries) into `(R_LNP22(1), R_LNP22(γ))`, i.e. `LNP22.Rel` on `LNP22.Stmt` |
| `thm:ca-arithmetization` | `Arith.caArith` | an arithmetization of `R_CA` into `R^LU_CA`, with the balance of every asset, for the same conditions and `d ∣ 256` |
| LNP22 completeness (algebraic part of `thm:lnp22`) | `LNP22.eqChecks_prove`, `LNP22.verify_prove_iff`, `verify_prove_iff_Rq` | for every witness satisfying the exact constraints, all prover values with `ct(p_i) = 0` and all challenges with `c* = c`, the honest transcript passes the three equality checks, so the verifier accepts it iff the norm checks pass |
| LNP22 knowledge soundness, LNP22-specific part (`thm:lnp22`) | `LNP22.Tree.rel_or_msis`, `LNP22.prob_ψBad_le`, `prob_ϑBad_le`, `prob_RBad_le` | from two accepting trees with the same `t_A`: a witness of `R_LNP22(γ)` outside three bad sets of challenges, or a nonzero short kernel vector of `[A ‖ A_ρ]`; the bad sets have probabilities `q^{-k}`, `B/#R` (for a ring with at most `B` solutions of `x a = b`, `a ≠ 0`; `q^{-d/2}` for `R_q`, not instantiated) and `K·ε` (for `R_i` satisfying the projection lemma with error `ε`, a hypothesis) |
| LNP22 knowledge soundness, one attempt (`thm:lnp22`) | `LNP22.lnp22_ks`, `lnp22_ks_real` | an explicit rewinding extractor: a prover accepted with probability `ε_acc` yields a witness of `R_LNP22(γ)` with probability at least `ε_acc − 2/#C − (K·ε_proj + q^{-k} + B/#R) − Adv^MSIS(msisRed₁) − 2√Adv^MSIS(msisRed₂)` |
| LNP22 zero-knowledge, one attempt, adaptive (`thm:lnp22`, with the statement and the witness chosen after `M`, as by the adversary of `def:zero-knowledge`) | `LNP22.attempt_zk_adaptive` | the statement (`A`, `f`, `F`) and the witness may depend on the rows `M`, and some outcomes run no attempt: `TV(Real, Sim) ≤ Σ_i ε_i + ε_RS + Adv^MLWE + ε_B` for one explicit `MLWE` adversary; the simulated attempt (`simAtt`) uses no witness, and the outcome is the adversary's own draw |
| HyperLNP22 knowledge soundness, one attempt (`app:lookup-ks`) | `Hyper.hyper_ks`, `hyper_ks_real` | the same extractor for HyperLNP22: a witness of `R_LU(γ)` with probability at least `ε_acc − 2/#C − (K·ε_proj + q^{-k} + B/#R) − (μ#𝒯 + 3μ + 3)/#𝔽 − Adv^MSIS(hyperRed₁) − 2√Adv^MSIS(hyperRed₂)`, where `(μ#𝒯 + 3μ + 3)/#𝔽` is the error the paper states on top of LNP22's |
| HyperLNP22 zero-knowledge, one attempt (`app:lookup-zk`) | `Hyper.hyper_zk` | non-abort honest-verifier: `TV(Real, Sim) ≤ Σ_i ε_i + ε_RS + Adv^MLWE + ε_B + (μ − κ)/#𝔽 + 2q^{k−2}/q^κ` for one explicit `MLWE` adversary; the simulator uses no witness |
| HyperLNP22 zero-knowledge, one attempt, adaptive (`app:lookup-zk`) | `Hyper.hyper_zk_adaptive` | the statement and the witness are chosen after the rows `M`, and the lookup challenges are a function of a seed (the hash answers, in the non-interactive argument): `TV ≤ Σ_i ε_i + ε_RS + Adv^MLWE + ε_B + Pr_seed[ζ not good]`, for statements whose `R_LNP22` part fits `st₀` (`Fits`); the bad `ζ` give `(μ − κ)/#𝔽 + 2q^{k−2}/q^κ` when `ζ` is uniform |
| CA protocol knowledge soundness, one attempt, interactive (`app:ca-security`) | `Hyper.ca_ks`, `ca_ks_real` | the same extractor for the CA protocol with `(ψ, θ, τ)` a public-coin challenge after `t_A`: a witness of `R^LU_CA` with probability at least `ε_acc − 2/#C − (q^{-k} + B/#R_q) − (2n + L' − 3)/#𝔽 − (μ#𝒯 + 3μ + 3)/#𝔽 − (μ' + 1)/#𝔽 − Adv^MSIS(caRed₁) − 2√Adv^MSIS(caRed₂)`, the terms of `thm:ca-protocol` for one hash query |
| zero-knowledge of one CA attempt (`app:ca-security`, non-abort honest-verifier, adaptive) | `Hyper.ca_zk_adaptive` | under `MLWE`, when the parameters, the statement and the witness depend on the rows `M` and the CA challenges are a function of a seed (as in the non-interactive argument): `LNP22.attempt_zk_adaptive`'s bound at `x_0''` (`ε_RS + Adv^MLWE + ε_B`, no norm constraints) plus `Pr[¬Good ζ]` for the masked evaluations and `n/#𝔽` for an undefined weight, when round 0's answer has `preP`'s law; the simulator draws `v` and `v_η` uniformly and simulates the sum-check from `Q_CA(ζ)`, and reads no witness |
| completeness of Fiat–Shamir with `T` restarts (`app:def-nizk`) | `FS.fs_complete` | for a staged public-coin protocol with aborts: `CompletenessError ≤ a^T + T·δ + C(T,2)·γ`, with `a` the abort probability and `δ` the probability of an accepted transcript failing the check, both with fresh answers, and `γ` the guessing probability of an attempt's first message |
| zero-knowledge of Fiat–Shamir with `T` restarts (`app:def-nizk`, `def:zero-knowledge`) | `FS.fs_zk` | for an adversary with at most `Q₁` and `Q₂` queries to `H` in its two phases: `Adv^ZK ≤ (T·Q₁ + C(T,2) + T·Q₂)·γ + Σ_{k<T} hvzkAdv`, with `γ` the guessing probability of an attempt's first message and the HVZK advantages of `T` explicit distinguishers (`FSProt.hybD`); the simulator `fsSim` programs `H` at the first accepted simulated transcript and never gives up |
| knowledge soundness of Fiat–Shamir (`app:def-nizk`, `def:knowledge-soundness`) | `FS.fs_ks_real` | for the chained transform of a staged protocol with a knowledge record (`FS.KSRec`: the last round's tree gives a solution or an opening; two openings at one first message give a solution; an opening with no bad earlier answer gives a witness), the replay extractor `FS.fsExt` has, against a prover with at most `Q` queries to `H` whose statements satisfy the record's `Good` on `Setup`'s support (for LNP22, `st₀` with the public key), and `Q' = Q + r`, `ksAdvT ≤ r/#Y + Q'·2/#C + Q'·ε + Adv(red₁) + √(Q'·Adv(red₂))`, with `red₁`, `red₂` explicit reductions to the record's hard problem; `FS.fs_ks` is the θ-form; the extractor runs at most `2·(Q + r)` continuations in expectation (`FS.fsExt_runs`) |
| completeness of the non-interactive LNP22 argument (`thm:lnp22`, `app:def-nizk`) | `LNP22.ni_complete` | Fiat–Shamir with `T` restarts of one attempt of `fig:lnp22`, hashing the transcript so far (`LNP22.niArg`): `CompletenessError ≤ (1 − (1 − Σ_i ε_i)·accB)^T + T·ε_c + C(T,2)·q^{−(d−1)k}`, where `1 − (1 − Σ_i ε_i)·accB` bounds an abort and `ε_c` a rejected transcript, as for one interactive attempt, and `q^{−(d−1)k}` bounds guessing the first message, from the pads; for the statements of a family that has the shape of a reference statement `st₀` on `Setup`'s support |
| knowledge soundness of non-interactive LNP22 (`app:def-nizk`, `thm:lnp22`) | `LNP22.ni_ks` | for the chained argument `LNP22.niArg` with the replay extractor and LNP22's knowledge record (`LNP22.NIKSData.record`), against a prover with at most `Q` queries to `H` whose statements are `st₀` with the public key `(A, A_ρ, B, B_p, B_Φ)` on `Setup`'s support (as the statements of `ni_complete` and `ni_zk` are, `LNP22.stOf_stAd_eq_stK`), when `Setup` draws `[A ‖ A_ρ]` uniformly first: `ksAdvT ≤ 4/#Y + (Q + 4)·2/#C + (Q + 4)·max(K·ε, q^{−k}, B/#R) + Adv^MSIS(B₁) + √((Q + 4)·Adv^MSIS(B₂))`, with explicit MSIS adversaries `B₁`, `B₂` |
| zero-knowledge of the non-interactive LNP22 argument (`thm:lnp22`, `app:def-nizk`, `def:zero-knowledge`) | `LNP22.ni_zk` | with the simulator `LNP22.niSim` (no witness, no public parameters), for an adversary with at most `Q₁` and `Q₂` queries to `H` in its two phases: `Adv^ZK ≤ (T·Q₁ + C(T,2) + T·Q₂)·q^{−(d−1)k} + T·(Σ_i ε_i + ε_RS + ε_B) + Σ_{j<T} Adv^MLWE(niRed j)`, for `T` explicit `MLWE` adversaries; `Setup` draws the rows `M = [A_ρ; B; B_p; B_Φ]` uniformly first, and the family's statements have the shape of `st₀` with the rows `M` |
| argument for `R_CT` from LNP22 (`lemma:arith-composition`), for transactions of exactly `n ≤ ν` entries | `Args.ctLNP22_complete`, `Args.ctLNP22_zk`, `Args.ctLNP22_ks` | `Args.ctLNP22Arg`, the non-interactive LNP22 argument composed with `ctToLNP22`, on CALLA's `Setup` `Args.ctSetup` (`V` and the LNP22 key uniform): `ni_complete`'s completeness error; `ni_zk`'s bound for `mapZK`'s adversary, with the simulator `niSim` at `ctMap`; `ni_ks`'s bound for `mapProver`'s prover and the extractor `liftExt`, with the MSIS adversaries on the `Setup` with `[A ‖ A_ρ]` first (knowledge soundness for prime `q`, as `ni_ks`). The `Setup`'s laws, the statements' shape and `hT` are proved, and the pads' laws follow from the parameter choice `hpadD : pa.padD = padD0`; LNP22's instantiation stays explicit: the decoder's laws, the challenges' `ShortMul η_c` with `η_c·√(νL + νmd + ν²L) ≤ T_z`, the numeric conditions, `hpadD`, and parameters built for CT statements (`hst₀`) |
| the argument for `R_CT` from the lookup argument (`subsec:ct-circuits`, `thm:lookup`, `lemma:arith-composition`), for transactions of exactly `n ≤ ν` entries | `Args.ctHyperLNP22_complete`, `Args.ctHyperLNP22_zk`, `Args.ctHyperLNP22_zk_mlwe`, `Args.ctHyperLNP22_ks` | `Args.ctHyperLNP22Arg`, the lookup argument `CP.luArg` over the commit-then-prove LNP22 `LNP22.cpArg` (`Args.ctHyperLNP22CP`, under the key `pp'`), composed with `ctToHyper` (with `pp'` added to the parameters, `Args.ctToH`), on CALLA's `Setup` `Args.ctHSetup` (`V`, `pp'` and `abd` uniform): completeness on average over `Setup` with `LNP22.cp_complete`'s error `(1 − accB)^T + T·ε_c + C(T,2)·collY` (`CP.lookup_complete`); the knowledge error `LNP22.cp_ks`'s bound for the lookup's inner prover plus `(Q + 1)·ε_LU + Adv^MSIS(CP.luBind)` (`CP.lookup_ks`), for `mapProver`'s prover and the extractor `liftExt` of `CP.luExt` around `LNP22.cpExt`, with the MSIS adversaries on the `Setup` with `pp'`'s `[A ‖ A_ρ]` first; the simulation advantage in `thm:lookup`'s form, `Adv_LNP22 + Adv_MLWE + ε_mask + Q₁/#𝔽` (`Args.ctHyperLNP22_zk`, by `CP.lookup_zk`: `Args.ctHyperLNP22AdvLNP22` is LNP22's simulation advantage against `Args.ctHyperLNP22ZKRed`, `Args.ctHyperLNP22AdvMLWE` the hiding of `cm` against `Args.ctHyperLNP22HideRed`), with the simulator `CP.luSim` around `LNP22.cpSim` at `ctHMap`; under `MLWE` (`Args.ctHyperLNP22_zk_mlwe`), `Adv_LNP22` is at most `LNP22.cp_zk`'s `Q₁·q^{−(d−1)k} + C(T,2)·collY + T·Q₂·gmax + T·ε_RS` plus two knapsack steps (`Args.ctHyperLNP22AdvLNP22_le`) and `Adv_MLWE` at most `Adv^MLWE + ε_B` (`Args.ctHyperLNP22AdvMLWE_le`), each knapsack step being `Adv^MLWE + ε_B`. CALLA's side is proved: the `Setup`'s two splits, the pinned statements `x_0'` on its support (`Args.ctHyperLNP22Pinned`, so LNP22's honest triples contain the lookup's, `Args.ctHyperLNP22Rh`), `T_z` from short witnesses (`Args.ctHT`), the query bounds of LNP22's adversary, and the pads' laws from `hpadD`; the instantiation stays explicit: LNP22's decoder (`hch`, `hTρ`, `hpadD`), the challenges' `ShortMul η_c` with `η_c·(2^ℓ − 1)·√(mW·d) ≤ T_z`, the table (`htab`), `hα₀`, `ν ≥ 1` (which gives `2 ≠ 0` in `𝔽`), for knowledge soundness `Args.CTHyperLNP22Knowledge` (LNP22's challenge set, `B`, the decoders' laws, `μ ≥ 1`, LNP22's slack `γ`), and for zero-knowledge `hζU` and `#𝔽 ≤ #R_q^κ` |
| the argument for `R_CA` (`app:ca-security`, `thm:ca-protocol`, `lemma:arith-composition`), for transactions of exactly `n ≤ ν` entries | `Args.ca_arg_complete`, `Args.ca_arg_zk`, `Args.ca_arg_zk_mlwe`, `Args.ca_arg_ks` | `Args.caArg`, the CA argument `CP.caArg` over the commit-then-prove LNP22 `LNP22.cpArg` (`Args.caCP`, under the key `pp''`; `Args.caProt`), composed with `caArith` (`Args.caToNI`: `map` is the identity), on CALLA's `Setup` `Args.caSetup` (`V`, `pp''` and `abd` uniform): completeness on average over `Setup` with `LNP22.cp_complete`'s error plus `n/#𝔽` (`CP.caprot_complete`); the knowledge error `LNP22.cp_ks`'s bound for the CA argument's inner prover plus `(Q + 1)·(ε_CA + ε_LU + (μ'+1)/#𝔽)` and the two binding reductions `CP.caBindA`, `CP.caBindAB` (`CP.caprot_ks`), for `mapProver`'s prover and the extractor `liftExt` of `CP.caExt` around `LNP22.cpExt`; the simulation advantage in `thm:ca-protocol`'s form, `Adv_LNP22 + 2·Adv_MLWE + ε_mask + (2n + 3Q₁)/#𝔽` (`Args.ca_arg_zk`, by `CP.caprot_zk`: `Args.caAdvLNP22`, `Args.caAdvMLWE₁`, `Args.caAdvMLWE₂`), with the simulator `CP.caSim` around `LNP22.cpSim`; under `MLWE` (`Args.ca_arg_zk_mlwe`), `Adv_LNP22` is at most `LNP22.cp_zk`'s bound (`Args.caAdvLNP22_le`) and each `Adv_MLWE` at most `Adv^MLWE + ε_B` (`Args.caAdvMLWE_le`). CALLA's side is proved: the `Setup`'s two splits, the pinned statements `x_0''` on its support (`Args.caPinned`, so LNP22's honest triples contain the CA argument's, `Args.caRh`), `T_z` from short witnesses (`Args.caT`: every coefficient of an honest witness is a digit of the table or `0`), the query bounds of LNP22's adversary, and the pads' laws from `hpadD`; the instantiation stays explicit: the CA layout (`CALayout`: the shape `S`, `hL'`, `hpre`), LNP22's decoder (`hch`, `hTρ`, `hpadD`), the challenges' `ShortMul η_c` with `η_c·(2^ℓ − 1)·√(mWCA·d) ≤ T_z`, `hα₀`, `ν ≥ 1`, for knowledge soundness `Args.CAKnowledge` (LNP22's challenge set, `B`, the decoders' laws, `n ≤ ν`, `μ' + μ'' ≥ 1`), and for zero-knowledge `hζU` and `#𝔽 ≤ #R_q^κA` |
| **CALLA is secure** (`thm:generic` over `TCom` with CALLA's arguments), for transactions of `n` entries, for every `n` | `Args.calla_ca_correctness`, `Args.calla_ca_soundness`, `Args.calla_ca_confidentiality`; the same for `calla_ctLNP22_*` (`R_CT` from LNP22) and `calla_ctHyperLNP22_*` (`R_CT` from the lookup argument) | each argument at exactly `n` entries, on its `Setup` with its commitment (`caCom`, `ctCom`, which are TCom on the columns of `V` they use): correctness for `n` entries with the argument's completeness error (for `calla_ctHyperLNP22_correctness` and `calla_ca_correctness` on average over `Setup`, with the transaction chosen after `pp` without queries to `H`: `CorrectnessErrorAvgAt`); soundness against every adversary with its knowledge error against `proverOf 𝒜` plus one binding term, `≤ 3^{a+m·d}/q^h`; confidentiality for transactions of `n` entries, `2·(Adv^ZK + n·E_s[2·Adv^LWE + 4/q^h])`, with its zero-knowledge bound against `zkRed` (for `R_CT` from the lookup argument and `R_CA` in the paper's form, with `Adv_LNP22` and `Adv_MLWE` as named terms; `calla_ctHyperLNP22_confidentiality_mlwe` and `calla_ca_confidentiality_mlwe` bound them under `MLWE`). Here `a = L + 256` for CA and `a = L` for CT. The hypotheses left are the arguments' instantiation (GRAPH's ◇ nodes) and a prime `q`; confidentiality also takes `2h ≤ m·d`, and for `R_CT` from LNP22 `q ≥ 3` (the others derive it from `2n·4^ℓ < q`) |
| hypotheses can be met | `Toy.toy_complete`, `toy_ks`, `toy_bind`, `toy_soundness` | completeness, knowledge soundness and binding hold for a commitment `Com(m; ρ) = m` with a proof that is the witness; this toy is neither hiding nor zero-knowledge |

The `generic_*` corollaries state the theorem for `argCA`, the argument for `R_CA` with honest
pairs `R_CA^χ`. The main theorems take any argument with `R_CA^χ ⊆ R°` (`hRh`) or `R ⊆ R_CA`
(`hR`). Correctness and confidentiality also assume `hM`: the commitment's message space `ℳ`
contains the valid values. Confidentiality additionally assumes that `v⋆` is valid.

Lean's `RCA` requires each opening's value to lie in `ℳ`. In `sec:definitions` this is implicit in
`Com(uᵢ, idᵢ; ρᵢ)` being defined only on `ℳ`. `thm:generic` assumes `hM` (its commitment's
message space contains all valid values): `Spend` commits to the valid output values, and 𝓑₂ commits
to `v⋆`. For `TCom`, `hM` holds by construction (`TCom.valCommitment_hM`).

## Layout

`CALLA/` has one folder per layer, each building on the ones before it:

| Folder | Contents |
|---|---|
| `Core/` | the random oracle model, commitments, arguments, the scheme and its games, arithmetization and composition, tools for games |
| `Security/` | correctness, soundness, confidentiality (with its hybrids), `thm:generic`, a toy instance |
| `TCom/` | the truncated commitment: binding, hiding, the instance |
| `LNP22/` | the LNP22 proof system: ring, statement, protocol, completeness, extraction, discrete Gaussians, rejection sampling, one attempt of the honest prover and its zero-knowledge, the step from the module knapsack game to `MLWE`, the non-interactive argument (`NI*.lean`, the Fiat–Shamir instance), and the commit-then-prove LNP22 (`CP/`) |
| `Arith/` | the arithmetizations: shared definitions, then `CT/` and `CA/` |
| `Hyper/` | HyperLNP22: the sum-check, lookups and `R_LU`, then the `CT/` and `CA/` instances |
| `FS/` | the Fiat–Shamir transform with restarts of a staged public-coin protocol with aborts |
| `CP/` | commit-then-prove arguments (LNP22 as the black box of `section:lnp22`), and the lookup and CA arguments over them |
| `Args/` | the arguments for CALLA's relations: an arithmetization composed with a non-interactive argument, on CALLA's `Setup` |

`Audit.lean` prints the axioms of the headline theorems. In the tables below, file names are
relative to `CALLA/` in the first table and to the section's folder elsewhere.

## Paper to Lean

| Paper | Lean (`CALLA/`) |
|---|---|
| random oracle `H`, coins | `Core/Oracle.lean`: `spec`, `roImpl`, `runRO`, `runRO_bind`, `runRO_pure`, `run'_runRO_bind`, `game`, `withLog` |
| `def:commitment`, `def:binding`, `def:hiding` | `Core/Commitment.lean`: `Commitment`, `ValidOpening`, `HonestOpening`, `bindAdv`, `hideAdv` |
| `def:nizk`, `def:completeness`, `def:knowledge-soundness`, `def:zero-knowledge` | `Core/Argument.lean`: `Argument`, `CompletenessError`, `Extractor`, `ksAdv`, `Simulator`, `zkAdv` |
| the same, for an honest prover and simulator that read a coin tape drawn from a `PMF` (discrete Gaussians, rejection coins) | `Core/Tape.lean`: `TArgument`, `toArg`, `ofArg`, `mixPr`, `mixPr_le_of_le`, `mixPr_pure`, `tsum_pmf_toReal`, `summable_pmf_toReal`, `summable_pmf_mul_of_le`, `summable_pmf_mul`, `mixPr_toReal`, `prob_toReal_bounds`, `boolDistAdvantage_le_one`, `mix_affine`, `TArgument.CompletenessError`, `mixPr_bind_le`, `TArgument.CompletenessErrorAvg` (`def:completeness` as the paper states it: on average over `Setup`, for a chooser of honest pairs that makes no queries to `H`), `TArgument.CompletenessError.avg` (the bound for every `pp` implies it), `ksGameT`, `ksAdvT`, `TSimulator`, `zkGameRealT`, `zkGameSimT`, `zkGameRealT_eq`, `zkGameSimT_eq`, `zkAdvT` (the distance of the two mixtures), `completenessError_ofArg`, `ksAdvT_ofArg`, `zkAdvT_ofArg` (a `ProbComp` argument is the trivial-tape case) |
| finite products of distributions, and sums against them | `Core/PMF.lean`: `map_fun_const`, `pmfPi`, `pmfPi_apply`, `pmfPi_map_eval`, `pmfPi_prod` (independence), `pmfPi_map`, `tsum_map_mul`, `tsum_bind_mul`; distances: `etvDist_bind_left_le`, `etvDist_bind_le_of_le`, `etvDist_bind_le_of_le_on`, `etvDist_bind_le_of_eq_off`, `etvDist_map_le'`, `bind_congr_support`, `etvDist_pmfPi_le`; products over a finite index and fibres: `pmfPiF`, `pmfPiF_map_eval`, `map_congr_support`, `fiberD`, `map_bind_fiberD` (disintegration), `eq_of_mem_support_fiberD`; sums and mixtures: `map_add_left_apply_le`, `map_apply_le_map_comp`, `toOuterMeasure_bind_le_of_le`, `tsum_pmf_pure_mul`, `tsum_mul_tsum_comm`, `bind_elim_le` |
| tools for comparing games; computations as `PMF`s | `Core/GameTools.lean`: `probT`, `boolOf`, `probT_none`, `probT_some`, `probT_pure`, `boolOf_true`, `boolOf_probT_true`, `boolOf_probT_pure`, `probOutput_bind_probT` (the probability of `true` after a bind, as a `PMF` expression), `probT_bind` (the law of a bind), `tsum_avg_le`, `tsum_probOutput_pure_mul`, `tsum_probOutput_bind_mul`, `tsum_probOutput_mul_le`, `tsum_probOutput_mul_le_one` |
| `lemma:arith-composition` and the scheme's argument, with a tape | `Core/Composition.lean`: `evalDist_zkGame_compose`; `Core/TapeComposition.lean`: `composeT`, `composeT_toArg`, `composeT_complete`, `composeT_completeAvg`, `composeT_ks`, `composeT_zk` (the same advantage), `argCAT`, `argCAT_toArg` |
| morphisms of commitments (binding and hiding transfer along a restriction of the parameters) | `Core/CommitMorph.lean`: `CommitMorph` (`setup` is `setup'` then an extension `ext` that `restr` undoes; `Com` agrees through a map `g` of the randomness on general openings; `g` sends `χ` to `χ'`), `bindMorph`, `hideMorph`, `bindWin_morph`, `evalDist_setup_bind`, `bindAdv_le_morph`, `evalDist_commit_morph`, `hideAdv_eq_morph` |
| `thm:generic` with tapes (correctness, soundness, confidentiality) | `Security/GenericTape.lean`: `CorrectnessErrorAt` (the correctness error as a predicate, which the CALLA theorems state), `correctnessT_on` (for transactions whose length lies in a set that the argument's honest pairs cover), `correctnessT` (every length; with `Correctness.lean`'s `correctGame_le_tsum`), `correctnessT_avg` (on average over `Setup`, for a chooser of inputs and outputs, from `CompletenessErrorAvg`), `CorrectnessErrorAvgAt` (that correctness error as a predicate, for exactly `n` entries), `correctnessT_avgAt`, `generic_correctnessT`, `generic_soundnessT`, `soundAdv_toArg_eq`, `bindRed_toArg_eq` (the soundness game never runs the honest prover), `generic_confidentialityT`, `confAdvT`, `conf_boundT_on`: `Adv^Conf ≤ 2·(Adv^ZK_{zkRed} + ν·E_s[Adv^Hide_{hideRed s}])`, the hiding term averaged over the simulator's tape (a `ProbComp` hiding adversary cannot sample it), with the argument's honest pairs needed only for the lengths of the adversary's transactions (`zkGame_zkRed_void`; a transaction that is not valid loses the same coin, `zkVoid`, in the real and the simulated game); `conf_boundT` (every length); `Confidentiality.lean`: `hideAdv_hideRed_eq` |
| `sec:definitions` (`R_CA`, `R_CA^χ`) | `Core/Scheme.lean`: `Val`, `Valid`, `Balanced`, `RCA`, `RCAh`, `argCA` |
| `thm:generic` | `Core/Scheme.lean`: `Tx`, `stmtOf`, `spend`, `verifyTx` |
| `sec:definitions`, `def:soundness`, `def:confidentiality` | `Core/Scheme.lean`: `correctGame`, `soundGame`/`soundAdv`, `confGame`/`confAdv` |
| `fig:conf-hybrids` (`Game₀`, `Game₁`, `Game_{1,k}`, `Game₂`) | `Security/Confidentiality.lean`: `confGameWith`, `confGame1`, `hybGame`, `hybGameAll`; slots in `Security/Hybrid.lean` |
| `def:arithmetization` | `Core/Composition.lean`: `Arithmetization`, `compose`, `Arithmetization.onImage` (the target's honest pairs restricted to the image of `map`) |
| `TCom` (`def:tcom`), matrix form (`subsec:ct-circuits`) | `TCom/Basic.lean`: `bin`, `PP`, `setup`, `com`, `commitment` |
| `prop:tcom` and the remark after it | `TCom/Binding.lean`: `Supported`, `diffs`, `probEvent_not_injOn_le`, `bindAdv_le` |
| `prop:tcom` | `TCom/Hiding.lean` (`knapGame`, `knapRed`), `TCom/Duality.lean` (`lweGame`, `dualRed`, `dualLoss`) |
| `TCom` in `thm:ca-arithmetization` | `TCom/Instance.lean`: `valEnc` (bits of `u`, then of `id`), `valCommitment` |

## Modelling choices

- **Honest coin tapes** (`Core/Tape.lean`). `ProbComp` computations are finitely supported with
  rational probabilities, so they cannot sample discrete Gaussians or rejection coins with real
  biases.
  - The honest prover and the simulator read a tape drawn from a `PMF`. One tape per game is
    enough, since each game runs the honest prover or the simulator once. Adversaries stay
    `ProbComp`.
  - The tape law reads neither the public parameters nor the statement nor the witness.
  - For LNP22 (`LNP22/NIProt.lean`, [LNP22, non-interactive](#lnp22-non-interactive)):
    - the Gaussian widths are fixed constants, the same for every output of `Setup`;
    - the tape holds a rejection coin for every offset in a bounded box, and the prover reads the
      one at its offset.
  - Zero-knowledge is the distance of the two mixtures (real proofs over the prover's tape,
    simulated proofs over the simulator's tape).
  - The hiding term of confidentiality is averaged over the simulator's tape: a `ProbComp` hiding
    adversary cannot sample it, so each tape gives its own explicit reduction.
  - `Argument` is the case of the trivial tape (`zkAdvT_ofArg`, `completenessError_ofArg`).
- **Message space.** A commitment carries its message space `ℳ`. Valid and honest openings
  require `m ∈ ℳ`, and the hiding game returns `false` on messages outside `ℳ`. Without `ℳ`,
  a commitment that reduces amounts modulo `q` would have openings `(u, ρ)` and `(u + q, ρ)`, so
  binding and soundness could not hold for any real instance.
- **Random oracle.** It is lazily sampled. Coin flips pass straight through, and only `H` is
  cached (`unifFwdImpl + randomOracle`).
- **Setup.** One shared `Setup` serves the commitment, the argument and `Π`.
- **Extractor.** It receives the prover, the statement and proof, and the query log of the
  prover's run (coins and `H` answers). This is the access forking needs, which the paper leaves
  implicit. The soundness extractor has the same access. The types do not force black-box use or
  bound the extractor's running time. Like running times, these are side conditions on the
  extractor for which a knowledge error is assumed. `soundness_bound` holds for every extractor,
  and the soundness extractor uses it only through `proverOf 𝒜`.
- **Simulator.** It runs in the game monad, so it can read and program the random oracle's
  cache.
- **ZK game.** It returns `false` when the submitted pair is not honest.
- **Advantages.** Hiding, ZK and confidentiality advantages are `|Pr₀ − Pr₁|`.
- **Confidentiality adversary.** It outputs the values of the two transactions in pairs, so both
  have the same shape. Both transactions must be balanced (the paper's fixed `fig:ca-conf-game`).
  `ν` bounds the total length of the pair lists over every output 𝒜's first phase can produce.
- **Composition, zero-knowledge.** The ZK game returns `false` on a pair outside `R°`. So the
  adversary `mapZK` against the arithmetized argument decides `R°` (classically, here) to answer
  `false` on such pairs; `lemma:arith-composition` counts that decision in its running time.
- **`TCom` at the matrix level.** `TCom(x, ρ) = V_X x + V_ρ ρ` over `ℤ_q`, as in
  `subsec:ct-circuits`. The paper's ring form (`def:tcom`), `TCom(x) = ct(V* x)` on all of `R_q^N`, is
  `Arith.tcom` (`Arith.tcom_eq_ct`), and on honest inputs it is this one (`Arith.ctCom_agree`,
  `Arith.caCom_agree`; see [Arithmetization](#arithmetization)). Only the coefficients that may be
  nonzero are columns of `V` (`k = L + ℓ + md` of them for a value), so `V` has `a + n` columns
  where the paper has `Nd`. The other columns are uniform, independent, and multiply coefficients
  that are zero for every message in `ℳ`, so an adversary that sees them is one that samples them
  itself; `Args/Bridge.lean` proves this for CALLA's `Setup`s.
- **`TCom` openings and setup.** Every binary randomness is a general one (`χ̄ = supp χ`, as in the
  confidential transaction arithmetization of `subsec:ct-circuits`). The setup samples `V`
  uniformly and independently of the argument's own parameters.
- **`TCom` hiding.** The duality reduction samples `G` uniformly among the rank-`h` matrices with
  `G A = 0` (for a full-rank `A`, a basis of the left kernel times a uniform invertible matrix;
  otherwise, by rejection). Computing it, and deciding `ℳ` in `knapRed`, are side conditions,
  like running times. The proof bounds the loss by the two rank-deficiency probabilities,
  `< q^{-h}/(q−1)` and `< q^{h−n}/(q−1)`, which sum to at most `q^{-h}` only for `q ≥ 3`; hence
  `q ≥ 3` here and the odd prime in `prop:tcom`. (A symmetry argument shows that the `G`
  of the reduction is exactly uniform among the rank-`h` matrices, which would remove the first
  term and the condition `q ≥ 3`; it is not formalized.)
- **The paper's protocols, not the implementation's.** LNP22 is `fig:lnp22` with the rejection
  sampling of `fig:rej`, and the arithmetizations are the paper's. The implementation differs in
  ways not modelled here:
  - bimodal rejection sampling (`rem:bimodal`), with the digits committed as they are or
    complemented by a secret flag, which changes the CT and CA circuits;
  - LaZer's compression: the low bits of `t_A` are dropped, a hint recovers the high bits of `w`,
    and the part of `z₂` at the identity block is not sent.

  Its (31, 10) challenge set is no longer a difference: `app:lnp22` takes any set of short
  challenges with `c* = c` and `#𝒞 ≥ 2^128`, and Lean keeps their algebra as hypotheses (node
  "challenges in `R_q`" of the graph). Its widths are sized for bimodal rejection, so the theorems, which use `fig:rej`, do not cover
  its parameter sets as they stand.
- **Not modelled.** Running time, expected running time and the asymptotic "in particular"
  clause are not formalized, nor is the cap on restarts: the paper's CA prover restarts until the
  weights are defined, Lean's gives up after `T` restarts, and its completeness error charges the
  first attempt only (`n/#𝔽` in `CP.caprot_complete`). The extractors' expected number of prover runs is proved
  (`LNP22.findTreeRuns_expect_le`; for Fiat–Shamir, `FS.fsExt_runs`: at most `2·(Q + r)`
  continuations, linear in `Q`). Query bounds are proved for `proverOf` and `zkRed`, not for the
  reductions of the composition lemma.

## LNP22 (algebraic layer)

The proving system of `app:lnp22`, with the norm constraints that only the plain-LNP22 mode needs, and the
algebraic part of the completeness claim of `thm:lnp22`: the honest transcript passes every
equality check of the verifier, so it is accepted exactly when the norm checks pass. The
probabilistic half (the norm checks pass, and an attempt does not abort) and the zero-knowledge of
one attempt are in [LNP22: Gaussians, rejection sampling, completeness,
zero-knowledge](#lnp22-gaussians-rejection-sampling-completeness-zero-knowledge). The paper states
`thm:lnp22` without proof. For knowledge soundness, see the next section.

| Paper | Lean (`CALLA/LNP22/`) |
|---|---|
| `R_q`, conjugation `*`, `ct`, `coef`, `ct(f* g) = ⟨coef f, coef g⟩` | `Ring.lean`: `CTRing`; `Negacyclic.lean`: `Rq`, `negacyclic` (the instance for `ℤ_q[X]/(X^d+1)`) |
| `𝓕`, extended witness `w = (x, x*, m, m*)` | `Scheme.lean`: `Quad`, `qeval`, `qveval`, `qveval_affine`, `ext`, `extU`, `liftU` |
| ABDLOP (`def:abdlop`), `R_LNP22(γ)` | `Scheme.lean`: `PP`, `com`, `Stmt`, `Rel`, `ExactRel`, `Rel.of_one` (`R_LNP22(1) ⊆ R_LNP22(γ)` for `γ ≥ 1`) |
| Fig. `fig:lnp22`: rounds, norm functions, batching, `Φ` | `Protocol.lean`: `msg1`–`msg5`, `normFun`, `Fall`, `phiData`, `prove` |
| the verifier of Fig. `fig:lnp22` | `Protocol.lean`: `eqChecks`, `normsOK`, `verify` |
| completeness (algebraic part of `thm:lnp22`) | `Completeness.lean`: `ct_msg3_eq_zero`, `linear_check`, `quadratic_check`, `eqChecks_prove`, `verify_prove_iff`, `verify_prove_iff_Rq` |

Modelling choices:

- **Ring.** The protocol is stated over any ring with the conjugation, `coef` and
  `ct(f* g) = ⟨coef f, coef g⟩` (`CTRing`, passed explicitly; `coef 1 = e₀` follows); `negacyclic`
  proves these for `ℤ_q[X]/(X^d+1)`, `q > 1`.
- **Extended witness.** Ordered `((x, x*, m_u, m_u*), (m_y, m_y*))`, the paper's `(x, x*, m, m*)` up
  to the order of coordinates. The long message is split into the user part `m_u` and the block
  `m_y` that holds the norm masks `y_i` ("at public positions of `m`, on which the `f_i` and `F_i`
  do not depend"), placed by an injective map `Fin K × Fin 256 ↪ Fin s × Fin d` (other coefficients
  of `m_y` are `0`); user constraints are functions of the user block, so placing the masks cannot
  break them. So the paper's `n` is Lean's `n + s`, and `w` has `2(m + n + s)` entries.
- **`cm` is the first message,** as in `R_LNP22` (`section:lnp22`) and Fig. `fig:lnp22`: the
  statement is the public parameters and the constraints (`Stmt`), and `R_LNP22(γ)` is stated on
  `(x, m_u)`. The ledger commitments of a transaction are public constants of the constraints, not
  `cm`.
- **Rounds.** Each prover round takes only the challenges sent before it (`msg2` the `R_i`, `msg3`
  also `ψ`, `msg4` also `ϑ`, `msg5` only `c`). Rejection sampling is modelled by the transcript of
  the accepted attempt; the norm masks `y_i, z_i` are integer vectors, coefficients are lifted to
  `(-q/2, q/2]`.
- **Hypotheses of completeness.** The exact constraints (`f_i(w) = 0`, `ct(F_i(w)) = 0`), pads with
  `ct(p_i) = 0`, and a challenge with `c* = c`; nothing else.

## LNP22 knowledge soundness (extraction from trees)

The LNP22-specific premises of the knowledge-soundness claim of `thm:lnp22`, for the
interactive protocol: what three accepting transcripts give, the bad challenges and their
probabilities, and the MSIS solutions with their norms. The generic steps, the rewinding extractor
that finds such trees (as in Attema–Cramer–Kohl, CRYPTO 2021) and one bound over all challenges, are
in [LNP22 knowledge soundness: the extractor](#lnp22-knowledge-soundness-the-extractor). The
Fiat–Shamir transform is defined generically in `FS/`, with its completeness and zero-knowledge, and
instantiated for LNP22 ([LNP22, non-interactive](#lnp22-non-interactive)), and so is its knowledge
soundness (in the multi-round analysis of Attema–Fehr–Klooß, TCC 2022). The paper states
`thm:lnp22` after LNP22, without proof.

| Step | Lean (`CALLA/LNP22/`) | Statement |
|---|---|---|
| three transcripts | `Extraction.lean`: `Tree`, `opening_eq`, `ker_mem`, `phi_eq_zero_of_ker` | three accepting transcripts with the same messages up to `c`, `c_i* = c_i` and invertible differences: `t_A = A x̄ + A_ρ ρ̄`; `ker = (c₁-c₀)(z₂-z₀) - (c₂-c₀)(z₁-z₀)` is in the kernel of `[A ‖ A_ρ]`; if it is zero, `Φ(w̄, p̄) = 0` (`vandermonde3`) |
| uniqueness | `Soundness.lean`: `diffKer_mem`, `extracted_eq` | the tree's opening equals an opening `O` of `t_A` fixed earlier, unless the kernel vector `diffKer` is nonzero |
| bad sets | `Soundness.lean`: `RBad`, `ψBad`, `ϑBad`, `rel_of_tree` | outside the three bad sets, `O` is a witness of `R_LNP22(γ)` |
| probabilities | `Probability.lean`: `prob_ψBad_le`, `prob_ϑBad_le`, `prob_RBad_le` | `≤ q^{-k}` over a uniform `ψ` (proved, `q` prime); `≤ B/#R` over a uniform `ϑ`; `≤ K ε` over any sampler of the `R_i` whose marginals satisfy `Projection` (union bound) |
| MSIS | `MSIS.lean`: `ker2_eq`, `ker2_mem`, `cnorm_ker_le`, `cnorm_ker2_le` | both kernel vectors have norms at most `4ησ√(2md)` and `4ησ_ρ√(2rd)` |
| summary | `MSIS.lean`: `rel_or_msis` | two accepting trees with the same `t_A`: a witness of `R_LNP22(γ)` outside the bad sets, or a nonzero short kernel vector |

Assumptions, as explicit hypotheses of the theorems that use them:

- **Challenges.** `c* = c` (part of the definition of the challenge set), invertible
  differences (`IsUnit`; for `ℤ_q[X]/(X^d+1)`, `q ≡ 5 (mod 8)`, by Lyubashevsky–Seiler), and
  `‖(c - c') v‖ ≤ η ‖v‖` (`ShortMul`; holds with `η = ‖c - c'‖₁`). None is proved here for
  `ℤ_q[X]/(X^d+1)`. The probability bounds are instantiated at `Rq` in `ca_ks`, which builds the
  sampling instance with `SampleableType.ofFintype`; `lnp22_ks` and `hyper_ks`, generic in `R`,
  take one as a hypothesis.
- **Batching over `R`.** `x a = b` has at most `B` solutions `x` for every `a ≠ 0`. For
  `ℤ_q[X]/(X^d+1)` with `q ≡ 5 (mod 8)`, a product of two fields of size `q^{d/2}`, `B = q^{d/2}`
  and `B/|R| = q^{-d/2}`; not proved here.
- **Projection lemma** (`Projection`). It is LNP22's Lemma 2.9; LNP22's proof of it rests on the
  heuristic of its Lemma 2.8. It is for approximate range proofs, which the paper omits and only
  the plain-LNP22 mode needs. Lean assumes it as stated, with error `ε` (`2^{-128}` in LNP22), for
  each marginal `R_i` of the verifier's sampler. `prob_RBad_le` takes `2σ_i√(512/26) ≤ γ B_i` and
  `γ B_i < q/(41 m_i d)`, strict where LNP22 has `≤`: the verifier accepts
  `‖z_i‖ = σ_i√512`, which the lemma's `<` does not cover at `b = γ B_i`, so the lemma is applied
  at `b = min(‖Π_i x°‖, q/(41 m_i d))`.

Modelling choices:

- **The opening is fixed by a first tree.** A tree's opening depends on its last responses,
  which come after every other challenge, so a bad set cannot be measured on it. The bad sets are
  evaluated on the opening `O` of a first tree `T'` with the same `t_A`; a second tree's opening
  equals `O` unless `ker2 = (c'₁-c'₀)·diffKer` is a nonzero MSIS solution (LNP22's uniqueness
  argument). Each bad set depends only on `O` and on messages and challenges sent before its own
  challenge: `R` on `t_B`; `ψ` also on `t_p`, the `R_i` and the `z_i`; `ϑ` also on `ψ` and `p̂`.
  The probability bounds need `O` itself to be independent of the tree's challenges.
  `rel_or_msis` does not express this (it also holds for `T' = T`, where the bounds do not
  apply). The extractor of the next section handles it with the most likely opening at the
  prover's coins.
- **Probabilities** are over one challenge with the bad set's data fixed: uniform `ψ` and `ϑ`,
  and the verifier's sampler of the `R_i` (only its marginals enter, through `Projection`). The
  knowledge error `2/#C + q^{-k} + q^{-d/2} + K·2^{-128}` of `prop:lnp22` is their sum
  with the special-soundness term `2/#C` for `c`, which belongs to the generic step (`lnp22_ks`,
  next section).

## LNP22 knowledge soundness: the extractor

The generic steps of knowledge soundness, for the interactive protocols: an explicit rewinding
extractor, the real efficient algorithm. In LNP22, HyperLNP22 and the CA protocol only the last
challenge `c` needs three transcripts; every earlier challenge only has to avoid a bad set.

| Step | Lean (`CALLA/LNP22/`) | Statement |
|---|---|---|
| rewinding the last round | `Rewind.lean`: `scan`, `findTree`, `mem_support_findTree`, `mem_support_findTree_prefix`, `findTree_bound`, `findTree_prefix_le` | sample the earlier challenges and `c₀`; if accepted, scan the other `c` in a uniformly random order and keep the first two accepted. The output is three distinct accepted challenges, and `ε_acc ≤ Pr[found] + 2/#C`. The prefix of a found tree is not biased upwards |
| the expected number of prover runs (ACK21) | `RewindCost.lean`: `scanStop`, `scanStop_fst`, `scanStop_snd`, `scanStop_congr`, `permPos`, `scanRuns`, `scan_eq_scanStop`, `scanRuns_eq_card`, `card_rank_lt_two_le`, `sum_rank_lt_two_eq`, `sum_scanRuns_le`, `pmfMean`, `pmfMean_map`, `pmfMean_bind`, `treeRuns`, `findTreeRuns`, `sum_treeRuns_le`, `findTreeRuns_expect_le`, `red₂Runs`, `red₂Runs_expect_le`, `findTree_eq_prod`, `findTreeCost`, `findTreeCost_fst`, `findTreeCost_snd`, `red₂Cost`, `red₂Cost_snd`, `TreeSpec.extractor_eq_cost`, `TreeSpec.red₁_eq_cost`, `TreeSpec.red₂_eq_cost` | `findTree` runs the prover at most `3` times in expectation, so the extractor and `red₁` too, and `red₂` at most `6`, for every prover |
| one bound over all challenges | `Rewind.lean`: `seq_union_le` | a bad event of a later round, bounded whenever no earlier one happened: `Pr[B₁ ∨ B₂] ≤ ε₁ + ε₂`, nested for more rounds |
| from `ProbComp` to `PMF` | `Rewind.lean`: `probEvent_eq_toOuterMeasure` | VCV-io's `Pr[· \| mx]` is a `PMF`'s event probability |
| the opening comes first (binding) | `Extract.lean`: `TreeSpec`, `TreeSpec.Sound`, `extractor`, `red₁`, `red₂`, `found_le`, `red₂_ge`, `found_bound` | a found tree is a solution (`inl`) or an opening (`inr`); two trees with different openings give a solution; an opening outside the bad sets gives a witness. The extractor outputs the found tree's witness; `red₁` its solution; `red₂` runs two trees and outputs the two-tree solution |
| the extraction bound | `Extract.lean`: `extract_bound`, `extract_bound_real` | `ε_acc ≤ Pr[E outputs a witness] + 2/#C + β + Adv(red₁) + θ + Adv(red₂)/θ` for every `θ > 0`, and `+ 2√Adv(red₂)` at the best `θ` |
| `sec:preliminaries` | `KS.lean`: `IsMSIS`, `msisAdv`, `isMSIS_of_cnorm` | a uniform `A`, and a nonzero kernel vector whose coefficients' centred lifts are at most `β`; ℓ₂ bounds on the two blocks of `[A ‖ A_ρ]` give one with `β = max β₁ β₂` |
| LNP22's cheating prover and its trees | `KS.lean`: `stAt`, `KSProver`, `trAt`, `accAt`, `treeAt`, `interpAt`, `twoAt`, `witAt`, `badAt`, `RBad_stAt`; `ker2_mem_of_linear`, `interpAt_inl`, `interpAt_inr`, `twoAt_isMSIS`, `rel_at` | messages as functions of the coins and the challenges so far, with optional pre-rounds (before `R`) and mid-rounds (between `z_i` and `ψ`) for HyperLNP22 and the CA protocol; a tree's kernel vector, or two trees' kernel vector, is an MSIS solution; an opening outside the bad sets is a witness of `R_LNP22(γ)` |
| knowledge soundness of one LNP22 attempt (`thm:lnp22`) | `KS.lean`: `KSProver.withF`, `ksSpec`, `ksSpec_sound`, `ksΩ`, `ksPx`, `ksBad_le`, `msisRed₁`, `msisRed₂`, `game_eq_msis`, `red₁Game_eq`, `red₂Game_eq`, `lnp22_ks`, `lnp22_ks_real` | `ε_acc ≤ Pr[witness of R_LNP22(γ)] + 2/#C + (K·ε_proj + q^{−k} + B/#R) + Adv^MSIS(msisRed₁) + θ + Adv^MSIS(msisRed₂)/θ`, and `+ 2√Adv^MSIS(msisRed₂)` at the best `θ`; the MSIS instance is `[A ‖ A_ρ]` with `β = 4η·max(σ√(2md), σ_ρ√(2rd))` |

Modelling choices:

- **The efficient algorithm.** The scan stops at the second extra acceptance, so the extractor and
  `red₁` run the prover at most `3` times in expectation and `red₂` at most `6`, for every prover
  (ACK21; `findTreeRuns_expect_le`, `red₂Runs_expect_le`).
  - **The count is the algorithm's.** `scanStop` evaluates the acceptance predicate only on the
    challenges it examines and stops at the second acceptance. Its output is `scan`'s
    (`scan_eq_scanStop`), and its count is `scanRuns`.
  - **The count is tied to the algorithms.** `findTreeCost` is the joint law of `findTree`'s output
    and its count, with marginals `findTree` and `findTreeRuns`. `extractor`, `red₁` and `red₂`
    are post-processings of it (`TreeSpec.extractor_eq_cost`, `red₁_eq_cost`, `red₂_eq_cost`).
    The scan's result depends on the acceptance predicate only on the challenges it examines
    (`scanStop_congr`).
  - **The proof is ACK21's symmetry argument.** In a uniformly random order, a rejected challenge
    is examined only if it precedes the second accepted one among itself and the `g` accepted
    others. That has probability at most `2/(g+1)`: all elements are equally likely to be among
    the first two (`sum_rank_lt_two_eq`), and at most two are (`card_rank_lt_two_le`).
  - **What is not modelled.**
    - The time of one prover run, as everywhere in this formalization.
    - The order `σ`. `findTree` draws a whole permutation, which an efficient implementation
      draws lazily, without replacement, one challenge at a time. That gives the same law of the
      examined challenges, so the count is unaffected.
    - The scan can go through all of `C` (for example when fewer than two others are accepted),
      which the bound covers.
- **Binding by the most likely opening.** A bad set is measured on an opening `O*` fixed before the
  challenges: the most likely opening of a found tree at the coins `ω`. `O*` exists only in the
  proof. The extractor outputs the found tree's own opening, which is `O*` unless `red₂`, running
  two trees at the same coins, finds two different openings. With `q(o)` the probability of opening
  `o` and `g` their sum, `red₂` succeeds with probability at least `g(g − q(O*))`, so the mass of
  other openings is at most `θ + Adv(red₂)/θ` (split on `g ≤ θ`). One tree suffices, and the bound
  is linear in `ε`; the price is the `2√Adv(red₂)` term.
- **LNP22's model.** One attempt, as `thm:lnp22` states it: an abort is a rejection. The
  prover is deterministic given
  its coins `ω`, which include `(A, A_ρ)` (uniform) and everything else it and the statement use.
  The statement keeps `st₀`'s data except `A`, `A_ρ` and the constraints (`stAt`), so `mi` stays
  definitional. In plain LNP22 the prover chooses the constraints from its coins
  (`KSProver.withF`); with pre- and mid-rounds they may depend on the pre-rounds, `R` and the
  mid-rounds, as HyperLNP22's `x_0'(ζ, v, g)` does through the prover's `v`, `g`. The last
  challenge is uniform on a set `C` of self-conjugate elements with invertible and `η`-short
  differences, `R` comes from any sampler whose marginals satisfy `Projection`, and `ψ`, `ϑ` are
  uniform. The MSIS adversaries get only `[A ‖ A_ρ]` and sample the rest of the coins themselves.
- **The paper's statement.** `lnp22_ks_real` is `thm:lnp22` (iii): `K·2^{-128}` is
  `K·ε_proj`, `q^{-d/2}` is `B/#R` for `B = q^{d/2}` (a hypothesis), and the
  paper's `β = 4·max‖c − c'‖₁·max(σ√(2md), σ_ρ√(2rd))` is `βks` with `η = max‖c − c'‖₁`, which
  satisfies `ShortMul` (a hypothesis). HyperLNP22's instance is
  `Hyper.hyper_ks` ([HyperLNP22: lookups](#hyperlnp22-lookups)); the CA protocol's is
  `Hyper.ca_ks` ([HyperLNP22: the CA protocol](#hyperlnp22-the-ca-protocol)).

## LNP22: Gaussians, rejection sampling, completeness, zero-knowledge

This section covers `lemma:rejection-sampling` (`fig:rej`), `lemma:discrete-gaussian-correctness`,
the probabilistic half of LNP22's completeness (one attempt of the honest prover as a
distribution, how often it is accepted and how often it aborts), and the zero-knowledge of one
attempt under `MLWE`.

| Paper | Lean (`CALLA/LNP22/`) |
|---|---|
| `def:discrete-gaussian`: `D^n_{v,σ}` on `ℤⁿ` | `Gaussian.lean`: `dgauss` (built from VCV-io's one-dimensional `LatticeCrypto.discreteGaussianDist`), `dgauss_apply`, `dgauss_apply_formula` (the paper's formula `e^{−‖z−v‖²/2σ²} / Σ_y e^{−‖y−v‖²/2σ²}`), `dgauss_sub`, `dgauss_map_add`, `dgauss_zero_eq` (`D_σ(z) = e^{(‖v‖² − 2⟨z,v⟩)/2σ²} D_{v,σ}(z)`) |
| the tail of `⟨z, v⟩` | `Gaussian.lean`: `discreteGaussianSum_le` (`S(c) ≤ S(0)`, by Poisson summation), `mgf_le` (`E[e^{t⟨z,v⟩}] ≤ e^{t²σ²‖v‖²/2}`), `tail_le` (`Pr[⟨z,v⟩ ≤ −rσ‖v‖] ≤ e^{−r²/2}` for `v ≠ 0`, `r ≥ 0`) |
| Lyubashevsky's lemma (2012, Lemma 4.7) | `Rejection.lean`: `coin`, `rejReal`, `rejIdeal`, `rejection_tv` (distance `≤ ε/M`), `rejection_accept` (acceptance `≥ (1 − ε)/M`) |
| `fig:rej`, `lemma:rejection-sampling` | `Rejection.lean`: `rLam`, `rejM`, `one_le_rejM`, `rejAcc`, `rsReal`, `rsIdeal`, `rejection_sampling` (distance `≤ 2^{−λ}/M`), `rejection_accept_rs` (acceptance `≥ (1 − 2^{−λ})/M`) |
| accepted responses are short | `Rejection.lean`: `rejReal_some_le` (`Pr[Real outputs z ∈ E] ≤ f(E)/M`, with no bound on the offset) |
| `lemma:discrete-gaussian-correctness` | `GaussianNorm.lean`: `mgfSq_le` (`E[e^{s‖z‖²}] ≤ (1 − 2sσ²)^{−n/2}`), `dgauss_norm_tail` (`Pr[‖z‖₂ ≥ τσ√n] ≤ τⁿ e^{n(1−τ²)/2}` for `τ > 1`, every `σ > 0`), `dgauss_norm_tail_sqrt2` (`τ = √2`, `gtail`) |
| one attempt of `fig:lnp22` | `Attempt.lean`: `liftCoef`, `ofIntCoef`, `cnorm_add_ofIntCoef_le` (the centred lift never lengthens a vector), `subAtt` (one component), `attComp`, `attOut`, `attempt` |
| completeness of one attempt (`thm:lnp22`, `prop:lnp22` (3)) | `Attempt.lean`: `attempt_complete` (an attempt does not abort and is rejected with probability `≤ ε_c` (joint), `ε_c = K·gtail 256 + gtail(md) + gtail(rd)`), `attempt_accept` (it does not abort with probability `≥ (1 − δ)·Π_j (1 − 2^{−λ})/M_j`), `offLong_le_proj`, `attempt_accept_proj` (`δ ≤ Σ_i ε_i` at `T_i = √337·B_i`, from `R_LNP22(1)` and `ProjectionUpper`) |
| zero-knowledge of one attempt (`thm:lnp22`): rejection sampling | `ZKTools.lean`: `subZ` (a component read as its response `z = y + v`), `idealZ`, `subZ_tv` (within `2^{−λ}/M` for a short offset), `compsZ`, `compsIdeal`, `attComp_map_shift`, `compsZ_tv` (all `K + 2` components within `ε_RS = Σ_j 2^{−λ}/M_j`), `etvDist_prod3_le` |
| zero-knowledge: the transcript | `ZK.lean`: `cmpl` (`t_y` and `v` from the verifier's two equations), `prove_eq_cmpl`, `stOf` (the rows `[A_ρ; B; B_p; B_Φ]` from a matrix `M`), `trU`, `attOut_eq_post` (ρ enters only through `u = M ρ`), `ct_sOf` (`p̂ = p + s` with `ct(s) = 0`), `shiftE` (the triangular bijection `u ↦ (t_A, t_B, t_p, t_Φ)`), `trS`, `trU_eq_trS` |
| zero-knowledge: the games | `ZK.lean`: `zkReal`, `zkKnapRed` (the reduction), `simAtt`, `zkSim` (the simulator), `real_tv_le` (Real is within `δ + ε_RS` of the knapsack game's real side), `attempt_knap_etv_le` (`real_tv_le`'s step at fixed `M` and `ρ`), `unif_eq_sim` (its uniform side is Sim, exactly), `attempt_zk` (`TV(Real, Sim) ≤ δ + ε_RS + Adv^mknap(zkKnapRed D)`), `attempt_zk_mlwe` (at `T_i = √337·B_i`: `≤ Σ_i ε_i + ε_RS + Adv^MLWE + ε_B`), `padD0`, `padD0_ct`, `padD0_map_add` (the paper's pads) |
| zero-knowledge with inserted rounds (hop 1 of `app:lookup-zk`) | `ZKMid.lean`: `stF` (`st₀` with the constraints `f`, `F`), `zkRealMid` (the witness and the mid data `a` drawn independently of `M` and `ρ`; the distinguisher also sees `a`), `zkSimMid` (`Game₁` of `fig:zk-hybrids`: the attempt is simulated, `a` comes from a given law, which may still depend on the witness), `knapRedMid` (one reduction, which draws `(w, a)` itself), `zkRealMid_eq`, `zkSimMid_eq`, `mknapGame_mid` (the mixture over `(w, a)` moves outermost), `attempt_zk_mid` (`≤ Σ_i ε_i + ε_RS + Adv^MLWE + ε_B`, with `attempt_zk_mlwe`'s hypotheses on the support) |
| zero-knowledge when the statement and the witness depend on the rows `M` (the adversary of `def:zero-knowledge` chooses after seeing `pp`) | `ZKAdaptive.lean`: `stAd` (`st₀` with `A`, `f`, `F`), `zkRealAd` (`M`, then `o ← mixD M`: no attempt on `inl`, as for a non-honest pair; an attempt with the witness and the statement of `inr (w, a)`), `zkSimAd` (the outcome from the marginal without the witness, then `simAtt`), `knapRedAd` (one reduction, which draws `mixD M` itself), `attempt_zk_adaptive` (`≤ Σ_i ε_i + ε_RS + Adv^MLWE + ε_B`, with `attempt_zk_mlwe`'s hypotheses on the attempted outcomes), `zkSimAd_etv_le` (simulated games are as close as their mixtures) |
| zero-knowledge at the paper's ring and distributions | `ZK.lean`: `attempt_zk_box` (`ψ` uniform on a box and the pads `padD0`: the `MLWE` secret is then `sec:preliminaries`'s box), `attempt_zk_Rq` (over `R_q = ℤ_q[X]/(X^d + 1)`); `Negacyclic.lean`: `instFintypeRq`, `card_Rq` (`#R_q = q^d`) |
| `M ρ` is pseudorandom under `MLWE` (`sec:preliminaries`) | `MLWE.lean`: `mknapGame`, `mknapAdv` (the module knapsack game), `mlweGame`, `mlweAdv` (`sec:preliminaries`), `blk` (`[A' ‖ I]`), `mlweRed`, `epsB`, `goodEquiv` (`(A', C) ↦ C·[A' ‖ I]`), `mknapAdv_le_mlweAdv` (`Adv^mknap ≤ Adv^MLWE + ε_B`), `tvDist_bool`, `boxD`, `boxD_map_equiv`, `uniform_map_fst`, `uniform_map_snd` (the marginals of a uniform pair) |
| binding of the Ajtai commitment (`def:binding`) | `Ajtai.lean`: `InfBox` (`(S_β^∞)^ι`), `natAbs_valMinAbs_sub_le` (in `MSIS.lean`: `abs(lift(a − b)) ≤ abs(lift a) + abs(lift b)`, for every `q`), `infBox_sub`, `boxOf`, `boxSample` (`χ`), `ajtai`, `ajtaiSetup`, `diffOf`, `ajtaiRun`, `ajtaiRed` (the reduction), `isMSIS_of_bindWin` (a binding win is an MSIS solution for `[A ‖ B]`), `ajtaiRed_succ`, `ajtai_binding` |

Modelling choices:

- **Distributions.** Everything is a Mathlib `PMF`. Statistical distance is VCV-io's
  `PMF.etvDist`, which is `(1/2) Σ |p − q|`. A Gaussian cannot be a `ProbComp`, because `ProbComp`
  samples only finite uniform distributions.
- **The coin.** `Rej` samples `u ← (0, 1)` and accepts if `u ≤ D_σ(z)/(M D_{v,σ}(z))`. In Lean
  this is a Bernoulli coin with probability `min(1, ·)` (`coin`), which gives the same output
  distribution.
- **Centres.** The centres are integers, as in the lemma (`V ⊆ ℤⁿ`); for them,
  `D_{v,σ}(z) = D_σ(z − v)`. VCV-io's Gaussian takes a real centre, and `S(c) ≤ S(0)` is proved for
  every real `c`.
- **The tail.** The one-sided bound gives `ε = 2^{−(λ+1)}`, within the paper's `2^{−λ}`. For
  `v = 0` the bad set is empty.
- **No smoothing condition.** `lemma:discrete-gaussian-correctness` holds for every `σ > 0`:
  Poisson summation gives `S_σ(0) = σ√(2π)·Σ_k e^{−2π²σ²k²}`, and the sum decreases in `σ`. The
  paper's condition `σ ≥ η_ε(ℤⁿ)` is not needed.
- **One attempt.** `attempt` is `fig:lnp22` with the projection rounds of LNP22's approximate range
  proofs (`K = 0` gives `fig:lnp22` itself), outputting `none` if any
  `Rej` rejects, the attempt `thm:lnp22` speaks about. The prover's restarts belong with
  Fiat–Shamir with aborts: the generic transform (`FS/`) restarts from step 1 with fresh coins, and
  its LNP22 instance is `LNP22.niArg`. The paper's restart from step 5 is not modelled.
- **Joint, not conditional.** `attempt_complete` bounds the probability that an attempt does not
  abort *and* is rejected. The completeness of the accepted transcript (the attempt conditioned on
  not aborting) follows by dividing by `attempt_accept`'s bound, which loses a factor `Π_j M_j`;
  this is not in Lean. The theorem itself states the two bounds, `p` (`attempt_accept_proj`) and
  `δ` (`attempt_complete`).
- **The attempt's distributions.** The challenges and the pads are any distributions with `c* = c`
  and `ct(p_i) = 0` on their supports (zero-knowledge also needs the pads' translation invariance,
  below). `ρ` is the witness's, and fresh (`ρ ← ψ^r`) in the zero-knowledge games. The masks `y_i`,
  `y`, `y_ρ` are discrete Gaussians, and each `Rej` uses the paper's widths `σ_i`, `σ`, `σ_ρ` from
  the statement.
- **Integers and `R_q`.** Rejection sampling acts on integer vectors: the offsets are
  `R_i·coef(Π_i x)` (as in `msg2`) and the centred lifts of `c·x` and `c·ρ`. The norm check on
  `z = c·x + y` in `R_q` needs no condition on `q`: the centred lift never lengthens a vector
  (`cnorm_add_ofIntCoef_le`).
- **The projection lemma's second part** (`‖R x‖ ≤ √337‖x‖` except with probability `2^{−128}`)
  is the hypothesis `ProjectionUpper`, for `x ∈ [±q/2]ⁿ` as in LNP22 (centred lifts are, by
  `abs_valMinAbs_le_half`), like its first part (`Projection`).
- **Zero-knowledge: what is proved.**
  - One attempt is non-abort honest-verifier zero-knowledge (naHVZK, Kiltz, Lyubashevsky and
    Schaffner 2018). Real (`attempt`) and Sim output `none`, or the challenges and the
    transcript, and `none` reveals nothing else.
  - This is the notion for the non-interactive version: Fiat–Shamir with aborts never publishes an
    aborted attempt.
  - This is the notion `thm:lnp22` claims, so `thm:lnp22` ZK is green.
  - In the interactive protocol of `fig:lnp22`, the verifier does see aborted attempts. A restart
    from step 5 reuses ρ, so `t_Φ = B_Φ ρ + Φ₁` is sent again with the same `B_Φ ρ`. This view is
    outside non-abort zero-knowledge and is not formalized. Under Fiat–Shamir with aborts the
    generic transform restarts from step 1; its zero-knowledge is `FS.fs_zk`, and LNP22's instance
    of it is `LNP22.ni_zk`.
- **Zero-knowledge: the proof.**
  1. Rejection sampling replaces the `K + 2` components by the Ideal (`δ + ε_RS`). Read through
     its responses, the transcript then uses ρ only through `u = M ρ`.
  2. The knapsack game replaces `u` by a uniform vector (`Adv^mknap`).
  3. `(t_A, t_B, t_p, t_Φ)` are then uniform, being a triangular bijection of `u`, and
     `p̂ = p + s` is distributed as the pads.
  4. `t_y` and `v` follow from the verifier's equations, which needs `R_LNP22`'s exact constraints
     and `c* = c`.
- **Zero-knowledge: who chooses what.**
  - The rows `M = [A_ρ; B; B_p; B_Φ]` are uniform, and the distinguisher sees them.
  - `ρ ← ψ^r` is fresh in every attempt.
  - In `attempt_zk_mlwe` the statement (`A`, the constraints, the norm data, the widths) is
    fixed, and the witness may depend on `M`.
  - In `attempt_zk_adaptive`, `A`, the constraints `f, F` and the witness may depend on `M`,
    through `mixD M`. `mi`, `Pm`, `bound`, `pos` and the widths stay fixed: `Chal`'s type depends
    on `mi`, and the rejection constants on the widths and `bound`.
- **Zero-knowledge: the pads.** The simulator samples `p̂` from the pads' distribution. That
  distribution must be invariant under translation by vectors with `ct = 0`, and the paper's pads,
  uniform on `{p : ct(p) = 0}`, are (`padD0`, `padD0_map_add`).
- **Zero-knowledge: games.**
  - The games are `PMF`s, since the reduction samples discrete Gaussians.
  - An advantage is the TV distance of the two output coins, which is `|Pr[1] − Pr[1]|`
    (`tvDist_bool`).
  - The reductions `zkKnapRed` and `mlweRed` are explicit. Their running time is not modelled.
- **The `MLWE` instance.**
  - The matrix `[A_ρ; B; B_p; B_Φ]` has `h = κ + (n + s) + k + 1` rows: ABDLOP's `κ + n'` with
    `n' = n + s` (the masks' block included), plus `B_p` and `B_Φ`. The instance is therefore
    `MLWE_{q, r − h, h, η}`. The paper names the dimension only for ABDLOP alone.
  - `e` places the columns of `[A' ‖ I]`. The secret distribution is `ψ^r ∘ e`, which is
    `sec:preliminaries`'s when `ψ` is uniform on a box `S_η` (`boxD_map_equiv`).
- **`ε_B` once.**
  - Writing `M = C·[A' ‖ I]` with `C` uniform and invertible needs the block `e(inr ·)` of `M` to
    be invertible, which fails with probability `ε_B` (`epsB`, a fraction of matrices).
  - Splitting the sum over `M` into good and bad matrices costs `ε_B` once.
  - `ε_B` is not bounded. The paper's `thm:lnp22` does not show such a term.

## LNP22, non-interactive

The LNP22 instance of the Fiat–Shamir transform of `FS/`: one attempt of `fig:lnp22` as a staged
public-coin protocol, and the non-interactive argument it gives.

| Paper | Lean (`CALLA/LNP22/`) |
|---|---|
| the challenges from the hash, the honest prover's coins, the hash inputs (`app:def-nizk`) | `NIProt.lean`: `Dec` (one decoder per round), `Dec.chal`, `chDOf`, `NIParams` (the reference statement `st₀` with the widths and bounds, the rejection constants `Ms`, `Mz`, `Mρ`, the laws of `ρ` and the pads), `rejCoin` (a mask and one rejection coin per offset index), `readRej`, `rejCoin_map_readRej` (read at one index, it is `subAtt` at that offset), `OffIdx`, `idxI`, `offOf`, `NICoin`, `NIParams.comps`, `NIParams.coinD` (it reads no public parameters, statement or witness), `witOf`, `coinsOf`, `reads`, `attCh`, `attCh_eq_some`, `Msg1`, `Pfx`, `pfx`, `HIn` (the statement and the messages so far), `pfx_prove_causal`, `fsProt`, `NIProof`, `NIDom` (the chained proof and hash domain), `niArg` (`FS.fsArg` of `fsProt`'s chain) |
| the attempts with fresh answers are the interactive ones | `NIBridge.lean`: `abs_offI_le` (with `R_i`'s entries in `[−1, 1]`, `2·\|R_i coef(Π_i x)\|_j ≤ m_i d q` for every witness), `offOf_idxI`, `mem_support_chDOf`, `chDOf_map_Ri`, `comps_map_reads` (the components read at their offsets are `attComp`), `coinD_bind_attCh` (the core identity), `attCh_map_snd_map`, `idealAtt_map_eq` (for completeness), `withSeeds` (the answers redrawn from the decoder's fibre), `realView_eq_attempt` (the real view is the interactive attempt, then `withSeeds`) |
| completeness (`thm:lnp22`, `app:def-nizk`) | `NIComplete.lean`: `card_ctZero` (`#{ct = 0} = q^{d−1}`), `padD_le` (a pad has probability `≤ q^{−(d−1)k}`, from its support and shift invariance), `coinD_first_le` (the first message, through `t_p = B_p ρ + p`), `accB`, `idealAtt_preimage`, `idealAtt_abort_le` (one attempt aborts with probability `≤ 1 − (1 − Σ ε_i)·accB`), `idealAtt_check_le` (an accepted transcript fails the check with probability `≤ ε_c`), `ni_complete` |
| the simulator | `NISim.lean`: `CompOut`, `SCoin` (the hash answers, the Ideal components, `t`, `p̂`), `simTr` (`trS` with the statement's rows), `simTr_stOf`, `simCoinD` (it reads only `NIParams`), `simAttF` (no witness, no public parameters), `niSim` (`FS.fsSim` of the chained protocol, with `FS.chainSim simAttF`), `bind_fiberD_attach`, `simCoinD_map_eq` (the simulated view is `simAtt`, then `withSeeds`) |
| zero-knowledge (`thm:lnp22`, `app:def-nizk`, `def:zero-knowledge`) | `NIZK.lean`: `mixOf`, `mem_support_mixOf` (instances of `FS/ZKRows.lean`'s), `seedDist` (a distinguisher of `FS/` composed with `withSeeds`), `hvzk_le` (one attempt's HVZK advantage is `attempt_zk_adaptive`'s game), `chooserM`, `chooserOf_eq` (Core's chooser factors through the rows), `mem_support_chooserM` (instances of `FS/ZKRows.lean`'s), `shape_of_rows` (`ni_complete`'s shape hypothesis from `ni_zk`'s), `niRed` (the `MLWE` reduction of hybrid `j`), `ni_zk` |

## LNP22, commit-then-prove (`LNP22/CP/`)

LNP22 as the commit-then-prove black box `CP.CPArg` of `section:lnp22`, for the lookup and CA
arguments: the protocol, its binding, completeness, knowledge soundness, the hiding of `cm` and
zero-knowledge (`cp_zk`). The lookup and CA theorems (`CP.lookup_*`, `CP.caprot_*`) take a `CP.CPArg`
as a parameter; `Args.ctHyperLNP22_*` and `Args.ca_arg_*` instantiate them with `cpArg`.

| Paper | Lean (`CALLA/LNP22/CP/`) |
|---|---|
| `fig:lnp22` with `cm` in the statement, three challenges, restarts from step 5 (`section:lnp22`) | `Prot.lean`: `CPParams` (`NIParams` without projections, `K = 0`, with the slack `γ` and the shortness `η` of the differences of challenges), `chal3` (`ψ`, `ϑ`, `c` from three answers), `CPfx`, `cpfx`, `CPIn` (the constraints and the messages so far), `CPXc` (a chained hash input: an outer point or LNP22's input, and the earlier answers), `CPX` (the hash domain: the round and a chained hash input, Fiat–Shamir's chained domain), `CPStmt`, `CPProof`, `CPWit` (a relaxed opening: `x̄`, `ρ̄`, `m̄`, `z̄ = c̄ x̄`, `z̄_ρ = c̄ ρ̄`, `c̄`), `Pinned` (the constraints carry `pp`'s key and the reference statement's norm data), `CPRel` (a relaxed opening of `cm` that satisfies the constraints with slack `γ`), `CPRh` (pinned constraints, `R_LNP22(1)` and short offsets `c x`), `cpSol`, `CPComps`, `CPTape` (`ρ`, the pads, `T` attempts' masks and rejection coins), `CPTape.coin`, `CPParams.tapeD`, `cpFS` (the verifier side of `fig:lnp22` as a staged protocol of three rounds), `cpPre`, `cpLoop` (the attempts of steps 5–7), `cpProve` (`ψ` and `ϑ` once, then at most `T` attempts), `cpArg` (generic in `PP` with the key `keyOf pp`; its verifier is `FS.fsVerify` of `cpFS`'s chain), `placeY_eq_zero`, `msg1_commit` (the honest first message is `(t_A, t_B, t_p)`), `cpSol_isMSIS`, `cp_bindingA`, `cp_binding` (two relaxed openings of one `t_A` with different `(x̄, ρ̄)`: an MSIS solution for `[A ‖ A_ρ]` with `βks`), `cpArg_rel` (`hRel`), `avoids_pure`, `avoids_bind`, `avoids_hashQ_bind`, `avoids_askRounds`, `OuterPts`, `notMem_outerPts`, `avoids_cpLoop`, `cpArg_off` (LNP22 queries no outer point: `hoff`) |
| completeness with restarts from step 5 (`thm:lnp22`, `section:lnp22`) | `Complete.lean`: `tyOf` (`t_y = A y + A_ρ y_ρ`), `gTy`, `collYAt` (two attempts' `t_y` collide), `collY` (averaged over `Setup`), `maskOf`, `collM` (two attempts draw the same masks `(y, y_ρ)`), `uniform_mulVec_eq_zero_le` (a uniform matrix kills a nonzero vector with probability `≤ ε^κ`), `cpfx_eq_of_lt`, `cpfx_two_eq`, `cpPoints` (the prover's hash points are the verifier's), `comps_map_reads_stK`, `comps_map_attCh`, `attCh_abort_le` (an attempt aborts with probability `≤ 1 − accB`, `attempt_accept`), `attCh_bad_le` (an accepted attempt fails the check with probability `≤ ε_c`, `attOut_bad_le`), `tsum_pmfPi_succ`, `tyPt`, `tyPt_cpPre_two`, `tyPt_cpPre_lt`, `LoopInv`, `cpCheck_acc`, `cpVerify_acc` (the verifier rereads an accepted attempt), `loopB`, `noneI`, `badI`, `tsum_mul_ind_eq`, `loopB_insert`, `loopB_succ`, `cpLoop_fail_le` (the attempts fail with probability `≤ (1 − accB)^T + T·ε_c + T·Σ_S Pr[t_y = z] + C(T,2)·collYAt`, from a cache whose `t_y` lie in `S`), `tsum_swap_le`, `tsum_bind_mul_eq`, `tsum_mul_le_of_mem_support`, `tsum_mul_probOutput_bind_le`, `runRO_within_cache` (a run that queries only `D` caches only `D`), `collY_le` (`collY ≤ collM + ε^κ` for a uniform `[A ‖ A_ρ]` and a per-row kernel bound `ε`), `cpLoop_tape`, `cpProve_fail_le` (`ψ` and `ϑ` are fresh), `cp_complete` (`(1 − accB)^T + T·ε_c + C(T,2)·collY`, on average over `Setup`, for every `T`) |
| knowledge soundness (`thm:lnp22`, `section:lnp22`) | `KS.lean`: `pad4`, `ts4` (three-round proofs in LNP22's four-round form, `K = 0`), `chal_pad4`, `cpBad` (the bad answers of `ψ` and `ϑ`), `cpWitOf` (a tree's opening with its short parts `c̄ = c₁ − c₀`, `z̄ = z₁ − z₀`, `z̄_ρ`), `cpValid_check` (a valid tree's constraints are pinned, its transcripts carry the statement's `cm` and pass `LNP22.verify`), `cpValid_pre`, `cpValid_accepts`, `cpValid_c`, `cpRec_in` (a tree's kernel vector is an MSIS solution), `cpRec_two` (two trees with one root and different openings: MSIS), `cpRec_wit` (an opening outside the bad sets, with the tree's short parts, is a witness: it opens `t_A`), `cpBad_le` (`max (q^{−k}) (B/#R)`), `cpRec` (the knowledge record of `cpFS`: every statement is good, since the check pins the constraints), `cpExt` (`FS.fsExt`), `cp_ks` (`3/#Y + (Q + 3)·2/#𝒞 + (Q + 3)·ε + Adv^MSIS(𝓑₁) + √((Q + 3)·Adv^MSIS(𝓑₂))`, by `FS.fs_ks_real`) |
| the hiding of `cm` (`Adv_MLWE` of `thm:lookup`, `thm:ca-protocol`; `app:def-commitments`) | `Hide.lean`: `probOutput_uniformSample_eq`, `tsum_unif_sum` (a uniform vector on `α ⊕ β` is two independent ones), `tsum_unif_shift`, `unif_rearrange`, `tsum4_swap`, `tsum3_rev`, `hideCore` (the hiding adversary's run with `t_A = f_A(x)`, `t_B = f_B(m)`), `idealCore` (with uniform `t_A`, `t_B`), `hideGame_false_eq`, `hideGame_true_eq`, `hideCore_eq`, `idealCore_eq`, `hideCore_unif` (uniform rows give uniform `t_A = A x + u`, `t_B = u + (m, 0)`), `cpHideRed` (the reduction on the rows `[A_ρ; B; B_p; B_Φ]`), `cp_hide` (`Adv^hide = Adv^mknap(cpHideRed)` for a `Setup` that draws the rows first), `cp_hide_mlwe` (`≤ Adv^MLWE + ε_B`) |
| the simulator (`section:lnp22`, zero-knowledge) | `ZKSim.lean`: `CPStrat` (a strategy after `cm`: `t_p`, `p̂` from `ψ`, the outcome from `ψ`, `ϑ`), `CPCompsI`, `CPSimTape`, `stP0`, `stP1`, `stP2` (the round points), `stagedP` (the staged game: `ψ`, `ϑ` read from `H`, the outcome's round-2 point programmed), `simOut` (the first accepted ideal attempt, with `t_y` and `v` from the verifier's equations at the real `cm`), `CPParams.simAttD`, `cpSim` |
| the staged game through laws | `ZKLaw.lean`: `firstD_map`, `firstD_bind_kernel`, `firstD_etv_le` (`T` attempts within `ε` each: first accepted views within `T·ε`), `tsum_mul_le_add_etv`, `stagedV` (the staged game's value from the laws of `(t_p, p̂, outcome)`), `stagedP_mix`, `stagedV_le`; hop 4: `rowsOf`, `trV`, `sOf_congr`, `msg3_eq_add_sOf`, `cpRealA`, `cpIdealA`, `cpRealA_etv_le` (one attempt within `ε_RS` of the ideal one); hop 6a: `CPParams.uTapeD`, `uStrat`, `simLaw`, `unif_uΦ_eq`, `uStrat_law_eq` (with uniform `u_p`, `u_Φ`, the simulator's laws) |
| the games before the proof | `ZKGames.lean`: `Wf`, `WfU` (the adversary's three choices, then a proof stage's value on honest outcomes), `Wf_mix`, `WfU_mix`, `Wf_le`, `zkGame_eq_Wf`, `hideCore_zkHideP_eq`, `idealCore_zkHideP_eq` |
| hops 5 and 6 | `ZKKnap.lean`: `uHide`, `uHideAt` (the hybrid's hiding adversaries), `zkRed₁` (hop 5's knapsack reduction), `knap₁_true` (its real side is the game after hop 4), `knap₁_false` (its uniform side is `uHide`'s idealized game), `uHide_ideal_eq_sim` (hop 6a: that is the simulator's) |
| hops 4–7 | `ZKUpper.lean`: `G3`, `G4` (the games after hops 3 and 4), `hop4_outcome`, `G3_G4_le` (`T·ε_RS`), `hideSim_true_eq`, `upper_le` (`|G3 − Sim| ≤ T·ε_RS + Adv^mknap(zkRed₁) + Adv^mknap(cpHideRed (zkHide cpSim))`) |
| hops 1–3, the attempts' loop | `ZKOracle.lean`: `pt2`, `cpIdealRun` (fresh answers, points written, aborted points listed), `FreshL`, `loop_fresh_eq` (on fresh tapes the loop is the ideal run), `idealRun_cache` (its cache is the programmed one off the aborted points), `atD`, `idealRun_law`, `TyD`, `tyD_not_le` (`C(T,2)·collYAt`), `gmaxAt`, `atD_snd_le`, `hitI`, `hits_le` (`T·Q₂·gmaxAt`), `loop_le` (the loop against the staged outcome, both ways) |
| hops 1–3 at one outcome | `ZKLower.lean`: `tpOfPt`, `cpPre0_eq`, `cpPre1_eq` (the prover's points of rounds 0 and 1 are the staged game's), `cpProve_val`, `stagedV_det`, `qlaw_off`, `atD_fst`, `badPad_le` (the pads whose `t_p` is among the cached points: `|N|·q^{−(d−1)k}`), `prove_good_le`, `prove_le`, `runRO_newOut_card_le` (`runRO_new_card_le` for the points outside a set) |
| zero-knowledge (`Adv_LNP22` of `thm:lookup`, `thm:ca-protocol`; `section:lnp22`) | `ZK.lean`: `gmax` (`t_y`'s largest point mass, averaged over `Setup`), `mix_le'`, `realVal`, `real_eq`, `outcome_le`, `lower_le` (hops 1–3), `cp_zk`: `Adv_LNP22 ≤ (Q_A + Q_B + Q_C)·q^{−(d−1)k} + C(T,2)·collY + T·Q₂·gmax + T·ε_RS + Adv^mknap(zkRed₁) + Adv^mknap(cpHideRed (zkHide cpSim))`, for a `Setup` that draws the rows uniformly first and an adversary with `Q_A`, `Q_B`, `Q_C`, `Q₂` queries to `H` at non-outer points |
| knowledge soundness (`app:def-nizk`, `def:knowledge-soundness`, `thm:lnp22`) | `NIKS.lean`: `stK` (`st₀`'s widths and norms with a public key and constraints), `eq_stK` (a statement with `st₀`'s norm data and slots is `stK` of its own key and constraints), `keyOf`, `stOf_stAd_eq_stK` (the statements of `ni_complete` and `ni_zk` are of this form, so one family meets all three theorems), `treeOfTs` (the tree of three chained proofs with one last input), `treeOfTs_core`, `treeOfTs_accepts_core` (protocol-free: equal messages and first answers give the tree's transcripts, challenges and acceptance), `treeOfTs_tr_ch` (its transcripts and challenges are the proofs'), `treeOfTs_accepts`, `treeOfTs_c` (the decoded challenges are in `C`, distinct), `interpTs` (the kernel vector if nonzero, else the opening), `interpTs_inr`, `interpTs_inl` (an MSIS solution at a good statement), `twoTs`, `twoTs_isMSIS` (two trees with one first message and different openings), `relTs` (an opening outside the bad sets is a witness), `NIOp` (an opening with its `t_B`), `niBad` (the bad answers of a round's point: `R`, `ψ` or `ϑ` bad), `toOuterMeasure_uniform_comp`, `niBad_le` (at most `max(K·ε, q^{−k}, B/#R)`, from the decoder's laws), `extract_inr`, `niRec` (LNP22's knowledge record: good statements are `st₀` with the public key `(A, A_ρ, B, B_p, B_Φ)` and their own constraints), `probEvent_sol_le_msis` (a reduction's advantage is an MSIS advantage when `Setup` draws `[A ‖ A_ρ]` first), `NIKSData` (the record's data and hypotheses), `NIKSData.ε`, `NIKSData.record`, `ni_ks` (knowledge soundness of non-interactive LNP22: `ksAdvT ≤ 4/#Y + (Q + 4)·2/#C + (Q + 4)·ε + Adv^MSIS(B₁) + √((Q + 4)·Adv^MSIS(B₂))`) |

Modelling choices:

- **Coins before challenges.** The honest prover's tape law is fixed before the statement is
  chosen (`Core/Tape.lean`). The rejection coin of `z_i` depends on its offset `R_i coef(Π_i x)`,
  which depends on the challenge and the witness. So the tape holds one coin per offset index, with
  `Rej`'s bias at that offset, and the prover reads the coin at its offset.
- **Finite indices.** For `z` and `z_ρ` the index is `c·x ∈ R^m`, resp. `c·ρ ∈ R^r`. For `z_i` it is
  the offset mod `2·Bo + 1`, which is exact for offsets within `Bo`.
- **Four rounds, hashing the transcript so far.** Each round hashes the statement and the messages
  so far (`HIn`), the earlier answers (`FS.FSProt.chain`, as `app:lnp22` says), and the
  round index (`FS/`). The proof carries the four answers, which the verifier checks against `H`.
  One decoder per round turns the answer into `R`, `ψ`, `ϑ` or `c`.
- **The family of statements.** The tape fixes the widths and the norm bounds, so the honest pairs
  are `R_LNP22(1)` on the statements of a family `fam`. On `Setup`'s support, these have the shape
  of a reference statement `st₀`: only `A`, `f`, `F` and the rows `[A_ρ; B; B_p; B_Φ]` vary. For CT,
  `fam` is the image of the arithmetization (`Arithmetization.onImage`). For knowledge soundness the
  key is the public one: a good statement is `st₀` with the public key `(A, A_ρ, B, B_p, B_Φ)` and
  its own constraints (`stK`), so `A` does not vary, and `ni_ks` holds for provers whose statements
  are good (`hGood`). A cheating prover built from a CALLA adversary through the arithmetization
  outputs such statements, and `Args.ctLNP22_ks` discharges it (`Args.ctGood`). The commit-then-prove
  LNP22 pins its statements in its check instead (`LNP22.Pinned`), so every statement is good there
  (`LNP22.cp_ks`).
- **Decoder hypotheses** are stated over every hash answer: `c* = c`, `‖c·x‖ ≤ T` on honest
  witnesses, `‖c·ρ‖ ≤ T_ρ` on `psiD`'s support, `R_i`'s entries in `[−1, 1]`, and `ProjectionUpper`
  for the law of `R_i`. Knowledge soundness adds (`NIKSData`): the last answer factors as
  `Y ≃ C × Z` with `c` its first component (`hdec`), `ψ` and `ϑ` are uniform (`hψU`, `hϑU`), and the
  law of `R` meets the projection lemma (`hRproj`). A product hash output, one uniform component per
  round, meets them all.
- **`γ` from the pads.** Guessing an attempt's first message is no easier than guessing
  `t_p = B_p ρ + p`. The pads are supported on `{ct = 0}^k` and invariant under its translations,
  so they are uniform there and `γ = q^{−(d−1)k}`. For `d = 1` or `k = 0` this is `1`, and the
  bounds say nothing: the proof ignores the entropy of `ρ` in `t_A` and `t_B`.
- **Zero-knowledge needs the rows first.** `attempt_zk_adaptive` reduces to `MLWE` on the rows
  `M = [A_ρ; B; B_p; B_Φ]` of the public parameters. So `Setup` draws `M` uniformly, then the rest
  (`probT setup = U.bind G`), and the adversary's statements have the shape of `st₀` with those
  rows. The views of both sides keep the hash answers. `withSeeds` redraws them from the decoder's
  fibre over the challenges, a `PMF` the reduction draws (running time is not modelled).

## Arithmetization

The three arithmetization theorems, each as a value of
`Arithmetization` (`def:arithmetization`), so that `compose_complete`, `compose_ks` and
`compose_zk` (`lemma:arith-composition`) apply to them; their side conditions are `rcth_rct`,
`rcah_rca` (honest pairs are pairs) and `rct'_mono` (`R'_CT(1) ⊆ R'_CT(γ)`). For `R_CT` and `R_CA`
all pairs are honest (`rct_rcth`, `rca_rcah`), as the paper says. All files are in
`CALLA/Arith/`: the shared definitions at the top, `CT/` and `CA/` for the two relations.

| Paper | Lean |
|---|---|
| bit polynomial, `g_k`, `G_k`, digit polynomial, `bits` (`subsec:ct-circuits`) | `Basic.lean`: `bitPoly`, `gad`, `Gad`, `digitPoly`, `bits`, `IsBin`, `lift`, `evalZ`; `coefs_ζ_mul` (multiplication by `T`) |
| `eq:ct-inner-product` | `Basic.lean`: `ct_star_mul_eq` |
| `TCom(x) := ct(V* x)` (`def:tcom`) | `TComFull.lean`: `tcom`, `tcom_eq_ct`; `ctCom`, `caCom`; `ctCom_agree`, `caCom_agree`; `unbin`, `binR_unbin` (a binary blinder is `binR` of its bits), `mem_support_χR_of` |
| bit encoding, bit range check | `CT/Props.lean`: `encZ_eq_zero_iff`, `ct_Gad`, `evalZ_lt_of_isBin`, `isBin_of_range` |
| quotient of a bit polynomial (existence and `‖ω‖∞ ≤ B`, by an explicit formula; uniqueness) and bit balance check | `CT/Props.lean`: `quot`, `quot_succ`, `quot_zero`, `quot_unique` (the only sequence with `δ = (T − b)·c` and finite support), `abs_quot_le`, `balance`, `balance_complete` |
| `R_CT`, `R'_CT(γ)` and the arithmetization of `R_CT` without lookups | `CT/Relation.lean`: `RCT`, `RCTh`, `RCT'`, `ctArith` |
| `lemma:quotient-range`, `prop:limb-balance` | `Digits.lean`: `cq_range_strict` (the paper's `[−(n⁺ − 1), n⁻ − 1]`, with an input and an output), `cq_range` (the weak bounds `[−n⁺, n⁻]` for any entries, which `prop:limb-balance` uses), `digit_balance_sound`, `digit_balance_complete` |
| `R^LU_CT`, `thm:ct-lookup-arithmetization` | `CT/Lookup.lean`: `RCTLU`, `ctLUArith` |
| `R^LU_CA`, `thm:ca-arithmetization` | `CA/Relation.lean`: `RCALU`, `RCAν`, `RCAhν`, `caArith` |
| `R'_CT(γ)` as an instance of `R_LNP22` | `CT/LNP22.lean`: `ctStmt` (constraints `linX`, `linXs`, `quadSX`; selectors `selCT`), `ctMap`, `encodeCT`, `decodeCT`, `rel_ctStmt_iff`, `rct'_iff_form`, `ctLNP22Arith`, `ctToLNP22`, `ctToLNP22_params`, `rct_zeros`; `Arithmetization.comp`, `restrict` |
| the parameters | `Params.lean`: `qCALLA` (the implementation's modulus `2^34 + 1245`), `fact_qCALLA_prime`, `fact_one_lt_qCALLA`, `qCALLA_mod_eight` (prime and `≡ 5 (mod 8)`), `sqrt_64`, `ctArith_params`, `ctLUArith_params`, `caArith_params` (the theorems instantiated), `params_ct_limit`, `not_three_dvd` |

Modelling choices:

- **The ring** is the concrete `ℤ_q[X]/(X^d+1)` of the LNP22 layer (`LNP22.Rq`); "coefficients
  viewed as integers in `(−q/2, q/2]`" is `lift` (`ZMod.valMinAbs`), "a digit in `(β)`" is a
  coefficient with `ZMod.val < β` (for such digits and `q > 2β` the two agree, which is how
  `lift` of the lookup relations evaluates digits).
- **`TCom`.** The relations use the paper's `TCom(x) = V·coef(x)` on all of `R_q^N`, since the
  soundness directions apply it to witnesses not yet known to be binary. On honest inputs it is
  the truncated `TCom` of `CALLA/TCom` with `V_X, V_ρ` the columns of `V` at the coefficients that
  honest inputs can make nonzero (`ctCom_agree`, `caCom_agree`). That these columns of a uniform
  `V` are uniform, and the correspondence of the randomness (`χ`: binary polynomials from uniform
  bits; `χ̄`: binary polynomials, against uniform bit vectors and `True` in the truncated `TCom`),
  are `Args/Bridge.lean`'s; `Args/Calla.lean` instantiates `thm:generic` with them.
- **`n ≤ ν` entries.** The paper fixes `ν` ("over `ν` inputs and outputs") and its conditions on `q`
  depend on it, while `R_CA` takes transactions of any length. The arithmetizations and the
  arguments are for exactly `n ≤ ν` entries, and the CALLA theorems take `ν = n`.
- **`R_CT`** is `R_CA` over a one-element identifier type, with `TCom` committing to the bit
  polynomial of the amount and `m` binary blinder polynomials. **`R_CA`**: identifiers are
  `256`-bit strings, committed as `256/d` binary polynomials.
- **Entry quotients.** The quotient is given by an explicit formula,
  `ω_j = Σ_{j<i<n} δ_i b^{i−j−1}` (`quot`), for base `2` and base `β`, and the only finitely
  supported solution (`quot_unique`). The binary entry quotients of `prop:limb-balance` (ii)
  follow the appendix. That proof uses the weak bounds `−n⁺ ≤ c_j ≤ n⁻` (`cq_range`), which need
  no separate case when all entries have one sign; the paper's `[−(n⁺ − 1), n⁻ − 1]`
  (`lemma:quotient-range`) holds when there are an input and an output (`cq_range_strict`).
  For `R^LU_CA` the quotients are built for the entries of each asset separately.
- **`R^LU_CA`** has fixed-length digit vectors per entry, as the paper says, so it has no degree
  check; `R^LU_CT` keeps the paper's degree check on polynomials.
- **`m ≥ 1`** in the arithmetization of `R_CT` without lookups: the condition
  `q > γ²νmd + γνmd` implies the bit range check for the amounts only if `md ≥ L`.
- **The parameters** are the implementation's: the
  modulus `qCALLA = 2^34 + 1245`, prime and `≡ 5 (mod 8)` (the one of 95 of its 128 parameter sets;
  the others are primes `2^34 + c ≡ 5 (mod 8)` too), `d = 128`, `τ = 64`-bit amounts (`L = 64`;
  the paper's examples use `L = 52`), `m = 5` blinders and `h = 38` rows for CT, `m = 6` and
  `h = 55` for CA, and `γ = 1000`. The conditions of the arithmetization of `R_CT` without lookups hold for `26` entries
  (`ctArith_params`, a margin of about `3%`, so the exact `q` matters; every modulus of the
  implementation lies between the thresholds) and fail for `27` (`params_ct_limit`); the lookup
  arithmetizations hold for `128` entries at `ℓ = 2` (`ctLUArith_params`, `caArith_params`).
  `ℓ = 3`, which `58` of the `128` parameter sets use, divides neither `d = 128` nor `L = 64`
  (`not_three_dvd`): it is outside the lookup theorems. `ℓ = 2` (`14` sets) and `ℓ = 4` (`56`)
  divide both.
- **`R'_CT(γ)` in `R_LNP22`.** For a fixed number `n ≤ ν` of entries (an LNP22 statement has fixed
  dimensions), `ctStmt` is the LNP22 statement of a CT statement: the short witness holds `u_i`,
  `ρ_{i,1..m}` and `ω` (`n(m+1)+1` elements, `encodeCT`), the user part of the long message is
  empty; one zero constraint (the balance), `nh + 3` constant constraints (the opening rows
  `ct(Σ_j V_{r,j}* x_{i,j}) − cm_{i,r}`, the range check, the blinder check, `ct(Tω) = −ω_{d−1}`),
  all quadratic in `(x, x*)` with constants in the `b` field, and three norm constraints selecting
  the amounts (`n` rows), the blinders (`nm` rows) and `ω` (one row) with bounds `√(νL)`, `√(νmd)`,
  `ν√L`. `map` is `ctMap`: `ctStmt` for statements with exactly `n` entries, and for any other
  length a statement whose zero constraint is `1 = 0`, which no witness satisfies; the target
  relations are `LNP22.Rel γ` and `LNP22.Rel 1` on `LNP22.Stmt` (`RLNP22`). The parameters of LNP22
  (ABDLOP's matrices, the mask positions, the widths) are the `P'` of `FPP`; the mask placement
  needs `s d ≥ 768` (`s = 6` at `d = 128` in `ctToLNP22_params`). `rct_zeros`: the source relation
  restricted to `n ≤ ν` entries is not empty.
- **Note: `R'_CT(γ)` and the conditions of `thm:lnp22`.** `thm:lnp22` needs
  `γB_i ≤ q/(41 m_i d)` for each norm constraint (`m_i` the rows it selects). For the single blinder
  constraint of `R'_CT(γ)` (`n·m` rows, `B = √(νmd)`), this holds at `q = qCALLA`, `γ = 1000`,
  `m = 5`, `d = 128` only for `n ≤ 5` entries (`ν = 26`). The paper does not use plain LNP22 for CT
  or CA (its CT and CA modes use the lookup arithmetizations), so this is a note, not a fix.
- **The protocol side.** The sections on HyperLNP22 below cover the rest:
  - that the lookup relations are instances of `R_LU`;
  - `lemma:ca-separation`;
  - `prop:ca-reduction`;
  - the weights.

## HyperLNP22: the sum-check

HyperLNP22 is LNP22 with the zero-knowledge sum-check of `fig:sc-protocol`. Its first layer, in
`CALLA/Hyper/`, is the sum-check itself (`fig:sumcheck`) over any finite field `𝔽`. The hypercube
`{0,1}^μ` is `Fin μ → Bool`, and variable `0` is the paper's `T_1`, the most significant bit.

| Paper | Lean |
|---|---|
| `eq`, multilinear extension (`app:sumcheck`) | `MLE.lean`: `eqMv`, `eqF`, `mle`, `eval_mle_pt`, `degreeOf_mle_le`, `sum_eqF` |
| zero-check, `Pr ≤ μ/#𝔽` (`app:sumcheck`) | `MLE.lean`: `zeroCheck_prob` (from Mathlib's Schwartz–Zippel) |
| sum-check rounds, the honest prover (`fig:sumcheck`) | `SumCheck.lean`: `Strategy`, `RoundsOK`, `finalClaim`, `honest`, `roundPoly`, `hsum_succ` |
| completeness | `SumCheck.lean`: `sumcheck_complete` |
| soundness of the rounds | `SumCheck.lean`: `card_eval_eq_le` (two different polynomials of degree `≤ D` agree at `≤ D` points), `card_sumcheck_le`, `sumcheck_sound`: `Pr ≤ μD/#𝔽` |
| soundness round by round (for Fiat–Shamir) | `SumCheckRounds.lean`: `RoundBad` (the sent polynomial differs from the true one along `ζ` and agrees at `ζ_j`), `sumcheck_rounds_sound` (a false claim, no bad round: the run does not end at `g(ζ)`), `natDegree_polyOf_le`, `natDegree_roundsAlong_le`, `prob_eval_eq_le` (`≤ D/#𝔽`), `LookBad1` (the `(λ, ξ, ε)` round: `LookBad` without `Lucky`), `prob_lookBad1_le` (`≤ 1/#𝔽 + μ/#𝔽 + 1/(#𝔽 − 1)`) |
| the round polynomials (`fig:sumcheck`) | `Rounds.lean`: `stratOf` (fixed polynomials as a strategy), `roundsOK_along`, `finalClaim_along` (the sum-check reads a strategy only along `ζ`, by its polynomials `roundsAlong`), `roundsAlong_congr`, `polyOf_coeffsOf`, `roundsOK_deg` (a strategy that passes the sum-check has round polynomials of degree `≤ D` along `ζ`) |
| soundness (`lemma:sumcheck`) | `SumCheckMasked.lean`: `maskedChal`, `MaskedAccepts`, `prob_maskedTrue_le` (`1/(#𝔽 − 1)` over `ε`), `degreeOf_masked_le`, `sumcheck_masked_sound` (`1/(#𝔽 − 1) + μD/#𝔽`), `sumcheck_masked_sound_le` (`2μD/#𝔽` for `μD ≥ 2`) |
| Libra mask `G` | `SumCheck.lean`: `libra`, `degreeOf_libra_le` |
| zero-knowledge (`lemma:sumcheck`) | `SumCheckZK.lean`: `roundsAlong`, `rounds_add`, `rounds_C_mul`, `finSuccEquiv_libra`, `peval_libra`, `coeff_rounds_libra`, `scRounds`, `scRounds_honest`, `SCView`, `scReal`, `scPost`, `scSim`, `scGCoeff`, `maskEquiv`, `scReal_eq`, `sumcheck_zk`: on a true claim the view `(σ_G, s_0, …, s_{μ−1}, G(ζ))` is exactly the simulator's, which reads only `H`, `ε`, `ζ` and `g(ζ)` |

- **The verifier does not read `g`.** `RoundsOK` runs the rounds from the claim, and `finalClaim` is
  the last claim `u_μ`. Soundness bounds the event that the rounds pass and `u_μ = g(ζ)`. In
  HyperLNP22 that last comparison goes through LNP22, where the prover sends `z̃(ζ)` and `G(ζ)`.
- **The masked sum-check.** `sumcheck_sound` bounds the rounds alone (`μD/#𝔽`).
  `sumcheck_masked_sound` adds the mask stage: from a false claim, at most one `ε ∈ 𝔽 ∖ {0}` makes
  the masked claim `Σ_b (g + εG)(b) = H + εσ_G` true, for any `σ_G` the prover sends and any `G` of
  degree at most `D`. The sum `1/(#𝔽 − 1) + μD/#𝔽` is `lemma:sumcheck`'s `2μD/#𝔽` when `μD ≥ 2`
  (`sumcheck_masked_sound_le`). For `μD ≤ 1` the paper's bound does not follow, and for `μ = 0` it
  is false: the only check, `ĝ = u_0`, passes for one `ε`. The paper uses the lemma with `μ ≥ 1` and
  `D = #𝒯 + 2 ≥ 2`. HyperLNP22's proof counts the mask stage inside `prob_lookBad_le`
  (`prob_badEps_le` below).
- **Deterministic adaptive strategies.** A strategy picks each round polynomial from the earlier
  challenges. A randomized prover is an average of these, so the bound holds for it too.
- **Zero-knowledge is exact, for every `ε ≠ 0` and `ζ`.** The mask's coefficients `(g₀, gs)` map
  bijectively onto `σ_G` and the coefficients `1 … D` of every round: round `i`'s coefficient
  `j + 1` gets `ε · 2^{μ−1−i} · gs_{i,j}` from `G` (`coeff_rounds_libra`), and
  `σ_G = 2^μ g₀ + Σ_b (libra 0 gs)(b)`. Completeness fixes each constant term and `G(ζ)`
  (`scRounds_honest`). This needs `2 ≠ 0` in `𝔽`, which holds since the paper takes `q ≡ 5 (mod 8)`.

## HyperLNP22: lookups

The second layer is `fig:sc-protocol` for `R_LU`: the polynomial `Q`, its two lemmas,
completeness, the bad challenges of knowledge soundness, zero-knowledge, and the lookup checks
inside LNP22. The
field `𝔽` is any field over `ℤ_q` with `q` prime; the LNP22 part takes a `ℤ_q`-basis of `𝔽` of
size `k`.

| Paper | Lean |
|---|---|
| `Z_𝒯`, `δ_α`, `sel`, `ẑ`, `φ̃_α`, `Q` (`fig:sc-protocol`) | `Lookup.lean`: `tableZ`, `lag`, `sel`, `Layout.zhat`, `Layout.phiT`, `lookQ` |
| the verifier's `Q(ζ)`, from the claimed `v` | `Lookup.lean`: `qVal`, `eval_lookQ` |
| `lemma:q-degree` | `Lookup.lean`: `degreeOf_lookQ_le` (`D = #𝒯 + 2`) |
| `lemma:q-brackets` | `Lookup.lean`: `hsum_lookQ`, `cB_eq_zero_iff`, `lookup_of_cB_eq_zero` |
| completeness (`app:lookup-zk`) | `Lookup.lean`: `lookup_complete`; `HyperLNP22.lean`: `hyper_complete` |
| batching, zero-check, Libra mask, sum-check | `LookupSound.lean`: `prob_badLam_le` (`1/#𝔽`), `prob_badXi_le` (`μ/#𝔽`), `prob_badEps_le` (`1/(#𝔽 − 1)`), `prob_lucky_le` (`μD/#𝔽`) |
| final check; the four cases | `LookupSound.lean`: `accepts_iff_lucky`, `lookup_cases` |
| `(μv + 3μ + 3)/#𝔽` (`thm:lookup`, with `v = #𝒯`) | `LookupSound.lean`: `err_le` |
| `R_LU(γ)` | `HyperLNP22.lean`: `LUStmt`, `RelLU` |
| the `2k` constraints `z̃(ζ) = v`, `G(ζ) = g` in LNP22 | `HyperLNP22.lean`: `affQuad`, `linQ`, `addV`, `addG`, `x0'`, `rel_x0'_iff` |
| the extraction step | `HyperLNP22.lean`: `hyper_extract` |
| `lemma:masked-eval` | `MaskedEval.lean`: `uniform_map_addHom_add`, `sum_eqF_fixed`, `Layout.tailPt`, `Layout.Good`, `Layout.eval_ztil_masks`, `Layout.maskLin`, `Layout.maskLin_surjective`, `Layout.masked_uniform` (at a good `ζ`, `z̃(ζ)` is uniform), `prob_coord_zero`, `prob_functional_tail_zero`, `exists_proj_of_span_ne_top`, `card_proj_ann1_le`, `Layout.prob_not_good_le` (`ζ` is bad with probability `≤ (μ − κ)/#𝔽 + 2q^{k−2}/q^κ`, `k = dim_{ℤ_q} 𝔽`) |
| the cheating prover and its trees | `KS.lean`: `HMid`, `HyperProver`, `hst₀`, `eff`, `stP_eff`, `hlong`, `hmu`, `he`, `append_hmu_he`, `witAt_eff`, `luAcc`, `LookBad`, `luBad`, `hyperBad`, `hyperSpec`, `hyperSpec_sound` |
| the lookup error over all four rounds | `KS.lean`: `midP`, `lookErr`, `prob_lookBad_le` |
| knowledge soundness, one attempt (`app:lookup-ks`) | `KS.lean`: `hyperPx`, `hyperBad_le`, `hyperRed₁`, `hyperRed₂`, `hyperRed₁Game_eq`, `hyperRed₂Game_eq`, `hyper_ks`, `hyper_ks_real`: `ε_acc ≤ Pr[witness of R_LU(γ)] + 2/#C + (K·ε_proj + q^{−k} + B/#R + lookErr) + Adv^MSIS(hyperRed₁) + θ + Adv^MSIS(hyperRed₂)/θ`, and with `(μ#𝒯 + 3μ + 3)/#𝔽` for `lookErr` and `2√Adv^MSIS(hyperRed₂)` at the best `θ` |
| zero-knowledge, one attempt (`app:lookup-zk`; `fig:zk-hybrids`) | `ZK.lean`: `HView` (the lookup messages and challenges), `honestLU`, `hfA`, `hFA`, `hyperReal` (`Game_0`), `hyperSim` (`Game_3`), `mixReal`, `aSim`, `hyperReal_eq`, `hyperSim_eq`, `honestLU_law_eq` (at a good `ζ`, the honest lookup messages have the simulator's law), `mid_etv_le` (hops 2–3), `hyper_zk`: `TV ≤ Σ_i ε_i + ε_RS + Adv^MLWE + ε_B + (μ − κ)/#𝔽 + 2q^{k−2}/q^κ`; `Lookup.lean`: `hsum_lookQ_eq` (the true claim), `degreeOf_lookQ_only_le`; `LNP22/ZKMid.lean`: `zkSimMid_etv_le`; `Core/PMF.lean`: `etvDist_bind_le_of_eq_off` |
| statements without their table | `HStmt.lean`: `HStmt` (an `R_LU` statement without its table, and `pp'`), `HStmt.luOf`, `LCoin`, `Fits` (the `R_LNP22` part has `st₀`'s projections, norm data and slots) |
| zero-knowledge, one attempt, adaptive (`app:lookup-zk`) | `ZKAdaptive.lean`: `rel_stAd_of_eq`, `hfH`, `hFH`, `mixH` (the adversary's outcome at `M`, then the lookup coins, the seed and the honest lookup messages), `simView`, `simMixH` (a uniform `v` and `scPost` of a uniform input), `mem_support_mixH`, `honest_swap_le` (hops 2–3 for one outcome), `hyper_zk_adaptive` (`attempt_zk_adaptive` at `mixH`, then the swap: `+ Pr_seed[ζ not good]`) |
| `R^LU_CT` as an instance of `R_LU` (`subsec:ct-circuits`) | `CT/Instance.lean`: `ctLUStmt` (balance, degree constraints, `Π` the digits, table `(β)`, `hn` table sums `phiCT`), `tcom_row_eq`, `phiCT_eq_paper`, `rel_ctLU_iff` (for every `γ`) |
| `R_CT` into `R_LU` | `CT/Instance.lean`: `ctHyperArith`, and `ctToHyper` (with `ctLUArith`), for exactly `n ≤ ν` entries |

- **Each bound is over one challenge**, with the opening and every earlier challenge fixed, as for
  LNP22. `lookup_cases` splits an accepting run into the four events, and `hyper_extract` adds
  `¬LookupOK` outside `R_LU`, so each event comes with the hypothesis its bound needs.
  `prob_lookBad_le` combines them over `(λ, ξ, ε, ζ)` by the sequential union bound, and
  `hyperBad_le` with LNP22's bad sets, in the order `R`, the lookup rounds, `ψ`, `ϑ`.
- **`σ_G` is the prover's value.** The Libra event compares with `H + εσ_G` for a free `σ_G`;
  only completeness sets `σ_G = Σ_b G(b)`.
- **Layout.** The mask points are `{1}^{μ−κ} × {0,1}^κ`; the real entries sit at any injective
  placement off them, and every other point holds a public `α₀ ∈ 𝒯`, which is all
  `subsec:ca-protocol` says HyperLNP22 needs. Soundness does not use `α₀ ∈ 𝒯`.
- **The opening comes first.** `hyper_extract` starts from an opening of `x_0'(ζ, v, g)`, what the
  LNP22 extractor returns. That it is fixed before the challenges (the binding of `t_A`) is proved
  generically (`LNP22.TreeSpec.extract_bound`) and instantiated in `hyper_ks`: the opening's
  `z`, masks and `G` are read from `t_B − B ρ̄` (`hlong`), which no challenge changes.
- **HyperLNP22's model.** One attempt, as for LNP22. The prover is an LNP22 prover whose mid-rounds
  (between `z_i` and `ψ`) are the lookup rounds, with `σ_G` sent before `λ` (it may depend on `R`;
  `fig:sc-protocol` sends it with the commitment), a sum-check
  strategy chosen after `(λ, ξ, ε)` and `v`, `g` after `ζ`; its LNP22 statement is `x_0'(ζ, v, g)`
  with `A`, `A_ρ` from the coins and the rest of the public parameters fixed (`stP_eff`). The
  statement `R_LU` is fixed in advance (it does not depend on the coins). `λ`, `ξ`, `ε ∈ 𝔽 ∖ {0}`
  and `ζ` are uniform. `R_LU(γ)` does not read the public parameters, so the witness is checked
  against `st` itself.
- **`R^LU_CT`.** The witness holds no long part and the statement no norm constraints, so
  `R_LU(γ)` does not depend on `γ`. `Π` reads only the digits below each polynomial's bound
  (`L/ℓ`, `d/ℓ`, `L/ℓ − 1`); the coefficients at or above it are the degree constraints.
  `ctToHyper_params` instantiates it at the implementation's parameters (`q = qCALLA`, `L = 64`,
  `ℓ = 2`, `ν = 128`) for `17` entries; `ℓ ∈ {2, 4}` divide `L = 64` and `d = 128`, while the
  implementation's `ℓ = 3` does not.
- **Masked evaluation.** `Good ζ` is the paper's condition: `ζ_0 ⋯ ζ_{μ−κ−1} ≠ 0`, and `1` with
  `ζ' = (ζ_{μ−κ}, …, ζ_{μ−1})` spans `𝔽` over `ℤ_q`. The masks' weights are `c·eq(ζ', b')`, whose
  sums over subcubes give `c` and `c·ζ'_i` (`sum_eqF_fixed`). The hyperplanes through `1` are the
  projective points of the functionals vanishing at `1` (Mathlib's `Projectivization.card''`).
  Neither the paper's `3 ≤ κ` nor `κ < μ` is a hypothesis. The lemma is informative only for
  `κ ≥ k − 1` (the paper's `κ ≥ 3` at `k = 4`): `1, ζ'` span at most `κ + 1` dimensions, so for a
  smaller `κ` no point is good and the bound exceeds `1`.
- **Zero-knowledge** follows `fig:zk-hybrids`.
  - **Hop 1** is `LNP22.attempt_zk_mid`, at the base statement `hst₀`: the witness `(x, m_u ++ e)`
    and the lookup messages are drawn independently of `M` and `ρ`. Its simulator is a
    post-processing of the lookup messages' law (`LNP22.zkSimMid_etv_le`).
  - **Hops 2–3** act on the lookup messages alone (`mid_etv_le`). For each `(λ, ξ, ε, ζ)`,
    `sumcheck_zk` simulates the sum-check from `Q(ζ) = qVal … v`, since `Σ_b Q(b) = H` for every
    mask (`hsum_lookQ_eq`, with `α₀ ∈ 𝒯`). At a good `ζ`, `v` is then uniform (`masked_uniform`).
    The bad `ζ` cost `prob_not_good_le`: `(μ − κ)/#𝔽 + 2q^{k−2}/q^κ`, which is the paper's
    `2q^{k−2−κ}` for `k ≥ 2`.
  - **The view.** The distinguisher sees `M`, the lookup messages and challenges, and the LNP22
    view, which is `⊥` on abort. It sees the lookup messages even on abort, which is stronger
    than hiding them.
- **The CA protocol** builds on this one: [HyperLNP22: the CA
  protocol](#hyperlnp22-the-ca-protocol).

## HyperLNP22: asset weights

For confidential assets, the balance check of `R^LU_CA` quantifies over assets, so the paper
combines the per-asset checks with random weights and proves the weighted equation and the weight
constraints as two more sum-check terms. This layer formalizes these parts over `𝔽`; the digit
matrix of `R^LU_CA` and the integration into HyperLNP22 are in the next two sections.

| Paper | Lean |
|---|---|
| fingerprint, weight, scalar balance (`def:asset-weight`, `eq:scalar-balance`) | `CA/Weights.lean`: `fpr`, `WeightsDefined`, `ScalarBalance`, `Dpoly` (`D_A`) |
| `lemma:ca-separation` | `CA/Weights.lean`: `prob_badFp_le` (`(#I−1)/#𝔽` over `θ`), `prob_badEv_le` (`(L'−1)/#𝔽` over `τ`), `prob_badPsi_le` (`(#I−1)/#𝔽` over `ψ`), `separation_cases`, `sep_err_le` (`(2ν + L' − 3)/#𝔽`); `CA/KS.lean`: `preP`, `prob_sepBad_le` (the lemma: `(2ν + L' − 3)/#𝔽` over `(ψ, θ, τ)`) |
| `P_bal`, `P_inv` (`subsec:ca-protocol`) and their sums | `CA/Terms.lean`: `Pbal`, `Pinv`, `hsum_Pbal`, `hsum_Pinv` (rows first, then columns) |
| `prop:ca-reduction` (i), (iii) | `CA/Terms.lean`: `reduction_complete`; `degreeOf_Pbal_row`, `degreeOf_Pinv_row` (`≤ 4`), `degreeOf_Pbal_col`, `degreeOf_Pinv_col` (`≤ 2`) |
| `prop:ca-reduction` (ii) | `CA/Terms.lean`: `prob_badXiInv_le` (`μ'/#𝔽` over `ξ_inv`), `prob_lin2_le` (`1/#𝔽` over `(λ_bal, λ_inv)`), `reduction_cases`, `reduction_err`; `CA/KS.lean`: `prob_reduction_le` (the statement: `(μ' + 1)/#𝔽` over `(ξ_inv, λ_bal, λ_inv)`) |

- **Each bound is over one challenge**, with the digits and every earlier challenge fixed, as for
  LNP22 and the lookups: the separation bounds over `θ`, then `τ`, then `ψ`; the reduction bounds
  over `ξ_inv`, then `(λ_bal, λ_inv)`. `separation_cases` and `reduction_cases` split an accepting
  run into the events these bounds cover; `prob_sepBad_le` and `prob_reduction_le` combine them by
  the sequential union bound into the statements of `lemma:ca-separation` and
  `prop:ca-reduction` (ii).
- **Undefined weights.** `η(A) = (ψ − f(A))⁻¹` reads `0⁻¹ = 0`, so the ψ-event conjoins
  `WeightsDefined`.
- **Any `η`.** The reduction bounds hold for any committed `η`, as the paper's (ii) says; `errInv`
  is the weight constraint at every row but the last.
- **Zero-knowledge** of one attempt is `ca_zk_adaptive` ([HyperLNP22: the CA
  protocol](#hyperlnp22-the-ca-protocol)), and the non-interactive argument's is `CP.caprot_zk`.

## HyperLNP22: the CA digit matrix

This layer places the digits of `R^LU_CA` in the matrix `Z` of `subsec:ca-protocol`, states the
opening and range checks as an `R_LU` statement, and links the weighted checks of the previous
layer to `R^LU_CA`'s per-asset balance.

| Paper | Lean |
|---|---|
| matrix positions `(T', T'')`, row bits first, `T_1` most significant | `CA/Matrix.lean`: `bitsEquiv`, `digPt` |
| the digit matrix (`subsec:ca-protocol`): amounts, quotients, identifiers per entry row, blinders in the next rows, masks in the last row | `CA/Matrix.lean`: `CADig`, `digRC`, `CAShape`, `n_le_of_shape` (the last row is no entry row), `caLayout` (a `Layout`), `Zof` |
| `sgn`, `ent`, `ev`, `fp` and `(Z ev)_i = u_i(τ) + (τ − β)ω_i(τ)`, `(Z fp)_i = f(a_i)` | `CA/Matrix.lean`: `sgnV`, `entV`, `evV`, `fpV`, `rowEv_eq`, `rowFp_eq` |
| the LNP22 short witness of `R^LU_CA` | `CA/Instance.lean`: `encodeCA`, `decodeCA`, `decodeCA_encodeCA` |
| `R^LU_CA`'s opening and range checks as `R_LU` | `CA/Instance.lean`: `caLUStmt` (table `(β)`, `Π` the digits, `hn` table sums `phiCA`), `tcom_row_eq_CA`, `rel_caLU_iff` (for every `γ`), `rcalu_iff`, `tabCA`, `NCA`, `CKParams` (`caLUStmt`'s parameters with the key `pp''` of `x_0''`) |
| the weights are defined; `Σ P_bal` is the scalar balance | `CA/Link.lean`: `weights_of_errInv`, `hsum_Pbal_CA` |
| `D_A = 0` in `ℤ_q[X]` is the balance in `R_q` | `CA/Link.lean`: `balance_iff_Dpoly` (`deg D_A < L' ≤ d`) |
| lookups, weights and `Σ P_bal = 0` give `R^LU_CA` | `CA/Link.lean`: `ca_link` (else some `D_A ≠ 0`, `WeightsDefined` and `ScalarBalance`: the event of `lemma:ca-separation` at every `A₀` with `D_{A₀} ≠ 0`) |

- **The paper's layout.** Entry row `i` holds the `L'` amount digits, the `L' − 1` quotient digits
  and the `L_id` identifier digits, in this order from column `0`; the `n m (d/ℓ)` blinder digits
  fill the rows after the entries; the masks lie in the last row, so every entry row is a weight
  row. The paper's variant that puts blinders in unused entry-row columns is not formalized.
- **Any `η`.** `ca_link` takes any row vector `η`; the weight constraints at the entry rows force
  `η_i = (ψ − f(a_i))⁻¹`, and the other rows have `sgn = 0`.
- **No degree check.** The short witness holds `u_i`, `ω_i`, the identifier blocks and the blinders
  as ring elements whose low coefficients are the digits; every constraint reads only the digits
  `Π` selects, so the higher coefficients are free and `decodeCA` ignores them.
- **Zero-knowledge** of one attempt is `ca_zk_adaptive` ([HyperLNP22: the CA
  protocol](#hyperlnp22-the-ca-protocol)), and the non-interactive argument's is `CP.caprot_zk`.

## HyperLNP22: the CA protocol

The protocol of `subsec:ca-protocol` runs the sum-check of HyperLNP22 on
`Q + λ_bal P_bal + λ_inv P_inv + εG`, proves `η̃(ζ') = v_η` in LNP22 next to `z̃(ζ) = v` and
`G(ζ) = g`, and proves `R^LU_CA`. `CA/Protocol.lean` is generic over the layout and the public
vectors, as `Lookup.lean` and `LookupSound.lean` are for `R_LU`; `CA/LNP22.lean` instantiates it.

| Paper | Lean |
|---|---|
| `Q + λ_bal P_bal + λ_inv P_inv` (with `εG`), its sum and degree | `CA/Protocol.lean`: `Qca`, `hsum_Qca`, `degreeOf_Qca_le` (`≤ #𝒯 + 2` when `#𝒯 ≥ 2`) |
| the final check with `v`, `v_η`, `g` | `CA/Protocol.lean`: `qcaVal` (public data only), `eval_Qca`, `AcceptsCA`, `accepts_iff_luckyCA` |
| the bad events and the case split | `CA/Protocol.lean`: `BadRunCA`, `ca_cases`; `prob_badXiInvCA_le` (`μ'/#𝔽` over `ξ_inv`), `prob_badLin_le` (`1/#𝔽` over `(λ_bal, λ_inv)`), `prob_luckyCA_le` (`(μ' + μ'')(#𝒯 + 2)/#𝔽` over `ζ`), with piece 2's `prob_badLam_le`, `prob_badXi_le`, `prob_badEps_le` |
| completeness of the run | `CA/Protocol.lean`: `caProto_complete` |
| the weights in the long witness, `η̃(ζ') = v_η` in LNP22 | `CA/LNP22.lean`: `etaOf`, `writeEta`, `addEta`, `x0''`, `rel_x0''_iff` |
| completeness (`app:ca-security`) | `CA/LNP22.lean`: `etaHon` (the honest weights), `weights_etaHon`, `scalarBalance_of_Dpoly`, `two_le_card_tab_caLU`, `ca_complete` |
| the extraction step | `CA/LNP22.lean`: `ca_extract` |
| the cheating prover and its trees | `CA/KS.lean`: `CAPre`, `CAMid`, `CAProver`, `cst₀`, `caEff`, `caStP_eff`, `calong`, `cae`, `caeη`, `append_cae`, `witAt_caEff`, `caAccAt`, `SepBad`, `sepBadAt`, `CARunBad`, `caRunBad_of`, `caRunBadAt`, `caBad`, `caSpec`, `caSpec_sound` |
| the separation error over `(ψ, θ, τ)` (`lemma:ca-separation`) | `CA/KS.lean`: `preP`, `prob_sepBad_le` (`(2n + L' − 3)/#𝔽`) |
| the error of the run over its six rounds | `CA/KS.lean`: `caMidP`, `prob_lookLam_le`, `prob_lookXi_le`, `prob_lookEps_le`, `prob_sumLucky_le`, `prob_caRunBad_le` (`lookErr + (μ' + 1)/#𝔽`) |
| knowledge soundness, one attempt (`app:ca-security`) | `CA/KS.lean`: `caPx`, `caBad_le`, `caRed₁`, `caRed₂`, `caRed₁Game_eq`, `caRed₂Game_eq`, `ca_ks`, `ca_ks_real`: `ε_acc ≤ Pr[witness of R^LU_CA] + 2/#C + (q^{−k} + B/#R_q + (2n + L' − 3)/#𝔽 + lookErr + (μ' + 1)/#𝔽) + Adv^MSIS(caRed₁) + t + Adv^MSIS(caRed₂)/t` for every trade-off `t > 0`, and with `(μ#𝒯 + 3μ + 3)/#𝔽` for `lookErr` (`μ = μ' + μ''`) and `2√Adv^MSIS(caRed₂)` at the best `t` |
| the parameters of one attempt and its honest messages | `CA/Params.lean`: `LkCh`, `CNIParams` (the basis, the layout, the placement of the weights, LNP22's parameters for `x_0''`, the decoders), `CNIParams.PPC`, `CNIParams.πC`, `CNIParams.cLU`, `CNIParams.LSt`, `CNIParams.CFits` (`x_0` fits `st₀`), `CNIParams.cx0` (`x_0''(ζ, v, g, v_η)`), `CNIParams.LC`, `CNIParams.Wt`, `CNIParams.cη` (the honest weights), `CNIParams.cw`, `CNIParams.cz`, `CNIParams.cv`, `CNIParams.cvη` |
| the honest messages' law (`app:ca-security`, zero-knowledge) | `CA/ZKFacts.lean`: `QcaQ` (`Q_CA` without the mask), `Qca_eq_QcaQ`, `degreeOf_QcaQ_le`, `eval_QcaQ`, `hsum_QcaQ` (`Σ_b Q_CA(b) = H` from the lookups, the weights and the balance), `rowNum_ones`, `etaHon_ηL`, `eqF_ones`, `eval_mle_etaHon` (`v_η = η̃₀(ζ') + η_L·Π_j ζ'_j`), `uniform_map_affine`, `prod_rowF_ne_zero` (a good `ζ` has nonzero row coordinates, `κ ≤ μ''`); `CA/ZK.lean`: `CView` (the CA lookup view), `CNIParams.cQQ`, `CNIParams.qcaOf`, `CNIParams.honestCA`, `CNIParams.simViewCA` (no witness), `CNIParams.honest_facts`, `CNIParams.honestCA_law_eq` (at a good `ζ` with defined weights, the honest messages are uniform `v`, uniform `v_η` and `scSim` of `Q_CA(ζ)`) |
| zero-knowledge of one attempt (`app:ca-security`) | `CA/ZKAdaptive.lean`: `CNIParams.CCh` (the CA challenges of a seed), `CNIParams.cfA`, `CNIParams.cFA`, `CNIParams.mixCA` (the real mixture: an undefined weight gives an aborted outcome with the seed), `CNIParams.simMixCA` (no witness), `CNIParams.mem_support_mixCA`, `CNIParams.caHonest_swap_le`, `ca_zk_adaptive` |

- **The order of the challenges.** The paper's messages are the digits (`t_A`); `(ψ, θ, τ)`;
  `η`, the masks and `G` (`t_B`), and `σ_G`; then `λ`, `ξ`, `ε`, `ξ_inv`, `(λ_bal, λ_inv)`, derived
  together and independent; then `ζ`. Each bound is over one challenge with everything earlier
  fixed, conditioning in the order `λ`, `ξ`, `ε` (piece 2's events), `ξ_inv`, `(λ_bal, λ_inv)`,
  `ζ`. With `ε` before the reduction challenges, piece 2's events and bounds apply unchanged and
  the reduction runs on `Q + εG` against `u_0 = H + εσ_G`; `ξ_inv` comes before `(λ_bal, λ_inv)`
  because the `λ`-bound's coefficients contain `Σ P_inv`.
- **Premises of the bounds.** `prob_badXiInvCA_le` and completeness need `2 ≠ 0` in `𝔽` (`q ≠ 2`);
  the degree premise `2 ≤ #𝒯` of `prob_luckyCA_le` always holds for the table `(β)`
  (`two_le_card_tab_caLU`).
- **What extraction gives.** `ca_extract` gives a witness of `R^LU_CA`; or some `D_A ≠ 0` with every
  weight defined and the scalar balance, to which `separation_cases` applies at an `A₀` fixed by the
  digits; or an event of `BadRunCA` for the data of the opening. As for `hyper_extract`, the
  opening comes first: that the digits are fixed before `(ψ, θ, τ)` (the binding of `t_A`) is
  proved generically (`LNP22.TreeSpec.extract_bound`) and instantiated in `ca_ks`: the separation
  event reads only the opening's digits `x̄` and `(ψ, θ, τ)`, and `sep_err_le` makes its bound
  uniform in the digits. The Fiat–Shamir order and the union over the `n_H` hash queries are in
  the non-interactive argument (`CP.caprot_ks`).
- **The CA protocol's model.** One attempt, interactive: `(ψ, θ, τ)` is a public-coin challenge
  after `t_A` (LNP22's pre-round), sampled `θ`, `τ`, `ψ`; `t_B` and `t_p` may depend on it. `R` is
  empty (`R^LU_CA` has no norm constraints, `K = 0`), so the error has no projection term. The CA
  rounds are LNP22's mid-rounds, with `σ_G` before `λ` and the sum-check strategy after
  `(λ_bal, λ_inv)`; the LNP22 statement is `x_0''(ζ, v, g, v_η)` (`caStP_eff`) with `A`, `A_ρ`
  from the coins and the rest of the public parameters `pp₀` fixed. The CA statement `(pp, x)` is
  fixed in advance, and the extracted digits are checked against it by `R^LU_CA`; `γ` plays no
  role, since `R^LU_CA` has no norm constraints. `n = x.length` is the paper's `ν`; the Lean `ν ≥ n`
  is `R^LU_CA`'s bound on the number of entries.
- **Against the paper.** The error has the terms of `thm:ca-protocol` for one hash query:
  `ε_CA = (2n + L' − 3)/#𝔽`; `ε_LU = (μ#𝒯 + 3μ + 3)/#𝔽`; `(μ' + 1)/#𝔽`; and LNP22's
  `2/#C + q^{−k} + B/#R_q` (`B/#R_q` stands for the paper's `q^{−d/2}`, under the hypothesis on
  `B`). The binding of `t_A` enters as `Adv^MSIS(caRed₁) + 2√Adv^MSIS(caRed₂)`, where the paper
  has `2 ε_bind`.
- **Any `η`.** `ca_extract` reads the weights from an arbitrary `e_η`. The honest weights are
  `(ψ − f(a_i))⁻¹` at the entry rows, any value at the last row and `0` at the blinder and padding
  rows, where blinder digits sit in identifier columns.
- **Completeness** assumes every weight defined. The restart when one is undefined is in the
  non-interactive argument (`CP.caprot_complete`): an attempt with an undefined weight restarts.
- **Zero-knowledge** (one attempt, non-abort, adaptive) is `ca_zk_adaptive`: the masks of
  `ẑ` hide `v`, and the uniform last-row weight `η_L` hides `v_η`.

## Fiat–Shamir (`FS/`)

The transform of `app:def-nizk` with restarts, for any public-coin protocol with aborts written as
one staged attempt. Round `i` hashes
`(i, pre … i ys)` with one random oracle, so two rounds never hash the same point.

| Paper | Lean (`FS/`) |
|---|---|
| a public-coin protocol with aborts, one attempt | `Protocol.lean`: `Causal` (round `i` reads only earlier answers), `FSProt` (`coinD`, `pre`, `attempt`, `preOf`, `preOf_attempt`, `check`, `root`, `first`, `root_pre`) |
| the rounds of hash queries | `Rounds.lean`: `hashQ`, `runRO_hashQ_some`, `runRO_hashQ_none`, `askRounds`, `sampRounds`, `cacheRounds`, `ansD`, `ansD_map_tail`, `probOutput_sampRounds` (fresh answers are uniform and independent), `runRO_askRounds_fresh` (no round's point cached: fresh answers, and the cache gains the rounds' points), `runRO_askRounds_cached` (every point cached: the cached answers), `cacheRounds_self`, `cacheRounds_of_forall_ne`, `cacheRounds_of_le`, `cacheRounds_congr`, `FSProt.RootsIn` (the first messages of the cached points), `FSProt.fresh_of_not_mem`, `FSProt.rootsIn_cacheRounds` |
| the random oracle's cache | `Cache.lean`: `runRO_query_bind`, `roImpl_inl_run`, `roImpl_inr_run_some`, `roImpl_inr_run_none` (one step), `runRO_cache_mono` (caches only grow), `NewIn`, `runRO_new_card_le` (a run with at most `Q` queries to `H` caches at most `Q` new points), `dropC`, `HitsD`, `runRO_agree_le`, `runRO_drop_le` (a run from a cache with the points of `D` dropped differs only if it caches a point of `D`) |
| views of attempts, hybrids, aborted first messages | `Views.lean`: `firstD` (the first accepted of `k` independent views), `firstD_succ_snoc` (the same law with the last view added at the end), `hybK`, `hyb`, `hyb_zero`, `hyb_last`, `hyb_real`, `hyb_sim`, `hybrid_le` (replacing the real views one at a time costs the sum of the one-view distances), `hybrid_mix_le` (the same under a mixture), `idealLoop`, `idealLoop_fst`, `aborted_roots_le` (a continuation that reads only the view hits an aborted attempt's first message with probability at most `k·Q·γ`), `FSProt.attD`, `FSProt.realView`, `FSProt.realView_eq`, `FSProt.attD_map_snd` |
| the simulator, the HVZK advantage, Core's game as a `PMF` | `ZK.lean`: `firstOf`, `firstOf_law`, `FSProt.programC`, `fsSim` (the first accepted simulated view, `H` programmed at its points, overwriting), `hvzkAdv` (one attempt, the chooser picking `(pp, x, w)`), `chooseRun`, `ChData`, `chooserOf` (`Setup` and `choose` as a `PMF`), `FSProt.guessK`, `FSProt.realCont`, `FSProt.hybD`, `fsArg_zkGameRealT_eq`, `fsArg_zkGameSimT_eq`, `mixPr_real_eq`, `mixPr_sim_eq` (Core's real and simulated games as `PMF` expressions), `hybrids_le` (hop C: `Σ_{k<T} hvzkAdv`) |
| hop A: the real prover on fresh tapes | `ZKReal.lean`: `FSProt.FreshT` (first messages avoiding the cached ones and each other), `FSProt.idealRunC` (fresh answers, every run attempt's points written), `FSProt.fsLoop_fresh_eq` (on a fresh tape the prover's run is the ideal run), `cacheRounds_apply`, `FSProt.programC_some`, `FSProt.programC_none`, `FSProt.idealRunC_cache` (the ideal cache is the programmed one except at the aborted attempts' first messages, where the programmed one is empty), `FSProt.idealRunC_law` (over the tape, the ideal run has the ideal loop's law), `FSProt.tape_not_fresh_le` (non-fresh tapes: at most `(T·n + C(T,2))·γ`) |
| zero-knowledge | `ZKProof.lean`: `FSProt.real_fresh_eq`, `FSProt.guessProb`, `FSProt.abortHitProb`, `FSProt.hopB_le` (hop B for one outcome of the ideal run), `FSProt.runG`, `FSProt.HitNew`, `FSProt.abortHitProb_le`, `FSProt.hit_le` (aborted attempts' points: `T·Q₂·γ`), `FSProt.realProb`, `FSProt.idealProb`, `FSProt.newHitProb`, `FSProt.idealHitProb`, `FSProt.notFresh`, `FSProt.tape_step`, `FSProt.outcome_le` (one outcome of the chooser: `(T·Q₁ + C(T,2) + T·Q₂)·γ` each way), `mem_support_chooserOf`, `fs_zk` |
| the transform with restarts | `Transform.lean`: `fsLoop` (at most `T` attempts, each with fresh coins; the proof is `none` if all abort), `fsVerify`, `fsVerify_none`, `fsArg` (a `TArgument` whose tape is the `T` attempts' coins), `FSProt.idealAtt` (one attempt with fresh uniform answers) |
| completeness | `Complete.lean`: `FSProt.toOuterMeasure_idealAtt`, `FSProt.tsum_first_mem_le`, `FSProt.verify_cached` (the verifier rereads an accepted attempt's answers), `FSProt.fsLoop_fail_le` (the induction over the attempts), `fs_complete` |
| hashing the transcript so far (`app:lnp22`, `fig:sc-protocol`, `fig:ca-protocol`) | `Chain.lean`: `before` (the answers before a round), `before_causal`, `FSProt.chain` (each round's input carries the earlier answers, and the proof carries all answers, checked against `H`), `FSProt.chain_check_iff` (the check pins the answers), `FSProt.chain_preOf_eq` (equal inputs carry equal earlier answers), `chainView`, `chainSim`, `FSProt.chain_idealAtt`, `FSProt.chain_realView`, `FSProt.hvzkAdv_chain`, `fs_complete_chain`, `fs_zk_chain` (completeness and zero-knowledge carry over, with the same bounds) |
| replaying a run (knowledge soundness, FS-E) | `Replay.lean`: `Ctx` (the cache, the history, the point and the continuation at a fresh query to `H`), `runH` (a run with its history: every query with its answer), `upTo` (the context at the `j`-th fresh query), `resume`, `runH_pure`, `runH_inl`, `runH_inr_some`, `runH_inr_none`, `upTo_pure`, `upTo_inl`, `upTo_inr_some`, `upTo_zero_inr_none`, `upTo_succ_inr_none`, `runH_fst` (`runRO`'s output and cache), `runH_eq_upTo` (the decomposition at the `j`-th fresh query), `upTo_done_of_bound` (no `Q`-th fresh query with at most `Q` queries), `replayTo` (replay from a log until the first fresh query to a point), `upTo_ctx` (a context's cache extends the start, its point is uncached, and replaying its history gives it back), `runH_hist`, `withLog_runH` (the game's log is the history), `qb_inr`, `qb_inl` (a query followed by a continuation is `queryBind`), `runH_cache_mono`, `runH_hist_cached` (every `H` entry a run appends is in its final cache), `upTo_ctx_earlier` (a context's history extends every earlier context's, with its answer) |
| fresh answers in sets fixed by the history (knowledge soundness, FS-E) | `Hit.lean`: `replayN` (the context and answer of the `j`-th fresh query, replayed from a log), `replayN_upTo`, `replayN_done`, `replayN_resume` (a resumed run's history labels its context), `replayN_eq_none_of_bound` (no fresh index at or past the query bound), `probEvent_replayN_le` (one fresh query: at most `ε`), `probEvent_hit_le` (a run with at most `Q` queries to `H`: at most `Q·ε`), `exists_replayN_of_new` (every point a run newly caches has a fresh index); at the queries of one kind: `tsum_upTo_pred_le` (the expected number of fresh queries to `P` is at most the bound on the queries to `P`), `probEvent_replayN_le_ctx` (a bound that depends on the context), `probEvent_exists_le_tsum` (a countable union bound), `probEvent_hit_le_pred` (`QP·ε` for sets, fixed by a query's index and context, that are empty off `P`; no bound on the other queries) |
| the first fresh query of a kind (`app:lookup-ks`) | `First.lean`: `firstIdx` (the first fresh query whose point satisfies `A`, read off a history), `ctxAt`, `ctxFirst` (the same, read off a later context; unlike `replayFirst`, both give the index), `replayN_hist_agree` (a context's history agrees with the run's at every earlier fresh index), `ctxFirst_eq` (from a later query's context, the run's first such query), `replayN_ctx` (a run's replayed `j`-th fresh query is a context of `upTo j`, from which the run resumed) |
| replaying to the first query with a property (FS-E) | `Root.lean`: `replayFirst` (replay until the first fresh query whose point satisfies `D`), `replayFirst_pure`, `replayFirst_inl_cons`, `replayFirst_inr_some_cons`, `replayFirst_inr_none_D`, `replayFirst_inr_none_cons`, `replayFirst_inl_inv`, `replayFirst_inr_some_inv`, `replayFirst_inr_none_inv`, `replayFirst_append` (replays only read what they consume), `replayFirst_spec` (`D` holds at the result's point, and at no point it freshly cached), `replayFirst_run` (on a real run's history, the result is the run's `j`-th fresh context), `upTo_ctx_first` (a root context is what the replay of its history returns), `replayFirst_isSome` |
| the knowledge-soundness game as one run (FS-E) | `KSPrep.lean`: `runH_bind` (runs compose), `ksGameT_eq` (the game is `Setup`, the prover's run with history, the verifier's run from there, and the extractor on the prover's history), `roundEntries`, `roundEntries_congr`, `runH_askRounds_hist` (the verifier's history), `verEntries`, `verify_hist_accept` (an accepting verifier's history is the proof's points with the answers it carries) |
| scanning lazily or with a table (FS-E) | `Table.lean` (namespace `CALLA`): `pmfPi_update_bind`, `pmfPiF_update_bind` (drawing a coordinate afresh from `q` gives the product with `q` there), `pmfPi_resample`, `pmfPiF_resample` (resampling a coordinate of an independent product keeps its law), `pmfPiF_update_map` (a function of the other coordinates does not see that coordinate's law), `pmfPiF_indep` (a coordinate is independent of the others), `scanT` (the table scan), `scanL` (the lazy scan), `scanT_nil`, `scanT_zero`, `scanT_cons`, `scanT_update`, `scanL_eq` (the lazy scan of a list without repetitions is the table scan) |
| finding the tree (FS-E) | `Tree.lean`: `lawP` (a computation's law as a `PMF`), `lawP_bind`, `lawP_pure`, `lawP_map`, `lawP_uniform`, `lawP_scanM`, `probEvent_eq_lawP`, `uniform_bind_equiv`, `others`, `card_lonely_le` (in any table, at most two challenges are accepted with fewer than two other accepted ones), `avg_lonely_le`, `scanOthers` (the scan of the other challenges), `contLaw`, `others_lt_of_scanT`, `lawP_scanOthers`, `fail_at_le`, `scanOthers_fail_le` (one context: accepted, and the scan finds fewer than two others, at most `2/#C`), `probEvent_bind_le_bind`, `probEvent_pure_le_pure`, `mem_support_runH_of_resume`, `resume_replay`, `mem_roundEntries`, `ksMain_accept` (an accepted combined run caches the proof's answers at its points), `lastPt`, `treeOf` (the found tree of a combined run), `ctxCont`, `per_ctx_le`, `tree_found_le` (accepted while no tree is found: at most `(Q + r)·2/#C`) |
| found trees are valid (FS-E) | `Valid.lean`: `mem_support_scanM` (the scan's finds are distinct entries of the list, each found by its continuation), `runH_mem_support` (a run's output is a possible output), `fresh_ctx` (a point a run cached has its fresh context, from which the run resumed), `ksMain_out` (an accepted run passes the check with its proof's answers, and its statement is a prover output), `accAt_eq_some`, `scanned_valid`, `twoOf_eq_some`, `treeOf_valid` (a found tree is a valid tree at the run's statement, starting with its proof) |
| binding at the root context (FS-E) | `Bind.lean`: `replayN_genuine` (a real run's `j`-th fresh context is in `upTo j`'s support), `replayN_index_unique` (a context has one fresh index), `KRes`, `KCtx`, `IsRoot`, `rootCtxOf` (the first fresh query with the proof's root), `openOf`, `openAt` (the opening law at a context), `Ostar` (the most likely opening), `Ostar_max`, `δAt`, `BindFail`, `isRoot_of_rootCtxOf`, `bind_decomp` (the opening differs from `Ostar` with probability at most `Σ_j E_{c ∼ upTo j}[1{root} δ(c)]`) |
| the binding reduction (FS-E) | `Red2.lean`: `two_mul_le_add_sq_div` (`2δ ≤ θ + δ²/θ`), `probEvent_finset_sum_le` (disjoint events add up to at most their union), `probEvent_some_ne`, `probEvent_isSome`, `δAt_le_ne` (every opening leaves at least `δ(c)` to the others), `δAt_le_sum`, `δAt_sq_le` (two continuations give different openings with probability at least `δ(c)²`), `openOf_eq_some`, `sol2`, `sol2_eq`, `red₂Fork`, `red₂Full`, `red₂` (find the tree, fork at its root context), `red₂_ge` (`red₂` succeeds with probability at least `Σ_j E[1{root} δ(c)²]`), `binding_le` (`2·Pr[opening ≠ Ostar] ≤ (Q + r)·θ + Adv(red₂)/θ`) |
| the extractor's gate (FS-E) | `Gate.lean`: `runH_cached_in_hist` (a run caches only what it queried), `probEvent_runH_history` (an event of the output and cache does not see the starting history), `fsVerify_queryBound`, `verify_cache_accept`, `gate_le` (an accepted proof that is not gated: at most `r/#Y`) |
| bad earlier answers (FS-E) | `Bad.lean`: `rootCtx` (a context's root context, from its history), `badSet` (bad for `Ostar` at the root context), `BadHit`, `rootCtx_of_round` (a round's fresh context replays to the run's root context), `bad_le` (bad earlier answers for `Ostar`: at most `(Q + r)·ε`) |
| knowledge soundness of the chained transform (FS-E) | `KS.lean`: `probEvent_bind_le_const`, `richRun`, `sol1`, `red₁` (find the tree, output its solution), `InlHit`, `mem_support_richRun`, `red₁_ge`, `jointRun`, `comb`, `ksMain_split`, `gamePP`, `game_pp_le` (at fixed public parameters: not gated, no tree, a solution, an opening other than `Ostar`, or a bad earlier answer), `solAdv` (a reduction's advantage over `Setup`), `solAdv_eq`, `ksAdvT_eq`, `fs_ks` (θ-form: `2·ksAdvT ≤ 2·(r/#Y + (Q + r)·2/#C + (Q + r)·ε + Adv(red₁)) + (Q + r)·θ + Adv(red₂)/θ`), `fs_ks_real` (`ksAdvT ≤ r/#Y + (Q + r)·2/#C + (Q + r)·ε + Adv(red₁) + √((Q + r)·Adv(red₂))`) |
| `lemma:sc-unique` | `Unique.lean`: `sc_core` (`(Σ_{o ≠ o*} p o)·Σ p ≤ Σ_{o ≠ o'} p o · p o'`), `cont`, `contP` (the continuation's mass on `o` from a context), `starO` (`o*_j`), `contP_le_starO`, `condO` (the continuation conditioned on returning `j`), `firstRun` (the run cut at its `j`-th fresh query), `rerunStep`, `rerunLaw` (the rerun adversary's law), `DiffPair`, `sc_ctx` (one context), `sc_unique`; at all queries: `HRun`, `condRun` (a rerun that returns `(j, o')`), `rerunStepAll`, `rerunAdv` (the paper's `𝒟`: a run, then a rerun from the context at the query it returns, keeping both runs), `DiffRuns`, `mem_support_lawP`, `condO_apply_of_ne`, `contP_ne_zero`, `mem_support_condRun`, `mem_support_rerunAdv` (two runs resumed from the same context), `condO_le_rerunStepAll`, `sc_ctx_runs`, `tsum_probOutput_bind_mul`, `sc_unique_all` (some `(j, o)` with `o ≠ o*_j`: at most `𝒟`'s chance of two different values), `starO_ctxFirst` (`o*` read off any later query with the key is the first query's), `rerunAdv_diff_le_of` (two runs of `𝒟` with different openings share the key of their first query) |
| the extractor's expected cost (FS-E) | `Runs.lean`: `scanMC` (the scan with the number of continuations it runs), `fst_scanMC`, `countT`, `countT_cons`, `countT_update`, `countT_update_self`, `lawP_count_scanMC` (the count's law with a table of continuations), `sum_scanRuns_good_le` (ACK21's count without the first run), `getOthers`, `scanOthersRuns`, `lawP_getOthers`, `lawP_scanOthersRuns`, `law_runs_at`, `runs_at_le` (per context: at most `2` continuations in expectation), `lawP_congr`, `mean_bind`, `mean_pure`, `mean_bind_le_const`, `mean_bind_le_bind`, `mean_le_sum`, `fsTreeFromC`, `fst_fsTreeFromC`, `fsTreeC`, `fst_fsTreeC` (the count's first component is the extractor's tree), `fsRuns`, `verify_gated_accept` (a gated proof is accepted), `runsOf`, `runs_le_comb`, `runs_comb_le`, `fsExt_runs` (the extractor runs at most `2·(Q + r)` continuations in expectation) |
| the knowledge record and the replay extractor (FS-E) | `KSRec.lean`: `ValidTree` (three accepted chained proofs with the same last input and distinct decoded challenges), `KSRec` (the last round, the decoder `Y ≃ C × Z`, the good statements, extraction, binding, witnesses, the bad sets and their bound), `scanM` (the lazy scan as a computation), `lawO`, `probT_map`, `probT_scanM` (its law is the lazy `PMF` scan), `ksMain` (the prover, then the verifier), `askRounds_queryBound`, `ksMain_queryBound` (at most `Q + r` queries to `H`), `accAt`, `scanEntry`, `twoOf`, `twoOf_eq_none`, `gateOK` (every verifier point is in the prover's log with the carried answer, and the check holds), `fsTreeFrom` (the found tree from a history: replay to the first fresh query to the proof's last point, then scan the challenges in a uniformly random order), `fsTree`, `witOfTree`, `fsExt` (the extractor: the found tree's witness) |

- **The collision term.** An attempt's answers are fresh unless an earlier attempt cached one of
  its hash inputs. On such a cache hit the answer depends on the coins, so a bound for fixed answers
  says nothing. Rounds never share a point, so a hit needs two attempts with the same first message
  (`FSProt.root_pre`): `C(T,2)·γ`. For LNP22, `γ = q^{−(d−1)k}`: the pad of `t_p` is uniform on
  `{ct = 0}^k` (`LNP22.padD_le`), and HyperLNP22's and the CA protocol's instances use the same
  bound.
- **Zero-knowledge** (`fs_zk`), in three hops per outcome of the adversary's choice:
  - **A.** On a fresh tape, the prover's answers are fresh. A tape is not fresh with probability at
    most `(T·Q₁ + C(T,2))·γ`, since the cache after `choose` holds at most `Q₁` points.
  - **B.** The aborted attempts' points are dropped. The guess phase notices only if it queries
    one, with probability at most `T·Q₂·γ`: after an abort, nothing reads that attempt's coins, so
    the bound needs no conditioning on the abort.
  - **C.** `T` hybrids replace the real views by simulated ones, at the cost of `Σ_k hvzkAdv`; the
    last game is the simulator's. The simulator programs `H` and overwrites, so every collision is
    paid on the real side, and only the real first message's `γ` appears.
- **Averaged hypotheses.** `a` and `δ` are probabilities over the coins and fresh uniform answers,
  as the interactive theorems give them (acceptance needs short offsets, which hold for most
  challenges), not bounds for every answer.

## Commit-then-prove (`CP/`)

LNP22 as the black box of `section:lnp22`: its statement contains `cm = (t_A, t_B)`, the prover
commits to `x`, then to `m` (possibly after challenges on `t_A`), then proves constraints chosen
after `cm`. The outer protocol and LNP22 share one random oracle; the outer protocol queries the
points of a set `D` only, LNP22 none of them.

| Paper | Lean (`CP/`) |
|---|---|
| the commit-then-prove interface, `ε^FS_LNP22`, `Adv_LNP22` (`section:lnp22`) | `Argument.lean`: `Avoids`, `Within` (queries off, or only at, the points of `D`), `CPArg`, `CPArg.Off`, `CPArg.completeGame`, `CPArg.CompletenessErrorAvg` (choosers that query `H` only at `D`), `CompletenessErrorAvg.mono`, `CPArg.toKS`, `CPArg.ksAdv` (statements `(t_A, t_B, constraints)`), `HideAdv`, `CPArg.hideGame`, `CPArg.hideAdv` (the hiding of `(t_A, t_B)` against an adversary that chooses `m` after `t_A`: the paper's `Adv_MLWE`), `CPArg.Binding`, `CPArg.BindingA` (two witnesses for one `cm`, or one `t_A`, with different openings give a solution), `ZKAdv` (`x`, then `m` after `t_A`, then the constraints after `t_B`), `Sim` (the rest of the proof from the real `cm`), `CPArg.zkGame` (the challenger computes `cm` with its own `ρ`), `CPArg.tapes`, `CPArg.zkAdv`, `CPArg.zkAdv_eq_zero_of_not_honest` |
| the lookup argument over the commit-then-prove LNP22 (`fig:sc-protocol`, `app:lookup-ni`) | `Lookup/Prot.lean`: `LuParams` (the basis, the table, the layout, the decoders of `(λ, ξ, ε)` and `ζ_j`), `LuIn` (the outer hash inputs: the statement, `cm`, `σ_G`, the transcript so far including the earlier challenges), `LuProof` (it carries the challenges, which the verifier checks against `H`), `pfx`, `scStrat`, `scProve` (the honest rounds), `askAll` (the verifier's queries), `LuStmt`, `LuCP`, `luPoly` (`Q + εG`), `LuSt`, `luChB` (the lookup coins and `m_u ++ e`), `LuData`, `luChC` (the lookup rounds after `cm`), `luProve`, `luVerify`, `luArg` |
| the simulated zero-knowledge game as a hiding game | `ZKHide.lean`: `CPArg.zkHideP` (a zero-knowledge adversary with a prover, as an adversary against the hiding of `cm`), `CPArg.zkHide` (with the simulator), `zkGame_true_eq_hideGame_false`, `mixPr_zk_true_eq_hide_false` (with the real `cm`, its hiding game is the simulated side) |
| fresh challenges are uniform (`app:lookup-zk`) | `Fresh.lean`: `ζOf`, `scOf`, `cacheOf` (the rounds' challenges, polynomials and cache for answers drawn up front), `ζOf_succ`, `ζOf_succ_of_ge`, `roundsAlong_ζOf`, `scOf_succ`, `scOf_succ_of_ge`, `ζOf_congr`, `scOf_congr`, `cacheOf_congr`, `cacheOf_apply`, `cacheFrom` (the cache read off a transcript), `ζOf_full`, `scOf_full`, `cacheOf_eq_cacheFrom`, `scProve_fresh` (from a cache without the rounds' inputs, the rounds are those of uniform answers drawn up front), `rounds_fresh`, `probOutput_rounds_fresh` (the challenge query too, then any continuation), `runRO_cache_list` (a run with at most `Q` queries caches at most `Q` new points) |
| zero-knowledge (`thm:lookup`, `app:lookup-zk`, `fig:zk-hybrids`) | `Lookup/ZK.lean`: `εMask`, `uniform_pi_eq`, `uniform_map_coord`, `tsum_mul_comp`, `probOutput_uniform_eq`, `tsum3_comm`, `tsum_mul_bind`, `tsum_prob_mul_le_one`, `mixPr_congr`, `mixPr_prod_fst`, `mixPr_prod_snd`, `mixPr_le_add`, `simStrat` (the sum-check simulator as a strategy), `coeffsOf_polyOf`, `eval_polyOf`, `coeffsOf_simStrat`, `finalClaim_simStrat`, `luMk`, `datR`, `datS` (the honest and the simulated lookup data), `datR_law_eq` (at a good `ζ` they have one law: `Hyper.honestLU_law_eq`), `luSimRest`, `luSim` (the paper's simulator), `LuHonest`, `luZKRed` (LNP22's adversary), `luHideRed` (the adversary against hiding), `PtA`, `tailΨ`, `datCache`, `fresh_of_good`, `realTail_eq`, `simTail_eq` (the tails with fresh rounds), `tails_close` (`ε_mask`), `prob_bad_le` (`Q₁/#𝔽`), `tsum_pr_add_le`, `prefix_close`, `hide_true_eq`, `sim_eq`, `luChB_run`, `probOutput_bind_eq_zero`, `cpRh_of_honest`, `real_eq_cpFalse` (`Game_0` is LNP22's real game), `cpTrue_eq_hideFalse` (`Game_1` is the hiding game), `tsum_pr_add_const_le`, `hide_sim_close` (`Game_2` and `Game_4`), `lookup_zk` (`zkAdvT ≤ cp.zkAdv + cp.hideAdv + ε_mask + Q₁/#𝔽`) |
| knowledge soundness (`thm:lookup`, `app:lookup-ks`) | `Lookup/KS.lean`: `εLU`, `hit_le_εLU` (`(Q + 1)` challenge and `Q + μ` round queries give `(Q + 1)·ε_LU`), `qb_withLog`, `qb_liftComp`, `qb_hashQ`, `qb_askAll`, `runRO_map`, `probEvent_bind_drop`, `probEvent_runRO_runH`, `askAll_support`, `pfx_inj` (a round's input fixes the round, its polynomial and the earlier challenges), `LuCns`, `luSt`, `luInner` (the prover that outputs `(cm, x_0')` and LNP22's proof), `luOpen`, `luLimbs`, `luE`, `luExt` (LNP22's extractor on `luInner`, then the limbs), `LuOut`, `luExp` (the experiment: `𝒫*`, the verifier, the extractor), `PtOf`, `luOut` (valid: the first query with the proof's `(t_A, t_B)`, and the opening), `lkBadO`, `qO`, `roundBadAt`, `lu_bad_of_extract` (an accepted valid outcome whose limbs are no witness has a bad challenge or round, `lemma:sc-bad`), `ChPt`, `RdPt`, `qb_luOuter_ch`, `qb_luOuter_rd`, `qb_luExp` (the experiment's queries of a kind), `luOuter_accept`, `luExp_accept`, `luOut_eq_some`, `luInnerExp`, `LuFail`, `ksGameT_luArg`, `ksGame_luInner`, `probEvent_luExp_inner`, `ksAdvT_luArg`, `ksAdv_luInner` (both games as runs of the experiment), `luStar` (`o*` of a query's first `(t_A, t_B)` query), `chBad`, `rdBad`, `probEvent_uniform_map`, `prob_chBad_le`, `prob_rdBad_le`, `luBind` (the adversary against binding), `rerunAdv_diff_le` (different openings for the same `(t_A, t_B)`: an MSIS solution), `sum_msis_le`, `luFail_le` (the three events of `app:lookup-ks` at fixed `pp`), `lookup_ks` (`ksAdvT ≤ cp.ksAdv + (Q + 1)·ε_LU + Adv^MSIS(luBind)`) |
| the CA argument over the commit-then-prove LNP22 (`fig:ca-protocol`, `app:ca-security`) | `CA/Prot.lean`: `piD` (independent tapes for the restarts), `CaCh`, `DCA`, `CaLC`, `CaParams` (the basis, the layout, the placement of the weights, the decoders of `(θ, τ, ψ)`, the challenge and `ζ_j`), `CaPP`, `CaCns`, `CaCP`, `CaIn` (the outer hash inputs: the statement and `t_A`; then `(θ, τ, ψ)`, `t_B`, `σ_G`; then the challenge and the rounds so far), `CaProof`, `CaParams.cLU`, `CaParams.cx0` (`x_0''` with `pp`'s key), `CaParams.cη`, `CaParams.cm`, `CaParams.cz`, `CaParams.cQ`, `CaParams.cv`, `CaParams.cvη`, `CaParams.cg`, `CaParams.acc`, `caChB`, `caChC`, `caAtt` (one attempt, `none` on an undefined weight), `caRetry`, `caProve`, `caOuter`, `CaParams.caLSt` (LNP22's statement for a proof, a dummy for `⊥`), `caPi`, `caOuterO`, `caVerify` (LNP22's verifier first, then the outer checks, which reject `⊥`), `caArg` |
| knowledge soundness of the CA argument (`thm:ca-protocol`, `app:ca-security`) | `CA/KS.lean`: `εCA`, `CAChBad` (the bad challenge: the lookup events and the two reduction events), `caRunBad_cases`, `caChP`, `caChP_eq`, `prob_caChBad_le`, `CaLS`, `CaOpen`, `CaProver`, `CaExtr`, `CaOut`, `caEo`, `caEηo`, `append_caEo`, `caInner`, `caExt`, `caExp`, `caInnerExp`, `CaFail`, `caEaPt`, `caChPt`, `caRdPt`, `caPtA`, `caPtAB` (the points with `t_A`, with `(t_A, t_B)`), `caKeyA`, `caKeyAB`, `caPtA_key`, `caPtAB_key`, `caOutA`, `caOutAB` (the first query with the key, and `x̄`, resp. `(x̄, m̄)`), `caOutA_eq_some`, `caOutAB_eq_some`, `CaParams.qO`, `CaParams.chBadO`, `CaParams.bad_of_extract` (`lemma:ca-bad` (ii), with `ca_extract`), `qb_caOuter_ea`, `qb_caOuter_ch`, `qb_caOuter_rd`, `qb_caOuterO`, `qb_caExp`, `caOuter_accept`, `caExp_accept`, `ksGameT_caArg`, `ksGame_caInner`, `probEvent_caExp_inner`, `ksAdvT_caArg`, `ksAdv_caInner`, `caStarA`, `caStarAB`, `caEarlyBad`, `caChBad`, `caRdBad`, `caBindA`, `caBindAB`, `prob_caEarlyBad_le`, `prob_caChBadY_le`, `prob_caRdBad_le`, `caDiffA_le`, `caDiffAB_le`, `caFail_le`, `caprot_ks` |
| the law of the honest CA data (`app:ca-security`, zero-knowledge) | `CA/ZKLaw.lean`: `CaParams.qcaOf`, `CaParams.cQQ`, `CaParams.cQ_eq`, `CaParams.datR` (the honest CA data), `CaParams.u₀`, `CaParams.datS` (the simulator's), `CaParams.honest_facts`, `CaParams.datR_law_eq` (at a good `ζ` with defined weights, one law) |
| zero-knowledge of the CA argument (`thm:ca-protocol`, `app:ca-security`, `fig:zk-hybrids`) | `CA/ZK.lean`: `CaZKAdv`, `caMk`, `CaHonest`, `CaGood` (every weight defined), `caSimRest`, `caSim` (the paper's simulator), `caσ₀`, `caZKRed`, `caHideRed`, `caGoodRed` (the reductions to `Adv_LNP22` and the two hiding advantages), `caG0` (`Game_0`: no restart, guarded by `Good`), `caG4` (`Game_4`, guarded), `tsum_mul_pmfBind`, `caTailΨ`, `caDatCache`, `CaFresh`, `caRealTail_eq`, `caSimTail_eq`, `caTails_close`, `CaBadTA`, `ca_prob_bad_le`, `caFresh_of_good`, `probOutput_hashQ_fresh`, `probOutput_liftM_bind`, `caRealP`, `caSimP`, `caSimP'`, `caPrefix_close` (`Game_2 → Game_4`: `ε_mask + Q₁/#𝔽`), `probOutput_RO_bind_le_add_event`, `probOutput_RO_bind_mono`, `caNotGood_le` (`Pr[¬Good] ≤ Q₁/#𝔽 + n/#𝔽` at a uniform `t_A`), `caSimP_guard`, `caHide_true_eq`, `caG4_eq`, `caSimT_eq`, `caReal_eq`, `caG0_eq`, `caGood_hide_eq`, `caRestart_le` (the restarts cost `Pr[¬Good]`), `caRh_of_honest`, `caG0_eq_cpFalse`, `caCpTrue_eq_hideFalse`, `tsum_choose_le`, `tsum_choose_const_le`, `mixPr_mono`, `mixPr_le_add₂`, `mixPr_le_const`, `caReal_le`, `caHideG4_close`, `caG4Sim_close`, `caNGu_le`, `caprot_zk` |
| completeness of the CA argument (`thm:ca-protocol`, `app:ca-security`) | `CA/Complete.lean`: `probOutput_bind_le_add_const`, `probOutput_bind_le_add_event`, `CaParams.rel_cx0` (the honest opening satisfies `x_0''` whatever the weights), `CaParams.acc_hon` (with defined weights, the honest messages pass, `ca_complete`), `caChC_cache`, `caVerify_eq`, `caprot_complete` (the first attempt is LNP22's completeness game with three choosers; its early challenge is the first query, so a weight is undefined with probability at most `n/#𝔽`) |
| completeness (`thm:lookup`, `app:lookup-zk`) | `Lookup/Complete.lean`: `within_liftComp`, `within_pure`, `within_bind`, `within_hashQ`, `within_scProve` (the honest choosers query `H` only at outer points), `hashQ_cached`, `mem_support_runRO_bind`, `pfx_congr`, `scProve_cache` (the prover's rounds leave their answers in the cache), `askAll_cached` (the verifier reads them), `luChC_cache`, `lu_accepts` (the honest messages pass, `hyper_complete`), `luVerify_eq` (from the prover's cache, the verifier is LNP22's), `run'_bind_congr`, `lookup_complete` (on average over `Setup`, the completeness error of the commit-then-prove LNP22) |

## The arguments (`Args/`)

Each argument for one of CALLA's relations composes an arithmetization with a non-interactive
argument (`composeT`, `lemma:arith-composition`), on a concrete `Setup` that draws the LNP22 key
uniformly. The hypotheses about CALLA's side (the `Setup`'s laws, the statements' shape, short
honest witnesses, the pads) are discharged; those about LNP22's instantiation (the hash decoder,
the challenge set, the numeric conditions) stay explicit.

| Paper | Lean (`CALLA/Args/`) |
|---|---|
| (generic pieces) | `Common.lean`: `isQueryBoundP_mapProver`, `isQueryBoundP_mapZK_choose`, `isQueryBoundP_mapZK_guess` (the composition keeps the bounds on queries to `H`), `probT_eq_map_lawP`, `uniform_bind_bind`, `keySetup` (the key `keyOf A Mt` with `Mt` and `A` uniform), `keyG`, `keyKS`, `keySetupKS`, `fromCols_keyKS`, `keyEquiv`, `keyOf_eq_keyKS`, `probT_keySetup` (zero-knowledge's split: the rows `[A_ρ; B; B_p; B_Φ]` first), `mem_keyG`, `keySetupZK`, `lawP_keySetupZK`, `mem_keySetupZK` (the same split as laws, for `LNP22.cp_zk` and `LNP22.cp_hide`), `lawP_keySetup` (knowledge soundness's split: `[A ‖ A_ρ]` first), `mem_keySetupKS`, `mem_keySetup`, `inorm_liftCoef` (the integer norm of the lifted coefficients is `cnorm`); the error formulas `completenessErr`, `knowledgeErr` (`κ(Q)`), `zkErr`; `LedgerStmt` (the statements of `R_CT` and `R_CA`) |
| `R_CT`'s argument from LNP22: CALLA's side | `CTLNP22.lean`: `VCT`, `PPCT` (`V`'s type and the parameters' type), `ctV` (the uniform `V`), `mkCT` (the parameters: `V`, the key, and `pa.st₀`'s mask placement and widths), `ctSetup` (CALLA's `Setup`: `V` and the key uniform), `famCT` (the honest family: the images of `ctMap`), `ctMap_pp`, `ctMap_mkCT` (at a point of the `Setup`, a CT statement is `pa.st₀` with the key and its own constraints, in both branches of `ctMap`), `ctGood` (`ni_ks`'s good statements), `ctFam` (`ni_zk`'s shape), `norms_ctMap`, `βCT`, `cnorm_le_βCT` (a witness of `R_LNP22(1)` at a CT statement has `cnorm ≤ √(νL + νmd + ν²L)`: the norm constraints cover every slot), `ctT` (`hT` from the challenges' `ShortMul η_c` and `η_c · βCT ≤ T_z`) |
| `R_CT`'s argument from LNP22: the argument | `CTLNP22.lean`: `CTLNP22Arith` (the arithmetic conditions), `arCT` (`ctToLNP22.onImage`), `ctLNP22Arg` (`composeT` of `LNP22.niArg` on `famCT` with `arCT`); the hypotheses as structures `CTLNP22ParamsFit` (an honest run fits the parameters) and `CTLNP22Knowledge` (the data of the extractor); `CTWit`, `CTLNP22Proof`, `CTLNP22Hash`, `CTLNP22Prover`, `CTLNP22ZKAdv`, `ctLNP22Ledger`; the named extractor, reductions and errors `CTLNP22Knowledge.extractor`, `.msis₁`, `.msis₂`, `.err`, `ctLNP22MLWE`, `ctLNP22ZKErr`, `ctLNP22AttemptErr`, `ctLNP22SimD`, `ctLNP22Sim`; `ctLNP22_complete`, `ctLNP22_zk`, `ctLNP22_ks` (`composeT_*` then `ni_*`, with CALLA's side discharged) |
| `R_CT`'s argument from the lookup argument (`subsec:ct-circuits`): CALLA's side | `CTHyper.lean`: `HKParams` (`ctToHyper`'s parameters with the key `pp'` of `x_0'`), `πH`, `PPH` (the parameters' type), `keyH` (`pp'`), `ctHMap` (`ctLUMap`'s statement without its table, with `pp'`), `luOf_ctHMap` (with `ctLUStmt`'s table it is `ctLUMap`'s, in both branches), `ctToH` (`ctToHyper` with the key added, for a table `tab` equal to `ctLUStmt`'s), `CTLuStmt`, `CTHyperLNP22Params` (the lookup argument's parameters `lp` and LNP22's `pa`), `ctHyperLNP22Ledger`, `mkH`, `otherH`, `ctHSetup` (CALLA's `Setup`: `V`, `pp'` and `abd` uniform, `σ` and `σ_ρ` LNP22's), `famH` (the honest family: the images of `ctHMap`), `fits_ctHMap` (a CT lookup statement fits `st₀`: no norm constraints, `K = 0`), `ctHyperLNP22Pinned` (on the `Setup`'s support every `x_0'` is pinned: `st₀` with the key `pp'`), `abs_valMinAbs_le_val`, `coefs_bound_ctLU` (every coefficient of a short witness is a digit in the table or a degree zero, so at most `2^ℓ − 1`), `cnorm_le_of_coef`, `βLU`, `cnorm_le_βLU` (a witness of `R_LU(1)` at a CT lookup statement has `cnorm ≤ (2^ℓ − 1)·√(mW·d)`, with no condition on `q`), `ctHT` (`T_z` from the challenges' `ShortMul η_c` and `η_c · βLU ≤ T_z`); one hash: a classical decidability on `CP.LuIn`, `avoids_mono`, `nonOuter_of_within`, `nonOuter_of_hQuery` (queries within the outer points, or bounded, are bounded off them), `CTIn` (the lookup's hash inputs), `CTX` (LNP22's chained domain over them), `ctEnc` (the lookup's points, `inl`), `ctEnc_injective`, `range_ctEnc_sub` (they are LNP22's outer points) |
| `R_CT`'s argument from the lookup argument: the argument | `CTHyper.lean`: `two_ne_zero_of_hq` (`2 ≠ 0` in `𝔽` from the table condition and `ν ≥ 1`), `CTHyperLNP22Arith`, `arH` (`ctToH.onImage`), `ctHyperLNP22CP` (`LNP22.cpArg` under the key `pp'`), `ctHyperLNP22Lu` (`CP.luArg` over it on `famH`), `ctHyperLNP22Arg` (`composeT` of `ctHyperLNP22Lu` with `arH`); `CTHyperLNP22Proof`, `CTHyperLNP22Prover`, `CTHyperLNP22ZKAdv`; the hypotheses as structures `CTHyperLNP22ParamsFit` and `CTHyperLNP22Knowledge`; `ctHyperLNP22Rh` (`CP.lookup_*`'s `hRh` on the `Setup`'s support), `ctHyperLNP22CompErr`, `ctHyperLNP22_complete` (`composeT_completeAvg`, `CP.lookup_complete`, `LNP22.cp_complete`); `CTHyperLNP22Knowledge.ε`, `.hBad` (`LNP22.cpBad_le`), `.record`, `.E`, `.extractor`, `ctHyperLNP22SetupKS`, `.msis₁`, `.msis₂` (LNP22's reductions), `.errLNP22` (`ε^FS_LNP22`), `.bind` (`ε_bind`, `CP.luBind`), `.err` (`ε^FS_LNP22 + (Q + 1)·ε_LU + ε_bind`), `ctHyperLNP22_ks` (`composeT_ks`, `CP.lookup_ks`, `LNP22.cp_ks`); `ctHyperLNP22SetupZK`, `ctHyperLNP22CPSim`, `ctHyperLNP22SimD`, `ctHyperLNP22Sim`, `ctHyperLNP22ZKRed`, `ctHyperLNP22HideRed`, `ctHyperLNP22AdvLNP22` (`Adv_LNP22`), `ctHyperLNP22AdvMLWE` (`Adv_MLWE`), `ctHyperLNP22ZKErr` (`thm:lookup`'s simulation advantage), `ctHyperLNP22_zk` (`composeT_zk`, `CP.lookup_zk`), `ctHyperLNP22LNP22ZKErr`, `ctHyperLNP22AdvLNP22_le` (`LNP22.cp_zk`, `LNP22.mknapAdv_le_mlweAdv`), `ctHyperLNP22AdvMLWE_le` (`LNP22.cp_hide_mlwe`), `ctHyperLNP22ZKErrMLWE`, `ctHyperLNP22_zk_mlwe` |
| `R_CA`'s argument (`app:ca-security`): CALLA's side | `CA.lean`: `CAArith`, `caToNI` (`caArith` with `x.length = n` on both sides; `map` is the identity), `VCA`, `CAParams` (the CA argument's parameters `ca` and LNP22's `pa`), `keyC` (`pp''`), `caLedger`, `mkCA` (the parameters: `V`, `abd`, LNP22's `σ` and `σ_ρ`, the key `pp''`), `otherCA`, `caSetup` (CALLA's `Setup`: `V`, `pp''` and `abd` uniform), `cfits_mkCA` (`caLUStmt`'s `x_0` fits `st₀`: `K = 0` and the `Setup`'s `σ`s), `caPinned` (on the `Setup`'s support every `x_0''` is pinned: `st₀` with the key `pp''`), `DigitsLt`, `coefs_ofDigits_lt`, `coefs_encodeCA_lt` (every coefficient of `encodeCA w` is a digit or `0`), `digits_of_rcalu` (the range check covers every entry, padding included), `βCA`, `cnorm_le_βCA` (`cnorm ≤ (2^ℓ − 1)·√(mWCA·d)`), `caT` (`T_z` from the challenges' `ShortMul η_c` and `η_c · βCA ≤ T_z`); one hash: a classical decidability on `CP.CaIn`, `CAIn`, `CAX`, `caEnc` (the CA argument's points, `inl`), `caEnc_injective`, `range_caEnc_sub` |
| `R_CA`'s argument: the argument | `CA.lean`: `arCA` (`caToNI` at the parameters' type), `caCP` (`LNP22.cpArg` under the key `pp''`), `caProt` (`CP.caArg` over it), `caArg` (`composeT` of `caProt` with `arCA`); the hypotheses as structures `CALayout` (the CA layout and the law of the early challenge), `CAParamsFit` and `CAKnowledge`, the last two extending `CALayout`; `CAProof`, `CAWit`, `CAProver`, `CAZKAdv`; `caRh` (`CP.caprot_*`'s `hRh` on the `Setup`'s support), `caCompErr`, `ca_arg_complete` (`composeT_completeAvg`, `CP.caprot_complete`, `LNP22.cp_complete`); `CAKnowledge.ε`, `.hBad`, `.record`, `.E`, `.extractor`, `caSetupKS`, `.msis₁`, `.msis₂` (LNP22's reductions), `.errLNP22` (`ε^FS_LNP22`), `.bindA`, `.bindAB` (the two `ε_bind`, `CP.caBindA`, `CP.caBindAB`), `.err`, `ca_arg_ks` (`composeT_ks`, `CP.caprot_ks`, `LNP22.cp_ks`); `caSetupZK`, `caCPSim`, `caSimD`, `caSim`, `caZKRed`, `caHideRed`, `caGoodRed`, `caAdvLNP22` (`Adv_LNP22`), `caAdvMLWE₁`, `caAdvMLWE₂` (the two `Adv_MLWE`), `caZKErr` (`thm:ca-protocol`'s simulation advantage), `ca_arg_zk` (`composeT_zk`, `CP.caprot_zk`), `caLNP22ZKErr`, `caAdvLNP22_le` (`LNP22.cp_zk`, `LNP22.mknapAdv_le_mlweAdv`), `caAdvMLWE_le` (`LNP22.cp_hide_mlwe`), `caZKErrMLWE`, `ca_arg_zk_mlwe` |
| CALLA's commitments are TCom's on the arguments' `Setup`s (`prop:tcom`, for `caCom` and `ctCom`) | `Bridge.lean`: `owEquiv`, `uniform_overwrite` (a uniform `V` with columns overwritten by independent uniform ones is uniform), `unbin_binR`, `flattenEquiv`, `flattenEquiv_apply`, `χR_map_flatten` (flattened blinder bits are uniform), `lawP_tcom_ext` (TCom's `Setup`, then the column overwrite, is a uniform `V` independent of the rest); `useCT`, `owCT`, `useCT_owCT`, `owCT_owCT`, `morphCT`, `bindAdv_ctCom_le` (`ctBindErr`, `3^{L+m·d}/q^h`), `hideAdv_ctCom_le` (`ctHideErr`, with `ctLWEAdv`: `2·Adv^LWE + 4/q^h`); `idx_lt`, `useCA`, `owCA`, `useCA_owCA`, `owCA_owCA`, `morphCA`, `bindAdv_caCom_le` (`caBindErr`, `3^{L+256+m·d}/q^h`), `hideAdv_caCom_le` (`caHideErr`, with `caLWEAdv`). The bounds hold on any `Setup` whose `V` is uniform and independent of the rest (`hlaw`); `lawP_ctSetup`, `lawP_ctHSetup` and `lawP_caSetup` give it for the three `Setup`s |
| CALLA is secure | `Calla.lean`: `caArg_rh` (the argument's honest pairs are `R_CA^χ` at `n` entries), `CASoundAdv`, `CAConfAdv`, `caHideAdv`, `caHidingErr`, `calla_ca_correctness`, `calla_ca_soundness`, `calla_ca_confidentiality`; the same for `ctHyperLNP22` and `ctLNP22` (`ctHyperLNP22Arg_rh`, `CTHyperLNP22SoundAdv`, `CTHyperLNP22ConfAdv`, `ctHyperLNP22HideAdv`, `ctHyperLNP22HidingErr`, `calla_ctHyperLNP22_*`, and `ctLNP22Arg_rh`, `CTLNP22SoundAdv`, `CTLNP22ConfAdv`, `ctLNP22HideAdv`, `ctLNP22HidingErr`, `calla_ctLNP22_*`) (`correctnessT_on`, for `calla_ctHyperLNP22_correctness` and `calla_ca_correctness` `correctnessT_avgAt`, `soundness_bound` and `conf_boundT_on` with each argument's three theorems and the bridges) |

- **Against `thm:generic`.** The bounds have the paper's shape with two differences.
  - The theorems are for transactions of exactly `n` entries, for every `n`: the LNP22 key and the
    sum-check layout depend on `n`. One `Setup` for several sizes is not modelled.
  - The hiding term is an average over the simulator's tape, `E_s[…]`, as in `conf_boundT` (see
    the `GenericTape` row): a hiding adversary cannot sample the simulator's coins.
- **The arguments' bounds against `thm:lookup` and `thm:ca-protocol`.** They are the paper's
  (`CP.lookup_*`, `CP.caprot_*`), with the black box's terms given by the commit-then-prove LNP22:
  `ε_LNP22^FS` by `LNP22.cp_ks`, `Adv_LNP22` by `LNP22.cp_zk` and each `Adv_MLWE` by
  `LNP22.cp_hide_mlwe`. Honest CA statements have `n` entries, at most the paper's `ν`.

## Paper labels

The labels cited here, in the order of the paper, with their numbers in its current version.
`scripts/labels.py` writes this table from the paper's `.aux` file.

<!-- labels:begin -->
| Label | In the paper |
|---|---|
| `sec:preliminaries` | Section 2, “Preliminaries” |
| `eq:ct-inner-product` | Equation 1 |
| `def:abdlop` | Definition 2.1 |
| `lemma:sumcheck` | Lemma 2.2 |
| `sec:definitions` | Section 3, “Confidential Assets Schemes” |
| `def:soundness` | Definition 3.2 |
| `def:confidentiality` | Definition 3.3 |
| `fig:ca-conf-game` | Algorithm 1 |
| `thm:generic` | Theorem 3.4 |
| `def:arithmetization` | Definition 3.5 |
| `lemma:arith-composition` | Lemma 3.6 |
| `section:lnp22` | Section 4, “Proving System” |
| `prop:lnp22` | Proposition 4.1 |
| `sec:arithmetization` | Section 5, “Arithmetization” |
| `subsec:ct-circuits` | Section 5.1, “Confidential Transactions” |
| `def:tcom` | Definition 5.1 |
| `prop:tcom` | Proposition 5.2 |
| `prop:limb-balance` | Proposition 5.3 |
| `thm:ct-lookup-arithmetization` | Theorem 5.4 |
| `subsec:lookups` | Section 5.1.1, “The Lookup Argument” |
| `lemma:lookup-encoding` | Lemma 5.5 |
| `thm:lookup` | Theorem 5.6 |
| `thm:ca-arithmetization` | Theorem 5.7 |
| `subsec:ca-weights` | Section 5.2.1, “Asset Weights” |
| `fig:sc-protocol` | Algorithm 2 |
| `def:asset-weight` | Definition 5.8 |
| `eq:scalar-balance` | Equation 3 |
| `lemma:ca-separation` | Lemma 5.9 |
| `subsec:ca-protocol` | Section 5.2.2, “Proving the Weighted Balance” |
| `prop:ca-reduction` | Lemma 5.10 |
| `thm:ca-protocol` | Theorem 5.11 |
| `fig:ca-protocol` | Algorithm 3 |
| `sec:experiments` | Section 6, “Experiments” |
| `subsec:plain-lnp22` | Section 6.4, “Lookups Against Plain LNP22” |
| `app:def-commitments` | Appendix A.1, “Commitments” |
| `def:commitment` | Definition A.1 |
| `def:binding` | Definition A.2 |
| `def:hiding` | Definition A.3 |
| `app:def-nizk` | Appendix A.2, “Non-Interactive Arguments” |
| `def:nizk` | Definition A.4 |
| `def:completeness` | Definition A.5 |
| `def:knowledge-soundness` | Definition A.6 |
| `def:zero-knowledge` | Definition A.7 |
| `app:sumcheck` | Appendix A.3, “Zero-Knowledge Sum-Check” |
| `fig:sumcheck` | Algorithm 4 |
| `lemma:sc-mask` | Lemma A.8 |
| `app:security` | Appendix B, “Security of the Generic Construction” |
| `app:lnp22` | Appendix C, “LNP22 Specification” |
| `fig:conf-hybrids` | Algorithm 5 |
| `fig:rej` | Algorithm 6 |
| `def:discrete-gaussian` | Definition C.1 |
| `lemma:discrete-gaussian-correctness` | Lemma C.2 |
| `lemma:rejection-sampling` | Lemma C.3 |
| `rem:bimodal` | Remark C.4 |
| `fig:lnp22` | Algorithm 7 |
| `thm:lnp22` | Theorem C.5 |
| `app:lookup-ni` | Appendix D.1, “The Non-Interactive Protocol” |
| `lemma:q-degree` | Lemma D.1 |
| `lemma:q-brackets` | Lemma D.2 |
| `app:bad-challenges` | Appendix D.3, “Bad Challenges” |
| `lemma:sc-bad` | Lemma D.3 |
| `lemma:sc-unique` | Lemma D.4 |
| `app:lookup-ks` | Appendix D.5, “Knowledge Soundness” |
| `app:lookup-zk` | Appendix D.6, “Completeness and Zero-Knowledge” |
| `lemma:masked-eval` | Lemma D.5 |
| `app:ct-proofs` | Appendix E.1, “Confidential Transactions” |
| `lemma:quotient-range` | Lemma E.1 |
| `fig:zk-hybrids` | Algorithm 8 |
| `app:ca-proofs` | Appendix E.2, “Confidential Assets” |
| `app:ca-security` | Appendix E.3 |
| `lemma:ca-bad` | Lemma E.2 |
<!-- labels:end -->

## Building

```sh
lake exe cache get    # prebuilt Mathlib
./scripts/check.sh    # build, no sorry/admit/axiom in CALLA/, axiom audit
```

Do not run `lake clean`. Rebuilding Mathlib from source takes hours.
