# The dependency graph of the formalization

This graph shows the theorems, lemmas and propositions of the paper that the formalization proves or
needs (see [Not in the graph](#not-in-the-graph) for the rest), and the statements that the paper's
proofs use or claim in the text without a label. A node without a label that the paper does not state
belongs to the plain-LNP22 mode. The [README](README.md#dependency-graph) shows the main results only.

- **Nodes.**
  - Green ✓: proved in Lean from the results with arrows into it.
  - Amber ◐: partly proved. The table [What is open](#what-is-open) says which part is missing.
  - Grey ○: not formalized.
  - Dashed ◇: a hypothesis of the Lean theorems that use it.
- **Arrows.** An arrow from A to B means that the proof of B uses A.
- **Colours are per node.** A green node can rest on amber or grey ones: it is green when its own
  statement is proved from the parts of the results it uses.
- **Abbreviations.**
  - C, KS and ZK are completeness, knowledge soundness and zero-knowledge.
  - Lean names are relative to `CALLA`.
  - `*` stands for several theorems:
    - `generic_*` is `generic_correctness`, `generic_soundness` and `generic_confidentiality`;
    - `compose_*`, `TCom.tcom_*` and `generic_*T` (the forms with tapes) follow the same pattern;
    - `LNP22.prob_*Bad_le` is `prob_RBad_le`, `prob_ψBad_le` and `prob_ϑBad_le`.
  - A node names the main Lean theorems. The README's sections list the rest and give the files.
- **Not modelled.** These are not modelled anywhere, and they do not make a node amber:
  - running time, proof size and the asymptotic clauses;
  - the query bounds of the composition lemma's reductions;
  - the cap on restarts and its terms in completeness errors (the `n/#𝔽` of
    `CP.caprot_complete`, which charges the first attempt only).

  See the README's [Modelling choices](README.md#modelling-choices).

```mermaid
flowchart LR
  classDef done fill:#d3f9d8,stroke:#2b8a3e,color:#0b3d1a
  classDef part fill:#fff3bf,stroke:#e67700,color:#4a2c00
  classDef todo fill:#e9ecef,stroke:#868e96,color:#495057
  classDef hyp fill:#ffffff,stroke:#868e96,color:#343a40,stroke-dasharray: 5 3
  subgraph S_ARITH["Arithmetization"]
    ctip["eq:ct-inner-product<br/>✓ Arith.ct_star_mul_eq"]:::done
    enc["bit encoding<br/>✓ Arith.encZ_eq_zero_iff"]:::done
    range["bit range check<br/>✓ Arith.isBin_of_range"]:::done
    quot["quotient of a bit polynomial<br/>✓ Arith.abs_quot_le,<br/>Arith.quot_unique"]:::done
    bal["bit balance check<br/>✓ Arith.balance"]:::done
    ctarith["R_CT without lookups<br/>✓ Arith.ctArith"]:::done
    ctlnp["R'_CT(γ) in R_LNP22<br/>✓ Arith.ctToLNP22"]:::done
    qrange["lemma:quotient-range<br/>✓ Arith.cq_range_strict,<br/>Arith.cq_range"]:::done
    dbal["prop:limb-balance<br/>✓ Arith.digit_balance_sound,<br/>Arith.digit_balance_complete"]:::done
    ctlu["thm:ct-lookup-arithmetization<br/>✓ Arith.ctLUArith"]:::done
    cthyp["R^LU_CT in R_LU<br/>✓ Hyper.ctToHyper"]:::done
    caarith["thm:ca-arithmetization<br/>✓ Arith.caArith"]:::done
  end
  subgraph S_GAP["Generic steps of knowledge soundness"]
    tree_ext["tree extraction by rewinding<br/>(ACK21, last round)<br/>✓ LNP22.findTree_bound,<br/>LNP22.findTreeRuns_expect_le"]:::done
    joint["one bound over all challenges<br/>(sequential union bound)<br/>✓ LNP22.seq_union_le"]:::done
    ajtai["binding of the Ajtai<br/>commitment<br/>✓ LNP22.ajtai_binding"]:::done
    scuniq["lemma:sc-unique<br/>✓ FS.sc_unique, FS.sc_unique_all"]:::done
    first["the opening comes first<br/>(binding of t_A)<br/>✓ LNP22.TreeSpec.extract_bound"]:::done
  end
  subgraph S_LNP["LNP22, interactive (one attempt)"]
    gauss["lemma:discrete-gaussian-correctness<br/>✓ LNP22.dgauss_norm_tail<br/>(every σ > 0)"]:::done
    rs["lemma:rejection-sampling<br/>✓ LNP22.rejection_sampling,<br/>LNP22.rejection_accept_rs"]:::done
    lem_proj["projection lemma (LNP22)<br/>◇ LNP22.Projection,<br/>LNP22.ProjectionUpper"]:::hyp
    rq_chal["challenges in R_q<br/>◇ IsUnit, LNP22.ShortMul, B"]:::hyp
    lnp_c["thm:lnp22: C<br/>✓ LNP22.attempt_complete,<br/>LNP22.attempt_accept_proj"]:::done
    lnp_ks["thm:lnp22: KS<br/>✓ LNP22.lnp22_ks_real,<br/>LNP22.lnp22_ks,<br/>LNP22.Tree.rel_or_msis"]:::done
    lnp_zk["thm:lnp22: ZK (non-abort)<br/>✓ LNP22.attempt_zk_mlwe,<br/>LNP22.attempt_zk_Rq,<br/>LNP22.attempt_zk_adaptive"]:::done
  end
  subgraph S_HYP["Sum-check and HyperLNP22, interactive (one attempt)"]
    sc_c["lemma:sumcheck: C<br/>✓ Hyper.sumcheck_complete"]:::done
    sc_s["lemma:sumcheck: soundness<br/>✓ Hyper.sumcheck_masked_sound,<br/>Hyper.sumcheck_sound,<br/>Hyper.sumcheck_rounds_sound"]:::done
    sc_zk["lemma:sumcheck: ZK<br/>✓ Hyper.sumcheck_zk"]:::done
    zc["zero-check<br/>(app:sumcheck)<br/>✓ Hyper.zeroCheck_prob"]:::done
    qdeg["lemma:q-degree<br/>✓ Hyper.degreeOf_lookQ_le"]:::done
    qbr["lemma:q-brackets<br/>✓ Hyper.hsum_lookQ"]:::done
    masked["lemma:masked-eval<br/>✓ Hyper.Layout.masked_uniform,<br/>Hyper.Layout.prob_not_good_le"]:::done
    lu_c["lookup protocol, one attempt: C<br/>(app:lookup-zk)<br/>✓ Hyper.hyper_complete"]:::done
    lu_ks["lookup protocol, one attempt: KS<br/>(app:lookup-ks)<br/>✓ Hyper.hyper_ks,<br/>Hyper.hyper_extract"]:::done
    lu_zk["lookup protocol, one attempt: ZK<br/>(non-abort, app:lookup-zk)<br/>✓ Hyper.hyper_zk,<br/>Hyper.hyper_zk_adaptive,<br/>Hyper.honestLU_law_eq"]:::done
  end
  subgraph S_CA["The CA protocol, interactive (one attempt)"]
    sep["lemma:ca-separation<br/>✓ Hyper.prob_sepBad_le,<br/>Hyper.separation_cases"]:::done
    red["prop:ca-reduction (ii), (iii)<br/>✓ Hyper.prob_reduction_le,<br/>Hyper.reduction_cases"]:::done
    red_c["prop:ca-reduction (i)<br/>✓ Hyper.reduction_complete"]:::done
    calu["R^LU_CA in R_LU, the link<br/>✓ Hyper.rel_caLU_iff,<br/>Hyper.ca_link"]:::done
    ca_c["CA protocol, one attempt: C<br/>(every weight defined)<br/>✓ Hyper.ca_complete"]:::done
    ca_ks["CA protocol, one attempt: KS<br/>(ψ, θ, τ a public coin)<br/>✓ Hyper.ca_ks,<br/>Hyper.ca_extract"]:::done
    ca_zk["CA protocol, one attempt: ZK<br/>(non-abort)<br/>✓ Hyper.ca_zk_adaptive"]:::done
  end
  subgraph S_NI["Non-interactive proving systems (Fiat–Shamir)"]
    fs["Fiat–Shamir with restarts<br/>(app:def-nizk)<br/>✓ C: FS.fs_complete<br/>✓ ZK: FS.fs_zk<br/>✓ KS: FS.fs_ks_real,<br/>FS.fsExt_runs"]:::done
    ni_lnp["LNP22, non-interactive<br/>✓ C: LNP22.ni_complete<br/>✓ ZK: LNP22.ni_zk<br/>✓ KS: LNP22.ni_ks"]:::done
    dec_hyp["hash decoder and parameters<br/>◇ LNP22.NIKSData, hR, hch, the pads,<br/>lookup and CA: hζU, hlkU, CA: hpre"]:::hyp
    ni_hyp["CALLA's Setup and prover's statements<br/>◇ hS, hA, hG, hfam, hGood, hT,<br/>CP: hkey, hRh"]:::hyp
    ni_lu["thm:lookup<br/>(non-interactive,<br/>LNP22 as a black box)<br/>✓ C: CP.lookup_complete<br/>✓ KS: CP.lookup_ks<br/>✓ ZK: CP.lookup_zk"]:::done
    cplnp["commit-then-prove LNP22<br/>(section:lnp22)<br/>✓ C: LNP22.cp_complete<br/>✓ KS: LNP22.cp_ks<br/>✓ ZK: LNP22.cp_zk<br/>✓ LNP22.cp_binding,<br/>LNP22.cp_bindingA, LNP22.cp_hide"]:::done
    ni_ca["thm:ca-protocol<br/>(the CA protocol, non-interactive,<br/>LNP22 as a black box)<br/>✓ C: CP.caprot_complete<br/>✓ KS: CP.caprot_ks<br/>✓ ZK: CP.caprot_zk"]:::done
  end
  subgraph S_GEN["Commitments, generic construction, the scheme"]
    generic["thm:generic<br/>✓ generic_*,<br/>with tapes: generic_*T,<br/>correctnessT_avgAt, conf_boundT_on"]:::done
    tbind["prop:tcom (i)<br/>✓ TCom.bindAdv_le"]:::done
    thide["prop:tcom (ii)<br/>✓ TCom.hideAdv_le_lweAdv"]:::done
    abd_mlwe["M ρ is pseudorandom<br/>under MLWE<br/>✓ LNP22.mknapAdv_le_mlweAdv"]:::done
    gentcom["thm:generic over TCom<br/>✓ TCom.tcom_*"]:::done
    comp["lemma:arith-composition<br/>✓ compose_*"]:::done
    arg_ctLNP22["argument for R_CT<br/>from LNP22, n entries<br/>✓ C: Args.ctLNP22_complete<br/>✓ ZK: Args.ctLNP22_zk<br/>✓ KS: Args.ctLNP22_ks"]:::done
    arg_ctHyperLNP22["argument for R_CT<br/>from the lookup argument, n entries<br/>(thm:lookup)<br/>✓ C: Args.ctHyperLNP22_complete<br/>✓ ZK: Args.ctHyperLNP22_zk,<br/>Args.ctHyperLNP22_zk_mlwe<br/>✓ KS: Args.ctHyperLNP22_ks"]:::done
    arg_ca["argument for R_CA<br/>from the CA protocol, n entries<br/>(thm:ca-protocol)<br/>✓ C: Args.ca_arg_complete<br/>✓ ZK: Args.ca_arg_zk,<br/>Args.ca_arg_zk_mlwe<br/>✓ KS: Args.ca_arg_ks"]:::done
    calla["CALLA is secure:<br/>thm:generic over TCom<br/>with CALLA's arguments, n entries<br/>✓ Args.calla_ca_*,<br/>Args.calla_ctLNP22_*, Args.calla_ctHyperLNP22_*"]:::done
  end
  ctip --> enc
  enc --> range
  enc --> ctarith
  range --> ctarith
  quot --> ctarith
  bal --> ctarith
  qrange --> dbal
  dbal --> ctlu
  dbal --> caarith
  gauss --> lnp_c
  lem_proj --> lnp_c
  rs --> lnp_c
  rs --> lnp_zk
  lem_proj --> lnp_zk
  abd_mlwe --> lnp_zk
  qdeg --> lu_c
  sc_c --> lu_c
  qbr --> lu_c
  lnp_zk --> lu_zk
  sc_zk --> lu_zk
  masked --> lu_zk
  lu_c --> lu_zk
  qbr --> lu_zk
  qdeg --> lu_zk
  lem_proj --> lu_zk
  lem_proj --> ni_lnp
  lnp_c --> cplnp
  lnp_ks --> cplnp
  lnp_zk --> cplnp
  rs --> cplnp
  gauss --> cplnp
  abd_mlwe --> cplnp
  fs --> cplnp
  ni_hyp --> cplnp
  dec_hyp --> cplnp
  rq_chal --> cplnp
  scuniq --> ni_lu
  scuniq --> ni_ca
  masked --> ni_lu
  lu_c --> ca_c
  red_c --> ca_c
  calu --> ca_c
  lu_zk --> ca_zk
  sc_zk --> ca_zk
  masked --> ca_zk
  lnp_zk --> ca_zk
  ca_c --> ca_zk
  tree_ext --> lnp_ks
  lem_proj --> lnp_ks
  rq_chal --> lnp_ks
  lem_proj --> lu_ks
  rq_chal --> lu_ks
  joint --> lnp_ks
  tree_ext --> first
  tree_ext --> fs
  lnp_ks --> lu_ks
  joint --> sc_s
  sc_s --> lu_ks
  zc --> lu_ks
  qdeg --> lu_ks
  qbr --> lu_ks
  first --> lnp_ks
  first --> lu_ks
  joint --> lu_ks
  joint --> sep
  joint --> red
  zc --> red
  joint --> ca_ks
  first --> ca_ks
  rq_chal --> ca_ks
  lu_ks --> ca_ks
  sep --> ca_ks
  red --> ca_ks
  calu --> ca_ks
  sc_s --> ca_ks
  qdeg --> ca_ks
  generic --> gentcom
  tbind --> gentcom
  thide --> gentcom
  ctarith --> ctlnp
  ctlu --> cthyp
  ctlnp --> arg_ctLNP22
  cthyp --> arg_ctHyperLNP22
  caarith --> arg_ca
  comp --> arg_ctLNP22
  comp --> arg_ctHyperLNP22
  comp --> arg_ca
  fs --> ni_lnp
  ni_hyp --> ni_lnp
  ni_hyp --> ni_lu
  ni_hyp --> ni_ca
  dec_hyp --> ni_lnp
  dec_hyp --> ni_lu
  dec_hyp --> arg_ctLNP22
  dec_hyp --> arg_ctHyperLNP22
  dec_hyp --> arg_ca
  dec_hyp --> ni_ca
  lem_proj --> arg_ctLNP22
  rq_chal --> arg_ctLNP22
  rq_chal --> arg_ctHyperLNP22
  rq_chal --> arg_ca
  sc_s --> ni_lu
  rq_chal --> ni_lnp
  ni_lnp --> arg_ctLNP22
  ni_lu --> arg_ctHyperLNP22
  cplnp --> arg_ctHyperLNP22
  abd_mlwe --> arg_ctHyperLNP22
  ni_ca --> arg_ca
  cplnp --> arg_ca
  abd_mlwe --> arg_ca
  generic --> calla
  tbind --> calla
  thide --> calla
  comp --> calla
  arg_ctLNP22 --> calla
  arg_ctHyperLNP22 --> calla
  arg_ca --> calla
  lnp_c --> ni_lnp
  lnp_ks --> ni_lnp
  lnp_zk --> ni_lnp
  lu_c --> ni_lu
  lu_ks --> ni_lu
  lu_zk --> ni_lu
  ca_c --> ni_ca
  ca_ks --> ni_ca
  sep --> ni_ca
  red --> ni_ca
  sc_s --> ni_ca
  sc_zk --> ni_ca
  masked --> ni_ca
  style S_ARITH fill:none,stroke:#868e96
  style S_GAP fill:none,stroke:#868e96
  style S_NI fill:none,stroke:#868e96
  style S_LNP fill:none,stroke:#868e96
  style S_HYP fill:none,stroke:#868e96
  style S_CA fill:none,stroke:#868e96
  style S_GEN fill:none,stroke:#868e96
```

## What is open

The amber nodes: none.

The dashed nodes:

| Node | In Lean | Open |
|---|---|---|
| projection lemma | `LNP22.Projection`, a hypothesis of `prob_RBad_le`; its second part, `LNP22.ProjectionUpper` (for `x ∈ [±q/2]ⁿ`), a hypothesis of `attempt_accept_proj`, `attempt_zk_mlwe`, `attempt_zk_box`, `attempt_zk_Rq`, `attempt_zk_mid`, `attempt_zk_adaptive`, `ni_complete`, `ni_zk`, `hvzk_le`, `Hyper.hyper_zk`, `Hyper.hyper_zk_adaptive`, `Args.ctLNP22_complete` and `Args.ctLNP22_zk` (and, through `LNP22.NIKSData`, `Args.ctLNP22_ks`) | LNP22's proof of it rests on a heuristic (its Lemma 2.8) |
| challenges in `R_q` | invertible differences (`IsUnit`) and `ShortMul`, hypotheses of the extraction lemmas and of `LNP22.NIKSData` (so of `Args.ctLNP22_ks`); `ShortMul η_c`, a hypothesis of `Args.ctLNP22_complete`, `Args.ctLNP22_zk`, `Args.ctHyperLNP22_complete`, `Args.ctHyperLNP22_zk`, `Args.ca_arg_complete` and `Args.ca_arg_zk` (and of the `Args.calla_*` theorems built on them); `B`, a hypothesis of `prob_ϑBad_le`; for the commit-then-prove LNP22, `hstar`, `hunit`, `hshort` of `LNP22.cp_ks` (so of `Args.ctHyperLNP22_ks` and `Args.ca_arg_ks`, in `Args.CTHyperLNP22Knowledge` and `Args.CAKnowledge`) | the differences are invertible for `q ≡ 5 (mod 8)`; `B = q^{d/2}`; `lnp22_ks` and `hyper_ks` take a sampling instance as a hypothesis (`ca_ks` builds one for `Rq`) |
| hash decoder and parameters | hypotheses (carried on to the `Args.calla_*` theorems) of `LNP22.ni_complete`, `LNP22.ni_zk`, `LNP22.ni_ks`, `Args.ctLNP22_complete`, `Args.ctLNP22_zk` and `Args.ctLNP22_ks`: a decoder meeting `hR` (`R`'s entries in `[−1, 1]`), `hch` (`c* = c`) and `ProjectionUpper` (node the projection lemma), and for knowledge soundness `LNP22.NIKSData` (the last answer factors as `Y ≃ C × Z`, `ψ` and `ϑ` uniform, `R` meets the projection lemma); the numeric conditions (`hBo`, `hTρ`, `NIKSData`'s `hγ`, `hq`); the pads (`hpad0`, `hpad`, which `Args.ctLNP22_*` and `Args.ctHyperLNP22_*` derive from the parameter choice `hpadD : pa.padD = padD0`). `Args.ctLNP22_*` also assume challenges with `ShortMul η_c` (node "challenges in `R_q`") and `η_c·√(νL + νmd + ν²L) ≤ T_z` (`hTz`), and parameters built for CT statements (`hst₀`). `Args.ctHyperLNP22_*` assume `ShortMul η_c` with `η_c·(2^ℓ − 1)·√(mW·d) ≤ T_z` (`hTz`), the argument's table that of `ctLUStmt` (`htab`), `hα₀`, `ν ≥ 1` (which gives `2 ≠ 0` in `𝔽`), LNP22's `hch`, `hTρ` and `hpadD`; knowledge soundness `Args.CTHyperLNP22Knowledge` (LNP22's challenge set with `hdec`, `hstar`, `hunit`, `hshort`, `η ≥ 0`, the bound `B` of `LNP22.cpBad_le` with uniform decoders of `ψ` and `ϑ`, `hlkU`, `hζU`, `μ ≥ 1` and LNP22's slack equal to the argument's, `hγ`); zero-knowledge `hζU` and `#𝔽 ≤ #R_q^κ` (`hF`, for `CP.lookup_zk`'s `hTA`). The CT lookup statements have no norm constraints (`K = 0`). `CP.caprot_complete`, `CP.caprot_ks` and `CP.caprot_zk` assume the CA shape (`Sh`, its layout `hL'`, `hℓd`, `hd`, `hL`), `2 ≠ 0` in `𝔽` (`h2`) and a uniform decoder of `(θ, τ, ψ)` (`hpre`); completeness and zero-knowledge also `α₀ ∈ 𝒯` (`hα₀`); knowledge soundness and zero-knowledge an injective encoding of the outer hash inputs (`henc`) and a uniform decoder of each `ζ_j` (`hζU`); knowledge soundness a uniform decoder of the challenge (`hlkU`), `n ≤ ν` (`hν`) and `μ' + μ'' ≥ 1` (`hμ`); zero-knowledge a sampler of `t_A` that takes each value with probability at most `1/#𝔽` (`hTA`, as `CP.lookup_zk`). `Args.ca_arg_*` assume the CA layout (`Args.CALayout`: the shape `S`, `hL'`, `hpre`), `ShortMul η_c` with `η_c·(2^ℓ − 1)·√(mWCA·d) ≤ T_z`, `hα₀`, `ν ≥ 1`, LNP22's `hch`, `hTρ` and `hpadD`; knowledge soundness `Args.CAKnowledge` (LNP22's challenge set with `hdec`, `hstar`, `hunit`, `hshort`, `η ≥ 0`, the bound `B` of `LNP22.cpBad_le` with uniform decoders of `ψ` and `ϑ`, `hlkU`, `hζU`, `n ≤ ν` and `μ' + μ'' ≥ 1`); zero-knowledge `hζU` and `#𝔽 ≤ #R_q^κA` (`hF`, for `CP.caprot_zk`'s `hTA`). `CP.lookup_ks` assumes uniform decoders of `(λ, ξ, ε)` (`hlkU`) and of `ζ_j` (`hζU`), an injective encoding `enc` of the outer hash inputs (`henc`) and `μ ≥ 1`; `CP.lookup_zk` assumes `hζU`, `henc`, `2 ≠ 0` in `𝔽` (`h2`), `α₀ ∈ 𝒯` and a uniform `t_A` that takes each value with probability at most `1/#𝔽` (`hTA`); for the commit-then-prove LNP22, the decoder `pa.dc` and its bad sets' bound `hBad` (`LNP22.cpBad_le`) of `LNP22.cp_ks`, `hch`, `hTρ` and the pads `hpad0` of `LNP22.cp_complete` and `LNP22.cp_zk`, and `hpad` of `LNP22.cp_zk` | a decoder from a concrete hash range, and parameters meeting all the conditions at once |
| CALLA's `Setup` and prover's statements | hypotheses of `LNP22.ni_complete`, `LNP22.ni_zk` and `LNP22.ni_ks`: `Setup` draws the public key uniformly, the rows `[A_ρ; B; B_p; B_Φ]` first for zero-knowledge (`hG`, `hfam`) and `[A ‖ A_ρ]` first for knowledge soundness (`hS`, `hA`); `hT` from `R_LNP22(1)`; provers whose statements are `st₀` with the public key (`hGood`). **Discharged for `R_CT` from LNP22** by `Args.ctLNP22_*`: `Args.ctSetup` draws `V` and the key uniformly (`Args.probT_keySetup` gives `hG`, `Args.lawP_keySetup` gives `hS` and `hA`), the honest family is the image of `ctMap` (`Args.ctFam` gives `hfam` and `hshape`, `Args.ctGood` gives `hGood`), and `Args.ctT` gives `hT`. **Discharged for `R_CT` from the lookup argument** by `Args.ctHyperLNP22_*`: `Args.ctHSetup` draws `V`, the key `pp'` of `x_0'` and `abd` uniformly (`Args.lawP_keySetup` gives `hS`, `hA` of `CP.lookup_ks` and `LNP22.cp_ks`; `Args.lawP_keySetupZK` gives `hS`, `hkey` of `LNP22.cp_zk` and `LNP22.cp_hide`), the statements fit `st₀` with no norm constraints (`Args.fits_ctHMap`), so on the `Setup`'s support every `x_0'` is pinned (`Args.ctHyperLNP22Pinned`) and LNP22's honest triples contain the lookup's (`Args.ctHyperLNP22Rh`, with `Args.ctHT` for `T_z`). **Discharged for `R_CA`** by `Args.ca_arg_*`: `Args.caSetup` draws `V`, the key `pp''` of `x_0''` and `abd` uniformly (`Args.lawP_keySetup` and `Args.mem_keySetupKS` give `hS`, `hA` of `CP.caprot_ks` and `LNP22.cp_ks`; `Args.lawP_keySetupZK` gives `hS`, `hkey` of `LNP22.cp_zk` and `LNP22.cp_hide`), its `x_0` fits `st₀` (`Args.cfits_mkCA`), so on its support every `x_0''` is pinned (`Args.caPinned`) and LNP22's honest triples contain the CA argument's (`Args.caRh`, with `Args.caT` for `T_z`). `CP.lookup_ks` and `CP.caprot_ks` assume `Setup` draws the binding matrix `Mat pp` uniformly first (`hS`, `hA`); for the commit-then-prove LNP22, `hS`, `hA` (`[A ‖ A_ρ]` uniform first) of `LNP22.cp_ks` and `LNP22.collY_le`, and `hS`, `hkey` (the rows `[A_ρ; B; B_p; B_Φ]` uniform first) of `LNP22.cp_hide` and `LNP22.cp_zk`; `CP.lookup_complete`, `CP.lookup_zk`, `CP.caprot_complete` and `CP.caprot_zk` need LNP22's honest triples to contain theirs on `Setup`'s support only (`hRh`) | none: every argument discharges them on CALLA's `Setup` (`arg_ctLNP22`, `arg_ctHyperLNP22`, `arg_ca`) |

**The commit-then-prove LNP22 (`cplnp`).** `CP.CPArg` is a parameter of `CP.lookup_*` and
`CP.caprot_*` (the paper's `ε_LNP22^FS`, `Adv_LNP22` and `Adv_MLWE` are `cp.ksAdv`, `cp.zkAdv` and
`cp.hideAdv`, terms of their bounds). The concrete LNP22 is `LNP22.cpArg` (`fig:lnp22` with three
challenges and restarts from step 5), and every property the compositions use is proved for it:
`CPArg.Binding`, `CPArg.BindingA` (`LNP22.cp_binding`, `LNP22.cp_bindingA`), `hoff`
(`LNP22.cpArg_off`), `hRel` (`LNP22.cpArg_rel`), completeness on average over `Setup`
(`LNP22.cp_complete`: `(1 − accB)^T + T·ε_c + C(T,2)·collY`), knowledge soundness
(`LNP22.cp_ks`, replay extractor `LNP22.cpExt`), the hiding of `cm` (`LNP22.cp_hide`, at most
`Adv^MLWE + ε_B`) and zero-knowledge against `LNP22.cpSim` (`LNP22.cp_zk`:
`(Q_A + Q_B + Q_C)·q^{−(d−1)k} + C(T,2)·collY + T·Q₂·gmax + T·ε_RS` plus two module knapsack
advantages). `gmax`, `t_y`'s largest point mass averaged over `Setup`, has no closed bound yet
(`√collY` by Jensen). `Args.ctHyperLNP22_*` instantiate `CP.lookup_*` with `LNP22.cpArg` (the `Setup`'s
factorizations, the query bounds of LNP22's adversary, the pads), and `Args.ca_arg_*` instantiate
`CP.caprot_*` the same way.

**The CA protocol, one attempt.** Its three nodes prove one attempt of the interactive protocol:
- `Hyper.ca_complete`, when every weight is defined;
- `Hyper.ca_ks` (`ca_ks_real`), an explicit extractor with `(ψ, θ, τ)` a public-coin challenge
  after `t_A`, with `ε_acc ≤ Pr[witness of R^LU_CA] + 2/#C + (q^{−k} + B/#R_q) +
  (2n + L' − 3)/#𝔽 + (μ#𝒯 + 3μ + 3)/#𝔽 + (μ' + 1)/#𝔽 + Adv^MSIS(caRed₁) + 2√Adv^MSIS(caRed₂)`,
  the terms of `thm:ca-protocol` for one hash query (premises `ca_extract`, `prob_sepBad_le`,
  `prob_caRunBad_le`, `caSpec_sound`);
- `Hyper.ca_zk_adaptive`, non-abort and adaptive.

The paper states only the non-interactive protocol (`thm:ca-protocol`). The hash of the early
challenge, the union over the prover's hash queries and the restarts on an undefined weight are
proved in the non-interactive node (`CP.caprot_complete`, `CP.caprot_ks`, `CP.caprot_zk`). For one
attempt, where the paper has `2 ε_bind` and `q^{−d/2}`, Lean has
`Adv^MSIS(caRed₁) + 2√Adv^MSIS(caRed₂)` and `B/#R_q` (under a hypothesis on `B`).

**Grey nodes.** None. `lemma:sc-unique` is proved (`FS.sc_unique`, and at all queries
`FS.sc_unique_all`), for the law of the rerun adversary (`FS.rerunLaw`, `FS.rerunAdv`); its expected
number of runs is running time, which is not modelled. Knowledge soundness of `thm:lookup` and
`thm:ca-protocol` for the paper's protocol uses it (`CP.lookup_ks`, `CP.caprot_ks` twice, a linear
`ε_bind`).

## Not in the graph

- **`lemma:sc-bad` and `lemma:ca-bad`.** The bounds on bad challenges are part of `Hyper.hyperBad_le`
  and `Hyper.caBad_le`, inside the knowledge soundness nodes.
- **Definitions and remarks.** Remarks (`rem:bimodal`) are left out. The matrix form of `TCom` is
  `Arith.tcom_eq_ct`.
- **`prop:lnp22`, the proof size and the running time.** Its security clauses restate `thm:lnp22` and
  are its nodes.
- **ABDLOP's hiding and binding** (`def:abdlop`). The paper states them without proof, and Lean does
  not prove them as such. The step that hiding rests on
  (`M ρ` is pseudorandom under `MLWE`, by `M = C·[A' ‖ I]`) is formalized for any row type
  (`LNP22.mknapAdv_le_mlweAdv`) and is a node of the graph.
- **Hardness assumptions.** The Lean theorems reduce to them explicitly: MSIS in `rel_or_msis` and `ajtai_binding`,
  LWE in `TCom.hideAdv_le_lweAdv`, MLWE in `LNP22.mknapAdv_le_mlweAdv`.
- **The binding of the Ajtai commitment has no arrow out.** The extractor does not use it: it proves the binding
  of `t_A` it needs directly (`LNP22.twoAt_isMSIS`, an MSIS solution for `msisAdv`).
