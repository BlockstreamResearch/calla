import CALLA.Security.Confidentiality
import CALLA.Security.Correctness
import CALLA.Security.Soundness
import CALLA.Core.Composition
import CALLA.Core.Tape
import CALLA.Core.PMF
import CALLA.FS.Complete
import CALLA.FS.Cache
import CALLA.FS.Views
import CALLA.FS.ZK
import CALLA.FS.ZKReal
import CALLA.FS.ZKProof
import CALLA.FS.Chain
import CALLA.FS.Replay
import CALLA.FS.Hit
import CALLA.FS.First
import CALLA.FS.Root
import CALLA.FS.KSPrep
import CALLA.FS.Table
import CALLA.FS.KSRec
import CALLA.FS.Tree
import CALLA.FS.Valid
import CALLA.FS.Bind
import CALLA.FS.Red2
import CALLA.FS.Gate
import CALLA.FS.Bad
import CALLA.FS.KS
import CALLA.FS.Runs
import CALLA.FS.Unique
import CALLA.CP.Argument
import CALLA.CP.Lookup.Complete
import CALLA.CP.Lookup.KS
import CALLA.CP.Lookup.ZK
import CALLA.CP.CA.Complete
import CALLA.CP.CA.KS
import CALLA.CP.CA.ZK
import CALLA.LNP22.CP.KS
import CALLA.LNP22.CP.Hide
import CALLA.CP.ZKHide
import CALLA.LNP22.CP.ZK
import CALLA.LNP22.NIKS
import CALLA.Hyper.HStmt
import CALLA.Hyper.ZKAdaptive
import CALLA.Hyper.SumCheckRounds
import CALLA.Hyper.CA.ZK
import CALLA.Hyper.CA.ZKAdaptive
import CALLA.Args.Common
import CALLA.Args.CTLNP22
import CALLA.Args.CTHyper
import CALLA.Args.CA
import CALLA.Args.Bridge
import CALLA.Args.Calla
import CALLA.Core.TapeComposition
import CALLA.Core.CommitMorph
import CALLA.Security.Generic
import CALLA.Security.GenericTape
import CALLA.Security.Toy
import CALLA.TCom.Binding
import CALLA.TCom.Instance
import CALLA.TCom.InstanceTape
import CALLA.LNP22.Probability
import CALLA.LNP22.MSIS
import CALLA.LNP22.Gaussian
import CALLA.LNP22.Rejection
import CALLA.LNP22.GaussianNorm
import CALLA.LNP22.Attempt
import CALLA.LNP22.MLWE
import CALLA.LNP22.ZKTools
import CALLA.LNP22.ZK
import CALLA.LNP22.ZKMid
import CALLA.LNP22.ZKAdaptive
import CALLA.LNP22.Rewind
import CALLA.LNP22.Extract
import CALLA.LNP22.RewindCost
import CALLA.LNP22.KS
import CALLA.LNP22.Ajtai
import CALLA.Arith.CT.Lookup
import CALLA.Arith.CA.Relation
import CALLA.Arith.Params
import CALLA.Arith.CT.LNP22
import CALLA.Hyper.MLE
import CALLA.Hyper.SumCheck
import CALLA.Hyper.SumCheckMasked
import CALLA.Hyper.SumCheckZK
import CALLA.Hyper.Lookup
import CALLA.Hyper.LookupSound
import CALLA.Hyper.HyperLNP22
import CALLA.Hyper.MaskedEval
import CALLA.Hyper.KS
import CALLA.Hyper.ZK
import CALLA.Hyper.CT.Instance
import CALLA.Hyper.CA.Weights
import CALLA.Hyper.CA.Terms
import CALLA.Hyper.CA.Matrix
import CALLA.Hyper.CA.Instance
import CALLA.Hyper.CA.Link
import CALLA.Hyper.CA.Protocol
import CALLA.Hyper.CA.LNP22
import CALLA.Hyper.CA.KS
import CALLA.LNP22.NIComplete
import CALLA.LNP22.NIZK

/-! # Axiom audit

`scripts/check.sh` fails unless every theorem below depends only on `propext`,
`Classical.choice` and `Quot.sound`. -/

#print axioms CALLA.correctness
#print axioms CALLA.soundness_bound
#print axioms CALLA.proverOf_queryBound
#print axioms CALLA.conf_bound
#print axioms CALLA.zkRed_choose_queryBound
#print axioms CALLA.zkRed_queryBound
#print axioms CALLA.confAdv_zero_of_empty
#print axioms CALLA.compose_complete
#print axioms CALLA.compose_ks
#print axioms CALLA.compose_zk
#print axioms CALLA.hideRed_valid
#print axioms CALLA.generic_correctness
#print axioms CALLA.generic_soundness
#print axioms CALLA.generic_confidentiality
#print axioms CALLA.Toy.toy_complete
#print axioms CALLA.Toy.toy_ks
#print axioms CALLA.Toy.toy_bind
#print axioms CALLA.Toy.toy_soundness
#print axioms CALLA.TCom.probEvent_not_injOn_le
#print axioms CALLA.TCom.bindAdv_le
#print axioms CALLA.TCom.hideAdv_eq_two_mul_knapAdv
#print axioms CALLA.TCom.tvDist_dualMat_le
#print axioms CALLA.TCom.knapAdv_le_lweAdv
#print axioms CALLA.TCom.dualLoss_le
#print axioms CALLA.TCom.hideAdv_le_lweAdv
#print axioms CALLA.TCom.tcom_correctness
#print axioms CALLA.TCom.tcom_soundness
#print axioms CALLA.TCom.tcom_confidentiality
#print axioms CALLA.LNP22.negacyclic
#print axioms CALLA.LNP22.eqChecks_prove
#print axioms CALLA.LNP22.verify_prove_iff
#print axioms CALLA.LNP22.verify_prove_iff_Rq
#print axioms CALLA.LNP22.Tree.opening_eq
#print axioms CALLA.LNP22.Tree.ker_mem
#print axioms CALLA.LNP22.Tree.phi_eq_zero_of_ker
#print axioms CALLA.LNP22.Tree.diffKer_mem
#print axioms CALLA.LNP22.Tree.extracted_eq
#print axioms CALLA.LNP22.Tree.rel_of_tree
#print axioms CALLA.LNP22.prob_ψBad_le
#print axioms CALLA.LNP22.prob_ϑBad_le
#print axioms CALLA.LNP22.prob_RBad_le
#print axioms CALLA.LNP22.Tree.ker2_mem
#print axioms CALLA.LNP22.Tree.cnorm_ker_le
#print axioms CALLA.LNP22.Tree.cnorm_ker2_le
#print axioms CALLA.LNP22.Tree.rel_or_msis
#print axioms CALLA.LNP22.dgauss_apply
#print axioms CALLA.LNP22.dgauss_sub
#print axioms CALLA.LNP22.dgauss_map_add
#print axioms CALLA.LNP22.dgauss_zero_eq
#print axioms CALLA.LNP22.discreteGaussianSum_le
#print axioms CALLA.LNP22.mgf_le
#print axioms CALLA.LNP22.tail_le
#print axioms CALLA.LNP22.rejection_tv
#print axioms CALLA.LNP22.rejection_accept
#print axioms CALLA.LNP22.rejReal_some_le
#print axioms CALLA.LNP22.rejection_sampling
#print axioms CALLA.LNP22.rejection_accept_rs
#print axioms CALLA.LNP22.mgfSq_le
#print axioms CALLA.LNP22.dgauss_norm_tail
#print axioms CALLA.LNP22.dgauss_norm_tail_sqrt2
#print axioms CALLA.pmfPi_apply
#print axioms CALLA.tsum_map_mul
#print axioms CALLA.tsum_bind_mul
#print axioms CALLA.LNP22.subAtt_some_le
#print axioms CALLA.LNP22.subAtt_accept
#print axioms CALLA.pmfPi_map_eval
#print axioms CALLA.LNP22.attOut_bad_le
#print axioms CALLA.LNP22.cnorm_add_ofIntCoef_le
#print axioms CALLA.LNP22.attempt_complete
#print axioms CALLA.pmfPi_prod
#print axioms CALLA.LNP22.prod3_prod
#print axioms CALLA.LNP22.attempt_accept
#print axioms CALLA.LNP22.attempt_accept_proj
#print axioms CALLA.LNP22.mknapAdv_le_mlweAdv
#print axioms CALLA.LNP22.boxD_map_equiv
#print axioms CALLA.LNP22.tvDist_bool
#print axioms CALLA.LNP22.offLong_le_proj
#print axioms CALLA.etvDist_pmfPi_le
#print axioms CALLA.LNP22.subZ_tv
#print axioms CALLA.LNP22.compsZ_tv
#print axioms CALLA.LNP22.attComp_map_shift
#print axioms CALLA.LNP22.prove_eq_cmpl
#print axioms CALLA.LNP22.attOut_eq_post
#print axioms CALLA.LNP22.trU_eq_trS
#print axioms CALLA.LNP22.ct_sOf
#print axioms CALLA.LNP22.padD0_ct
#print axioms CALLA.LNP22.padD0_map_add
#print axioms CALLA.LNP22.real_tv_le
#print axioms CALLA.LNP22.unif_eq_sim
#print axioms CALLA.LNP22.attempt_zk
#print axioms CALLA.LNP22.attempt_zk_mlwe
#print axioms CALLA.LNP22.attempt_zk_box
#print axioms CALLA.LNP22.attempt_zk_mid
#print axioms CALLA.LNP22.attempt_knap_etv_le
#print axioms CALLA.LNP22.attempt_zk_adaptive
#print axioms CALLA.LNP22.ajtai_binding
#print axioms CALLA.LNP22.findTreeRuns_expect_le
#print axioms CALLA.LNP22.red₂Runs_expect_le
#print axioms CALLA.zkAdvT_ofArg
#print axioms CALLA.TArgument.completenessError_ofArg
#print axioms CALLA.mixPr_bind_le
#print axioms CALLA.TArgument.CompletenessError.avg
#print axioms CALLA.composeT_completeAvg
#print axioms CALLA.composeT_zk
#print axioms CALLA.composeT_ks
#print axioms CALLA.conf_boundT
#print axioms CALLA.correctnessT
#print axioms CALLA.generic_correctnessT
#print axioms CALLA.generic_soundnessT
#print axioms CALLA.generic_confidentialityT
#print axioms CALLA.TCom.tcom_correctnessT
#print axioms CALLA.TCom.tcom_soundnessT
#print axioms CALLA.TCom.tcom_confidentialityT
#print axioms CALLA.LNP22.attempt_zk_Rq
#print axioms CALLA.LNP22.card_Rq
#print axioms CALLA.LNP22.dgauss_apply_formula
#print axioms CALLA.LNP22.abs_valMinAbs_le_half
#print axioms CALLA.LNP22.findTree_bound
#print axioms CALLA.LNP22.findTree_prefix_le
#print axioms CALLA.LNP22.mem_support_findTree
#print axioms CALLA.LNP22.seq_union_le
#print axioms CALLA.LNP22.probEvent_eq_toOuterMeasure
#print axioms CALLA.LNP22.TreeSpec.found_bound
#print axioms CALLA.LNP22.TreeSpec.extract_bound
#print axioms CALLA.LNP22.TreeSpec.extract_bound_real
#print axioms CALLA.LNP22.isMSIS_of_cnorm
#print axioms CALLA.LNP22.ker2_mem_of_linear
#print axioms CALLA.LNP22.interpAt_inl
#print axioms CALLA.LNP22.twoAt_isMSIS
#print axioms CALLA.LNP22.rel_at
#print axioms CALLA.LNP22.ksSpec_sound
#print axioms CALLA.LNP22.ksBad_le
#print axioms CALLA.LNP22.red₁Game_eq
#print axioms CALLA.LNP22.red₂Game_eq
#print axioms CALLA.LNP22.lnp22_ks
#print axioms CALLA.LNP22.lnp22_ks_real
#print axioms CALLA.LNP22.mem_support_findTree_prefix
#print axioms CALLA.LNP22.RBad_stAt
#print axioms CALLA.Hyper.sumcheck_masked_sound
#print axioms CALLA.Hyper.sumcheck_masked_sound_le
#print axioms CALLA.Hyper.Layout.masked_uniform
#print axioms CALLA.Hyper.Layout.prob_not_good_le
#print axioms CALLA.Hyper.sumcheck_zk
#print axioms CALLA.Hyper.hyperSpec_sound
#print axioms CALLA.Hyper.prob_lookBad_le
#print axioms CALLA.Hyper.hyperBad_le
#print axioms CALLA.Hyper.hyper_ks
#print axioms CALLA.Hyper.hyper_ks_real
#print axioms CALLA.Hyper.hyper_zk
#print axioms CALLA.Hyper.caSpec_sound
#print axioms CALLA.Hyper.prob_sepBad_le
#print axioms CALLA.Hyper.prob_reduction_le
#print axioms CALLA.Hyper.prob_caRunBad_le
#print axioms CALLA.Hyper.caBad_le
#print axioms CALLA.Hyper.ca_ks
#print axioms CALLA.Hyper.ca_ks_real
#print axioms CALLA.Arith.ctArith
#print axioms CALLA.Arith.ctLUArith
#print axioms CALLA.Arith.caArith
#print axioms CALLA.Arith.ctArith_params
#print axioms CALLA.Arith.ctLUArith_params
#print axioms CALLA.Arith.caArith_params
#print axioms CALLA.Arith.rel_ctStmt_iff
#print axioms CALLA.Arith.ctLNP22Arith
#print axioms CALLA.Arith.ctToLNP22
#print axioms CALLA.Arith.ctToLNP22_params
#print axioms CALLA.Arith.qCALLA_mod_eight
#print axioms CALLA.Arith.fact_qCALLA_prime
#print axioms CALLA.Hyper.ctToHyper_params
#print axioms CALLA.Arith.rct_zeros
#print axioms CALLA.Hyper.eval_mle_pt
#print axioms CALLA.Hyper.sum_eqF
#print axioms CALLA.Hyper.prob_le_of_card
#print axioms CALLA.Hyper.zeroCheck_prob
#print axioms CALLA.Hyper.eval_peval
#print axioms CALLA.Hyper.hsum_succ
#print axioms CALLA.Hyper.sumcheck_complete
#print axioms CALLA.Hyper.card_sumcheck_le
#print axioms CALLA.Hyper.sumcheck_sound
#print axioms CALLA.Hyper.sumcheck_sound_zero
#print axioms CALLA.Hyper.degreeOf_libra_le
#print axioms CALLA.Hyper.tableZ_eval_eq_zero_iff
#print axioms CALLA.Hyper.lag_eval
#print axioms CALLA.Hyper.eval_sel_pt
#print axioms CALLA.Hyper.eval_lookQ
#print axioms CALLA.Hyper.degreeOf_lookQ_le
#print axioms CALLA.Hyper.hsum_lookQ
#print axioms CALLA.Hyper.cB_eq_zero_iff
#print axioms CALLA.Hyper.lookup_complete
#print axioms CALLA.Hyper.lookup_of_cB_eq_zero
#print axioms CALLA.Hyper.prob_badLam_le
#print axioms CALLA.Hyper.prob_badXi_le
#print axioms CALLA.Hyper.prob_badEps_le
#print axioms CALLA.Hyper.prob_lucky_le
#print axioms CALLA.Hyper.accepts_iff_lucky
#print axioms CALLA.Hyper.lookup_cases
#print axioms CALLA.Hyper.err_le
#print axioms CALLA.Hyper.ct_qeval_affQuad
#print axioms CALLA.Hyper.ct_qeval_linQ
#print axioms CALLA.Hyper.qeval_liftQ
#print axioms CALLA.Hyper.Gof_writeE
#print axioms CALLA.Hyper.ct_addV
#print axioms CALLA.Hyper.ct_addG
#print axioms CALLA.Hyper.rel_x0'_iff
#print axioms CALLA.Hyper.hyper_complete
#print axioms CALLA.Hyper.hyper_extract
#print axioms CALLA.Hyper.decodeLU_encodeLU
#print axioms CALLA.Hyper.qeval_balance
#print axioms CALLA.Hyper.ct_degF
#print axioms CALLA.Hyper.phiCT_eq_paper
#print axioms CALLA.Hyper.tcom_row_eq
#print axioms CALLA.Hyper.rel_iff_form
#print axioms CALLA.Hyper.rel_ctLU_iff
#print axioms CALLA.Hyper.ctHyperArith
#print axioms CALLA.Hyper.ctToHyper
#print axioms CALLA.Hyper.natDegree_Dpoly_le
#print axioms CALLA.Hyper.prob_badFp_le
#print axioms CALLA.Hyper.prob_badEv_le
#print axioms CALLA.Hyper.scalar_eq_poles
#print axioms CALLA.Hyper.Phi_ne_zero
#print axioms CALLA.Hyper.prob_badPsi_le
#print axioms CALLA.Hyper.separation_cases
#print axioms CALLA.Hyper.sep_err_le
#print axioms CALLA.Hyper.hsum_Pbal
#print axioms CALLA.Hyper.hsum_Pinv
#print axioms CALLA.Hyper.reduction_complete
#print axioms CALLA.Hyper.degreeOf_Pbal_row
#print axioms CALLA.Hyper.degreeOf_Pbal_col
#print axioms CALLA.Hyper.degreeOf_Pinv_row
#print axioms CALLA.Hyper.degreeOf_Pinv_col
#print axioms CALLA.Hyper.prob_badXiInv_le
#print axioms CALLA.Hyper.prob_lin2_le
#print axioms CALLA.Hyper.reduction_cases
#print axioms CALLA.Hyper.reduction_err
#print axioms CALLA.Hyper.bitsEquiv_eq_true_iff
#print axioms CALLA.Hyper.digPt_injective
#print axioms CALLA.Hyper.digPt_not_mask
#print axioms CALLA.Hyper.ztM_Zof
#print axioms CALLA.Hyper.rowEv_eq
#print axioms CALLA.Hyper.rowFp_eq
#print axioms CALLA.Hyper.decodeCA_encodeCA
#print axioms CALLA.Hyper.zOf_caLU
#print axioms CALLA.Hyper.tcom_row_eq_CA
#print axioms CALLA.Hyper.rel_caLU_iff
#print axioms CALLA.Hyper.rcalu_iff
#print axioms CALLA.Hyper.weights_of_errInv
#print axioms CALLA.Hyper.hsum_Pbal_CA
#print axioms CALLA.Hyper.balance_iff_Dpoly
#print axioms CALLA.Hyper.ca_link
#print axioms CALLA.Hyper.eval_Qca
#print axioms CALLA.Hyper.hsum_Qca
#print axioms CALLA.Hyper.degreeOf_Qca_le
#print axioms CALLA.Hyper.accepts_iff_luckyCA
#print axioms CALLA.Hyper.ca_cases
#print axioms CALLA.Hyper.prob_badXiInvCA_le
#print axioms CALLA.Hyper.prob_badLin_le
#print axioms CALLA.Hyper.prob_luckyCA_le
#print axioms CALLA.Hyper.caProto_complete
#print axioms CALLA.Hyper.etaOf_writeEta
#print axioms CALLA.Hyper.rel_x0''_iff
#print axioms CALLA.Hyper.scalarBalance_of_Dpoly
#print axioms CALLA.Hyper.weights_etaHon
#print axioms CALLA.Hyper.ca_complete
#print axioms CALLA.Hyper.ca_extract
#print axioms CALLA.Hyper.two_le_card_tab_caLU
#print axioms CALLA.FS.runRO_askRounds_fresh
#print axioms CALLA.FS.runRO_askRounds_cached
#print axioms CALLA.FS.cacheRounds_self
#print axioms CALLA.FS.probOutput_sampRounds
#print axioms CALLA.FS.FSProt.verify_cached
#print axioms CALLA.FS.FSProt.fsLoop_fail_le
#print axioms CALLA.FS.fs_complete
#print axioms CALLA.FS.runRO_cache_mono
#print axioms CALLA.FS.runRO_new_card_le
#print axioms CALLA.FS.runRO_agree_le
#print axioms CALLA.FS.runRO_drop_le
#print axioms CALLA.FS.firstD_succ_snoc
#print axioms CALLA.FS.hybrid_le
#print axioms CALLA.FS.idealLoop_fst
#print axioms CALLA.FS.aborted_roots_le
#print axioms CALLA.FS.FSProt.attD_map_snd
#print axioms CALLA.FS.hybrid_mix_le
#print axioms CALLA.probOutput_bind_probT
#print axioms CALLA.FS.firstOf_law
#print axioms CALLA.FS.mixPr_real_eq
#print axioms CALLA.FS.mixPr_sim_eq
#print axioms CALLA.FS.hybrids_le
#print axioms CALLA.FS.FSProt.fsLoop_fresh_eq
#print axioms CALLA.FS.FSProt.idealRunC_cache
#print axioms CALLA.FS.FSProt.idealRunC_law
#print axioms CALLA.FS.FSProt.tape_not_fresh_le
#print axioms CALLA.FS.FSProt.hopB_le
#print axioms CALLA.FS.FSProt.hit_le
#print axioms CALLA.FS.FSProt.outcome_le
#print axioms CALLA.FS.mem_support_chooserOf
#print axioms CALLA.FS.fs_zk
#print axioms CALLA.probT_bind
#print axioms CALLA.pmfPiF_map_eval
#print axioms CALLA.map_bind_fiberD
#print axioms CALLA.eq_of_mem_support_fiberD
#print axioms CALLA.Arithmetization.onImage
#print axioms CALLA.LNP22.Rel.of_one
#print axioms CALLA.LNP22.rejCoin_map_readRej
#print axioms CALLA.LNP22.attCh_eq_some
#print axioms CALLA.LNP22.pfx_prove_causal
#print axioms CALLA.LNP22.niArg
#print axioms CALLA.map_congr_support
#print axioms CALLA.LNP22.abs_offI_le
#print axioms CALLA.LNP22.offOf_idxI
#print axioms CALLA.LNP22.chDOf_map_Ri
#print axioms CALLA.LNP22.comps_map_reads
#print axioms CALLA.LNP22.coinD_bind_attCh
#print axioms CALLA.LNP22.idealAtt_map_eq
#print axioms CALLA.LNP22.realView_eq_attempt
#print axioms CALLA.LNP22.card_ctZero
#print axioms CALLA.LNP22.padD_le
#print axioms CALLA.LNP22.coinD_first_le
#print axioms CALLA.LNP22.ni_complete
#print axioms CALLA.LNP22.niSim
#print axioms CALLA.LNP22.bind_fiberD_attach
#print axioms CALLA.LNP22.simCoinD_map_eq
#print axioms CALLA.LNP22.mem_support_mixOf
#print axioms CALLA.LNP22.hvzk_le
#print axioms CALLA.LNP22.chooserOf_eq
#print axioms CALLA.LNP22.mem_support_chooserM
#print axioms CALLA.LNP22.niRed
#print axioms CALLA.LNP22.ni_zk
#print axioms CALLA.LNP22.shape_of_rows
#print axioms CALLA.FS.FSProt.chain_idealAtt
#print axioms CALLA.FS.FSProt.chain_realView
#print axioms CALLA.FS.FSProt.hvzkAdv_chain
#print axioms CALLA.FS.fs_complete_chain
#print axioms CALLA.FS.fs_zk_chain
#print axioms CALLA.FS.runH_fst
#print axioms CALLA.FS.runH_eq_upTo
#print axioms CALLA.FS.upTo_done_of_bound
#print axioms CALLA.FS.upTo_ctx
#print axioms CALLA.FS.runH_hist
#print axioms CALLA.FS.withLog_runH
#print axioms CALLA.FS.FSProt.chain_check_iff
#print axioms CALLA.FS.FSProt.chain_preOf_eq
#print axioms CALLA.FS.replayN_upTo
#print axioms CALLA.FS.replayN_done
#print axioms CALLA.FS.probEvent_replayN_le
#print axioms CALLA.FS.probEvent_hit_le
#print axioms CALLA.FS.runH_bind
#print axioms CALLA.FS.ksGameT_eq
#print axioms CALLA.FS.runH_askRounds_hist
#print axioms CALLA.FS.verify_hist_accept
#print axioms CALLA.pmfPi_resample
#print axioms CALLA.pmfPiF_resample
#print axioms CALLA.pmfPiF_indep
#print axioms CALLA.scanL_eq
#print axioms CALLA.FS.probT_scanM
#print axioms CALLA.FS.fsExt
#print axioms CALLA.FS.ksMain_queryBound
#print axioms CALLA.FS.runH_hist_cached
#print axioms CALLA.FS.upTo_ctx_earlier
#print axioms CALLA.FS.replayN_resume
#print axioms CALLA.FS.replayN_eq_none_of_bound
#print axioms CALLA.FS.exists_replayN_of_new
#print axioms CALLA.pmfPiF_update_bind
#print axioms CALLA.pmfPiF_update_map
#print axioms CALLA.FS.scanOthers_fail_le
#print axioms CALLA.FS.ksMain_accept
#print axioms CALLA.FS.tree_found_le
#print axioms CALLA.FS.replayFirst_append
#print axioms CALLA.FS.replayFirst_spec
#print axioms CALLA.FS.replayFirst_run
#print axioms CALLA.FS.upTo_ctx_first
#print axioms CALLA.FS.replayFirst_isSome
#print axioms CALLA.FS.fresh_ctx
#print axioms CALLA.FS.treeOf_valid
#print axioms CALLA.FS.replayN_index_unique
#print axioms CALLA.FS.bind_decomp
#print axioms CALLA.FS.δAt_sq_le
#print axioms CALLA.FS.red₂_ge
#print axioms CALLA.FS.binding_le
#print axioms CALLA.FS.runH_cached_in_hist
#print axioms CALLA.FS.gate_le
#print axioms CALLA.FS.rootCtx_of_round
#print axioms CALLA.FS.bad_le
#print axioms CALLA.FS.red₁_ge
#print axioms CALLA.FS.game_pp_le
#print axioms CALLA.FS.fs_ks
#print axioms CALLA.FS.fs_ks_real
#print axioms CALLA.FS.lawP_count_scanMC
#print axioms CALLA.FS.runs_at_le
#print axioms CALLA.FS.fst_fsTreeC
#print axioms CALLA.FS.fsExt_runs
#print axioms CALLA.LNP22.treeOfTs_accepts
#print axioms CALLA.LNP22.interpTs_inl
#print axioms CALLA.LNP22.twoTs_isMSIS
#print axioms CALLA.LNP22.relTs
#print axioms CALLA.LNP22.niBad_le
#print axioms CALLA.LNP22.niRec
#print axioms CALLA.LNP22.probEvent_sol_le_msis
#print axioms CALLA.LNP22.ni_ks
#print axioms CALLA.LNP22.stOf_stAd_eq_stK
#print axioms CALLA.Hyper.roundsOK_along
#print axioms CALLA.Hyper.finalClaim_along
#print axioms CALLA.Hyper.roundsAlong_congr
#print axioms CALLA.Hyper.polyOf_coeffsOf
#print axioms CALLA.LNP22.idealAtt_abort_le
#print axioms CALLA.LNP22.idealAtt_check_le
#print axioms CALLA.Hyper.roundsOK_deg
#print axioms CALLA.LNP22.eq_stK
#print axioms CALLA.Hyper.honestLU_law_eq
#print axioms CALLA.LNP22.zkSimAd_etv_le
#print axioms CALLA.Hyper.rel_stAd_of_eq
#print axioms CALLA.Hyper.mem_support_mixH
#print axioms CALLA.Hyper.honest_swap_le
#print axioms CALLA.Hyper.hyper_zk_adaptive
#print axioms CALLA.FS.FSProt.realView_eq_map
#print axioms CALLA.FS.chooserOf_eq_bind
#print axioms CALLA.FS.mem_support_chooserM
#print axioms CALLA.FS.exists_rows_of_mem_support
#print axioms CALLA.FS.mem_support_mixOf
#print axioms CALLA.Hyper.card_eval_eq_le
#print axioms CALLA.Hyper.sumcheck_rounds_sound
#print axioms CALLA.Hyper.natDegree_polyOf_le
#print axioms CALLA.Hyper.natDegree_roundsAlong_le
#print axioms CALLA.Hyper.prob_eval_eq_le
#print axioms CALLA.Hyper.prob_lookBad1_le
#print axioms CALLA.LNP22.treeOfTs_core
#print axioms CALLA.LNP22.treeOfTs_accepts_core
#print axioms CALLA.LNP22.twoTs_isMSIS_of_eq
#print axioms CALLA.Args.isQueryBoundP_mapProver
#print axioms CALLA.Args.isQueryBoundP_mapZK_choose
#print axioms CALLA.Args.isQueryBoundP_mapZK_guess
#print axioms CALLA.Args.probT_eq_map_lawP
#print axioms CALLA.Args.uniform_bind_bind
#print axioms CALLA.Args.fromCols_keyKS
#print axioms CALLA.Args.keyOf_eq_keyKS
#print axioms CALLA.Args.probT_keySetup
#print axioms CALLA.Args.lawP_keySetupZK
#print axioms CALLA.Args.mem_keySetupZK
#print axioms CALLA.Args.mem_keyG
#print axioms CALLA.Args.lawP_keySetup
#print axioms CALLA.Args.mem_keySetupKS
#print axioms CALLA.Args.mem_keySetup
#print axioms CALLA.Args.inorm_liftCoef
#print axioms CALLA.Args.ctMap_pp
#print axioms CALLA.Args.ctMap_mkCT
#print axioms CALLA.Args.ctGood
#print axioms CALLA.Args.ctFam
#print axioms CALLA.Args.norms_ctMap
#print axioms CALLA.Args.cnorm_le_βCT
#print axioms CALLA.Args.ctT
#print axioms CALLA.Args.ctLNP22_complete
#print axioms CALLA.Args.ctLNP22_zk
#print axioms CALLA.Args.ctLNP22_ks
#print axioms CALLA.Args.luOf_ctHMap
#print axioms CALLA.Args.fits_ctHMap
#print axioms CALLA.Args.ctHyperLNP22Pinned
#print axioms CALLA.Args.abs_valMinAbs_le_val
#print axioms CALLA.Args.coefs_bound_ctLU
#print axioms CALLA.Args.cnorm_le_of_coef
#print axioms CALLA.Args.cnorm_le_βLU
#print axioms CALLA.Args.ctHT
#print axioms CALLA.Args.avoids_mono
#print axioms CALLA.Args.nonOuter_of_within
#print axioms CALLA.Args.nonOuter_of_hQuery
#print axioms CALLA.Args.ctEnc_injective
#print axioms CALLA.Args.range_ctEnc_sub
#print axioms CALLA.Args.ctHyperLNP22Rh
#print axioms CALLA.Args.CTHyperLNP22Knowledge.hBad
#print axioms CALLA.Args.ctHyperLNP22_complete
#print axioms CALLA.Args.ctHyperLNP22_zk
#print axioms CALLA.Args.ctHyperLNP22AdvLNP22_le
#print axioms CALLA.Args.ctHyperLNP22AdvMLWE_le
#print axioms CALLA.Args.ctHyperLNP22_zk_mlwe
#print axioms CALLA.Args.ctHyperLNP22_ks
#print axioms CALLA.Args.two_ne_zero_of_hq
#print axioms CALLA.Hyper.prob_not_weightsDefined_le
#print axioms CALLA.Hyper.prob_preP_not_weightsDefined_le
#print axioms CALLA.LNP22.uniform_map_fst
#print axioms CALLA.LNP22.uniform_map_snd
#print axioms CALLA.Args.cfits_mkCA
#print axioms CALLA.Args.caPinned
#print axioms CALLA.Args.caEnc_injective
#print axioms CALLA.Args.range_caEnc_sub
#print axioms CALLA.Args.caRh
#print axioms CALLA.Args.CAKnowledge.hBad
#print axioms CALLA.Args.coefs_ofDigits_lt
#print axioms CALLA.Args.coefs_encodeCA_lt
#print axioms CALLA.Args.digits_of_rcalu
#print axioms CALLA.Args.cnorm_le_βCA
#print axioms CALLA.Args.caT
#print axioms CALLA.Args.ca_arg_complete
#print axioms CALLA.Args.ca_arg_ks
#print axioms CALLA.Hyper.Qca_eq_QcaQ
#print axioms CALLA.Hyper.degreeOf_QcaQ_le
#print axioms CALLA.Hyper.eval_QcaQ
#print axioms CALLA.Hyper.hsum_QcaQ
#print axioms CALLA.Hyper.rowNum_ones
#print axioms CALLA.Hyper.etaHon_ηL
#print axioms CALLA.Hyper.eqF_ones
#print axioms CALLA.Hyper.eval_mle_etaHon
#print axioms CALLA.Hyper.uniform_map_affine
#print axioms CALLA.Hyper.CNIParams.honest_facts
#print axioms CALLA.Hyper.n_le_of_shape
#print axioms CALLA.Hyper.prod_rowF_ne_zero
#print axioms CALLA.Hyper.CNIParams.honestCA_law_eq
#print axioms CALLA.Hyper.CNIParams.mem_support_mixCA
#print axioms CALLA.Hyper.CNIParams.caHonest_swap_le
#print axioms CALLA.Hyper.ca_zk_adaptive
#print axioms CALLA.FS.ansD_map_tail
#print axioms CALLA.Args.ca_arg_zk
#print axioms CALLA.Args.caAdvLNP22_le
#print axioms CALLA.Args.caAdvMLWE_le
#print axioms CALLA.Args.ca_arg_zk_mlwe
#print axioms CALLA.probOutput_bind_add
#print axioms CALLA.mix_affine_sub
#print axioms CALLA.zkGame_zkRed_void
#print axioms CALLA.conf_boundT_on
#print axioms CALLA.correctnessT_on
#print axioms CALLA.correctnessT_avg
#print axioms CALLA.correctnessT_avgAt
#print axioms CALLA.bindWin_morph
#print axioms CALLA.evalDist_setup_bind
#print axioms CALLA.bindAdv_le_morph
#print axioms CALLA.evalDist_commit_morph
#print axioms CALLA.hideAdv_eq_morph
#print axioms CALLA.Args.uniform_overwrite
#print axioms CALLA.Args.unbin_binR
#print axioms CALLA.Arith.binR_unbin
#print axioms CALLA.Args.χR_map_flatten
#print axioms CALLA.Args.lawP_tcom_ext
#print axioms CALLA.Args.useCT_owCT
#print axioms CALLA.Args.owCT_owCT
#print axioms CALLA.Args.bindAdv_ctCom_le
#print axioms CALLA.Args.hideAdv_ctCom_le
#print axioms CALLA.Args.idx_lt
#print axioms CALLA.Args.useCA_owCA
#print axioms CALLA.Args.owCA_owCA
#print axioms CALLA.Args.bindAdv_caCom_le
#print axioms CALLA.Args.hideAdv_caCom_le
#print axioms CALLA.Args.lawP_ctSetup
#print axioms CALLA.Args.lawP_ctHSetup
#print axioms CALLA.Args.lawP_caSetup
#print axioms CALLA.Args.caArg_rh
#print axioms CALLA.Args.calla_ca_correctness
#print axioms CALLA.Args.calla_ca_soundness
#print axioms CALLA.Args.calla_ca_confidentiality
#print axioms CALLA.Args.calla_ca_confidentiality_mlwe
#print axioms CALLA.Args.ctHyperLNP22Arg_rh
#print axioms CALLA.Args.calla_ctHyperLNP22_correctness
#print axioms CALLA.Args.calla_ctHyperLNP22_soundness
#print axioms CALLA.Args.calla_ctHyperLNP22_confidentiality
#print axioms CALLA.Args.calla_ctHyperLNP22_confidentiality_mlwe
#print axioms CALLA.Args.ctLNP22Arg_rh
#print axioms CALLA.Args.calla_ctLNP22_correctness
#print axioms CALLA.Args.calla_ctLNP22_soundness
#print axioms CALLA.Args.calla_ctLNP22_confidentiality
#print axioms CALLA.Arith.quot_unique
#print axioms CALLA.Arith.cq_range_strict
#print axioms CALLA.FS.sc_core
#print axioms CALLA.FS.sc_ctx
#print axioms CALLA.FS.sc_unique
#print axioms CALLA.CP.CPArg.zkAdv_eq_zero_of_not_honest
#print axioms CALLA.CP.lookup_complete
#print axioms CALLA.FS.tsum_upTo_pred_le
#print axioms CALLA.FS.probEvent_hit_le_pred
#print axioms CALLA.FS.ctxFirst_eq
#print axioms CALLA.FS.sc_unique_all
#print axioms CALLA.CP.lookup_ks
#print axioms CALLA.CP.scProve_fresh
#print axioms CALLA.CP.lookup_zk
#print axioms CALLA.CP.caprot_complete
#print axioms CALLA.FS.starO_ctxFirst
#print axioms CALLA.FS.rerunAdv_diff_le_of
#print axioms CALLA.CP.caprot_ks
#print axioms CALLA.CP.CaParams.datR_law_eq
#print axioms CALLA.CP.caprot_zk
#print axioms CALLA.LNP22.cp_binding
#print axioms CALLA.LNP22.cp_bindingA
#print axioms CALLA.LNP22.cpArg_off
#print axioms CALLA.LNP22.msg1_commit
#print axioms CALLA.LNP22.cpPoints
#print axioms CALLA.LNP22.cpLoop_fail_le
#print axioms CALLA.LNP22.cp_complete
#print axioms CALLA.LNP22.collY_le
#print axioms CALLA.LNP22.cpRec_wit
#print axioms CALLA.LNP22.cpBad_le
#print axioms CALLA.LNP22.cp_ks
#print axioms CALLA.LNP22.hideCore_unif
#print axioms CALLA.LNP22.cp_hide
#print axioms CALLA.LNP22.cp_hide_mlwe
#print axioms CALLA.CP.zkGame_true_eq_hideGame_false
#print axioms CALLA.LNP22.upper_le
#print axioms CALLA.LNP22.cp_zk
