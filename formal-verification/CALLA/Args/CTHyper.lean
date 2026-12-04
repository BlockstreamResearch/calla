import CALLA.Args.CTLNP22
import CALLA.Hyper.CT.Instance
import CALLA.CP.Lookup.ZK
import CALLA.LNP22.CP.ZK
import CALLA.LNP22.CP.KS

/-! # The argument for `R_CT` from the lookup argument (`subsec:ct-circuits`)

By `lemma:arith-composition` and `thm:ct-lookup-arithmetization`, the lookup argument of
`thm:lookup` gives an argument for `R_CT` (the text after `thm:lookup`). Here that argument is
`composeT` of the lookup argument `CP.luArg` over the commit-then-prove LNP22 `LNP22.cpArg` with
`ctToH`, for transactions of exactly `n ≤ ν` entries, on CALLA's `Setup`.

- **The parameters** (`HKParams`) are `ctToHyper`'s `HLParams` together with the key `pp'` of the
  extended statement `x_0'`, which LNP22 commits under (its long part holds the masks).
  `HLParams.abd` is never read: `x_0'` takes its key from `pp'`. The argument's own parameters
  (`CTHyperLNP22Params`) are the lookup argument's (`lp`) and LNP22's (`pa`).
- **The statements** (`ctHMap`) are `ctLUMap`'s without their table, with `pp'`. With the
  argument's table that of `ctLUStmt` (`htab`), they are `ctLUMap`'s again (`luOf_ctHMap`), so
  `ctToH` is `ctToHyper` with the key added.
- **One hash.** The lookup rounds and LNP22 query one random oracle: the lookup's inputs
  (`CTIn`) are its outer points (`ctEnc`, `inl`), LNP22's never query them (`LNP22.cpArg_off`).
- **The `Setup`** (`ctHSetup`) draws `V`, `pp'` and `abd` uniformly. `σ` and `σ_ρ` are LNP22's
  (`pa.st₀`'s). The CT lookup statements have no norm constraints (`K = 0`), so their `R_LNP22` part
  fits `st₀` with no hypothesis (`fits_ctHMap`), and on the `Setup`'s support every `x_0'` is pinned
  to `st₀` with the key `pp'` (`ctHyperLNP22Pinned`): LNP22's honest triples contain the lookup's
  (`ctHyperLNP22Rh`).
- **The bounds** are `CP.lookup_*`'s with LNP22's plugged in (`LNP22.cp_complete`, `LNP22.cp_ks`,
  `LNP22.cp_zk`, `LNP22.cp_hide_mlwe`); each module knapsack step is at most `Adv^MLWE + ε_B`.
-/

open OracleComp OracleSpec ENNReal Matrix Finset CALLA.LNP22 CALLA.Arith CALLA.Hyper

namespace CALLA.Args

/-- The parameters of the CT argument from the lookup argument: `ctToHyper`'s parameters, with the
key `pp'` of `x_0'` (long width `0 + n'`, the masks). -/
structure HKParams (q d κ mWn r s k n' : ℕ) where
  hl : HLParams q d κ mWn r s k
  key : LNP22.PP (Rq q d) κ mWn r (0 + n') s k

variable {q d : ℕ} [NeZero d] [Fact q.Prime] {h : ℕ} {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽]
  {n m κ r s k n' ℓ L ν : ℕ}

/-- `ctToHyper`'s parameters: forget `pp'`. -/
abbrev πH (pp : FPP q h (Option (Fin m)) d (HKParams q d κ (mW n m) r s k n')) :
    FPP q h (Option (Fin m)) d (HLParams q d κ (mW n m) r s k) :=
  (pp.1, pp.2.hl)

/-- The parameters' type of the CT argument. -/
abbrev PPH (q h m d κ n r s k n' : ℕ) : Type :=
  FPP q h (Option (Fin m)) d (HKParams q d κ (mW n m) r s k n')

/-- The key `pp'` of the parameters. -/
abbrev keyH (pp : PPH q h m d κ n r s k n') : LNP22.PP (Rq q d) κ (mW n m) r (0 + n') s k :=
  pp.2.key

/-! ## The statements and the arithmetization -/

section Map

/-- **The lookup statement of a CT statement**: `ctLUMap`'s, without its table, with the key
`pp'`. -/
noncomputable def ctHMap (n L ℓ : ℕ)
    (pp : FPP q h (Option (Fin m)) d (HKParams q d κ (mW n m) r s k n'))
    (x : CALLA.Stmt (Fin h → ZMod q)) :
    HStmt (Rq q d) 𝔽 q d κ (mW n m) r 0 n' s k 1 (Fintype.card (DegIdx n m ℓ L d)) 0
      (Fintype.card (DigIdx n m ℓ L d)) (n * h) :=
  let u := ctLUMap (𝔽 := 𝔽) n L ℓ (πH pp) x
  ⟨u.x0, u.proj, u.φ, u.H, pp.2.key⟩

/-- With `ctLUStmt`'s table, the statement is `ctLUMap`'s again, in both branches. -/
theorem luOf_ctHMap (n L ℓ : ℕ) (pp : FPP q h (Option (Fin m)) d (HKParams q d κ (mW n m) r s k n'))
    (x : CALLA.Stmt (Fin h → ZMod q)) :
    (ctHMap (𝔽 := 𝔽) n L ℓ pp x).luOf (univ.filter fun a : ZMod q => a.val < 2 ^ ℓ) =
      ctLUMap n L ℓ (πH pp) x := by
  unfold ctHMap ctLUMap
  split_ifs <;> rfl

/-- **`R_CT` into the lookup argument's `R_LU` over the table `tab`**: `ctToHyper` with the key
`pp'` added to the statements, when the table is `ctLUStmt`'s (`htab`). -/
noncomputable def ctToH (hℓ : 0 < ℓ) (hℓL : ℓ ∣ L) (hℓd : ℓ ∣ d) (hL : L ≤ d)
    (hq : 2 * ν * (2 ^ ℓ) ^ 2 < q) (hn : n ≤ ν) {γ : ℝ} (tab : Finset (ZMod q))
    (htab : tab = univ.filter fun a : ZMod q => a.val < 2 ^ ℓ) :
    Arithmetization
      (fun (pp : FPP q h (Option (Fin m)) d (HKParams q d κ (mW n m) r s k n')) x w =>
        x.length = n ∧ RCT ν L m pp x w)
      (fun pp x w => x.length = n ∧ RCTh ν L m pp x w)
      (fun _ (x : HStmt (Rq q d) 𝔽 q d κ (mW n m) r 0 n' s k 1 (Fintype.card (DegIdx n m ℓ L d)) 0
          (Fintype.card (DigIdx n m ℓ L d)) (n * h))
        (w : (Fin (mW n m) → Rq q d) × (Fin 0 → Rq q d)) =>
        RelLU (negacyclic q d) γ (x.luOf tab) w.1 w.2)
      (fun _ x (w : (Fin (mW n m) → Rq q d) × (Fin 0 → Rq q d)) =>
        RelLU (negacyclic q d) 1 (x.luOf tab) w.1 w.2) where
  map pp x := ctHMap n L ℓ pp x
  wit pp x w := (ctToHyper (𝔽 := 𝔽) (κ := κ) (r := r) (s := s) (k := k) n hℓ hℓL hℓd hL hq hn
    (γ := γ)).wit (πH pp) x w
  lift pp x w := (ctToHyper (𝔽 := 𝔽) (κ := κ) (r := r) (s := s) (k := k) n hℓ hℓL hℓd hL hq hn
    (γ := γ)).lift (πH pp) x w
  complete pp x w hw := by
    show RelLU _ 1 ((ctHMap n L ℓ pp x).luOf tab) _ _
    rw [htab, luOf_ctHMap]
    exact (ctToHyper (𝔽 := 𝔽) (κ := κ) (r := r) (s := s) (k := k) n hℓ hℓL hℓd hL hq hn
      (γ := γ)).complete (πH pp) x w hw
  sound pp x w hw := by
    have hw' : RelLU (negacyclic q d) γ ((ctHMap n L ℓ pp x).luOf tab) w.1 w.2 := hw
    rw [htab, luOf_ctHMap] at hw'
    exact (ctToHyper (𝔽 := 𝔽) (κ := κ) (r := r) (s := s) (k := k) n hℓ hℓL hℓd hL hq hn
      (γ := γ)).sound (πH pp) x w hw'

end Map

/-! ## The argument's parameters, CALLA's `Setup` and the honest statements -/

/-- The lookup statements of the CT argument. -/
abbrev CTLuStmt (q h m d κ n r s k n' ℓ L : ℕ) (𝔽 : Type) [Field 𝔽] [Algebra (ZMod q) 𝔽] :=
  HStmt (Rq q d) 𝔽 q d κ (mW n m) r 0 n' s k 1 (Fintype.card (DegIdx n m ℓ L d)) 0
    (Fintype.card (DigIdx n m ℓ L d)) (n * h)

/-- **The parameters of the CT argument**: the lookup argument's (`lp`: the basis of `𝔽`, the
table, the layout and the hash decoders) and the commit-then-prove LNP22's for the statements
`x_0'` (`pa`). -/
structure CTHyperLNP22Params (Y 𝔽 : Type) [Field 𝔽] (q : ℕ) [Algebra (ZMod q) 𝔽]
    (d h n m ℓ L μ κH n' kF κ r s k : ℕ) where
  lp : CP.LuParams Y 𝔽 q d μ κH (Fintype.card (DigIdx n m ℓ L d)) n' kF (n * h)
  pa : LNP22.CPParams Y (Rq q d) q d κ (mW n m) r (0 + n') s k 1
    (Fintype.card (DegIdx n m ℓ L d) + (kF + kF))

/-- **CALLA's ledger commitment for amounts**, at the parameters of the CT argument: `TCom` of the
amount and the blinder. -/
noncomputable abbrev ctHyperLNP22Ledger {Y : Type} {μ κH kF : ℕ}
    (_prm : CTHyperLNP22Params Y 𝔽 q d h n m ℓ L μ κH n' kF κ r s k) :=
  ctCom (q := q) (d := d) h L m (HKParams q d κ (mW n m) r s k n')

section Setup

variable {Y : Type} {μ κH kF : ℕ} (prm : CTHyperLNP22Params Y 𝔽 q d h n m ℓ L μ κH n' kF κ r s k)

/-- The parameters with `V`, `ctToHyper`'s key `abd`, LNP22's `σ` and `σ_ρ`, and the key `pp'`. -/
def mkH (key : LNP22.PP (Rq q d) κ (mW n m) r (0 + n') s k)
    (o : VCT q h m d × LNP22.PP (Rq q d) κ (mW n m) r 0 s k) :
    FPP q h (Option (Fin m)) d (HKParams q d κ (mW n m) r s k n') :=
  (o.1, ⟨⟨o.2, prm.pa.st₀.σ, prm.pa.st₀.σρ⟩, key⟩)

variable [SampleableType (Rq q d)]

/-- The rest of the `Setup`: `V` and `abd`, uniform. -/
noncomputable def otherH : ProbComp (VCT q h m d × LNP22.PP (Rq q d) κ (mW n m) r 0 s k) := do
  let V ← ctV
  let A₀ ← $ᵗ Matrix (Fin κ) (Fin (mW n m)) (Rq q d)
  let M₀ ← $ᵗ Matrix (Rows κ 0 s k) (Fin r) (Rq q d)
  return (V, keyOf A₀ M₀)

/-- **CALLA's `Setup` for the CT argument**: `pp'` (`keySetup`), `V` and `abd`, uniform. -/
noncomputable def ctHSetup :
    ProbComp (FPP q h (Option (Fin m)) d (HKParams q d κ (mW n m) r s k n')) :=
  keySetup (mkH prm) otherH

/-- **The honest family**: the lookup statements of CT statements. -/
def famH (n L ℓ : ℕ) (pp : FPP q h (Option (Fin m)) d (HKParams q d κ (mW n m) r s k n'))
    (x : HStmt (Rq q d) 𝔽 q d κ (mW n m) r 0 n' s k 1 (Fintype.card (DegIdx n m ℓ L d)) 0
      (Fintype.card (DigIdx n m ℓ L d)) (n * h)) : Prop :=
  ∃ xc, x = ctHMap n L ℓ pp xc

omit [SampleableType (Rq q d)] in
/-- **The `R_LNP22` part of a CT lookup statement fits `st₀`**, in both branches of `ctLUMap`:
its projections, norm data and slots are functions on the empty `Fin 0`, and `σ`, `σ_ρ` are the
`Setup`'s. -/
theorem fits_ctHMap (key : LNP22.PP (Rq q d) κ (mW n m) r (0 + n') s k)
    (o : VCT q h m d × LNP22.PP (Rq q d) κ (mW n m) r 0 s k) (x : CALLA.Stmt (Fin h → ZMod q)) :
    Fits prm.pa.st₀ (ctHMap (𝔽 := 𝔽) n L ℓ (mkH prm key o) x).x0 := by
  have h0 : ∀ st : LNP22.Stmt (Rq q d) d κ (mW n m) r 0 s k 1 (Fintype.card (DegIdx n m ℓ L d)) 0,
      st.σ = prm.pa.st₀.σ → st.σρ = prm.pa.st₀.σρ → Fits prm.pa.st₀ st := by
    intro st hσ hσρ
    refine ⟨funext fun i => i.elim0, Function.hfunext rfl fun i => i.elim0,
      funext fun i => i.elim0, DFunLike.ext _ _ fun p => p.1.elim0, hσ, hσρ,
      funext fun i => i.elim0⟩
  unfold ctHMap ctLUMap
  split_ifs <;> exact h0 _ rfl rfl

/-- **On CALLA's `Setup`, every `x_0'(ζ, v, g)` of a CT lookup statement is pinned**
(`LNP22.Pinned`): it is LNP22's reference statement `st₀` with the key `pp'` and its own
constraints. -/
theorem ctHyperLNP22Pinned : ∀ pp ∈ support (ctHSetup prm), ∀ (xc : CALLA.Stmt (Fin h → ZMod q))
    (ζ : Fin μ → 𝔽) (v g : 𝔽),
    Pinned prm.pa (keyH pp) (x0' (negacyclic q d) prm.lp.bF prm.lp.hp
      ((ctHMap (𝔽 := 𝔽) n L ℓ pp xc).luOf prm.lp.tab) (ctHMap (𝔽 := 𝔽) n L ℓ pp xc).pp' ζ v g) := by
  intro pp hpp xc ζ v g
  obtain ⟨key, o, rfl⟩ := mem_keySetup hpp
  have hfit := fits_ctHMap prm key o xc
  unfold Pinned
  exact eq_stK (st := x0' (negacyclic q d) prm.lp.bF prm.lp.hp
      ((ctHMap (𝔽 := 𝔽) n L ℓ (mkH prm key o) xc).luOf prm.lp.tab)
      (ctHMap (𝔽 := 𝔽) n L ℓ (mkH prm key o) xc).pp' ζ v g)
    hfit.1 hfit.2.1 hfit.2.2.1 hfit.2.2.2.1 hfit.2.2.2.2.1 hfit.2.2.2.2.2.1 hfit.2.2.2.2.2.2

end Setup

/-! ## Honest witnesses are short -/

section Short

/-- The centred lift of `a` is at most `a.val` in absolute value. -/
theorem abs_valMinAbs_le_val (a : ZMod q) : |(ZMod.valMinAbs a : ℝ)| ≤ a.val := by
  have h2 : (ZMod.valMinAbs a).natAbs ≤ a.val :=
    (ZMod.valMinAbs_natAbs_eq_min a) ▸ min_le_left _ _
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast h2

/-- **Every coefficient of a short witness of a CT lookup statement is at most `2^ℓ − 1`**: below
its degree bound it is a digit, in the table; above it, a degree constraint sets it to `0`. -/
theorem coefs_bound_ctLU {pp : FPP q h (Option (Fin m)) d (HLParams q d κ (mW n m) r s k)}
    {x : CALLA.Stmt (Fin h → ZMod q)} {xW : Fin (mW n m) → Rq q d}
    (hF : ∀ t, (negacyclic q d).ct (qeval ((ctLUStmt (𝔽 := 𝔽) L ℓ pp x).x0.F t)
        (extU (negacyclic q d) xW Fin.elim0)) = 0)
    (hz : ∀ j, zOf (negacyclic q d) (ctLUStmt (𝔽 := 𝔽) L ℓ pp x) xW Fin.elim0 j ∈
      (ctLUStmt (𝔽 := 𝔽) L ℓ pp x).tab)
    (i : Fin n) (j : Fin (m + 2)) (c : Fin d) :
    |(lift (xW (slotW i j)) c : ℝ)| ≤ 2 ^ ℓ - 1 := by
  by_cases hc : (c : ℕ) < bnd m ℓ L d j
  · set dI : DigIdx n m ℓ L d := (i, ⟨j, ⟨c, hc⟩⟩)
    have h := hz ((Fintype.equivFin _) dI)
    rw [zOf_ctLU, mem_tab] at h
    have hd : digOf (n := n) (m := m) (ℓ := ℓ) (L := L) (d := d) ((Fintype.equivFin _) dI) = dI :=
      Equiv.symm_apply_apply _ _
    rw [hd] at h
    have h3 : ((((coefs (xW (slotW i j)) c).val + 1 : ℕ)) : ℝ) ≤ ((2 ^ ℓ : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h3
    exact (abs_valMinAbs_le_val _).trans (by linarith)
  · set dg : DegIdx n m ℓ L d := (i, ⟨j, ⟨c, not_lt.mp hc⟩⟩)
    have h := hF ((Fintype.equivFin _) dg)
    rw [ct_degF] at h
    have hd : degOf (n := n) (m := m) (ℓ := ℓ) (L := L) (d := d) ((Fintype.equivFin _) dg) = dg :=
      Equiv.symm_apply_apply _ _
    rw [hd] at h
    simp only [lift, show coefs (xW (slotW i j)) c = 0 from h, ZMod.valMinAbs_zero, Int.cast_zero,
      abs_zero, sub_nonneg]
    exact one_le_pow₀ (by norm_num)

/-- A vector whose coefficients are all at most `B` has `cnorm ≤ B·√(#ι·d)`. -/
theorem cnorm_le_of_coef {ι : Type} [Fintype ι] (v : ι → Rq q d) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t c, |(lift (v t) c : ℝ)| ≤ B) :
    cnorm (negacyclic q d) v ≤ B * Real.sqrt (Fintype.card ι * d) := by
  rw [cnorm_eq, ← Real.sqrt_sq hB, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ t, ∑ c, (lift (v t) c : ℝ) ^ 2 ≤ ∑ _t : ι, ∑ _c : Fin d, B ^ 2 :=
        Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun c _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h t c) 2
    _ = B ^ 2 * (Fintype.card ι * d) := by simp [Finset.sum_const, Finset.card_univ]; ring

/-- The norm bound of every short witness of a CT lookup statement. -/
noncomputable def βLU (ℓ n m d : ℕ) : ℝ := (2 ^ ℓ - 1) * Real.sqrt (mW n m * d)

/-- **A witness of `R_LU(1)` at a CT lookup statement has `cnorm ≤ βLU`**, in both branches of
`ctLUMap`, with no condition on `q`. -/
theorem cnorm_le_βLU {pp : FPP q h (Option (Fin m)) d (HLParams q d κ (mW n m) r s k)}
    {x : CALLA.Stmt (Fin h → ZMod q)} {xW : Fin (mW n m) → Rq q d} {mu : Fin 0 → Rq q d}
    (hr : RelLU (negacyclic q d) 1 (ctLUMap (𝔽 := 𝔽) n L ℓ pp x) xW mu) :
    cnorm (negacyclic q d) xW ≤ βLU ℓ n m d := by
  obtain rfl : mu = Fin.elim0 := funext fun i => i.elim0
  have hc : ctLUMap (𝔽 := 𝔽) n L ℓ pp x = ctLUStmt L ℓ pp x ∨
      ctLUMap (𝔽 := 𝔽) n L ℓ pp x = { ctLUStmt (𝔽 := 𝔽) L ℓ pp x with
        x0 := { (ctLUStmt (𝔽 := 𝔽) L ℓ pp x).x0 with f := fun _ => linX 0 1 } } := by
    unfold ctLUMap
    split_ifs
    exacts [Or.inl rfl, Or.inr rfl]
  have hb : ∀ t c, |(lift (xW t) c : ℝ)| ≤ 2 ^ ℓ - 1 := by
    intro t c
    have ht : t = slotW (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 :=
      (finProdFinEquiv.apply_symm_apply t).symm
    rw [ht]
    rcases hc with hc | hc <;> rw [hc] at hr <;>
      exact coefs_bound_ctLU (𝔽 := 𝔽) (pp := pp) (x := x) (fun t => hr.1.2.1 t)
        (fun j => hr.2.1 j) _ _ c
  have h := cnorm_le_of_coef xW (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) hb
  simpa [βLU] using h

variable {Y : Type} {μ κH kF : ℕ} (prm : CTHyperLNP22Params Y 𝔽 q d h n m ℓ L μ κH n' kF κ r s k)

/-- **The `T_z` part of LNP22's honest triples**: a challenge with `ShortMul η_c` keeps an honest
witness within `T_z`, when `η_c · βLU ≤ T_z`. -/
theorem ctHT (htab : prm.lp.tab = univ.filter fun a : ZMod q => a.val < 2 ^ ℓ) {ηc : ℝ}
    (hη : 0 ≤ ηc) (hc : ∀ y, ShortMul (negacyclic q d) ηc (prm.pa.dc.c y))
    (hTz : ηc * βLU ℓ n m d ≤ prm.pa.Tz) :
    ∀ (pp : PPH q h m d κ n r s k n') (x : CTLuStmt q h m d κ n r s k n' ℓ L 𝔽)
      (w : (Fin (mW n m) → Rq q d) × (Fin 0 → Rq q d)), famH n L ℓ pp x →
      RelLU (negacyclic q d) 1 (x.luOf prm.lp.tab) w.1 w.2 → ∀ y,
      inorm (liftCoef (negacyclic q d) (prm.pa.dc.c y • w.1)) ≤ prm.pa.Tz := by
  rintro pp x w ⟨xc, rfl⟩ hw y
  have hw' : RelLU (negacyclic q d) 1 ((ctHMap n L ℓ pp xc).luOf prm.lp.tab) w.1 w.2 := hw
  rw [htab, luOf_ctHMap] at hw'
  rw [inorm_liftCoef]
  exact (LNP22.cnorm_smul_le _ hη (hc y) w.1).trans
    ((mul_le_mul_of_nonneg_left (cnorm_le_βLU hw') hη).trans hTz)

end Short

/-! ## One hash for the lookup rounds and LNP22 -/

/-- A classical decidability on the lookup's hash inputs: the hash domain needs one. -/
noncomputable instance {S TA TB 𝔽 : Type} [Field 𝔽] {μ D J : ℕ} :
    DecidableEq (CP.LuIn S TA TB 𝔽 μ D J) := Classical.decEq _

section Hash

variable {X : Type}

open Classical in
/-- `CP.Avoids` for a set gives it for a smaller set. -/
theorem avoids_mono {Y α : Type} {oa : OracleComp (spec X Y) α} {D D' : Set X}
    (h : CP.Avoids oa D') (hD : D ⊆ D') : CP.Avoids oa D :=
  IsQueryBoundP.of_imp (fun _ ⟨x, hx, ht⟩ => ⟨x, hD hx, ht⟩) h

open Classical in
/-- A computation that queries the points of `D ⊆ O` only makes no query outside `O`. -/
theorem nonOuter_of_within {Y α : Type} {oa : OracleComp (spec X Y) α} {D O : Set X}
    (hD : D ⊆ O) (h : CP.Within oa D) :
    IsQueryBoundP oa (fun t => ∃ x, x ∉ O ∧ t = Sum.inr x) 0 :=
  IsQueryBoundP.of_imp (fun _ ⟨x, hx, ht⟩ => ⟨x, fun hxD => hx (hD hxD), ht⟩) h

open Classical in
/-- A bound on the queries to `H` bounds the queries outside `O`. -/
theorem nonOuter_of_hQuery {Y α : Type} {oa : OracleComp (spec X Y) α} {O : Set X} {Q : ℕ}
    (h : IsQueryBoundP oa IsHQuery Q) :
    IsQueryBoundP oa (fun t => ∃ x, x ∉ O ∧ t = Sum.inr x) Q :=
  IsQueryBoundP.of_imp (fun _ ⟨_, _, ht⟩ => ht ▸ rfl) h

end Hash

section HashCT

variable {Y : Type} {μ κH kF : ℕ} (prm : CTHyperLNP22Params Y 𝔽 q d h n m ℓ L μ κH n' kF κ r s k)

/-- **The lookup's hash inputs** (`CP.LuIn`): the statement, `t_A`, `t_B`, `σ_G`, the challenge
and the rounds so far. -/
abbrev CTIn (_prm : CTHyperLNP22Params Y 𝔽 q d h n m ℓ L μ κH n' kF κ r s k) :=
  CP.LuIn (CTLuStmt q h m d κ n r s k n' ℓ L 𝔽) (Fin κ → Rq q d) (LNP22.L (0 + n') s → Rq q d) 𝔽
    μ (_prm.lp.tab.card + 2) (n * h)

/-- **The hash domain**: LNP22's chained domain over the lookup's inputs. -/
abbrev CTX :=
  CPX (CTIn prm) (Rq q d) Y d κ (mW n m) r (0 + n') s k 1
    (Fintype.card (DegIdx n m ℓ L d) + (kF + kF))

/-- **The lookup's hash points**: its inputs as LNP22's outer points (`inl`). -/
def ctEnc (xo : CTIn prm) : CTX prm := ((0 : Fin 3), (Sum.inl xo, fun _ => none))

omit [NeZero d] in
theorem ctEnc_injective : Function.Injective (ctEnc prm) := by
  intro a b h
  simpa [ctEnc] using h

omit [NeZero d] in
/-- The lookup's hash points are LNP22's outer points. -/
theorem range_ctEnc_sub : Set.range (ctEnc prm) ⊆ OuterPts (CTIn prm) := by
  rintro _ ⟨xo, rfl⟩
  exact ⟨xo, rfl⟩

end HashCT

/-! ## The argument and its three properties -/

section Arg

variable {Y : Type} {μ κH kF : ℕ} [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽] [Fintype Y]
  [Nonempty Y] [SampleableType Y] [Inhabited Y] [DecidableEq Y] [SampleableType (Rq q d)]
  [NeZero q] {γ : ℝ} (prm : CTHyperLNP22Params Y 𝔽 q d h n m ℓ L μ κH n' kF κ r s k)

omit [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽] [NeZero q] in
/-- **`2 ≠ 0` in `𝔽`**: the table condition `2ν(2^ℓ)² < q` with `ν ≥ 1` gives `q > 2`. -/
theorem two_ne_zero_of_hq {ν ℓ : ℕ} (hν : 0 < ν) (hq : 2 * ν * (2 ^ ℓ) ^ 2 < q) : (2 : 𝔽) ≠ 0 := by
  have hq2 : 2 < q := by
    have : 1 ≤ (2 ^ ℓ) ^ 2 := Nat.one_le_pow _ _ Nat.one_le_two_pow
    nlinarith
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  intro h
  apply h2
  apply (algebraMap (ZMod q) 𝔽).injective
  rw [map_ofNat, map_zero]
  exact h

/-- **The arithmetic conditions of `thm:ct-lookup-arithmetization`**, with `β = 2^ℓ`: `ν ≥ 1`, `ℓ`
divides `L` and `d`, `L ≤ d`, `q > 2νβ²`, the table of the argument is `𝒯 = [0, β)`, the statements
have `n ≤ ν` entries, and the slack is `γ ≥ 1`. -/
structure CTHyperLNP22Arith (ν : ℕ) (γ : ℝ) : Prop where
  hν : 0 < ν
  /-- The table is `[0, 2^ℓ)`. -/
  htab : prm.lp.tab = univ.filter fun a : ZMod q => a.val < 2 ^ ℓ
  hℓ : 0 < ℓ
  hℓL : ℓ ∣ L
  hℓd : ℓ ∣ d
  hL : L ≤ d
  hq : 2 * ν * (2 ^ ℓ) ^ 2 < q
  hn : n ≤ ν
  hγ : 1 ≤ γ

/-- `ctToH` with the honest side restricted to its image. -/
noncomputable def arH (H : CTHyperLNP22Arith prm ν γ) :=
  (ctToH (𝔽 := 𝔽) (L := L) (m := m) (s := s) (h := h) (κ := κ) (r := r) (k := k) (n' := n')
    H.hℓ H.hℓL H.hℓd H.hL H.hq H.hn (γ := γ) prm.lp.tab H.htab).onImage

/-- **The commit-then-prove LNP22 of the CT argument**, with at most `T` attempts of steps 5–7,
under the key `pp'`. -/
noncomputable abbrev ctHyperLNP22CP (T : ℕ) :=
  LNP22.cpArg (negacyclic q d) prm.pa (keyH (q := q) (h := h) (m := m) (d := d) (κ := κ) (n := n)
    (r := r) (s := s) (k := k) (n' := n')) (CTIn prm) T

/-- **The lookup argument for `R_LU(γ)`** (`thm:lookup`) over the table `(β)`, with honest pairs
`R_LU(1)` on `famH`, over `ctHyperLNP22CP`. -/
noncomputable def ctHyperLNP22Lu (H : CTHyperLNP22Arith prm ν γ) (T : ℕ) :=
  CP.luArg (negacyclic q d) prm.lp (ctHyperLNP22CP prm T) (ctEnc prm) γ H.hγ (famH n L ℓ)

/-- **The argument for `R_CT`** (`subsec:ct-circuits`), for transactions of exactly `n ≤ ν`
entries: the lookup argument composed with `ctToH`. -/
noncomputable def ctHyperLNP22Arg (H : CTHyperLNP22Arith prm ν γ) (T : ℕ) :=
  composeT (ctHyperLNP22Lu prm H T) (arH prm H) (fun pp x w hw => ⟨hw.1, rcth_rct pp x w hw.2⟩)

/-! ### The types of the games -/

/-- A proof: the lookup's messages and LNP22's proof. -/
abbrev CTHyperLNP22Proof :=
  CP.LuProof (Fin κ → Rq q d) (LNP22.L (0 + n') s → Rq q d) 𝔽
    (CPProof (Rq q d) Y κ (mW n m) r (0 + n') s k) μ (prm.lp.tab.card + 2) (n * h)

/-- A malicious prover. -/
abbrev CTHyperLNP22Prover := Prover (PPH q h m d κ n r s k n') (LedgerStmt q h)
    (CTHyperLNP22Proof prm) (CTX prm) Y

/-- A zero-knowledge adversary. -/
abbrev CTHyperLNP22ZKAdv :=
  ZKAdv (PPH q h m d κ n r s k n') (LedgerStmt q h) (CTWit q d m) (CTHyperLNP22Proof prm)
      (CTX prm) Y

/-! ### What the theorems assume -/

/-- **An honest run fits the parameters**: the padding digit lies in the table, and the challenges
(`ηc`) and the pads are as LNP22 asks. -/
structure CTHyperLNP22ParamsFit (ηc : ℝ) : Prop where
  /-- The padding digit lies in the table. -/
  hα₀ : prm.lp.hp.α₀ ∈ prm.lp.tab
  /-- `ηc` is not negative. -/
  hη : 0 ≤ ηc
  /-- A challenge stretches norms by at most `ηc`. -/
  hc : ∀ y, ShortMul (negacyclic q d) ηc (prm.pa.dc.c y)
  /-- A challenge keeps an honest witness (`βLU`) within `T_z`. -/
  hTz : ηc * βLU ℓ n m d ≤ prm.pa.Tz
  /-- A challenge keeps an honest blinder within `T_ρ`. -/
  hTρ : ∀ ρ ∈ prm.pa.psiD.support, ∀ y,
    inorm (liftCoef (negacyclic q d) (prm.pa.dc.c y • ρ)) ≤ prm.pa.Tρ
  /-- The challenges are self-conjugate. -/
  hch : ∀ y, (negacyclic q d).star (prm.pa.dc.c y) = prm.pa.dc.c y
  /-- The pads are uniform with zero constant term. -/
  hpadD : prm.pa.padD = padD0 (negacyclic q d) k

omit [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽] [Fintype Y] [Nonempty Y] [SampleableType Y]
  [DecidableEq Y] in
/-- **LNP22's honest triples contain the lookup's** on CALLA's `Setup` (`CP.lookup_*`'s `hRh`):
`x_0'` is pinned (`ctHyperLNP22Pinned`), the opening satisfies it exactly, and every challenge keeps
the witness within `T_z` (`ctHT`). -/
theorem ctHyperLNP22Rh (htab : prm.lp.tab = univ.filter fun a : ZMod q => a.val < 2 ^ ℓ) {ηc : ℝ}
    (hη : 0 ≤ ηc) (hc : ∀ y, ShortMul (negacyclic q d) ηc (prm.pa.dc.c y))
    (hTz : ηc * βLU ℓ n m d ≤ prm.pa.Tz) (T : ℕ) :
    ∀ pp ∈ support (ctHSetup prm), ∀ (x : CTLuStmt q h m d κ n r s k n' ℓ L 𝔽)
      (w : (Fin (mW n m) → Rq q d) × (Fin 0 → Rq q d)) (e : Fin n' → Rq q d) (ζ : Fin μ → 𝔽)
      (v g : 𝔽), famH n L ℓ pp x → RelLU (negacyclic q d) 1 (x.luOf prm.lp.tab) w.1 w.2 →
      LNP22.Rel (negacyclic q d) 1
        (x0' (negacyclic q d) prm.lp.bF prm.lp.hp (x.luOf prm.lp.tab) x.pp' ζ v g) w.1
        (Fin.append w.2 e) →
      (ctHyperLNP22CP prm T).Rh pp w.1 (Fin.append w.2 e)
        (x0' (negacyclic q d) prm.lp.bF prm.lp.hp (x.luOf prm.lp.tab) x.pp' ζ v g) := by
  intro pp hpp x w e ζ v g hx hw hrel
  refine ⟨?_, hrel, ctHT prm htab hη hc hTz pp x w hx hw⟩
  obtain ⟨xc, rfl⟩ := hx
  exact ctHyperLNP22Pinned prm pp hpp xc ζ v g

/-! ### Completeness -/

/-- **The completeness error**: `(1 − accB)^T + T·ε_c + C(T,2)·collY`, with `collY` the collision
probability of two attempts' `t_y` at `pp'`'s `[A ‖ A_ρ]`, averaged over CALLA's `Setup`. -/
noncomputable def ctHyperLNP22CompErr (T : ℕ) : ℝ≥0∞ :=
  (1 - accB prm.pa.toNIParams) ^ T + T * ENNReal.ofReal (epsC (mW n m) r d 0) +
    T.choose 2 * collY (negacyclic q d) prm.pa (ctHSetup prm)
      fun pp => fromCols (keyH pp).A (keyH pp).Aρ

omit [Fintype 𝔽] [DecidableEq 𝔽] in
/-- **Completeness of the argument for `R_CT`**, on average over CALLA's `Setup`
(`def:completeness`). -/
theorem ctHyperLNP22_complete (H : CTHyperLNP22Arith prm ν γ) (T : ℕ) {ηc : ℝ}
    (hfit : CTHyperLNP22ParamsFit prm ηc) :
    (ctHyperLNP22Arg prm H T).CompletenessErrorAvg (ctHSetup prm) (ctHyperLNP22CompErr prm T) := by
  classical
  have hcp := LNP22.cp_complete (negacyclic q d) prm.pa (keyH (h := h)) (CTIn prm) (ctHSetup prm) T
    (Set.range (ctEnc prm)) (range_ctEnc_sub prm) hfit.hTρ hfit.hch
    (by rw [hfit.hpadD]; exact padD0_ct _ k)
  exact composeT_completeAvg _ _ _ _ _
    (CP.lookup_complete (negacyclic q d) prm.lp (ctHyperLNP22CP prm T)
    (ctEnc prm) (ctHSetup prm) γ H.hγ (famH n L ℓ) _ hcp
    (ctHyperLNP22Rh prm H.htab hfit.hη hfit.hc hfit.hTz T) hfit.hα₀)

/-! ### Knowledge soundness: the extractor, the reductions and the error -/

/-- **What knowledge extraction needs**: LNP22's challenge set `𝒞` with its algebra (the
differences are invertible and short), the bound `B` on the solutions of `x·a = b`, the laws of the
hash decoders, and the slack `γ` of LNP22's relation. -/
structure CTHyperLNP22Knowledge [DecidableEq (Rq q d)] (_H : CTHyperLNP22Arith prm ν γ)
    (Z : Type) where
  /-- The challenge set. -/
  Cs : Finset (Rq q d)
  /-- The hash answers: a challenge and the rest. -/
  eY : Y ≃ ↥Cs × Z
  hdec : ∀ y, prm.pa.dc.c y = ((eY y).1 : Rq q d)
  hstar : ∀ c ∈ Cs, (negacyclic q d).star c = c
  hunit : ∀ c ∈ Cs, ∀ c' ∈ Cs, c ≠ c' → IsUnit (c - c')
  hshort : ∀ c ∈ Cs, ∀ c' ∈ Cs, ShortMul (negacyclic q d) prm.pa.η (c - c')
  hη : 0 ≤ prm.pa.η
  /-- LNP22's slack is the lookup argument's. -/
  hγ : prm.pa.γ = γ
  /-- `x·a = b` has at most `B` solutions for `a ≠ 0`. -/
  B : ℕ
  hB : ∀ a : Rq q d, a ≠ 0 → ∀ b : Rq q d, (univ.filter fun x : Rq q d => x * a = b).card ≤ B
  hψU : 𝒟[prm.pa.dc.ψ <$> ($ᵗ Y)] =
    𝒟[$ᵗ (Fin k → Fin (Fintype.card (DegIdx n m ℓ L d) + (kF + kF)) ⊕ Fin 0 × Fin 256 → ZMod q)]
  hϑU : 𝒟[prm.pa.dc.ϑ <$> ($ᵗ Y)] = 𝒟[$ᵗ (Fin 1 ⊕ Fin k → Rq q d)]
  /-- The hash decodes the lookup challenges uniformly. -/
  hlkU : (PMF.uniformOfFintype Y).map prm.lp.lk =
    PMF.uniformOfFintype ((Fin (n * h) → 𝔽) × (Fin μ → 𝔽) × 𝔽ˣ)
  /-- The hash decodes each `ζ_j` uniformly. -/
  hζU : (PMF.uniformOfFintype Y).map prm.lp.ζ = PMF.uniformOfFintype 𝔽
  /-- At least one round. -/
  hμ : 1 ≤ μ

section Knowledge

variable {prm} [DecidableEq (Rq q d)] {Z : Type} [Fintype Z] [Nonempty Z] [SampleableType Z]
  {H : CTHyperLNP22Arith prm ν γ} (K : CTHyperLNP22Knowledge prm H Z)

/-- A uniform answer is bad for an opening with probability at most this (`LNP22.cpBad_le`). -/
noncomputable def CTHyperLNP22Knowledge.ε : ℝ≥0∞ :=
  max ((q : ℝ≥0∞) ^ k)⁻¹ (K.B / Fintype.card (Rq q d))

omit [Inhabited Y] [DecidableEq Y] [Fintype Z] [Nonempty Z] [SampleableType Z] in
/-- `K.ε` bounds LNP22's bad answers. -/
theorem CTHyperLNP22Knowledge.hBad : ∀ o z, (PMF.uniformOfFintype Y).toOuterMeasure
    {y | cpBad (negacyclic q d) prm.pa (CTIn prm) o z y} ≤ K.ε :=
  fun o z => cpBad_le (negacyclic q d) prm.pa (CTIn prm) K.B K.hB K.hψU K.hϑU o z

/-- LNP22's knowledge record (`LNP22.cpRec`). -/
noncomputable def CTHyperLNP22Knowledge.record :=
  cpRec (negacyclic q d) prm.pa (keyH (h := h)) (CTIn prm) K.Cs K.eY K.hdec K.hstar K.hunit K.hshort
    K.hη K.ε
    K.hBad

/-- LNP22's extractor (`LNP22.cpExt`). -/
noncomputable def CTHyperLNP22Knowledge.E :=
  cpExt (negacyclic q d) prm.pa (keyH (h := h)) (CTIn prm) K.Cs K.eY K.hdec K.hstar K.hunit K.hshort
    K.hη K.ε
    K.hBad

/-- **The knowledge extractor**: the lookup's extractor around LNP22's, lifted to `R_CT`. -/
noncomputable def CTHyperLNP22Knowledge.extractor (T : ℕ) :=
  liftExt (arH prm H) (CP.luExt (negacyclic q d) prm.lp (ctHyperLNP22CP prm T) K.E)

/-- The rest of CALLA's `Setup` once `[A ‖ A_ρ]` of `pp'` is drawn. -/
noncomputable abbrev ctHyperLNP22SetupKS :=
  keySetupKS (mkH prm) (otherH (q := q) (h := h) (m := m) (d := d) (κ := κ) (n := n) (r := r)
    (s := s) (k := k))

/-- LNP22's MSIS reduction `𝓑₁` (a tree that is not an opening), against the lookup's inner
prover. -/
noncomputable def CTHyperLNP22Knowledge.msis₁ (P : CTHyperLNP22Prover prm) :=
  msisAdv (negacyclic q d) (βks prm.pa.st₀ prm.pa.η)
    (fun Mt => FS.lawP (ctHyperLNP22SetupKS (prm := prm) Mt >>=
      FS.red₁ (cpFS (negacyclic q d) prm.pa (keyH (h := h))
      (CTIn prm)) K.record (CP.luInner (negacyclic q d) prm.lp (mapProver (arH prm H) P))))

/-- LNP22's MSIS reduction `𝓑₂` (two trees with different openings). -/
noncomputable def CTHyperLNP22Knowledge.msis₂ (P : CTHyperLNP22Prover prm) :=
  msisAdv (negacyclic q d) (βks prm.pa.st₀ prm.pa.η)
    (fun Mt => FS.lawP (ctHyperLNP22SetupKS (prm := prm) Mt >>=
      FS.red₂ (cpFS (negacyclic q d) prm.pa (keyH (h := h))
      (CTIn prm)) K.record (CP.luInner (negacyclic q d) prm.lp (mapProver (arH prm H) P))))

/-- **`ε_bind`** of `thm:lookup`: the MSIS advantage of the lookup's binding adversary
(`CP.luBind`), which finds two openings of one `cm` by rerunning the prover (`lemma:sc-unique`). -/
noncomputable def CTHyperLNP22Knowledge.bind (T : ℕ) (P : CTHyperLNP22Prover prm) :=
  msisAdv (negacyclic q d) (βks prm.pa.st₀ prm.pa.η)
    (CP.luBind (negacyclic q d) prm.lp (ctHyperLNP22CP prm T) (ctEnc prm) K.E
        (mapProver (arH prm H) P)
      (ctHyperLNP22SetupKS (prm := prm)) cpSol)

/-- **`ε^FS_LNP22`** of `thm:lookup`: LNP22's knowledge error (`LNP22.cp_ks`) against the
lookup's inner prover, `3/#𝒴 + (Q+3)·2/#𝒞 + (Q+3)·ε + Adv^MSIS(𝓑₁) + √((Q+3)·Adv^MSIS(𝓑₂))`. -/
noncomputable def CTHyperLNP22Knowledge.errLNP22 (Q : ℕ) (P : CTHyperLNP22Prover prm) : ℝ≥0∞ :=
  knowledgeErr Y 3 K.Cs.card Q K.ε (K.msis₁ P) (K.msis₂ P)

/-- **The knowledge error** against `P` with at most `Q` queries, in the form of `thm:lookup`:
`ε^FS_LNP22 + (Q + 1)·ε_LU + ε_bind`. -/
noncomputable def CTHyperLNP22Knowledge.err (T Q : ℕ) (P : CTHyperLNP22Prover prm) : ℝ≥0∞ :=
  K.errLNP22 Q P + (Q + 1) * CP.εLU μ prm.lp.tab.card 𝔽 + K.bind T P

end Knowledge

/-- **Knowledge soundness of the argument for `R_CT`** (under `MSIS`), on CALLA's `Setup`: the
extractor fails against `P` with probability at most `K.err`. -/
theorem ctHyperLNP22_ks [DecidableEq (Rq q d)] {Z : Type} [Fintype Z] [Nonempty Z]
    [SampleableType Z]
    {H : CTHyperLNP22Arith prm ν γ} (K : CTHyperLNP22Knowledge prm H Z) (T Q : ℕ)
    (P : CTHyperLNP22Prover prm) (hQ : ∀ pp, IsQueryBoundP (P pp) IsHQuery Q) :
    ksAdvT (ctHSetup prm) (ctHyperLNP22Arg prm H T) (K.extractor T) P ≤ K.err T Q P := by
  classical
  have hA : ∀ Mt, ∀ pp ∈ support (ctHyperLNP22SetupKS (prm := prm) Mt),
      fromCols (keyH pp).A (keyH pp).Aρ = Mt := by
    intro Mt pp hpp
    obtain ⟨B, Bp, BΦ, o, rfl⟩ := mem_keySetupKS hpp
    exact fromCols_keyKS Mt B Bp BΦ
  have hP := isQueryBoundP_mapProver (arH prm H) P hQ
  have h1 := CP.lookup_ks (negacyclic q d) prm.lp (ctHyperLNP22CP prm T) (ctEnc prm)
    (ctHSetup prm) γ H.hγ (famH n L ℓ) (ctEnc_injective prm)
    (fun pp st π => avoids_mono
      ((cpArg_off (negacyclic q d) prm.pa (keyH (h := h)) (CTIn prm) T).2 pp st π)
      (range_ctEnc_sub prm))
    (fun pp c w hw => K.hγ ▸
      cpArg_rel (negacyclic q d) prm.pa (keyH (h := h)) (CTIn prm) T pp c w hw)
    (βks prm.pa.st₀ prm.pa.η) (fun pp => fromCols (keyH pp).A (keyH pp).Aρ) cpSol
    (cp_binding (negacyclic q d) prm.pa (keyH (h := h)) (CTIn prm) T K.hη)
    (ctHyperLNP22SetupKS (prm := prm))
    (lawP_keySetup _ _) hA K.hlkU K.hζU K.hμ K.E (mapProver (arH prm H) P) Q hP
  have h2 := LNP22.cp_ks (negacyclic q d) prm.pa (keyH (h := h)) (CTIn prm) K.Cs K.eY K.hdec K.hstar
    K.hunit
    K.hshort K.hη K.ε K.hBad T Q (ctHSetup prm) (ctHyperLNP22SetupKS (prm := prm))
    (lawP_keySetup _ _) hA (CP.luInner (negacyclic q d) prm.lp (mapProver (arH prm H) P))
    (fun pp => by simpa only [CP.luInner, isQueryBoundP_map_iff] using hP pp)
  refine (composeT_ks _ _ _ _ _ P).trans (h1.trans ?_)
  have h2' : (ctHyperLNP22CP prm T).ksAdv (ctHSetup prm) K.E
      (CP.luInner (negacyclic q d) prm.lp (mapProver (arH prm H) P)) ≤
      K.errLNP22 Q P := by
    refine h2.trans (le_of_eq ?_)
    simp only [CTHyperLNP22Knowledge.errLNP22, knowledgeErr, Nat.cast_ofNat]
    rfl
  exact add_le_add (add_le_add h2' le_rfl) le_rfl

/-! ### Zero-knowledge: the simulator and the error -/

/-- The rest of CALLA's `Setup` once the rows `[A_ρ; B; B_p; B_Φ]` of `pp'` are drawn. -/
noncomputable abbrev ctHyperLNP22SetupZK :=
  keySetupZK (mkH prm) (otherH (q := q) (h := h) (m := m) (d := d) (κ := κ) (n := n) (r := r)
    (s := s) (k := k))

/-- LNP22's simulator (`LNP22.cpSim`), with at most `T` ideal attempts. -/
noncomputable abbrev ctHyperLNP22CPSim (T : ℕ) :=
  cpSim (negacyclic q d) prm.pa (PP := PPH q h m d κ n r s k n') (CTIn prm) T

/-- The law of the simulator's tape. -/
noncomputable abbrev ctHyperLNP22SimD (T : ℕ) := (ctHyperLNP22CPSim prm T).tapeD

/-- **The simulator**: the lookup's (`CP.luSim`) around LNP22's, at the statement `ctHMap`. -/
noncomputable abbrev ctHyperLNP22Sim (T : ℕ) :=
  fun (pp : PPH q h m d κ n r s k n') x sc =>
    CP.luSim (negacyclic q d) prm.lp (ctEnc prm) (ctHyperLNP22CPSim prm T) pp (ctHMap n L ℓ pp x) sc

/-- The zero-knowledge adversary against LNP22 (`CP.luZKRed`). -/
noncomputable abbrev ctHyperLNP22ZKRed (H : CTHyperLNP22Arith prm ν γ)
    (B : CTHyperLNP22ZKAdv prm) :=
  CP.luZKRed (negacyclic q d) prm.lp (ctEnc prm) (famH n L ℓ) (mapZK (arH prm H) B)

/-- The hiding adversary against LNP22's `cm` (`CP.luHideRed`). -/
noncomputable abbrev ctHyperLNP22HideRed (H : CTHyperLNP22Arith prm ν γ) (T : ℕ)
    (B : CTHyperLNP22ZKAdv prm) :=
  CP.luHideRed (negacyclic q d) prm.lp (ctEnc prm) (famH n L ℓ) (ctHyperLNP22CPSim prm T)
    (mapZK (arH prm H) B)

/-- **`Adv_LNP22`** of `thm:lookup` for the argument for `R_CT`: LNP22's simulation advantage
against the adversary `ctHyperLNP22ZKRed` that runs `B` around the lookup rounds. -/
noncomputable def ctHyperLNP22AdvLNP22 (H : CTHyperLNP22Arith prm ν γ) (T : ℕ)
    (B : CTHyperLNP22ZKAdv prm) : ℝ :=
  (ctHyperLNP22CP prm T).zkAdv (ctHSetup prm) (ctHyperLNP22CPSim prm T) (ctHyperLNP22ZKRed prm H B)

/-- **`Adv_MLWE`** of `thm:lookup`: the hiding advantage of `cm` against the adversary
`ctHyperLNP22HideRed`. -/
noncomputable def ctHyperLNP22AdvMLWE (H : CTHyperLNP22Arith prm ν γ) (T : ℕ)
    (B : CTHyperLNP22ZKAdv prm) : ℝ :=
  (ctHyperLNP22CP prm T).hideAdv (ctHSetup prm) (ctHyperLNP22HideRed prm H T B)

/-- **The zero-knowledge error** against `B` with at most `Q₁` queries to `H` before the proof,
in the form of `thm:lookup`: `Adv_LNP22 + Adv_MLWE + ε_mask + Q₁/#𝔽`. -/
noncomputable def ctHyperLNP22ZKErr (H : CTHyperLNP22Arith prm ν γ) (T Q₁ : ℕ)
    (B : CTHyperLNP22ZKAdv prm) : ℝ :=
  ctHyperLNP22AdvLNP22 prm H T B + ctHyperLNP22AdvMLWE prm H T B + (CP.εMask μ κH kF q 𝔽).toReal +
    Q₁ / Fintype.card 𝔽

/-- **Zero-knowledge of the argument for `R_CT`** (`thm:lookup`), on CALLA's `Setup` and the
simulator `ctHyperLNP22Sim`: the simulation advantage against `B` is at most
`Adv_LNP22 + Adv_MLWE + ε_mask + Q₁/#𝔽` (`ctHyperLNP22ZKErr`). `Q₁` bounds `B`'s queries to `H`
before the proof; `#𝔽 ≤ #R_q^κ` (`hF`) makes a uniform `t_A` take each value with probability at
most `1/#𝔽`. `ctHyperLNP22AdvLNP22_le` and `ctHyperLNP22AdvMLWE_le` bound the two advantages under
`MLWE`, and `ctHyperLNP22_zk_mlwe` puts the three together. -/
theorem ctHyperLNP22_zk (H : CTHyperLNP22Arith prm ν γ) (T : ℕ) {ηc : ℝ}
    (hfit : CTHyperLNP22ParamsFit prm ηc)
    (hζU : (PMF.uniformOfFintype Y).map prm.lp.ζ = PMF.uniformOfFintype 𝔽)
    (hF : Fintype.card 𝔽 ≤ Fintype.card (Fin κ → Rq q d)) (B : CTHyperLNP22ZKAdv prm) (Q₁ : ℕ)
    (hQ₁ : ∀ pp, IsQueryBoundP (B.choose pp) IsHQuery Q₁) :
    zkAdvT (ctHSetup prm) (ctHyperLNP22Arg prm H T) (ctHyperLNP22SimD prm T)
      (ctHyperLNP22Sim prm T) B ≤
      ctHyperLNP22ZKErr prm H T Q₁ B := by
  classical
  have hTA : ∀ t : Fin κ → Rq q d, Pr[= t | ($ᵗ (Fin κ → Rq q d) : ProbComp _)] ≤
      (Fintype.card 𝔽 : ℝ≥0∞)⁻¹ := fun t => by
    rw [CP.probOutput_uniform_eq, PMF.uniformOfFintype_apply]
    exact ENNReal.inv_le_inv.mpr (by exact_mod_cast hF)
  have h1 := composeT_zk (ctHSetup prm) (ctHyperLNP22Lu prm H T) (arH prm H)
    (fun pp x w hw => ⟨hw.1, rcth_rct pp x w hw.2⟩) (ctHyperLNP22SimD prm T)
    (CP.luSim (negacyclic q d) prm.lp (ctEnc prm) (ctHyperLNP22CPSim prm T)) B
  exact h1.le.trans
    (CP.lookup_zk (negacyclic q d) prm.lp (ctHyperLNP22CP prm T) (ctEnc prm) (ctHSetup prm)
    γ H.hγ (famH n L ℓ) (ctHyperLNP22CPSim prm T)
    (ctHyperLNP22Rh prm H.htab hfit.hη hfit.hc hfit.hTz T) hfit.hα₀
    (two_ne_zero_of_hq H.hν H.hq) (ctEnc_injective prm) hζU hTA (mapZK (arH prm H) B) Q₁
    (isQueryBoundP_mapZK_choose _ B hQ₁))

/-- **LNP22's simulation advantage under `MLWE`** (`LNP22.cp_zk`), for the argument for `R_CT`:
- `(Q₁·q^{−(d−1)k} + C(T,2)·collY + T·Q₂·gmax)`: a cached point carries the pads' `t_p`; two
  attempts' `t_y` collide; the guess hits an aborted attempt's point;
- `T·ε_RS`: rejection sampling in each attempt;
- two `Adv^MLWE + ε_B`: LNP22's two module knapsack steps. -/
noncomputable def ctHyperLNP22LNP22ZKErr [DecidableEq (Rq q d)] (H : CTHyperLNP22Arith prm ν γ)
    (T Q₁ Q₂ : ℕ)
    {l : ℕ} (e : Fin l ⊕ Rows κ (0 + n') s k ≃ Fin r) (B : CTHyperLNP22ZKAdv prm) : ℝ :=
  ((Q₁ : ℝ≥0∞) * ((q : ℝ≥0∞) ^ ((d - 1) * k))⁻¹ +
      (((T.choose 2 : ℕ) : ℝ≥0∞) * collY (negacyclic q d) prm.pa (ctHSetup prm)
          (fun pp => fromCols (keyH pp).A (keyH pp).Aρ) +
        (T : ℝ≥0∞) * Q₂ * gmax (negacyclic q d) prm.pa (ctHSetup prm)
          (fun pp => fromCols (keyH pp).A (keyH pp).Aρ))).toReal +
    T * prm.pa.epsR.toReal +
    (mlweAdv (prm.pa.psiD.map (· ∘ e))
      (mlweRed e (zkRed₁ (negacyclic q d) prm.pa (keyH (h := h)) (CTIn prm)
      (ctHyperLNP22ZKRed prm H B) (ctHyperLNP22SetupZK prm) T)) + epsB (Rq q d) e) +
    (mlweAdv (prm.pa.psiD.map (· ∘ e))
      (mlweRed e (cpHideRed (keyH (h := h)) (CTIn prm) (ctHyperLNP22SetupZK prm)
      ((ctHyperLNP22CP prm T).zkHide (ctHyperLNP22CPSim prm T) (ctHyperLNP22ZKRed prm H B)))) +
      epsB (Rq q d) e)

omit [Fintype 𝔽] [DecidableEq 𝔽] in
/-- **`Adv_LNP22` under `MLWE`** (`LNP22.cp_zk` at `ctHyperLNP22ZKRed`): `Q₁` and `Q₂` bound `B`'s
queries to `H` before and after the proof. -/
theorem ctHyperLNP22AdvLNP22_le [DecidableEq (Rq q d)] (H : CTHyperLNP22Arith prm ν γ) (T : ℕ)
    {ηc : ℝ} (hfit : CTHyperLNP22ParamsFit prm ηc) (B : CTHyperLNP22ZKAdv prm) (Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ pp, IsQueryBoundP (B.choose pp) IsHQuery Q₁)
    (hQ₂ : ∀ st π, IsQueryBoundP (B.guess st π) IsHQuery Q₂) {l : ℕ}
    (e : Fin l ⊕ Rows κ (0 + n') s k ≃ Fin r) :
    ctHyperLNP22AdvLNP22 prm H T B ≤ ctHyperLNP22LNP22ZKErr prm H T Q₁ Q₂ e B := by
  classical
  have hS : FS.lawP (ctHSetup prm) =
      (PMF.uniformOfFintype _).bind fun Mt => FS.lawP (ctHyperLNP22SetupZK prm Mt) :=
    lawP_keySetupZK _ _
  have hkey : ∀ Mt, ∀ pp ∈ support (ctHyperLNP22SetupZK prm Mt),
      keyH pp = LNP22.keyOf (keyH pp).A Mt := by
    intro Mt pp hpp
    obtain ⟨A, o, rfl⟩ := mem_keySetupZK hpp
    rfl
  have hpad0 : ∀ p ∈ prm.pa.padD.support, ∀ i, (negacyclic q d).ct (p i) = 0 := by
    rw [hfit.hpadD]; exact padD0_ct _ k
  have hpad : ∀ s' : Fin k → Rq q d, (∀ i, (negacyclic q d).ct (s' i) = 0) →
      prm.pa.padD.map (· + s') = prm.pa.padD := by
    rw [hfit.hpadD]; exact padD0_map_add _ k
  have h3 := LNP22.cp_zk (negacyclic q d) prm.pa (keyH (h := h)) (CTIn prm)
    (ctHyperLNP22ZKRed prm H B) T
    (ctHSetup prm) (ctHyperLNP22SetupZK prm) hS hkey hfit.hTρ hfit.hch hpad0 hpad Q₁ 0 0 Q₂
    (fun pp => by
      simpa only [ctHyperLNP22ZKRed, CP.luZKRed, bind_pure_comp, isQueryBoundP_map_iff] using
        nonOuter_of_hQuery (O := OuterPts (CTIn prm))
          (isQueryBoundP_mapZK_choose (arH prm H) B hQ₁ pp))
    (fun σ tA => by
      have hW : CP.Within (CP.luChB (negacyclic q d) prm.lp (X := CTX prm) (Y := Y) σ.2.1)
          (Set.range (ctEnc prm)) :=
        CP.within_bind (CP.within_liftComp _ _) fun _ => CP.within_pure _ _
      simpa only [ctHyperLNP22ZKRed, CP.luZKRed, bind_pure_comp, isQueryBoundP_map_iff] using
        nonOuter_of_within (range_ctEnc_sub prm) hW)
    (fun σ tB => by
      have hW : CP.Within (CP.luChC (negacyclic q d) prm.lp (ctEnc prm) σ.2.1 σ.2.2.2 tB)
          (Set.range (ctEnc prm)) :=
        CP.within_bind (CP.within_hashQ (Set.mem_range_self _)) fun _ =>
          CP.within_bind (CP.within_scProve _ _ _ (fun _ => Set.mem_range_self _) μ) fun _ =>
            CP.within_pure _ _
      simpa only [ctHyperLNP22ZKRed, CP.luZKRed, bind_pure_comp, isQueryBoundP_map_iff] using
        nonOuter_of_within (range_ctEnc_sub prm) hW)
    (fun σ π => by
      simp only [ctHyperLNP22ZKRed, CP.luZKRed]
      split_ifs
      · exact nonOuter_of_hQuery (isQueryBoundP_mapZK_guess (arH prm H) B hQ₂ _ _)
      · exact isQueryBoundP_pure _ _ _)
  have h5 := mknapAdv_le_mlweAdv e prm.pa.psiD
    (zkRed₁ (negacyclic q d) prm.pa (keyH (h := h)) (CTIn prm) (ctHyperLNP22ZKRed prm H B)
        (ctHyperLNP22SetupZK prm)
      T)
  have h6 := mknapAdv_le_mlweAdv e prm.pa.psiD
    (cpHideRed (keyH (h := h)) (CTIn prm) (ctHyperLNP22SetupZK prm)
    ((ctHyperLNP22CP prm T).zkHide (ctHyperLNP22CPSim prm T) (ctHyperLNP22ZKRed prm H B)))
  simp only [Nat.add_zero] at h3
  unfold ctHyperLNP22AdvLNP22 ctHyperLNP22LNP22ZKErr
  linarith

omit [Fintype 𝔽] [DecidableEq 𝔽] in
/-- **`Adv_MLWE` under `MLWE`** (`LNP22.cp_hide_mlwe` at `ctHyperLNP22HideRed`). -/
theorem ctHyperLNP22AdvMLWE_le [DecidableEq (Rq q d)] (H : CTHyperLNP22Arith prm ν γ) (T : ℕ)
    (B : CTHyperLNP22ZKAdv prm) {l : ℕ} (e : Fin l ⊕ Rows κ (0 + n') s k ≃ Fin r) :
    ctHyperLNP22AdvMLWE prm H T B ≤
      mlweAdv (prm.pa.psiD.map (· ∘ e)) (mlweRed e (cpHideRed (keyH (h := h)) (CTIn prm)
        (ctHyperLNP22SetupZK prm) (ctHyperLNP22HideRed prm H T B))) + epsB (Rq q d) e := by
  classical
  refine LNP22.cp_hide_mlwe (negacyclic q d) prm.pa (keyH (h := h)) (CTIn prm) T (ctHSetup prm)
    (ctHyperLNP22SetupZK prm) (lawP_keySetupZK _ _) (fun Mt pp hpp => ?_)
    (ctHyperLNP22HideRed prm H T B) e
  obtain ⟨A, o, rfl⟩ := mem_keySetupZK hpp
  rfl

/-- **The zero-knowledge error under `MLWE`**: `ctHyperLNP22ZKErr` with `Adv_LNP22` bounded by
`ctHyperLNP22LNP22ZKErr` and `Adv_MLWE` by `Adv^MLWE + ε_B`. -/
noncomputable def ctHyperLNP22ZKErrMLWE [DecidableEq (Rq q d)] (H : CTHyperLNP22Arith prm ν γ)
    (T Q₁ Q₂ : ℕ)
    {l : ℕ} (e : Fin l ⊕ Rows κ (0 + n') s k ≃ Fin r) (B : CTHyperLNP22ZKAdv prm) : ℝ :=
  ctHyperLNP22LNP22ZKErr prm H T Q₁ Q₂ e B +
    (mlweAdv (prm.pa.psiD.map (· ∘ e)) (mlweRed e (cpHideRed (keyH (h := h)) (CTIn prm)
      (ctHyperLNP22SetupZK prm) (ctHyperLNP22HideRed prm H T B))) + epsB (Rq q d) e) +
    (CP.εMask μ κH kF q 𝔽).toReal + Q₁ / Fintype.card 𝔽

/-- **Zero-knowledge of the argument for `R_CT` under `MLWE`**: `ctHyperLNP22_zk` with
`ctHyperLNP22AdvLNP22_le` and `ctHyperLNP22AdvMLWE_le`. `Q₁`, `Q₂` bound `B`'s queries to `H` before
and after the proof. -/
theorem ctHyperLNP22_zk_mlwe [DecidableEq (Rq q d)] (H : CTHyperLNP22Arith prm ν γ) (T : ℕ) {ηc : ℝ}
    (hfit : CTHyperLNP22ParamsFit prm ηc)
    (hζU : (PMF.uniformOfFintype Y).map prm.lp.ζ = PMF.uniformOfFintype 𝔽)
    (hF : Fintype.card 𝔽 ≤ Fintype.card (Fin κ → Rq q d)) (B : CTHyperLNP22ZKAdv prm) (Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ pp, IsQueryBoundP (B.choose pp) IsHQuery Q₁)
    (hQ₂ : ∀ st π, IsQueryBoundP (B.guess st π) IsHQuery Q₂) {l : ℕ}
    (e : Fin l ⊕ Rows κ (0 + n') s k ≃ Fin r) :
    zkAdvT (ctHSetup prm) (ctHyperLNP22Arg prm H T) (ctHyperLNP22SimD prm T)
      (ctHyperLNP22Sim prm T) B ≤
      ctHyperLNP22ZKErrMLWE prm H T Q₁ Q₂ e B := by
  have h1 := ctHyperLNP22_zk prm H T hfit hζU hF B Q₁ hQ₁
  have h2 := ctHyperLNP22AdvLNP22_le prm H T hfit B Q₁ Q₂ hQ₁ hQ₂ e
  have h3 := ctHyperLNP22AdvMLWE_le prm H T B e
  refine h1.trans ?_
  unfold ctHyperLNP22ZKErr ctHyperLNP22ZKErrMLWE
  linarith

end Arg

end CALLA.Args
