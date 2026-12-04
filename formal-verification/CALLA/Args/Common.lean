import CALLA.Core.TapeComposition
import CALLA.LNP22.NIKS

/-! # Generic pieces of the arguments

The arguments for CALLA's relations compose an arithmetization with a non-interactive argument
(`composeT`), on a concrete `Setup`. This file holds what every such argument needs.

- **Query bounds.** `mapProver` and both phases of `mapZK` keep a bound on the queries to `H`.
- **Uniform keys.** `keySetup` draws an LNP22 key `keyOf A Mt` uniformly: the rows
  `Mt = [A_ρ; B; B_p; B_Φ]` first (zero-knowledge's split, `probT_keySetup`, and as laws
  `lawP_keySetupZK`), and, re-associated, `[A ‖ A_ρ]` first (knowledge soundness's split,
  `lawP_keySetup`). `A_ρ` lies in both blocks.
- **Norms.** The integer norm of the lifted coefficients is `cnorm` (`inorm_liftCoef`); with
  `LNP22.cnorm_smul_le`, a challenge with `ShortMul η` stretches it by at most `η`.
- **Errors.** The formulas of the errors of the argument from LNP22 (`completenessErr`, `zkErr`)
  and of Fiat–Shamir's knowledge error (`knowledgeErr`, which the other arguments use for LNP22's
  part), so that each theorem states its bound by name.
-/

open OracleComp OracleSpec ENNReal Matrix CALLA.LNP22

namespace CALLA.Args

/-! ## Query bounds through the composition -/

section Bounds

variable {PP S W S' W' Proof X Y : Type} {R Rh : PP → S → W → Prop}
  {R' Rh' : PP → S' → W' → Prop}

/-- `mapProver` keeps a bound on the queries to `H`. -/
theorem isQueryBoundP_mapProver (ar : Arithmetization R Rh R' Rh') (P : Prover PP S Proof X Y)
    {Q : ℕ} (hP : ∀ pp, IsQueryBoundP (P pp) IsHQuery Q) :
    ∀ pp, IsQueryBoundP (mapProver ar P pp) IsHQuery Q := fun pp => by
  simpa only [mapProver, isQueryBoundP_map_iff] using hP pp

/-- `mapZK`'s first phase keeps a bound on the queries to `H`. -/
theorem isQueryBoundP_mapZK_choose (ar : Arithmetization R Rh R' Rh')
    (B : ZKAdv PP S W Proof X Y) {Q : ℕ} (h : ∀ pp, IsQueryBoundP (B.choose pp) IsHQuery Q) :
    ∀ pp, IsQueryBoundP ((mapZK ar B).choose pp) IsHQuery Q := fun pp => by
  simpa only [mapZK, isQueryBoundP_map_iff] using h pp

/-- `mapZK`'s second phase keeps a bound on the queries to `H`: on a non-honest pair it makes
none. -/
theorem isQueryBoundP_mapZK_guess (ar : Arithmetization R Rh R' Rh')
    (B : ZKAdv PP S W Proof X Y) {Q : ℕ} (h : ∀ st π, IsQueryBoundP (B.guess st π) IsHQuery Q) :
    ∀ st π, IsQueryBoundP ((mapZK ar B).guess st π) IsHQuery Q := fun st π => by
  rcases st with ⟨b, st⟩
  cases b
  · simp [mapZK, isQueryBoundP_pure]
  · simpa [mapZK] using h st π

end Bounds

/-! ## Uniform keys -/

section Law

/-- The law of a computation, with `none` for failure, is its law: a `ProbComp` never fails. -/
theorem probT_eq_map_lawP {α : Type} (g : ProbComp α) : probT g = (FS.lawP g).map some := by
  ext o
  cases o with
  | none =>
    rw [probT_none, PMF.map_apply]
    simp
  | some a =>
    rw [probT_some, PMF.map_apply, tsum_eq_single a (fun b hb => by simp [Ne.symm hb])]
    simp [FS.lawP_apply]

/-- Two uniform draws are one uniform draw of the pair. -/
theorem uniform_bind_bind {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (g : α → β → PMF γ) :
    ((PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).bind (g a)) =
      (PMF.uniformOfFintype (α × β)).bind fun p => g p.1 p.2 := by
  rw [← LNP22.uniform_prod, PMF.bind_bind]
  congr 1
  funext a
  rw [PMF.bind_map]
  rfl

end Law

section Keys

variable {R : Type} [CommRing R] [Fintype R] [SampleableType R] {κ m r n s k : ℕ} {PP O : Type}

/-- **The `Setup` with a uniform LNP22 key**: the rows `Mt = [A_ρ; B; B_p; B_Φ]`, then `A`, then
the rest `o ← other`; the parameters are `mk (keyOf A Mt) o`. -/
noncomputable def keySetup (mk : LNP22.PP R κ m r n s k → O → PP) (other : ProbComp O) :
    ProbComp PP := do
  let Mt ← $ᵗ Matrix (Rows κ n s k) (Fin r) R
  let A ← $ᵗ Matrix (Fin κ) (Fin m) R
  let o ← other
  return mk (keyOf A Mt) o

/-- The rest of `keySetup` once the rows `Mt` are drawn (zero-knowledge's split). -/
noncomputable def keyG (mk : LNP22.PP R κ m r n s k → O → PP) (other : ProbComp O)
    (Mt : Matrix (Rows κ n s k) (Fin r) R) : PMF (Option PP) :=
  probT (do
    let A ← $ᵗ Matrix (Fin κ) (Fin m) R
    let o ← other
    return mk (keyOf A Mt) o)

/-- The key with `[A ‖ A_ρ] = AA` and the rows `B`, `B_p`, `B_Φ`. -/
def keyKS (AA : Matrix (Fin κ) (Fin m ⊕ Fin r) R) (B : Matrix (L n s) (Fin r) R)
    (Bp : Matrix (Fin k) (Fin r) R) (BΦ : Fin r → R) : LNP22.PP R κ m r n s k :=
  ⟨AA.toCols₁, AA.toCols₂, B, Bp, BΦ⟩

/-- The rest of `keySetup` once `[A ‖ A_ρ]` is drawn (knowledge soundness's split). -/
noncomputable def keySetupKS (mk : LNP22.PP R κ m r n s k → O → PP) (other : ProbComp O)
    (AA : Matrix (Fin κ) (Fin m ⊕ Fin r) R) : ProbComp PP := do
  let B ← $ᵗ Matrix (L n s) (Fin r) R
  let Bp ← $ᵗ Matrix (Fin k) (Fin r) R
  let BΦ ← $ᵗ (Fin r → R)
  let o ← other
  return mk (keyKS AA B Bp BΦ) o

omit [CommRing R] [Fintype R] [SampleableType R] in
theorem fromCols_keyKS (AA : Matrix (Fin κ) (Fin m ⊕ Fin r) R) (B : Matrix (L n s) (Fin r) R)
    (Bp : Matrix (Fin k) (Fin r) R) (BΦ : Fin r → R) :
    fromCols (keyKS AA B Bp BΦ).A (keyKS AA B Bp BΦ).Aρ = AA :=
  fromCols_toCols AA

/-- The blocks of the key: `(Mt, A) ↦ ((([A ‖ A_ρ], B), B_p), B_Φ)`. -/
def keyEquiv :
    Matrix (Rows κ n s k) (Fin r) R × Matrix (Fin κ) (Fin m) R ≃
      ((Matrix (Fin κ) (Fin m ⊕ Fin r) R × Matrix (L n s) (Fin r) R) × Matrix (Fin k) (Fin r) R) ×
        (Fin r → R) where
  toFun p := (((fromCols p.2 (p.1.submatrix Sum.inl id), p.1.submatrix (Sum.inr ∘ Sum.inl) id),
    p.1.submatrix (Sum.inr ∘ Sum.inr ∘ Sum.inl) id), p.1 (Sum.inr (Sum.inr (Sum.inr ()))))
  invFun p := (fun i j => Sum.elim (fun i => p.1.1.1.toCols₂ i j) (Sum.elim (fun i => p.1.1.2 i j)
    (Sum.elim (fun i => p.1.2 i j) fun _ => p.2 j)) i, p.1.1.1.toCols₁)
  left_inv p := by
    refine Prod.ext ?_ (by simp)
    funext i j
    rcases i with i | i | i | ⟨⟩ <;> simp
  right_inv p := by
    obtain ⟨⟨⟨AA, B⟩, Bp⟩, BΦ⟩ := p
    simp only [Prod.mk.injEq]
    refine ⟨⟨⟨(congrArg (fromCols AA.toCols₁) ?_).trans (fromCols_toCols AA), rfl⟩, rfl⟩, rfl⟩
    ext i j
    rfl

omit [CommRing R] [Fintype R] [SampleableType R] in
/-- The key is the same through the blocks: `lawP_keySetup` closes on this equation, by `rfl`. -/
theorem keyOf_eq_keyKS (Mt : Matrix (Rows κ n s k) (Fin r) R) (A : Matrix (Fin κ) (Fin m) R) :
    keyOf A Mt = keyKS (keyEquiv (Mt, A)).1.1.1 (keyEquiv (Mt, A)).1.1.2 (keyEquiv (Mt, A)).1.2
      (keyEquiv (Mt, A)).2 := by
  simp [keyOf, keyKS, keyEquiv]

omit [CommRing R] in
/-- **Zero-knowledge's split**: `keySetup` draws the rows `Mt` uniformly first. -/
theorem probT_keySetup (mk : LNP22.PP R κ m r n s k → O → PP) (other : ProbComp O) :
    probT (keySetup mk other) = (PMF.uniformOfFintype _).bind (keyG mk other) := by
  rw [probT_eq_map_lawP, keySetup, FS.lawP_bind, FS.lawP_uniform, PMF.map_bind]
  congr 1
  funext Mt
  rw [keyG, probT_eq_map_lawP]

omit [CommRing R] [Fintype R] in
/-- The parameters of zero-knowledge's split have the key `keyOf A Mt`. -/
theorem mem_keyG {mk : LNP22.PP R κ m r n s k → O → PP} {other : ProbComp O}
    {Mt : Matrix (Rows κ n s k) (Fin r) R} {pp : PP} (h : some pp ∈ (keyG mk other Mt).support) :
    ∃ A o, pp = mk (keyOf A Mt) o := by
  rw [keyG, PMF.mem_support_iff, probT_some, Ne, probOutput_eq_zero_iff, not_not] at h
  obtain ⟨A, -, h⟩ := (mem_support_bind_iff _ _ _).mp h
  obtain ⟨o, -, h⟩ := (mem_support_bind_iff _ _ _).mp h
  exact ⟨A, o, (mem_support_pure_iff _ _).mp h⟩

omit [CommRing R] in
/-- **Knowledge soundness's split**: `keySetup` draws `[A ‖ A_ρ]` uniformly first. -/
theorem lawP_keySetup (mk : LNP22.PP R κ m r n s k → O → PP) (other : ProbComp O) :
    FS.lawP (keySetup mk other) =
      (PMF.uniformOfFintype _).bind fun AA => FS.lawP (keySetupKS mk other AA) := by
  simp only [keySetup, keySetupKS, FS.lawP_bind, FS.lawP_uniform, FS.lawP_pure]
  rw [uniform_bind_bind, uniform_bind_bind, uniform_bind_bind, uniform_bind_bind,
    ← LNP22.uniform_map_equiv keyEquiv, PMF.bind_map]
  congr 1

omit [CommRing R] [Fintype R] in
/-- The parameters of knowledge soundness's split have the key `keyKS AA B Bp BΦ`. -/
theorem mem_keySetupKS {mk : LNP22.PP R κ m r n s k → O → PP} {other : ProbComp O}
    {AA : Matrix (Fin κ) (Fin m ⊕ Fin r) R} {pp : PP} (h : pp ∈ support (keySetupKS mk other AA)) :
    ∃ B Bp BΦ o, pp = mk (keyKS AA B Bp BΦ) o := by
  simp only [keySetupKS, mem_support_bind_iff, mem_support_pure_iff] at h
  obtain ⟨B, -, Bp, -, BΦ, -, o, -, h⟩ := h
  exact ⟨B, Bp, BΦ, o, h⟩

/-- The rest of `keySetup` once the rows `Mt` are drawn, as a computation (zero-knowledge's split,
in the form of `LNP22.cp_zk` and `LNP22.cp_hide`). -/
noncomputable def keySetupZK (mk : LNP22.PP R κ m r n s k → O → PP) (other : ProbComp O)
    (Mt : Matrix (Rows κ n s k) (Fin r) R) : ProbComp PP := do
  let A ← $ᵗ Matrix (Fin κ) (Fin m) R
  let o ← other
  return mk (keyOf A Mt) o

omit [CommRing R] in
/-- **Zero-knowledge's split, as laws**: `keySetup` draws the rows `Mt` uniformly first. -/
theorem lawP_keySetupZK (mk : LNP22.PP R κ m r n s k → O → PP) (other : ProbComp O) :
    FS.lawP (keySetup mk other) =
      (PMF.uniformOfFintype _).bind fun Mt => FS.lawP (keySetupZK mk other Mt) := by
  rw [keySetup, FS.lawP_bind, FS.lawP_uniform]
  rfl

omit [CommRing R] [Fintype R] in
/-- The parameters of zero-knowledge's split have the key `keyOf A Mt`. -/
theorem mem_keySetupZK {mk : LNP22.PP R κ m r n s k → O → PP} {other : ProbComp O}
    {Mt : Matrix (Rows κ n s k) (Fin r) R} {pp : PP} (h : pp ∈ support (keySetupZK mk other Mt)) :
    ∃ A o, pp = mk (keyOf A Mt) o := by
  obtain ⟨A, -, h⟩ := (mem_support_bind_iff _ _ _).mp h
  obtain ⟨o, -, h⟩ := (mem_support_bind_iff _ _ _).mp h
  exact ⟨A, o, (mem_support_pure_iff _ _).mp h⟩

omit [CommRing R] [Fintype R] in
/-- Every point of `keySetup` is `mk key o`. -/
theorem mem_keySetup {mk : LNP22.PP R κ m r n s k → O → PP} {other : ProbComp O} {pp : PP}
    (h : pp ∈ support (keySetup mk other)) : ∃ key o, pp = mk key o := by
  obtain ⟨Mt, -, h⟩ := (mem_support_bind_iff _ _ _).mp h
  obtain ⟨A, -, h⟩ := (mem_support_bind_iff _ _ _).mp h
  obtain ⟨o, -, h⟩ := (mem_support_bind_iff _ _ _).mp h
  exact ⟨keyOf A Mt, o, (mem_support_pure_iff _ _).mp h⟩

end Keys

/-! ## Norms -/

section Norms

variable {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)

/-- The integer norm of the lifted coefficients is `cnorm`. -/
theorem inorm_liftCoef {m : ℕ} (v : Fin m → R) : inorm (liftCoef Rg v) = cnorm Rg v := by
  unfold inorm liftCoef cnorm
  congr 1
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl

end Norms

/-! ## The error terms of the arguments

The three arguments have errors of the same shape, with different parameters. Each shape is one
definition, written as in the paper, and each argument plugs in its own parameters. -/

section Errors

/-- **Completeness error** of an argument with at most `T` attempts, each of which succeeds with
probability at least `p`:

`(1 − p)^T + T·ε_c + C(T,2)·q^{−(d−1)k}`.

- `(1 − p)^T`: every attempt aborts.
- `T·ε_c`: an attempt is not aborted, but its transcript fails the check.
- `C(T,2)·q^{−(d−1)k}`: two attempts send the same first message (the pads have this min-entropy). -/
noncomputable def completenessErr (p : ℝ≥0∞) (εc : ℝ) (q d k T : ℕ) : ℝ≥0∞ :=
  (1 - p) ^ T + T * ENNReal.ofReal εc + T.choose 2 * ((q : ℝ≥0∞) ^ ((d - 1) * k))⁻¹

/-- **Knowledge error** `κ(Q)` of a Fiat–Shamir argument with `r` hashes per proof, `#𝒞` challenges,
hash range `𝒴`, against provers with at most `Q` queries. With `Q' = Q + r`:

`κ(Q) = r/#𝒴 + Q'·2/#𝒞 + Q'·ε + Adv^MSIS(𝓑₁) + √(Q'·Adv^MSIS(𝓑₂))`.

- `ε` bounds the probability that a uniform answer is bad (`cε`, `hε`, `D.ε`).
- `a₁`, `a₂` are the MSIS advantages of the explicit reductions `𝓑₁`, `𝓑₂`. The square root is the
  cost of binding: `𝓑₂` forks the prover at its first message, which it may choose after seeing
  answers of the hash. -/
noncomputable def knowledgeErr (Y : Type) [Fintype Y] (r C Q : ℕ) (ε a₁ a₂ : ℝ≥0∞) : ℝ≥0∞ :=
  r * (Fintype.card Y : ℝ≥0∞)⁻¹ + (Q + r) * (2 / C) + (Q + r) * ε + a₁ +
    ENNReal.ofReal (Real.sqrt ((Q + r : ℝ) * a₂.toReal))

/-- **Zero-knowledge error** of an argument with at most `T` attempts, against an adversary with at
most `Q₁` and `Q₂` queries to the hash in its two phases:

`(T·Q₁ + C(T,2) + T·Q₂)·q^{−(d−1)k} + T·δ + Σ_{j<T} Adv^MLWE_j`.

- The first term: the hash is already fixed where the simulator has to program it.
- `δ` is the error of one attempt: rejection sampling, the block that is not invertible, and the
  masked evaluations.
- `mlwe j` is the MLWE advantage of the explicit reduction for attempt `j`. -/
noncomputable def zkErr (q d k T Q₁ Q₂ : ℕ) (δ : ℝ) (mlwe : ℕ → ℝ) : ℝ :=
  (((T * Q₁ + T.choose 2 + T * Q₂ : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) ^ ((d - 1) * k))⁻¹).toReal +
    T * δ + ∑ j ∈ Finset.range T, mlwe j

end Errors

/-! ## The statements of the arguments -/

/-- A statement of `R_CT` and `R_CA`: the signed ledger commitments of a transaction. -/
abbrev LedgerStmt (q h : ℕ) := CALLA.Stmt (Fin h → ZMod q)

end CALLA.Args
