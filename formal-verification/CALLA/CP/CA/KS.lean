import CALLA.CP.CA.Complete
import CALLA.CP.Lookup.KS

/-! # `thm:ca-protocol`, knowledge soundness (`app:ca-security`)

The proof of `app:ca-security`, as `CP.lookup_ks` for `thm:lookup`, with one more challenge and
one more committed vector:

- **The experiment** (`caExp`): `𝒫*`, the verifier (LNP22's, then the outer checks), then LNP22's
  extractor on the inner prover (`caInner`), which outputs `cm` and `x_0''`.
- **Event 1**, an invalid outcome: LNP22's knowledge error for the inner prover (`cp.ksAdv`).
- **Event 2**, `lemma:sc-unique` twice (`FS.sc_unique_all`): at the first query with the proof's
  `t_A` and the limbs `x̄` (`caOutA`), and at the first query with its `(t_A, t_B)` and the opening
  `(x̄, m̄)` (`caOutAB`). Two runs with one `t_A` and different `x̄` break the binding of `t_A`
  (`CPArg.BindingA`), two with one `(t_A, t_B)` and different openings that of `cm`
  (`CPArg.Binding`): the paper's `2ε_bind` as two MSIS advantages (`caBindA`, `caBindAB`).
- **Event 3**, a bad challenge (`lemma:ca-bad`): an early answer bad for `x̄*` (`caEarlyBad`, the
  separation event of `lemma:ca-separation`), a challenge answer bad for `o*` (`caChBad`,
  `prop:ca-reduction` and the lookup events), or a round answer bad for `o*` (`caRdBad`). Every
  query contains the earlier challenges, so `x̄*` and `o*` are fixed before it is answered, and
  the hit bound (`FS.probEvent_hit_le_pred`) gives `(Q + 1)(ε_CA + ε_LU + (μ' + 1)/#𝔽)`. -/

namespace CALLA.CP

open Hyper LNP22 MvPolynomial OracleComp OracleSpec ENNReal CALLA.Arith

/-- **`ε_CA`** (`thm:ca-protocol`, `lemma:ca-separation`): `(2ν + L' − 3)/#𝔽`. -/
noncomputable def εCA (ν L' : ℕ) (𝔽 : Type) [Fintype 𝔽] : ℝ≥0∞ :=
  ((2 * ν + L' - 3 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽

/-! ## The bad challenge (`lemma:ca-bad`) -/

section ChBad

variable {q : ℕ} [Fact q.Prime] {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] {μ' μ'' κ N J : ℕ}
  (L : Layout (μ' + μ'') κ N) (𝒯 : Finset (ZMod q)) (α₀ : ZMod q) (z : Fin N → ZMod q)
  (r : (Fin κ → Bool) → ZMod q) (φ : Fin J → Fin N → ZMod q → 𝔽) (H : Fin J → 𝔽) (g₀ : 𝔽)
  (gs : Fin (μ' + μ'') → Fin (𝒯.card + 2) → 𝔽) (σG : 𝔽) (sgn ent η : (Fin μ' → Bool) → 𝔽)
  (ev fp : (Fin μ'' → Bool) → 𝔽) (ψ : 𝔽)

/-- **The challenge `(λ, ξ, ε, ξ_inv, (λ_bal, λ_inv))` is bad** (`lemma:ca-bad`): the lookup events
when the lookups fail, and the two reduction events of `prop:ca-reduction` (`CARunBad` without the
sum-check). -/
def CAChBad (lam : Fin J → 𝔽) (ξ : Fin (μ' + μ'') → 𝔽) (ε : 𝔽) (ξinv : Fin μ' → 𝔽)
    (l : Fin 2 → 𝔽) : Prop :=
  (¬ LookupOK 𝒯 z φ H ∧ BadLam 𝒯 z φ H lam) ∨
    ((¬ LookupOK 𝒯 z φ H ∧ BadXi L 𝒯 α₀ z r φ H lam ξ) ∨
    ((¬ LookupOK 𝒯 z φ H ∧ BadEps L 𝒯 α₀ z r φ H g₀ gs σG lam ξ ε) ∨
    (BadXiInv L α₀ z r ent η fp ψ ξinv ∨
    BadLin L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l)))

/-- A bad CA run has a bad challenge, or a lucky sum-check. -/
theorem caRunBad_cases {lam : Fin J → 𝔽} {ξ : Fin (μ' + μ'') → 𝔽} {ε : 𝔽} {ξinv : Fin μ' → 𝔽}
    {l : Fin 2 → 𝔽} {P : Strategy 𝔽 (μ' + μ'')} {ζ : Fin (μ' + μ'') → 𝔽}
    (h : CARunBad L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l P ζ) :
    CAChBad L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l ∨
      (¬ BadSumCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l ∧
        LuckyCA L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l P ζ) := by
  rcases h with h | h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inr h

variable [Fintype 𝔽] [DecidableEq 𝔽]

/-- The CA challenge, each part uniform and independent. -/
noncomputable def caChP (𝔽 : Type) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] (J μ' μ'' : ℕ) :
    PMF ((Fin J → 𝔽) × (Fin (μ' + μ'') → 𝔽) × 𝔽ˣ × (Fin μ' → 𝔽) × (Fin 2 → 𝔽)) :=
  (PMF.uniformOfFintype (Fin J → 𝔽)).bind fun lam =>
    ((PMF.uniformOfFintype (Fin (μ' + μ'') → 𝔽)).bind fun ξ =>
      ((PMF.uniformOfFintype 𝔽ˣ).bind fun ε =>
        ((PMF.uniformOfFintype (Fin μ' → 𝔽)).bind fun ξinv =>
          (PMF.uniformOfFintype (Fin 2 → 𝔽)).map (ξinv, ·)).map (ε, ·)).map (ξ, ·)).map (lam, ·)

omit [Fact q.Prime] [Algebra (ZMod q) 𝔽] in
theorem caChP_eq : caChP 𝔽 J μ' μ'' = PMF.uniformOfFintype _ := by
  simp only [caChP, LNP22.uniform_prod]

variable [SampleableType 𝔽]

/-- **A uniform challenge is bad with probability at most
`1/#𝔽 + (μ' + μ'')/#𝔽 + 1/(#𝔽 − 1) + (μ' + 1)/#𝔽`** (`lemma:ca-bad` (i), second bound), for any
opening, `(ψ, θ, τ)` and `σ_G`. -/
theorem prob_caChBad_le (h2 : (2 : 𝔽) ≠ 0) :
    (caChP 𝔽 J μ' μ'').toOuterMeasure {x | CAChBad L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ
        x.1 x.2.1 (x.2.2.1 : 𝔽) x.2.2.2.1 x.2.2.2.2} ≤
      1 / Fintype.card 𝔽 + ((μ' + μ'' : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 +
        1 / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞) + ((μ' + 1 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 := by
  set n𝔽 := Fintype.card 𝔽
  refine (seq_union_le (PMF.uniformOfFintype (Fin J → 𝔽))
    (fun _ => (PMF.uniformOfFintype (Fin (μ' + μ'') → 𝔽)).bind fun ξ =>
      ((PMF.uniformOfFintype 𝔽ˣ).bind fun ε =>
        ((PMF.uniformOfFintype (Fin μ' → 𝔽)).bind fun ξinv =>
          (PMF.uniformOfFintype (Fin 2 → 𝔽)).map (ξinv, ·)).map (ε, ·)).map (ξ, ·))
    (fun lam => ¬ LookupOK 𝒯 z φ H ∧ BadLam 𝒯 z φ H lam)
    (fun lam y => (¬ LookupOK 𝒯 z φ H ∧ BadXi L 𝒯 α₀ z r φ H lam y.1) ∨
      ((¬ LookupOK 𝒯 z φ H ∧ BadEps L 𝒯 α₀ z r φ H g₀ gs σG lam y.1 y.2.1) ∨
      (BadXiInv L α₀ z r ent η fp ψ y.2.2.1 ∨
      BadLin L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam y.1 y.2.1 y.2.2.1 y.2.2.2)))
    (1 / n𝔽) (((μ' + μ'' : ℕ) : ℝ≥0∞) / n𝔽 + (1 / ((n𝔽 - 1 : ℕ) : ℝ≥0∞) +
      ((μ' : ℝ≥0∞) / n𝔽 + 1 / n𝔽))) ?_ fun lam hl => ?_).trans
    (le_of_eq (by rw [← reduction_err]; ring))
  · exact prob_lookLam_le 𝒯 z φ H
  refine seq_union_le (PMF.uniformOfFintype (Fin (μ' + μ'') → 𝔽))
    (fun _ => (PMF.uniformOfFintype 𝔽ˣ).bind fun ε =>
      ((PMF.uniformOfFintype (Fin μ' → 𝔽)).bind fun ξinv =>
        (PMF.uniformOfFintype (Fin 2 → 𝔽)).map (ξinv, ·)).map (ε, ·))
    (fun ξ => ¬ LookupOK 𝒯 z φ H ∧ BadXi L 𝒯 α₀ z r φ H lam ξ)
    (fun ξ y => (¬ LookupOK 𝒯 z φ H ∧ BadEps L 𝒯 α₀ z r φ H g₀ gs σG lam ξ y.1) ∨
      (BadXiInv L α₀ z r ent η fp ψ y.2.1 ∨
      BadLin L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ y.1 y.2.1 y.2.2))
    (((μ' + μ'' : ℕ) : ℝ≥0∞) / n𝔽) (1 / ((n𝔽 - 1 : ℕ) : ℝ≥0∞) + ((μ' : ℝ≥0∞) / n𝔽 + 1 / n𝔽))
    ?_ fun ξ hx => ?_
  · exact prob_lookXi_le L 𝒯 α₀ z r φ H lam hl
  refine seq_union_le (PMF.uniformOfFintype 𝔽ˣ)
    (fun _ => (PMF.uniformOfFintype (Fin μ' → 𝔽)).bind fun ξinv =>
      (PMF.uniformOfFintype (Fin 2 → 𝔽)).map (ξinv, ·))
    (fun ε => ¬ LookupOK 𝒯 z φ H ∧ BadEps L 𝒯 α₀ z r φ H g₀ gs σG lam ξ ε)
    (fun ε y => BadXiInv L α₀ z r ent η fp ψ y.1 ∨
      BadLin L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε y.1 y.2)
    (1 / ((n𝔽 - 1 : ℕ) : ℝ≥0∞)) ((μ' : ℝ≥0∞) / n𝔽 + 1 / n𝔽) ?_ fun ε _ => ?_
  · exact prob_lookEps_le L 𝒯 α₀ z r φ H g₀ gs σG lam ξ hx
  refine seq_union_le (PMF.uniformOfFintype (Fin μ' → 𝔽))
    (fun _ => PMF.uniformOfFintype (Fin 2 → 𝔽))
    (fun ξinv => BadXiInv L α₀ z r ent η fp ψ ξinv)
    (fun ξinv l => BadLin L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv l)
    ((μ' : ℝ≥0∞) / n𝔽) (1 / n𝔽) ?_ fun ξinv _ => ?_
  · rw [← probEvent_uniform]
    exact prob_badXiInvCA_le L α₀ z r ent η fp ψ h2
  · rw [← probEvent_uniform]
    exact prob_badLin_le L 𝒯 α₀ z r φ H g₀ gs σG sgn ent η ev fp ψ lam ξ ε ξinv

end ChBad

/-! ## The experiment -/

/-- LNP22's statements in the CA argument: `cm` and `x_0''`. -/
abbrev CaLS (TA TB : Type) (q d n m κA r s k n' nη kF : ℕ) :=
  TA × TB × CaCns q d n m κA r s k n' nη kF

/-- The openings `(x̄, m̄)` of `cm`. -/
abbrev CaOpen (q d n m n' nη : ℕ) := (Fin (mWCA n m d) → Rq q d) × (Fin (0 + n' + nη) → Rq q d)

/-- The provers against the CA argument. -/
abbrev CaProver (X Y TA TB 𝔽 Pi : Type) [Field 𝔽] (q h d m n κA r s k n' nη ℓ μ' μ'' : ℕ)
    [NeZero q] :=
  Prover (CaPP q h d m n κA r s k n' nη) (CALLA.Stmt (Fin h → ZMod q))
    (Option (CaPf TA TB 𝔽 Pi q n h ℓ μ' μ'')) X Y

/-- The extractors of the commit-then-prove LNP22. -/
abbrev CaExtr (X Y TA TB Pi Wit' : Type) (q h d m n κA r s k n' nη kF : ℕ) :=
  Extractor (CaPP q h d m n κA r s k n' nη) (CaLS TA TB q d n m κA r s k n' nη kF) Wit' Pi X Y

/-- The experiment's outcome: the statement, the proof, LNP22's verdict, the outer checks'
verdict, and the witness LNP22's extractor returns. -/
abbrev CaOut (TA TB 𝔽 Pi Wit' : Type) [Field 𝔽] (q h n ℓ μ' μ'' : ℕ) [NeZero q] :=
  CALLA.Stmt (Fin h → ZMod q) × Option (CaPf TA TB 𝔽 Pi q n h ℓ μ' μ'') × Bool × Bool × Wit'

/-- The rest `e` of `m̄`: the masks and `G`. -/
def caEo {q d n m n' nη : ℕ} (o : CaOpen q d n m n' nη) : Fin n' → Rq q d :=
  fun i => o.2 (Fin.castAdd nη (Fin.natAdd 0 i))

/-- The weights' block `e_η` of `m̄`. -/
def caEηo {q d n m n' nη : ℕ} (o : CaOpen q d n m n' nη) : Fin nη → Rq q d :=
  fun i => o.2 (Fin.natAdd (0 + n') i)

theorem append_caEo {q d n m n' nη : ℕ} (o : CaOpen q d n m n' nη) :
    Fin.append (Fin.append Fin.elim0 (caEo o)) (caEηo o) = o.2 := by
  have h1 : Fin.append (Fin.elim0 : Fin 0 → Rq q d) (caEo o) =
      fun i => o.2 (Fin.castAdd nη i) := by
    rw [← Fin.append_castAdd_natAdd (f := fun i : Fin (0 + n') => o.2 (Fin.castAdd nη i))]
    congr 1
    funext i
    exact i.elim0
  rw [h1]
  exact Fin.append_castAdd_natAdd

variable {X Y : Type} [DecidableEq X] [SampleableType Y]

section Defs

variable {q d : ℕ} [NeZero d] [Fact q.Prime] {h : ℕ} {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽]
  {n m L ℓ μ' μ'' κ n' nη kF κA r s k : ℕ} {Wit' TA TB Pi Tape S₁ S₂ : Type}
  [Inhabited TA] [Inhabited TB] [Inhabited Pi]
  (ca : CaParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF)
  (cp : CaCP q d n m h κA r s k n' nη kF Wit' TA TB Pi X Y Tape S₁ S₂)
  (enc : CaIn (CALLA.Stmt (Fin h → ZMod q)) TA TB 𝔽 (CAPre 𝔽 (256 / ℓ)) (CaCh 𝔽 n h μ' μ'')
    (μ' + μ'') (DCA q ℓ) → X)

/-- **The inner prover** (`app:ca-security`): it runs `𝒫*` and outputs `(cm, x_0'')` and LNP22's
proof. -/
noncomputable def caInner (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'') :
    Prover (CaPP q h d m n κA r s k n' nη) (CaLS TA TB q d n m κA r s k n' nη kF) Pi X Y :=
  fun pp => (fun xo => (ca.caLSt pp xo.1 xo.2, caPi xo.2)) <$> P pp

/-- **The extractor** (`app:ca-security`): LNP22's extractor on the inner prover, then the limbs of
`x̄`. -/
noncomputable def caExt (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF) :
    Extractor (CaPP q h d m n κA r s k n' nη) (CALLA.Stmt (Fin h → ZMod q))
      (List (EntryCA q d m ℓ (L / ℓ))) (Option (CaPf TA TB 𝔽 Pi q n h ℓ μ' μ'')) X Y :=
  fun P pp x o log => (fun w => decodeCA n m ℓ (L / ℓ) (cp.openA w)) <$>
    E (caInner ca P) pp (ca.caLSt pp x o) (caPi o) log

/-- **The experiment of `app:ca-security`**: `𝒫*`, the verifier (LNP22's, then the outer checks),
then the extractor on `𝒫*`'s log. -/
noncomputable def caExp (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF)
    (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'')
    (pp : CaPP q h d m n κA r s k n' nη) :
    OracleComp (spec X Y) (CaOut TA TB 𝔽 Pi Wit' q h n ℓ μ' μ'') := do
  let a ← withLog (P pp)
  let ok ← cp.verify pp (ca.caLSt pp a.1.1 a.1.2) (caPi a.1.2)
  let b ← caOuterO ca enc pp a.1.1 a.1.2
  let w ← liftComp (E (caInner ca P) pp (ca.caLSt pp a.1.1 a.1.2) (caPi a.1.2) a.2) (spec X Y)
  pure (a.1.1, a.1.2, ok, b, w)

/-- **LNP22's knowledge-soundness experiment for the inner prover**. -/
noncomputable def caInnerExp (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF)
    (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'')
    (pp : CaPP q h d m n κA r s k n' nη) :
    OracleComp (spec X Y) (CALLA.Stmt (Fin h → ZMod q) × Option (CaPf TA TB 𝔽 Pi q n h ℓ μ' μ'') ×
      Bool × Wit') := do
  let a ← withLog (P pp)
  let ok ← cp.verify pp (ca.caLSt pp a.1.1 a.1.2) (caPi a.1.2)
  let w ← liftComp (E (caInner ca P) pp (ca.caLSt pp a.1.1 a.1.2) (caPi a.1.2) a.2) (spec X Y)
  pure (a.1.1, a.1.2, ok, w)

/-- The extractor fails on an accepted proof: both verdicts, and the limbs are not a witness of
`R^LU_CA` with `n` entries. -/
def CaFail (ν : ℕ) (pp : CaPP q h d m n κA r s k n' nη)
    (o : CaOut TA TB 𝔽 Pi Wit' q h n ℓ μ' μ'') : Prop :=
  o.2.2.2.1 = true ∧ o.2.2.1 = true ∧
    ¬ (o.1.length = n ∧ RCALU ν L m ℓ pp o.1 (decodeCA n m ℓ (L / ℓ) (cp.openA o.2.2.2.2)))

/-! ### The points and the keys -/

/-- The early points `(𝕩, t_A)`. -/
def caEaPt (p : X) : Prop := ∃ a, enc a = p ∧ a.2.2 = none

/-- The challenge points `(𝕩, t_A, (θ, τ, ψ), t_B, σ_G)`. -/
def caChPt (p : X) : Prop := ∃ a pr tB σG, enc a = p ∧ a.2.2 = some (pr, tB, σG, none)

/-- The round points. -/
def caRdPt (p : X) : Prop :=
  ∃ a pr tB σG ch pf, enc a = p ∧ a.2.2 = some (pr, tB, σG, some (ch, pf))

/-- The points that contain the key `t_A`. -/
def caPtA (k : Option TA) (p : X) : Prop := ∃ tA a, k = some tA ∧ enc a = p ∧ a.2.1 = tA

/-- The points that contain the key `(t_A, t_B)`: the challenge and round points. -/
def caPtAB (k : Option (TA × TB)) (p : X) : Prop :=
  ∃ tA tB a pr σG rest, k = some (tA, tB) ∧ enc a = p ∧ a.2.1 = tA ∧
    a.2.2 = some (pr, tB, σG, rest)

/-- A run's key `t_A`. -/
def caKeyA (o : CaOut TA TB 𝔽 Pi Wit' q h n ℓ μ' μ'') : Option TA := o.2.1.map fun π => π.tA

/-- A run's key `(t_A, t_B)`. -/
def caKeyAB (o : CaOut TA TB 𝔽 Pi Wit' q h n ℓ μ' μ'') : Option (TA × TB) :=
  o.2.1.map fun π => (π.tA, π.tB)

omit [DecidableEq X] [SampleableType Y] [NeZero d] [Algebra (ZMod q) 𝔽]
  [Inhabited TA] [Inhabited TB] [Inhabited Pi] in
theorem caPtA_key (henc : Function.Injective enc) :
    ∀ k k' p, caPtA enc k p → caPtA enc k' p → k = k' := by
  rintro k k' p ⟨tA, a, rfl, ha, rfl⟩ ⟨tA', a', rfl, ha', rfl⟩
  obtain rfl := henc (ha.trans ha'.symm)
  rfl

omit [DecidableEq X] [SampleableType Y] [NeZero d] [Algebra (ZMod q) 𝔽]
  [Inhabited TA] [Inhabited TB] [Inhabited Pi] in
theorem caPtAB_key (henc : Function.Injective enc) :
    ∀ k k' p, caPtAB enc k p → caPtAB enc k' p → k = k' := by
  rintro k k' p ⟨tA, tB, a, pr, σG, rest, rfl, ha, rfl, hs⟩
    ⟨tA', tB', a', pr', σG', rest', rfl, ha', rfl, hs'⟩
  obtain rfl := henc (ha.trans ha'.symm)
  rw [hs] at hs'
  simp only [Option.some.injEq, Prod.mk.injEq] at hs'
  rw [hs'.2.1]

open Classical in
/-- **What the experiment returns for `t_A`** (`app:ca-security`): if the outcome is valid, the
first query that contains the proof's `t_A`, and the limbs `x̄`. -/
noncomputable def caOutA (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF)
    (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'')
    (pp : CaPP q h d m n κA r s k n' nη)
    (rr : FS.HRun X Y (CaOut TA TB 𝔽 Pi Wit' q h n ℓ μ' μ'')) :
    Option (ℕ × (Fin (mWCA n m d) → Rq q d)) :=
  if rr.1.2.2.1 = true ∧ rr.1.2.2.2.1 = true ∧
      cp.R pp (ca.caLSt pp rr.1.1 rr.1.2.1) rr.1.2.2.2.2 then
    (FS.firstIdx (caExp ca cp enc E P pp) (caPtA enc (caKeyA rr.1)) rr.2.2).map
      fun j => (j, cp.openA rr.1.2.2.2.2)
  else none

open Classical in
/-- **What the experiment returns for `(t_A, t_B)`**: if the outcome is valid, the first query
that contains the proof's `(t_A, t_B)`, and the opening `(x̄, m̄)`. -/
noncomputable def caOutAB (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF)
    (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'')
    (pp : CaPP q h d m n κA r s k n' nη)
    (rr : FS.HRun X Y (CaOut TA TB 𝔽 Pi Wit' q h n ℓ μ' μ'')) :
    Option (ℕ × CaOpen q d n m n' nη) :=
  if rr.1.2.2.1 = true ∧ rr.1.2.2.2.1 = true ∧
      cp.R pp (ca.caLSt pp rr.1.1 rr.1.2.1) rr.1.2.2.2.2 then
    (FS.firstIdx (caExp ca cp enc E P pp) (caPtAB enc (caKeyAB rr.1)) rr.2.2).map
      fun j => (j, (cp.openA rr.1.2.2.2.2, cp.openB rr.1.2.2.2.2))
  else none

omit [SampleableType Y] in
theorem caOutA_eq_some (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF)
    (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'')
    (pp : CaPP q h d m n κA r s k n' nη)
    (rr : FS.HRun X Y (CaOut TA TB 𝔽 Pi Wit' q h n ℓ μ' μ'')) (j : ℕ)
    (o : Fin (mWCA n m d) → Rq q d) (hh : caOutA ca cp enc E P pp rr = some (j, o)) :
    rr.1.2.2.1 = true ∧ rr.1.2.2.2.1 = true ∧ cp.R pp (ca.caLSt pp rr.1.1 rr.1.2.1) rr.1.2.2.2.2 ∧
      FS.firstIdx (caExp ca cp enc E P pp) (caPtA enc (caKeyA rr.1)) rr.2.2 = some j ∧
      o = cp.openA rr.1.2.2.2.2 := by
  unfold caOutA at hh
  split_ifs at hh with hv
  · obtain ⟨j', hj', he⟩ := Option.map_eq_some_iff.mp hh
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨hv.1, hv.2.1, hv.2.2, hj', rfl⟩

omit [SampleableType Y] in
theorem caOutAB_eq_some (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF)
    (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'')
    (pp : CaPP q h d m n κA r s k n' nη)
    (rr : FS.HRun X Y (CaOut TA TB 𝔽 Pi Wit' q h n ℓ μ' μ'')) (j : ℕ)
    (o : CaOpen q d n m n' nη) (hh : caOutAB ca cp enc E P pp rr = some (j, o)) :
    rr.1.2.2.1 = true ∧ rr.1.2.2.2.1 = true ∧ cp.R pp (ca.caLSt pp rr.1.1 rr.1.2.1) rr.1.2.2.2.2 ∧
      FS.firstIdx (caExp ca cp enc E P pp) (caPtAB enc (caKeyAB rr.1)) rr.2.2 = some j ∧
      o = (cp.openA rr.1.2.2.2.2, cp.openB rr.1.2.2.2.2) := by
  unfold caOutAB at hh
  split_ifs at hh with hv
  · obtain ⟨j', hj', he⟩ := Option.map_eq_some_iff.mp hh
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨hv.1, hv.2.1, hv.2.2, hj', rfl⟩

/-! ### The bad answers for an opening -/

/-- The sum-check polynomial `Q_CA + εG` of the opening `o`, for `(θ, τ, ψ)` and the challenge. -/
noncomputable def CaParams.qO (pp : CaPP q h d m n κA r s k n' nη)
    (x : CALLA.Stmt (Fin h → ZMod q)) (o : CaOpen q d n m n' nη) (pr : CAPre 𝔽 (256 / ℓ))
    (l : CaCh 𝔽 n h μ' μ'') : MvPolynomial (Fin (μ' + μ'')) 𝔽 :=
  Qca ca.hp.L (ca.cLU pp x).tab ca.hp.α₀ (zOf (negacyclic q d) (ca.cLU pp x) o.1 Fin.elim0)
    (maskOf (negacyclic q d) ca.hp (caEo o)) (ca.cLU pp x).φ
    (gOf (negacyclic q d) ca.bF ca.hp (caEo o) none)
    (fun i j => gOf (negacyclic q d) ca.bF ca.hp (caEo o) (some (i, j)))
    (sgnV fun i : Fin n => sgnAt x i) (entV n) (etaOf (negacyclic q d) ca.bF ca.ηp (caEηo o))
    (evV (L / ℓ) (algebraMap (ZMod q) 𝔽 (2 ^ ℓ)) pr.2.1) (fpV (L / ℓ) pr.1) pr.2.2 l.1 l.2.1
    (l.2.2.1 : 𝔽) l.2.2.2.1 l.2.2.2.2

/-- **The challenge is bad** for the opening `o` (`lemma:ca-bad`). -/
def CaParams.chBadO (pp : CaPP q h d m n κA r s k n' nη) (x : CALLA.Stmt (Fin h → ZMod q))
    (o : CaOpen q d n m n' nη) (pr : CAPre 𝔽 (256 / ℓ)) (σG : 𝔽) (l : CaCh 𝔽 n h μ' μ'') : Prop :=
  CAChBad ca.hp.L (ca.cLU pp x).tab ca.hp.α₀ (zOf (negacyclic q d) (ca.cLU pp x) o.1 Fin.elim0)
    (maskOf (negacyclic q d) ca.hp (caEo o)) (ca.cLU pp x).φ (ca.cLU pp x).H
    (gOf (negacyclic q d) ca.bF ca.hp (caEo o) none)
    (fun i j => gOf (negacyclic q d) ca.bF ca.hp (caEo o) (some (i, j))) σG
    (sgnV fun i : Fin n => sgnAt x i) (entV n) (etaOf (negacyclic q d) ca.bF ca.ηp (caEηo o))
    (evV (L / ℓ) (algebraMap (ZMod q) 𝔽 (2 ^ ℓ)) pr.2.1) (fpV (L / ℓ) pr.1) pr.2.2 l.1 l.2.1
    (l.2.2.1 : 𝔽) l.2.2.2.1 l.2.2.2.2

omit [SampleableType Y] [Inhabited TA] [Inhabited TB] [Inhabited Pi] in
/-- **An accepted proof whose opening is not a witness has a bad challenge** (`lemma:ca-bad` (ii),
with `ca_extract`): the early challenge is bad for the limbs (the separation event), or the
challenge or some round is bad for the opening. -/
theorem CaParams.bad_of_extract {ν : ℕ} (Sh : CAShape n m (L / ℓ) (256 / ℓ) (d / ℓ) μ' μ'' κ)
    (hℓd : ℓ ∣ d) (hd : d ∣ 256) (hL : L ≤ d) (hν : n ≤ ν) (hL' : ca.hp.L = caLayout Sh) (γ : ℝ)
    (pp : CaPP q h d m n κA r s k n' nη) (x : CALLA.Stmt (Fin h → ZMod q)) (hx : x.length = n)
    (π : CaPf TA TB 𝔽 Pi q n h ℓ μ' μ'') (o : CaOpen q d n m n' nη)
    (hrel : LNP22.Rel (negacyclic q d) γ (ca.cx0 pp x π.ζ π.v π.g π.vη) o.1 o.2)
    (hacc : ca.acc pp x π.pre π.σG π.ch π.sc π.ζ π.v π.vη π.g)
    (hnot : ¬ RCALU ν L m ℓ pp x (decodeCA n m ℓ (L / ℓ) o.1)) :
    SepBad (caDataL n x (decodeCA n m ℓ (L / ℓ) o.1)) π.pre.2.2 π.pre.1 π.pre.2.1 ∨
      ca.chBadO pp x o π.pre π.σG π.ch ∨
      ∃ i, roundBadAt (ca.qO pp x o π.pre π.ch) (polyOf (π.sc i)) π.ζ i (π.ζ i) := by
  letI : DecidableEq 𝔽 := Classical.decEq 𝔽
  rw [← append_caEo o] at hrel
  rcases ca_extract ca.bF Sh hℓd hd hL hν γ (πC pp) hx ca.hp hL' ca.ηp pp.2.key o.1 (caEo o)
      (caEηo o) π.σG π.pre.2.2 π.pre.2.1 π.pre.1 π.ch.1 π.ch.2.1 (π.ch.2.2.1 : 𝔽) π.ch.2.2.2.1
      π.ch.2.2.2.2 (scStrat π.sc) π.ζ π.v π.g π.vη hrel hacc with hh | hh | hh
  · exact absurd hh hnot
  · exact Or.inl hh
  · rcases caRunBad_cases _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (caRunBad_of _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ hh) with h' | ⟨h4, h5⟩
    · exact Or.inr (Or.inl h')
    · refine Or.inr (Or.inr ?_)
      by_contra hall
      push Not at hall
      exact sumcheck_rounds_sound (ca.qO pp x o π.pre π.ch) _ (fun i => polyOf (π.sc i)) π.ζ
        (fun hh => h4 hh.symm) (fun i hi => hall i hi) h5.1 h5.2

/-! ### Query counts -/

omit [DecidableEq X] [SampleableType Y] [Inhabited TA] [Inhabited TB] [Inhabited Pi] in
open Classical in
theorem qb_caOuter_ea (henc : Function.Injective enc) (pp : CaPP q h d m n κA r s k n' nη)
    (x : CALLA.Stmt (Fin h → ZMod q)) (π : CaPf TA TB 𝔽 Pi q n h ℓ μ' μ'') :
    IsQueryBoundP (caOuter ca enc pp x π) (fun t => ∃ p, caEaPt enc p ∧ t = Sum.inr p) 1 := by
  classical
  unfold caOuter
  refine (isQueryBoundP_bind (qb_hashQ _ _ 1 fun _ => Nat.one_pos) fun _ _ =>
    isQueryBoundP_bind (qb_hashQ _ _ 0 ?_) fun _ _ =>
      isQueryBoundP_bind (qb_askAll _ _ 0 ?_ _) fun _ _ => isQueryBoundP_pure _ _ 0).mono
    (by simp)
  · rintro ⟨a, ha, hn⟩
    obtain rfl := henc ha
    simp at hn
  · rintro i ⟨a, ha, hn⟩
    obtain rfl := henc ha
    simp at hn

omit [DecidableEq X] [SampleableType Y] [Inhabited TA] [Inhabited TB] [Inhabited Pi] in
open Classical in
theorem qb_caOuter_ch (henc : Function.Injective enc) (pp : CaPP q h d m n κA r s k n' nη)
    (x : CALLA.Stmt (Fin h → ZMod q)) (π : CaPf TA TB 𝔽 Pi q n h ℓ μ' μ'') :
    IsQueryBoundP (caOuter ca enc pp x π) (fun t => ∃ p, caChPt enc p ∧ t = Sum.inr p) 1 := by
  classical
  unfold caOuter
  refine (isQueryBoundP_bind (qb_hashQ _ _ 0 ?_) fun _ _ =>
    isQueryBoundP_bind (qb_hashQ _ _ 1 fun _ => Nat.one_pos) fun _ _ =>
      isQueryBoundP_bind (qb_askAll _ _ 0 ?_ _) fun _ _ => isQueryBoundP_pure _ _ 0).mono
    (by simp)
  · rintro ⟨a, pr, tB, σG, ha, hn⟩
    obtain rfl := henc ha
    simp at hn
  · rintro i ⟨a, pr, tB, σG, ha, hn⟩
    obtain rfl := henc ha
    simp at hn

omit [DecidableEq X] [SampleableType Y] [Inhabited TA] [Inhabited TB] [Inhabited Pi] in
open Classical in
theorem qb_caOuter_rd (henc : Function.Injective enc) (pp : CaPP q h d m n κA r s k n' nη)
    (x : CALLA.Stmt (Fin h → ZMod q)) (π : CaPf TA TB 𝔽 Pi q n h ℓ μ' μ'') :
    IsQueryBoundP (caOuter ca enc pp x π) (fun t => ∃ p, caRdPt enc p ∧ t = Sum.inr p)
      (μ' + μ'') := by
  classical
  unfold caOuter
  refine (isQueryBoundP_bind (qb_hashQ _ _ 0 ?_) fun _ _ =>
    isQueryBoundP_bind (qb_hashQ _ _ 0 ?_) fun _ _ =>
      isQueryBoundP_bind (qb_askAll _ _ 1 (fun _ _ => Nat.one_pos) _) fun _ _ =>
        isQueryBoundP_pure _ _ 0).mono (by simp)
  · rintro ⟨a, pr, tB, σG, ch, pf, ha, hn⟩
    obtain rfl := henc ha
    simp at hn
  · rintro ⟨a, pr, tB, σG, ch, pf, ha, hn⟩
    obtain rfl := henc ha
    simp at hn

omit [DecidableEq X] [SampleableType Y] [Inhabited TA] [Inhabited TB] [Inhabited Pi] in
open Classical in
theorem qb_caOuterO (pp : CaPP q h d m n κA r s k n' nη) (x : CALLA.Stmt (Fin h → ZMod q))
    (A : X → Prop) (b : ℕ)
    (hb : ∀ π : CaPf TA TB 𝔽 Pi q n h ℓ μ' μ'',
      IsQueryBoundP (caOuter ca enc pp x π) (fun t => ∃ p, A p ∧ t = Sum.inr p) b)
    (o : Option (CaPf TA TB 𝔽 Pi q n h ℓ μ' μ'')) :
    IsQueryBoundP (caOuterO ca enc pp x o) (fun t => ∃ p, A p ∧ t = Sum.inr p) b := by
  cases o with
  | none => exact isQueryBoundP_pure _ _ _
  | some π => exact hb π

omit [DecidableEq X] [SampleableType Y] in
open Classical in
/-- **The experiment's queries of a kind** `A` of outer points: at most `Q` from `𝒫*` and `b`
from the outer checks; LNP22's verifier and the extractor make none. -/
theorem qb_caExp (hoff : ∀ pp st π, Avoids (cp.verify pp st π) (Set.range enc))
    (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF)
    (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'') (Q : ℕ)
    (hQ : ∀ pp, IsQueryBoundP (P pp) IsHQuery Q) (pp : CaPP q h d m n κA r s k n' nη)
    (A : X → Prop) (hA : ∀ p, A p → p ∈ Set.range enc) (b : ℕ)
    (hb : ∀ (x : CALLA.Stmt (Fin h → ZMod q)) (π : CaPf TA TB 𝔽 Pi q n h ℓ μ' μ''),
      IsQueryBoundP (caOuter ca enc pp x π) (fun t => ∃ p, A p ∧ t = Sum.inr p) b) :
    IsQueryBoundP (caExp ca cp enc E P pp) (fun t => ∃ p, A p ∧ t = Sum.inr p) (Q + b) := by
  classical
  unfold caExp
  have hP : IsQueryBoundP (withLog (P pp)) (fun t => ∃ p, A p ∧ t = Sum.inr p) Q := by
    rw [qb_withLog]
    refine IsQueryBoundP.of_imp (fun t ht => ?_) (hQ pp)
    obtain ⟨p, -, rfl⟩ := ht
    rfl
  refine (isQueryBoundP_bind hP fun a _ => isQueryBoundP_bind (n := 0) ?_ fun _ _ =>
    isQueryBoundP_bind (qb_caOuterO ca enc pp _ A b (hb _) _) fun _ _ =>
      isQueryBoundP_bind (qb_liftComp _ _) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by simp)
  have hh := hoff pp (ca.caLSt pp a.1.1 a.1.2) (caPi a.1.2)
  unfold Avoids at hh
  refine IsQueryBoundP.of_imp (fun t ht => ?_) hh
  obtain ⟨p, hp, rfl⟩ := ht
  exact ⟨p, hA p hp, rfl⟩

/-! ### Accepted runs -/

omit [Inhabited TA] [Inhabited TB] [Inhabited Pi] in
/-- **Accepted outer checks**: the statement has `n` entries, the cache holds the early, challenge
and round answers that the proof carries, and the sum-check and the final check pass. -/
theorem caOuter_accept (pp : CaPP q h d m n κA r s k n' nη) (x : CALLA.Stmt (Fin h → ZMod q))
    (π : CaPf TA TB 𝔽 Pi q n h ℓ μ' μ'') (c₀ : (hSpec X Y).QueryCache)
    (z : Bool × (hSpec X Y).QueryCache) (hz : z ∈ support ((runRO (caOuter ca enc pp x π)).run c₀))
    (h1 : z.1 = true) :
    c₀ ≤ z.2 ∧ x.length = n ∧
      (∃ y, z.2 (enc (x, π.tA, none)) = some y ∧ ca.pre y = π.pre) ∧
      (∃ y, z.2 (enc (x, π.tA, some (π.pre, π.tB, π.σG, none))) = some y ∧ ca.lk y = π.ch) ∧
      (∀ i, ∃ y, z.2 (enc (x, π.tA, some (π.pre, π.tB, π.σG, some (π.ch, pfx π.sc π.ζ i)))) =
        some y ∧ ca.ζ y = π.ζ i) ∧
      ca.acc pp x π.pre π.σG π.ch π.sc π.ζ π.v π.vη π.g := by
  classical
  unfold caOuter at hz
  obtain ⟨a, ha, hz⟩ := mem_support_runRO_bind hz
  obtain ⟨a', ha', hz⟩ := mem_support_runRO_bind hz
  obtain ⟨b, hb, hz⟩ := mem_support_runRO_bind hz
  simp only [runRO_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  obtain ⟨ha1, ha2⟩ := hashQ_cached ha
  obtain ⟨ha1', ha2'⟩ := hashQ_cached ha'
  obtain ⟨hb1, hb2⟩ := askAll_support _ (μ' + μ'') a'.2 b hb
  simp only [decide_eq_true_eq] at h1
  obtain ⟨hx, hpre, hlk, hζ, hacc⟩ := h1
  refine ⟨ha2.trans (ha2'.trans hb1), hx, ⟨a.1, QueryCache.le_def.mp (ha2'.trans hb1) ha1, hpre⟩,
    ⟨a'.1, QueryCache.le_def.mp hb1 ha1', hlk⟩, fun i => ?_, hacc⟩
  obtain ⟨y, hy1, hy2⟩ := hb2 i i.isLt
  refine ⟨y, hy2, ?_⟩
  have := hζ i
  rw [hy1] at this
  simpa using this

/-- **An accepted run of the experiment** carries a proof, and its final cache holds the answers
that the proof carries; the sum-check and the final check pass. -/
theorem caExp_accept (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF)
    (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'')
    (pp : CaPP q h d m n κA r s k n' nη) (rr : FS.HRun X Y (CaOut TA TB 𝔽 Pi Wit' q h n ℓ μ' μ''))
    (hr : rr ∈ support (FS.runH (caExp ca cp enc E P pp) ∅ [])) (hb : rr.1.2.2.2.1 = true) :
    ∃ π, rr.1.2.1 = some π ∧ rr.1.1.length = n ∧
      (∃ y, rr.2.1 (enc (rr.1.1, π.tA, none)) = some y ∧ ca.pre y = π.pre) ∧
      (∃ y, rr.2.1 (enc (rr.1.1, π.tA, some (π.pre, π.tB, π.σG, none))) = some y ∧
        ca.lk y = π.ch) ∧
      (∀ i, ∃ y, rr.2.1 (enc (rr.1.1, π.tA, some (π.pre, π.tB, π.σG,
        some (π.ch, pfx π.sc π.ζ i)))) = some y ∧ ca.ζ y = π.ζ i) ∧
      ca.acc pp rr.1.1 π.pre π.σG π.ch π.sc π.ζ π.v π.vη π.g := by
  have hr' : (rr.1, rr.2.1) ∈ support ((runRO (caExp ca cp enc E P pp)).run ∅) := by
    rw [← mem_support_iff_of_evalDist_eq (FS.runH_fst _ ∅ []), support_map]
    exact ⟨rr, hr, rfl⟩
  unfold caExp at hr'
  obtain ⟨a, -, hr'⟩ := mem_support_runRO_bind hr'
  obtain ⟨b, -, hr'⟩ := mem_support_runRO_bind hr'
  obtain ⟨c, hc, hr'⟩ := mem_support_runRO_bind hr'
  obtain ⟨e, he, hr'⟩ := mem_support_runRO_bind hr'
  simp only [runRO_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr'
  rw [runRO_liftComp, support_map] at he
  obtain ⟨w, -, rfl⟩ := he
  rcases rr with ⟨⟨x, o, ok, bb, w'⟩, cache, hist⟩
  simp only [Prod.mk.injEq] at hr'
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ := hr'
  dsimp only at hb ⊢
  rcases ho : a.1.1.2 with _ | π
  · rw [ho] at hc
    simp only [caOuterO, Option.elim, runRO_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hc
    rw [hc] at hb
    exact absurd hb (by simp)
  · rw [ho] at hc
    obtain ⟨-, h1, h2, h3, h4, h5⟩ := caOuter_accept ca enc pp _ π _ c hc hb
    exact ⟨π, rfl, h1, h2, h3, h4, h5⟩

/-! ### The games -/

open Classical in
/-- **The CA argument's knowledge-soundness game is the experiment.** -/
theorem ksGameT_caArg [SampleableType (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))]
    (setup : ProbComp (CaPP q h d m n κA r s k n' nη)) (ν T : ℕ)
    (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF)
    (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'') :
    𝒟[ksGameT setup (caArg ca cp enc ν T) (caExt ca cp E) P] =
      𝒟[setup >>= fun pp =>
        (fun o : CaOut TA TB 𝔽 Pi Wit' q h n ℓ μ' μ'' =>
          o.2.2.2.1 && o.2.2.1 && !decide ((caArg ca cp enc ν T).R pp o.1
            (decodeCA n m ℓ (L / ℓ) (cp.openA o.2.2.2.2)))) <$>
          (runRO (caExp ca cp enc E P pp)).run' ∅] := by
  rw [ksGameT, game, StateT.run'_eq, StateT.run_bind]
  rw [show StateT.run (liftM setup : RO X Y (CaPP q h d m n κA r s k n' nη)) ∅ =
    setup >>= fun pp => pure (pp, ∅) from rfl]
  simp only [bind_assoc, pure_bind, map_bind, StateT.run_bind]
  rw [evalDist_bind, evalDist_bind]
  congr 1; funext pp
  simp only [caExp, caArg, caVerify, caExt, runRO_bind, StateT.run'_eq, StateT.run_bind, map_bind,
    bind_assoc]
  simp only [runRO_pure, StateT.run_pure, runRO_liftComp, StateT.run_monadLift, pure_bind,
    map_pure, bind_map_left, liftM]
  simp only [monadLift_self, bind_assoc, bind_map_left, pure_bind]

open Classical in
/-- **LNP22's knowledge-soundness game for the inner prover is the inner experiment.** -/
theorem ksGame_caInner (setup : ProbComp (CaPP q h d m n κA r s k n' nη))
    (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF)
    (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'') :
    𝒟[ksGame setup cp.toKS E (caInner ca P)] =
      𝒟[setup >>= fun pp => (fun o : CALLA.Stmt (Fin h → ZMod q) ×
        Option (CaPf TA TB 𝔽 Pi q n h ℓ μ' μ'') × Bool × Wit' =>
          o.2.2.1 && !decide (cp.R pp (ca.caLSt pp o.1 o.2.1) o.2.2.2)) <$>
        (runRO (caInnerExp ca cp E P pp)).run' ∅] := by
  rw [ksGame, game, StateT.run'_eq, StateT.run_bind]
  rw [show StateT.run (liftM setup : RO X Y (CaPP q h d m n κA r s k n' nη)) ∅ =
    setup >>= fun pp => pure (pp, ∅) from rfl]
  simp only [bind_assoc, pure_bind, map_bind, StateT.run_bind]
  rw [evalDist_bind, evalDist_bind]
  congr 1; funext pp
  simp only [caInnerExp, caInner, withLog_map, CPArg.toKS, runRO_bind, StateT.run'_eq,
    StateT.run_bind, map_bind]
  simp only [runRO_map, StateT.run_map, bind_map_left]
  simp only [runRO_pure, StateT.run_pure, runRO_liftComp, StateT.run_monadLift,
    map_pure, bind_map_left, liftM]
  simp only [monadLift_self, bind_assoc, pure_bind]
  congr! 1

/-- **The outer checks drop out of LNP22's event** (`app:ca-security`, event 1). -/
theorem probEvent_caExp_inner (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF)
    (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'')
    (pp : CaPP q h d m n κA r s k n' nη) :
    Pr[fun o => o.2.2.1 = true ∧ ¬ cp.R pp (ca.caLSt pp o.1 o.2.1) o.2.2.2.2 |
      (runRO (caExp ca cp enc E P pp)).run' ∅] =
    Pr[fun o => o.2.2.1 = true ∧ ¬ cp.R pp (ca.caLSt pp o.1 o.2.1) o.2.2.2 |
      (runRO (caInnerExp ca cp E P pp)).run' ∅] := by
  simp only [caExp, caInnerExp, runRO_bind, StateT.run'_eq, StateT.run_bind, map_bind, runRO_pure,
    StateT.run_pure, runRO_liftComp, bind_map_left, map_pure]
  rw [probEvent_bind_eq_tsum, probEvent_bind_eq_tsum]
  refine tsum_congr fun a => congrArg _ ?_
  rw [probEvent_bind_eq_tsum, probEvent_bind_eq_tsum]
  refine tsum_congr fun b => congrArg _ ?_
  exact probEvent_bind_drop _ _ _ _ _ _ fun _ _ => Iff.rfl

/-- **The knowledge error, as runs of the experiment.** -/
theorem ksAdvT_caArg [SampleableType (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))]
    (setup : ProbComp (CaPP q h d m n κA r s k n' nη)) (ν T : ℕ)
    (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF)
    (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'') :
    ksAdvT setup (caArg ca cp enc ν T) (caExt ca cp E) P =
      ∑' pp, Pr[= pp | setup] *
        Pr[fun rr => CaFail (L := L) cp ν pp rr.1 | FS.runH (caExp ca cp enc E P pp) ∅ []] := by
  classical
  unfold ksAdvT
  rw [probOutput_def, ksGameT_caArg, ← probOutput_def, probOutput_bind_eq_tsum]
  refine tsum_congr fun pp => congrArg _ ?_
  rw [← probEvent_eq_eq_probOutput, probEvent_map, ← probEvent_runRO_runH]
  congr 1
  funext o
  simp [CaFail, caArg, and_assoc]
  tauto

/-- **LNP22's knowledge error for the inner prover, as runs of the experiment.** -/
theorem ksAdv_caInner (setup : ProbComp (CaPP q h d m n κA r s k n' nη))
    (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF)
    (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'') :
    cp.ksAdv setup E (caInner ca P) =
      ∑' pp, Pr[= pp | setup] * Pr[fun rr => rr.1.2.2.1 = true ∧
        ¬ cp.R pp (ca.caLSt pp rr.1.1 rr.1.2.1) rr.1.2.2.2.2 |
          FS.runH (caExp ca cp enc E P pp) ∅ []] := by
  classical
  unfold CPArg.ksAdv CALLA.ksAdv
  rw [probOutput_def, ksGame_caInner, ← probOutput_def, probOutput_bind_eq_tsum]
  refine tsum_congr fun pp => congrArg _ ?_
  rw [← probEvent_eq_eq_probOutput, probEvent_map, ← probEvent_runRO_runH (caExp ca cp enc E P pp)
    (fun o => o.2.2.1 = true ∧ ¬ cp.R pp (ca.caLSt pp o.1 o.2.1) o.2.2.2.2),
    probEvent_caExp_inner]
  congr 1
  funext o
  simp

/-! ### `x̄*`, `o*` and the bad answers -/

/-- **`x̄*` for a query** (`app:ca-security`): the most likely limbs at the first query, up to the
`j`-th, that contains `t_A`, read off the `j`-th context `c`. -/
noncomputable def caStarA (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF)
    (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'')
    (pp : CaPP q h d m n κA r s k n' nη) (j : ℕ)
    (c : FS.Ctx X Y (CaOut TA TB 𝔽 Pi Wit' q h n ℓ μ' μ'')) (tA : TA) :
    Fin (mWCA n m d) → Rq q d :=
  FS.starO (caOutA ca cp enc E P pp)
    (FS.ctxFirst (caExp ca cp enc E P pp) (caPtA enc (some tA)) j c).1
    (FS.ctxFirst (caExp ca cp enc E P pp) (caPtA enc (some tA)) j c).2

/-- **`o*` for a query**: the most likely opening at the first query, up to the `j`-th, that
contains `(t_A, t_B)`, read off the `j`-th context `c`. -/
noncomputable def caStarAB (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF)
    (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'')
    (pp : CaPP q h d m n κA r s k n' nη) (j : ℕ)
    (c : FS.Ctx X Y (CaOut TA TB 𝔽 Pi Wit' q h n ℓ μ' μ'')) (tA : TA) (tB : TB) :
    CaOpen q d n m n' nη :=
  FS.starO (caOutAB ca cp enc E P pp)
    (FS.ctxFirst (caExp ca cp enc E P pp) (caPtAB enc (some (tA, tB))) j c).1
    (FS.ctxFirst (caExp ca cp enc E P pp) (caPtAB enc (some (tA, tB))) j c).2

/-- **The bad answers at an early query** `enc (x, t_A, none)`: `(θ, τ, ψ)` in the separation event
for the limbs `x̄*` of `t_A` (`lemma:ca-separation`). -/
def caEarlyBad (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF)
    (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'')
    (pp : CaPP q h d m n κA r s k n' nη) (j : ℕ)
    (c : FS.Ctx X Y (CaOut TA TB 𝔽 Pi Wit' q h n ℓ μ' μ'')) : Set Y :=
  {y | ∃ a, enc a = c.pt ∧ a.2.2 = none ∧
    SepBad (caDataL n a.1 (decodeCA n m ℓ (L / ℓ) (caStarA ca cp enc E P pp j c a.2.1)))
      (ca.pre y).2.2 (ca.pre y).1 (ca.pre y).2.1}

/-- **The bad answers at a challenge query**: the challenge bad for `o*` of `(t_A, t_B)`. -/
def caChBad (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF)
    (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'')
    (pp : CaPP q h d m n κA r s k n' nη) (j : ℕ)
    (c : FS.Ctx X Y (CaOut TA TB 𝔽 Pi Wit' q h n ℓ μ' μ'')) : Set Y :=
  {y | ∃ a pr tB σG, enc a = c.pt ∧ a.2.2 = some (pr, tB, σG, none) ∧
    ca.chBadO pp a.1 (caStarAB ca cp enc E P pp j c a.2.1 tB) pr σG (ca.lk y)}

/-- **The bad answers at a round query**: round `i` bad for `o*` of `(t_A, t_B)`, `(θ, τ, ψ)` and
the challenge. -/
def caRdBad (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF)
    (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'')
    (pp : CaPP q h d m n κA r s k n' nη) (j : ℕ)
    (c : FS.Ctx X Y (CaOut TA TB 𝔽 Pi Wit' q h n ℓ μ' μ'')) : Set Y :=
  {y | ∃ a pr tB σG ch i sc ζ, enc a = c.pt ∧
    a.2.2 = some (pr, tB, σG, some (ch, pfx sc ζ i)) ∧
    roundBadAt (ca.qO pp a.1 (caStarAB ca cp enc E P pp j c a.2.1 tB) pr ch) (polyOf (sc i)) ζ i
      (ca.ζ y)}

/-- **The adversary against the binding of `t_A`** (`app:ca-security`, event 2): `Setup` from the
matrix (`S`), the rerun adversary of `lemma:sc-unique` at the first query with `t_A`, and the
solution `sol` of the two witnesses. -/
noncomputable def caBindA (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF)
    (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'') {Mat ι : Type}
    (S : Mat → ProbComp (CaPP q h d m n κA r s k n' nη))
    (sol : CaPP q h d m n κA r s k n' nη → Wit' → Wit' → Option (ι → Rq q d)) (Mt : Mat) :
    PMF (Option (ι → Rq q d)) :=
  (FS.lawP (S Mt)).bind fun pp =>
    (FS.rerunAdv (caExp ca cp enc E P pp) (caOutA ca cp enc E P pp)).map fun z =>
      z.bind fun rr => sol pp rr.1.1.2.2.2.2 rr.2.1.2.2.2.2

/-- **The adversary against the binding of `cm`**: as `caBindA`, at the first query with
`(t_A, t_B)`. -/
noncomputable def caBindAB (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF)
    (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'') {Mat ι : Type}
    (S : Mat → ProbComp (CaPP q h d m n κA r s k n' nη))
    (sol : CaPP q h d m n κA r s k n' nη → Wit' → Wit' → Option (ι → Rq q d)) (Mt : Mat) :
    PMF (Option (ι → Rq q d)) :=
  (FS.lawP (S Mt)).bind fun pp =>
    (FS.rerunAdv (caExp ca cp enc E P pp) (caOutAB ca cp enc E P pp)).map fun z =>
      z.bind fun rr => sol pp rr.1.1.2.2.2.2 rr.2.1.2.2.2.2

end Defs

section Thm

variable {q d : ℕ} [NeZero d] [Fact q.Prime] {h : ℕ} {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽]
  [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽] [Fintype Y] [Nonempty Y]
  {n m L ℓ μ' μ'' κ n' nη kF κA r s k : ℕ} {Wit' TA TB Pi Tape S₁ S₂ : Type}
  [Inhabited TA] [Inhabited TB] [Inhabited Pi]
  (ca : CaParams Y 𝔽 q d n m L ℓ h μ' μ'' κ n' nη kF)
  (cp : CaCP q d n m h κA r s k n' nη kF Wit' TA TB Pi X Y Tape S₁ S₂)
  (enc : CaIn (CALLA.Stmt (Fin h → ZMod q)) TA TB 𝔽 (CAPre 𝔽 (256 / ℓ)) (CaCh 𝔽 n h μ' μ'')
    (μ' + μ'') (DCA q ℓ) → X)

/-! ### The bad answers are unlikely (`lemma:ca-bad` (i)) -/

/-- **An early answer is bad with probability at most `(2n + L' − 3)/#𝔽`** (`lemma:ca-separation`),
whatever the context: the input fixes the statement and `t_A`, so the limbs `x̄*`. -/
theorem prob_caEarlyBad_le (henc : Function.Injective enc)
    (hpre : (PMF.uniformOfFintype Y).map ca.pre = preP 𝔽 (256 / ℓ))
    (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF)
    (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'')
    (pp : CaPP q h d m n κA r s k n' nη) (j : ℕ)
    (c : FS.Ctx X Y (CaOut TA TB 𝔽 Pi Wit' q h n ℓ μ' μ'')) :
    Pr[fun y => y ∈ caEarlyBad ca cp enc E P pp j c | ($ᵗ Y : ProbComp Y)] ≤
      ((2 * n + L / ℓ - 3 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 := by
  by_cases hh : ∃ a, enc a = c.pt
  · obtain ⟨a₀, ha₀⟩ := hh
    set D := caDataL n a₀.1 (decodeCA n m ℓ (L / ℓ) (caStarA ca cp enc E P pp j c a₀.2.1))
    calc _ ≤ Pr[fun y => SepBad D (ca.pre y).2.2 (ca.pre y).1 (ca.pre y).2.1 |
          ($ᵗ Y : ProbComp Y)] :=
          probEvent_mono fun y _ hy => by
            obtain ⟨a, ha, -, hb⟩ := hy
            obtain rfl := henc (ha.trans ha₀.symm)
            exact hb
      _ = _ := probEvent_uniform_map ca.pre _ hpre (fun pr => SepBad D pr.2.2 pr.1 pr.2.1)
      _ ≤ _ := prob_sepBad_le D
  · refine le_trans (le_of_eq (probEvent_eq_zero fun y _ hy => ?_)) zero_le
    obtain ⟨a, ha, -⟩ := hy
    exact hh ⟨a, ha⟩

/-- **A challenge answer is bad with probability at most
`1/#𝔽 + μ/#𝔽 + 1/(#𝔽 − 1) + (μ' + 1)/#𝔽`** (`lemma:ca-bad` (i)), whatever the context: the input
fixes the statement, `(t_A, t_B)`, `(θ, τ, ψ)` and `σ_G`, so `o*`. -/
theorem prob_caChBadY_le (henc : Function.Injective enc) (h2 : (2 : 𝔽) ≠ 0)
    (hlkU : (PMF.uniformOfFintype Y).map ca.lk = PMF.uniformOfFintype (CaCh 𝔽 n h μ' μ''))
    (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF)
    (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'')
    (pp : CaPP q h d m n κA r s k n' nη) (j : ℕ)
    (c : FS.Ctx X Y (CaOut TA TB 𝔽 Pi Wit' q h n ℓ μ' μ'')) :
    Pr[fun y => y ∈ caChBad ca cp enc E P pp j c | ($ᵗ Y : ProbComp Y)] ≤
      1 / Fintype.card 𝔽 + ((μ' + μ'' : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 +
        1 / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞) + ((μ' + 1 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 := by
  by_cases hh : ∃ a pr tB σG, enc a = c.pt ∧ a.2.2 = some (pr, tB, σG, none)
  · obtain ⟨a₀, pr₀, tB₀, σG₀, ha₀, hs₀⟩ := hh
    calc _ ≤ Pr[fun y => ca.chBadO pp a₀.1 (caStarAB ca cp enc E P pp j c a₀.2.1 tB₀) pr₀ σG₀
          (ca.lk y) | ($ᵗ Y : ProbComp Y)] :=
          probEvent_mono fun y _ hy => by
            obtain ⟨a, pr, tB, σG, ha, hs, hb⟩ := hy
            obtain rfl := henc (ha.trans ha₀.symm)
            rw [hs₀] at hs
            simp only [Option.some.injEq, Prod.mk.injEq, and_true] at hs
            obtain ⟨rfl, rfl, rfl⟩ := hs
            exact hb
      _ = _ := probEvent_uniform_map ca.lk _ (hlkU.trans caChP_eq.symm)
          (fun l => ca.chBadO pp a₀.1 (caStarAB ca cp enc E P pp j c a₀.2.1 tB₀) pr₀ σG₀ l)
      _ ≤ _ := prob_caChBad_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2
  · refine le_trans (le_of_eq (probEvent_eq_zero fun y _ hy => ?_)) zero_le
    obtain ⟨a, pr, tB, σG, ha, hs, -⟩ := hy
    exact hh ⟨a, pr, tB, σG, ha, hs⟩

/-- **A round answer is bad with probability at most `(#𝒯 + 2)/#𝔽`** (`lemma:ca-bad` (i)),
whatever the context: the input fixes the round, its polynomial, the earlier challenges,
`(θ, τ, ψ)` and the challenge. -/
theorem prob_caRdBad_le (henc : Function.Injective enc) (hℓd : ℓ ∣ d)
    (hζU : (PMF.uniformOfFintype Y).map ca.ζ = PMF.uniformOfFintype 𝔽)
    (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF)
    (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'')
    (pp : CaPP q h d m n κA r s k n' nη) (j : ℕ)
    (c : FS.Ctx X Y (CaOut TA TB 𝔽 Pi Wit' q h n ℓ μ' μ'')) :
    Pr[fun y => y ∈ caRdBad ca cp enc E P pp j c | ($ᵗ Y : ProbComp Y)] ≤
      ((DCA q ℓ : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 := by
  by_cases hh : ∃ a pr tB σG ch i sc ζ, enc a = c.pt ∧
      a.2.2 = some (pr, tB, σG, some (ch, pfx sc ζ i))
  · obtain ⟨a₀, pr₀, tB₀, σG₀, ch₀, i₀, sc₀, ζ₀, ha₀, hs₀⟩ := hh
    set g := ca.qO pp a₀.1 (caStarAB ca cp enc E P pp j c a₀.2.1 tB₀) pr₀ ch₀
    calc _ ≤ Pr[fun y => roundBadAt g (polyOf (sc₀ i₀)) ζ₀ i₀ (ca.ζ y) | ($ᵗ Y : ProbComp Y)] :=
          probEvent_mono fun y _ hy => by
            obtain ⟨a, pr, tB, σG, ch, i, sc, ζ, ha, hs, hb⟩ := hy
            obtain rfl := henc (ha.trans ha₀.symm)
            rw [hs₀] at hs
            simp only [Option.some.injEq, Prod.mk.injEq] at hs
            obtain ⟨rfl, rfl, rfl, rfl, hpf⟩ := hs
            obtain ⟨rfl, hsc, hζ⟩ := pfx_inj hpf.symm
            have hra : roundsAlong (honest g) ζ i = roundsAlong (honest g) ζ₀ i :=
              roundsAlong_congr _ _ _ _ hζ
            rw [roundBadAt, hra, hsc] at hb
            exact hb
      _ = _ := probEvent_uniform_map ca.ζ _ hζU (fun v => roundBadAt g (polyOf (sc₀ i₀)) ζ₀ i₀ v)
      _ ≤ _ := prob_eval_eq_le _ _ (natDegree_polyOf_le _)
          (natDegree_roundsAlong_le _ (fun i => degreeOf_Qca_le _ _ _ _ _ _ _ _ _ _ _ _ _ _
            (two_le_card_tab_caLU hℓd _ _) _ _ _ _ _ i) _ _)
  · refine le_trans (le_of_eq (probEvent_eq_zero fun y _ hy => ?_)) zero_le
    obtain ⟨a, pr, tB, σG, ch, i, sc, ζ, ha, hs, -⟩ := hy
    exact hh ⟨a, pr, tB, σG, ch, i, sc, ζ, ha, hs⟩

/-! ### Binding (`app:ca-security`, event 2) -/

omit [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽] [Fintype Y] [Nonempty Y] in
/-- **Two runs of the rerun adversary at `t_A` with different limbs break the binding of `t_A`.** -/
theorem caDiffA_le (henc : Function.Injective enc) {ι : Type} [Fintype ι] {κM : ℕ} (β : ℝ)
    (Mat : CaPP q h d m n κA r s k n' nη → Matrix (Fin κM) ι (Rq q d))
    (sol : CaPP q h d m n κA r s k n' nη → Wit' → Wit' → Option (ι → Rq q d))
    (hbindA : cp.BindingA sol fun pp u => LNP22.IsMSIS (negacyclic q d) β (Mat pp) u)
    (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF)
    (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'')
    (pp : CaPP q h d m n κA r s k n' nη) :
    (FS.rerunAdv (caExp ca cp enc E P pp) (caOutA ca cp enc E P pp)).toOuterMeasure
        (FS.DiffRuns (caOutA ca cp enc E P pp)) ≤
      ((FS.rerunAdv (caExp ca cp enc E P pp) (caOutA ca cp enc E P pp)).map fun z =>
        z.bind fun rr => sol pp rr.1.1.2.2.2.2 rr.2.1.2.2.2.2).toOuterMeasure
          {z | ∃ u, z = some u ∧ LNP22.IsMSIS (negacyclic q d) β (Mat pp) u} :=
  FS.rerunAdv_diff_le_of _ _ (caPtA enc) caKeyA (caPtA_key enc henc)
    (fun rr j o hh => (caOutA_eq_some ca cp enc E P pp rr j o hh).2.2.2.1) (fun o => o.2.2.2.2)
    (sol pp) _ fun rr rr' j o o' hr hr' hh hh' hne hk => by
      obtain ⟨-, hb, hR, -, rfl⟩ := caOutA_eq_some ca cp enc E P pp rr j o hh
      obtain ⟨-, hb', hR', -, rfl⟩ := caOutA_eq_some ca cp enc E P pp rr' j o' hh'
      obtain ⟨π, hπ, -⟩ := caExp_accept ca cp enc E P pp rr hr hb
      obtain ⟨π', hπ', -⟩ := caExp_accept ca cp enc E P pp rr' hr' hb'
      simp only [caKeyA, hπ, hπ', Option.map_some, Option.some.injEq] at hk
      rw [hπ] at hR
      rw [hπ'] at hR'
      have hR'' : cp.R pp (π.tA, π'.tB, ca.cx0 pp rr'.1.1 π'.ζ π'.v π'.g π'.vη) rr'.1.2.2.2.2 := by
        rw [hk]; exact hR'
      exact hbindA pp π.tA π.tB π'.tB _ _ _ _ hR hR'' hne

omit [Fintype 𝔽] [DecidableEq 𝔽] [SampleableType 𝔽] [Fintype Y] [Nonempty Y] in
/-- **Two runs of the rerun adversary at `(t_A, t_B)` with different openings break the binding
of `cm`.** -/
theorem caDiffAB_le (henc : Function.Injective enc) {ι : Type} [Fintype ι] {κM : ℕ} (β : ℝ)
    (Mat : CaPP q h d m n κA r s k n' nη → Matrix (Fin κM) ι (Rq q d))
    (sol : CaPP q h d m n κA r s k n' nη → Wit' → Wit' → Option (ι → Rq q d))
    (hbind : cp.Binding sol fun pp u => LNP22.IsMSIS (negacyclic q d) β (Mat pp) u)
    (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF)
    (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'')
    (pp : CaPP q h d m n κA r s k n' nη) :
    (FS.rerunAdv (caExp ca cp enc E P pp) (caOutAB ca cp enc E P pp)).toOuterMeasure
        (FS.DiffRuns (caOutAB ca cp enc E P pp)) ≤
      ((FS.rerunAdv (caExp ca cp enc E P pp) (caOutAB ca cp enc E P pp)).map fun z =>
        z.bind fun rr => sol pp rr.1.1.2.2.2.2 rr.2.1.2.2.2.2).toOuterMeasure
          {z | ∃ u, z = some u ∧ LNP22.IsMSIS (negacyclic q d) β (Mat pp) u} :=
  FS.rerunAdv_diff_le_of _ _ (caPtAB enc) caKeyAB (caPtAB_key enc henc)
    (fun rr j o hh => (caOutAB_eq_some ca cp enc E P pp rr j o hh).2.2.2.1) (fun o => o.2.2.2.2)
    (sol pp) _ fun rr rr' j o o' hr hr' hh hh' hne hk => by
      obtain ⟨-, hb, hR, -, rfl⟩ := caOutAB_eq_some ca cp enc E P pp rr j o hh
      obtain ⟨-, hb', hR', -, rfl⟩ := caOutAB_eq_some ca cp enc E P pp rr' j o' hh'
      obtain ⟨π, hπ, -⟩ := caExp_accept ca cp enc E P pp rr hr hb
      obtain ⟨π', hπ', -⟩ := caExp_accept ca cp enc E P pp rr' hr' hb'
      simp only [caKeyAB, hπ, hπ', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk
      rw [hπ] at hR
      rw [hπ'] at hR'
      have hR'' : cp.R pp (π.tA, π.tB, ca.cx0 pp rr'.1.1 π'.ζ π'.v π'.g π'.vη) rr'.1.2.2.2.2 := by
        rw [hk.1, hk.2]; exact hR'
      exact hbind pp π.tA π.tB _ _ _ _ hR hR'' hne

/-! ### The three events -/

open Classical in
/-- **The three events at fixed public parameters** (`app:ca-security`): the extractor fails on an
accepted proof only if LNP22's outcome is not valid, or the limbs are not `x̄*` of their first
query, or the opening is not `o*` of its first query, or some early, challenge or round answer is
bad for them. -/
theorem caFail_le {ν : ℕ} (Sh : CAShape n m (L / ℓ) (256 / ℓ) (d / ℓ) μ' μ'' κ) (hℓd : ℓ ∣ d)
    (hd : d ∣ 256) (hL : L ≤ d) (hν : n ≤ ν) (hL' : ca.hp.L = caLayout Sh) (h2 : (2 : 𝔽) ≠ 0)
    (γ : ℝ) (henc : Function.Injective enc)
    (hoff : ∀ pp st π, Avoids (cp.verify pp st π) (Set.range enc))
    (hRel : ∀ pp (c : CaLS TA TB q d n m κA r s k n' nη kF) w, cp.R pp c w →
      LNP22.Rel (negacyclic q d) γ c.2.2 (cp.openA w) (cp.openB w))
    (hpre : (PMF.uniformOfFintype Y).map ca.pre = preP 𝔽 (256 / ℓ))
    (hlkU : (PMF.uniformOfFintype Y).map ca.lk = PMF.uniformOfFintype (CaCh 𝔽 n h μ' μ''))
    (hζU : (PMF.uniformOfFintype Y).map ca.ζ = PMF.uniformOfFintype 𝔽)
    (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF)
    (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'')
    (Q : ℕ) (hQ : ∀ pp, IsQueryBoundP (P pp) IsHQuery Q) (pp : CaPP q h d m n κA r s k n' nη) :
    Pr[fun rr => CaFail (L := L) cp ν pp rr.1 | FS.runH (caExp ca cp enc E P pp) ∅ []] ≤
      Pr[fun rr => rr.1.2.2.1 = true ∧ ¬ cp.R pp (ca.caLSt pp rr.1.1 rr.1.2.1) rr.1.2.2.2.2 |
          FS.runH (caExp ca cp enc E P pp) ∅ []] +
        ((FS.rerunAdv (caExp ca cp enc E P pp) (caOutA ca cp enc E P pp)).toOuterMeasure
            (FS.DiffRuns (caOutA ca cp enc E P pp)) +
          ((FS.rerunAdv (caExp ca cp enc E P pp) (caOutAB ca cp enc E P pp)).toOuterMeasure
              (FS.DiffRuns (caOutAB ca cp enc E P pp)) +
            (((Q + 1 : ℕ) : ℝ≥0∞) * (((2 * n + L / ℓ - 3 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽) +
              (((Q + 1 : ℕ) : ℝ≥0∞) * (1 / Fintype.card 𝔽 +
                  ((μ' + μ'' : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 +
                  1 / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞) +
                  ((μ' + 1 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽) +
                ((Q + (μ' + μ'') : ℕ) : ℝ≥0∞) *
                  (((DCA q ℓ : ℕ) : ℝ≥0∞) / Fintype.card 𝔽))))) := by
  set oa := caExp ca cp enc E P pp
  set outA := caOutA ca cp enc E P pp
  set outB := caOutAB ca cp enc E P pp
  have core : ∀ rr ∈ support (FS.runH oa ∅ []), CaFail (L := L) cp ν pp rr.1 →
      (rr.1.2.2.1 = true ∧ ¬ cp.R pp (ca.caLSt pp rr.1.1 rr.1.2.1) rr.1.2.2.2.2) ∨
      ((∃ j o c y, outA rr = some (j, o) ∧ FS.replayN j rr.2.2 oa ∅ [] = some (c, y) ∧
          o ≠ FS.starO outA j c) ∨
        ((∃ j o c y, outB rr = some (j, o) ∧ FS.replayN j rr.2.2 oa ∅ [] = some (c, y) ∧
            o ≠ FS.starO outB j c) ∨
          ((∃ j c y, FS.replayN j rr.2.2 oa ∅ [] = some (c, y) ∧
              y ∈ caEarlyBad ca cp enc E P pp j c) ∨
            ((∃ j c y, FS.replayN j rr.2.2 oa ∅ [] = some (c, y) ∧
                y ∈ caChBad ca cp enc E P pp j c) ∨
              (∃ j c y, FS.replayN j rr.2.2 oa ∅ [] = some (c, y) ∧
                y ∈ caRdBad ca cp enc E P pp j c))))) := by
    rintro ⟨⟨x, o, ok, b, w⟩, cache, hist⟩ hr ⟨hb, hok, hnot⟩
    dsimp only at hb hok hnot ⊢
    by_cases hR : cp.R pp (ca.caLSt pp x o) w
    swap
    · exact Or.inl ⟨hok, hR⟩
    refine Or.inr ?_
    obtain ⟨π, rfl, hx, ⟨yp, hyp, hpr⟩, ⟨yc, hyc, hlk⟩, hrounds, hacc⟩ :=
      caExp_accept ca cp enc E P pp _ hr hb
    dsimp only at hx hyp hpr hyc hlk hrounds hacc
    -- the first query with `t_A`
    obtain ⟨je, ce, hce, hrese, hpte, hrepe⟩ := FS.fresh_ctx oa _ hr _ yp hyp
    have hAe : caPtA enc (some π.tA) ce.pt := ⟨π.tA, (x, π.tA, none), rfl, hpte.symm, rfl⟩
    obtain ⟨jA, cA, yA, hfirstA, hrepA, -⟩ :=
      FS.ctxFirst_eq oa (caPtA enc (some π.tA)) je ce hce yp _ hrese hAe
    have houtA : outA ((x, some π, ok, b, w), cache, hist) = some (jA, cp.openA w) := by
      show caOutA ca cp enc E P pp _ = _
      unfold caOutA
      rw [if_pos ⟨hok, hb, hR⟩]
      simp only
      rw [show caKeyA (x, some π, ok, b, w) = some π.tA from rfl, hfirstA]
      rfl
    by_cases hstA : cp.openA w = FS.starO outA jA cA
    swap
    · exact Or.inl ⟨jA, cp.openA w, cA, yA, houtA, hrepA, hstA⟩
    refine Or.inr ?_
    -- the first query with `(t_A, t_B)`
    obtain ⟨jc, cc, hcc, hresc, hptc, hrepc⟩ := FS.fresh_ctx oa _ hr _ yc hyc
    have hAc : caPtAB enc (some (π.tA, π.tB)) cc.pt :=
      ⟨π.tA, π.tB, (x, π.tA, some (π.pre, π.tB, π.σG, none)), π.pre, π.σG, none, rfl, hptc.symm,
        rfl, rfl⟩
    obtain ⟨jB, cB, yB, hfirstB, hrepB, -⟩ :=
      FS.ctxFirst_eq oa (caPtAB enc (some (π.tA, π.tB))) jc cc hcc yc _ hresc hAc
    have houtB : outB ((x, some π, ok, b, w), cache, hist) =
        some (jB, (cp.openA w, cp.openB w)) := by
      show caOutAB ca cp enc E P pp _ = _
      unfold caOutAB
      rw [if_pos ⟨hok, hb, hR⟩]
      simp only
      rw [show caKeyAB (x, some π, ok, b, w) = some (π.tA, π.tB) from rfl, hfirstB]
      rfl
    by_cases hstB : (cp.openA w, cp.openB w) = FS.starO outB jB cB
    swap
    · exact Or.inl ⟨jB, (cp.openA w, cp.openB w), cB, yB, houtB, hrepB, hstB⟩
    refine Or.inr ?_
    -- `x̄*` and `o*` read off any query of the proof are the first queries'
    have hstarA : ∀ j c y, Sum.inr c ∈ support (FS.upTo j oa ∅ []) →
        ((x, some π, ok, b, w), cache, hist) ∈ support (FS.resume c y) →
        caPtA enc (some π.tA) c.pt → caStarA ca cp enc E P pp j c π.tA = cp.openA w :=
      fun j c y hc hres hA =>
        (FS.starO_ctxFirst oa outA _ _ hfirstA hrepA j c y hc hres hA).trans hstA.symm
    have hstarB : ∀ j c y, Sum.inr c ∈ support (FS.upTo j oa ∅ []) →
        ((x, some π, ok, b, w), cache, hist) ∈ support (FS.resume c y) →
        caPtAB enc (some (π.tA, π.tB)) c.pt →
          caStarAB ca cp enc E P pp j c π.tA π.tB = (cp.openA w, cp.openB w) :=
      fun j c y hc hres hA =>
        (FS.starO_ctxFirst oa outB _ _ hfirstB hrepB j c y hc hres hA).trans hstB.symm
    have hrel : LNP22.Rel (negacyclic q d) γ (ca.cx0 pp x π.ζ π.v π.g π.vη)
        (cp.openA w, cp.openB w).1 (cp.openA w, cp.openB w).2 :=
      hRel pp (ca.caLSt pp x (some π)) w hR
    have hnot' : ¬ RCALU ν L m ℓ pp x (decodeCA n m ℓ (L / ℓ) (cp.openA w, cp.openB w).1) :=
      fun h' => hnot ⟨hx, h'⟩
    rcases ca.bad_of_extract Sh hℓd hd hL hν hL' γ pp x hx π (cp.openA w, cp.openB w) hrel hacc
        hnot' with hs | hc | ⟨i, hi⟩
    · refine Or.inl ⟨je, ce, yp, hrepe, (x, π.tA, none), hpte.symm, rfl, ?_⟩
      show SepBad (caDataL n x (decodeCA n m ℓ (L / ℓ) (caStarA ca cp enc E P pp je ce π.tA)))
        (ca.pre yp).2.2 (ca.pre yp).1 (ca.pre yp).2.1
      rw [hstarA je ce yp hce hrese hAe, hpr]
      exact hs
    · refine Or.inr (Or.inl ⟨jc, cc, yc, hrepc, (x, π.tA, some (π.pre, π.tB, π.σG, none)), π.pre,
        π.tB, π.σG, hptc.symm, rfl, ?_⟩)
      show ca.chBadO pp x (caStarAB ca cp enc E P pp jc cc π.tA π.tB) π.pre π.σG (ca.lk yc)
      rw [hstarB jc cc yc hcc hresc hAc, hlk]
      exact hc
    · obtain ⟨yi, hyi, hζi⟩ := hrounds i
      obtain ⟨ji, ci, hci, hresi, hpti, hrepi⟩ := FS.fresh_ctx oa _ hr _ yi hyi
      have hAi : caPtAB enc (some (π.tA, π.tB)) ci.pt :=
        ⟨π.tA, π.tB, (x, π.tA, some (π.pre, π.tB, π.σG, some (π.ch, pfx π.sc π.ζ i))), π.pre, π.σG,
          some (π.ch, pfx π.sc π.ζ i), rfl, hpti.symm, rfl, rfl⟩
      refine Or.inr (Or.inr ⟨ji, ci, yi, hrepi,
        (x, π.tA, some (π.pre, π.tB, π.σG, some (π.ch, pfx π.sc π.ζ i))), π.pre, π.tB, π.σG, π.ch,
        i, π.sc, π.ζ, hpti.symm, rfl, ?_⟩)
      show roundBadAt (ca.qO pp x (caStarAB ca cp enc E P pp ji ci π.tA π.tB) π.pre π.ch)
        (polyOf (π.sc i)) π.ζ i (ca.ζ yi)
      rw [hstarB ji ci yi hci hresi hAi, hζi]
      exact hi
  calc _ ≤ Pr[fun rr => (rr.1.2.2.1 = true ∧ ¬ cp.R pp (ca.caLSt pp rr.1.1 rr.1.2.1)
          rr.1.2.2.2.2) ∨
        ((∃ j o c y, outA rr = some (j, o) ∧ FS.replayN j rr.2.2 oa ∅ [] = some (c, y) ∧
            o ≠ FS.starO outA j c) ∨
          ((∃ j o c y, outB rr = some (j, o) ∧ FS.replayN j rr.2.2 oa ∅ [] = some (c, y) ∧
              o ≠ FS.starO outB j c) ∨
            ((∃ j c y, FS.replayN j rr.2.2 oa ∅ [] = some (c, y) ∧
                y ∈ caEarlyBad ca cp enc E P pp j c) ∨
              ((∃ j c y, FS.replayN j rr.2.2 oa ∅ [] = some (c, y) ∧
                  y ∈ caChBad ca cp enc E P pp j c) ∨
                (∃ j c y, FS.replayN j rr.2.2 oa ∅ [] = some (c, y) ∧
                  y ∈ caRdBad ca cp enc E P pp j c))))) | FS.runH oa ∅ []] :=
        probEvent_mono fun rr hr hF => core rr hr hF
    _ ≤ _ := by
        refine (probEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
        refine (probEvent_or_le _ _ _).trans (add_le_add (FS.sc_unique_all oa outA) ?_)
        refine (probEvent_or_le _ _ _).trans (add_le_add (FS.sc_unique_all oa outB) ?_)
        refine (probEvent_or_le _ _ _).trans (add_le_add ?_ ?_)
        · refine FS.probEvent_hit_le_pred oa ∅ (caEaPt enc) (Q + 1)
            ((qb_caExp ca cp enc hoff E P Q hQ pp _ (fun p ⟨a, ha, _⟩ => ⟨a, ha⟩) 1
              (qb_caOuter_ea ca enc henc pp)).mono le_rfl) _ _ (fun j c hc => ?_)
            (fun j c _ => prob_caEarlyBad_le ca cp enc henc hpre E P pp j c)
          refine Set.eq_empty_of_forall_notMem fun y hy => hc ?_
          obtain ⟨a, ha, hn, -⟩ := hy
          exact ⟨a, ha, hn⟩
        refine (probEvent_or_le _ _ _).trans (add_le_add ?_ ?_)
        · refine FS.probEvent_hit_le_pred oa ∅ (caChPt enc) (Q + 1)
            ((qb_caExp ca cp enc hoff E P Q hQ pp _ (fun p ⟨a, _, _, _, ha, _⟩ => ⟨a, ha⟩) 1
              (qb_caOuter_ch ca enc henc pp)).mono le_rfl) _ _ (fun j c hc => ?_)
            (fun j c _ => prob_caChBadY_le ca cp enc henc h2 hlkU E P pp j c)
          refine Set.eq_empty_of_forall_notMem fun y hy => hc ?_
          obtain ⟨a, pr, tB, σG, ha, hs, -⟩ := hy
          exact ⟨a, pr, tB, σG, ha, hs⟩
        · refine FS.probEvent_hit_le_pred oa ∅ (caRdPt enc) (Q + (μ' + μ''))
            ((qb_caExp ca cp enc hoff E P Q hQ pp _ (fun p ⟨a, _, _, _, _, _, ha, _⟩ => ⟨a, ha⟩)
              (μ' + μ'') (qb_caOuter_rd ca enc henc pp)).mono le_rfl) _ _ (fun j c hc => ?_)
            (fun j c _ => prob_caRdBad_le ca cp enc henc hℓd hζU E P pp j c)
          refine Set.eq_empty_of_forall_notMem fun y hy => hc ?_
          obtain ⟨a, pr, tB, σG, ch, i, sc, ζ, ha, hs, -⟩ := hy
          exact ⟨a, pr, tB, σG, ch, pfx sc ζ i, ha, hs⟩

/-- **Knowledge soundness of the CA argument** (`thm:ca-protocol`): against a prover with at most
`Q` queries to `H`,
`ksAdvT ≤ ε^FS_LNP22 + (Q + 1)(ε_CA + ε_LU + (μ' + 1)/#𝔽) + 2ε_bind`, where `ε^FS_LNP22` is
LNP22's knowledge error for the inner prover (`cp.ksAdv`) and the paper's `2ε_bind` is the MSIS
advantages of the two binding adversaries (`caBindA` for `t_A`, `caBindAB` for `cm`).
- The parameters fit `caLUStmt` (`Sh`, `hℓd`, `hd`, `hL`, `hL'`, `h2`), as for `ca_extract`, and
  `n ≤ ν`.
- `enc` is injective, and LNP22's verifier never queries `H` at its points (`hoff`).
- A witness of LNP22 gives an opening of `x_0''` with slack `γ` (`hRel`); two witnesses for one
  `t_A` with different `x̄` (`hbindA`), or for one `(t_A, t_B)` with different openings (`hbind`),
  give an MSIS solution for `Mat pp`.
- `Setup` draws `Mat pp` uniformly first (`hS`, `hA`).
- The decoders of `(θ, τ, ψ)`, of the challenge and of `ζ_j` are uniform (`hpre`, `hlkU`, `hζU`),
  and `μ' + μ'' ≥ 1`. -/
theorem caprot_ks [SampleableType (CaLC 𝔽 q (μ' + μ'') κ (DCA q ℓ))]
    (setup : ProbComp (CaPP q h d m n κA r s k n' nη)) (ν T : ℕ)
    (Sh : CAShape n m (L / ℓ) (256 / ℓ) (d / ℓ) μ' μ'' κ) (hℓd : ℓ ∣ d) (hd : d ∣ 256)
    (hL : L ≤ d) (hν : n ≤ ν) (hL' : ca.hp.L = caLayout Sh) (h2 : (2 : 𝔽) ≠ 0) (γ : ℝ)
    (henc : Function.Injective enc)
    (hoff : ∀ pp st π, Avoids (cp.verify pp st π) (Set.range enc))
    (hRel : ∀ pp (c : CaLS TA TB q d n m κA r s k n' nη kF) w, cp.R pp c w →
      LNP22.Rel (negacyclic q d) γ c.2.2 (cp.openA w) (cp.openB w))
    {ι : Type} [Fintype ι] [DecidableEq ι] {κM : ℕ} (β : ℝ)
    (Mat : CaPP q h d m n κA r s k n' nη → Matrix (Fin κM) ι (Rq q d))
    (sol : CaPP q h d m n κA r s k n' nη → Wit' → Wit' → Option (ι → Rq q d))
    (hbindA : cp.BindingA sol fun pp u => LNP22.IsMSIS (negacyclic q d) β (Mat pp) u)
    (hbind : cp.Binding sol fun pp u => LNP22.IsMSIS (negacyclic q d) β (Mat pp) u)
    (S : Matrix (Fin κM) ι (Rq q d) → ProbComp (CaPP q h d m n κA r s k n' nη))
    (hS : FS.lawP setup = (PMF.uniformOfFintype _).bind fun Mt => FS.lawP (S Mt))
    (hA : ∀ Mt, ∀ pp ∈ support (S Mt), Mat pp = Mt)
    (hpre : (PMF.uniformOfFintype Y).map ca.pre = preP 𝔽 (256 / ℓ))
    (hlkU : (PMF.uniformOfFintype Y).map ca.lk = PMF.uniformOfFintype (CaCh 𝔽 n h μ' μ''))
    (hζU : (PMF.uniformOfFintype Y).map ca.ζ = PMF.uniformOfFintype 𝔽) (hμ : 1 ≤ μ' + μ'')
    (E : CaExtr X Y TA TB Pi Wit' q h d m n κA r s k n' nη kF)
    (P : CaProver X Y TA TB 𝔽 Pi q h d m n κA r s k n' nη ℓ μ' μ'')
    (Q : ℕ) (hQ : ∀ pp, IsQueryBoundP (P pp) IsHQuery Q) :
    ksAdvT setup (caArg ca cp enc ν T) (caExt ca cp E) P ≤
      cp.ksAdv setup E (caInner ca P) +
        (Q + 1) * (εCA ν (L / ℓ) 𝔽 + εLU (μ' + μ'') (tabCA q ℓ).card 𝔽 +
          ((μ' + 1 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽) +
        msisAdv (negacyclic q d) β (caBindA ca cp enc E P S sol) +
        msisAdv (negacyclic q d) β (caBindAB ca cp enc E P S sol) := by
  classical
  have hF2 : 2 ≤ Fintype.card 𝔽 := Fintype.one_lt_card
  set F := Fintype.card 𝔽 with hF
  set C : ℝ≥0∞ := ((Q + 1 : ℕ) : ℝ≥0∞) * (((2 * n + L / ℓ - 3 : ℕ) : ℝ≥0∞) / F) +
    (((Q + 1 : ℕ) : ℝ≥0∞) * (1 / F + ((μ' + μ'' : ℕ) : ℝ≥0∞) / F +
        1 / ((F - 1 : ℕ) : ℝ≥0∞) + ((μ' + 1 : ℕ) : ℝ≥0∞) / F) +
      ((Q + (μ' + μ'') : ℕ) : ℝ≥0∞) * (((DCA q ℓ : ℕ) : ℝ≥0∞) / F)) with hC
  have hDA : ∑' pp, Pr[= pp | setup] *
      (FS.rerunAdv (caExp ca cp enc E P pp) (caOutA ca cp enc E P pp)).toOuterMeasure
        (FS.DiffRuns (caOutA ca cp enc E P pp)) ≤
      msisAdv (negacyclic q d) β (caBindA ca cp enc E P S sol) :=
    (ENNReal.tsum_le_tsum fun pp => mul_le_mul' le_rfl
      (caDiffA_le ca cp enc henc β Mat sol hbindA E P pp)).trans
      (sum_msis_le (negacyclic q d) β Mat setup S hS hA _)
  have hDB : ∑' pp, Pr[= pp | setup] *
      (FS.rerunAdv (caExp ca cp enc E P pp) (caOutAB ca cp enc E P pp)).toOuterMeasure
        (FS.DiffRuns (caOutAB ca cp enc E P pp)) ≤
      msisAdv (negacyclic q d) β (caBindAB ca cp enc E P S sol) :=
    (ENNReal.tsum_le_tsum fun pp => mul_le_mul' le_rfl
      (caDiffAB_le ca cp enc henc β Mat sol hbind E P pp)).trans
      (sum_msis_le (negacyclic q d) β Mat setup S hS hA _)
  have hCs : ∑' pp, Pr[= pp | setup] * C ≤ C := by
    rw [ENNReal.tsum_mul_right]
    exact mul_le_of_le_one_left' tsum_probOutput_le_one
  have hCb : C ≤ (Q + 1) * (εCA ν (L / ℓ) 𝔽 + εLU (μ' + μ'') (tabCA q ℓ).card 𝔽 +
      ((μ' + 1 : ℕ) : ℝ≥0∞) / F) := by
    have hE : ((Q + 1 : ℕ) : ℝ≥0∞) * (((2 * n + L / ℓ - 3 : ℕ) : ℝ≥0∞) / F) ≤
        ((Q : ℝ≥0∞) + 1) * εCA ν (L / ℓ) 𝔽 := by
      push_cast
      refine mul_le_mul' le_rfl (ENNReal.div_le_div_right ?_ _)
      exact_mod_cast Nat.sub_le_sub_right (by omega) 3
    have hL2 := hit_le_εLU F (μ' + μ'') (tabCA q ℓ).card Q hF2 hμ
    have hsplit : ((Q + 1 : ℕ) : ℝ≥0∞) * (1 / F + ((μ' + μ'' : ℕ) : ℝ≥0∞) / F +
          1 / ((F - 1 : ℕ) : ℝ≥0∞) + ((μ' + 1 : ℕ) : ℝ≥0∞) / F) +
        ((Q + (μ' + μ'') : ℕ) : ℝ≥0∞) * (((DCA q ℓ : ℕ) : ℝ≥0∞) / F) =
      (((Q + 1 : ℕ) : ℝ≥0∞) * (1 / F + ((μ' + μ'' : ℕ) : ℝ≥0∞) / F +
          1 / ((F - 1 : ℕ) : ℝ≥0∞)) +
        ((Q + (μ' + μ'') : ℕ) : ℝ≥0∞) * ((((tabCA q ℓ).card + 2 : ℕ) : ℝ≥0∞) / F)) +
      ((Q + 1 : ℕ) : ℝ≥0∞) * (((μ' + 1 : ℕ) : ℝ≥0∞) / F) := by
      rw [mul_add]; ring
    rw [hC, hsplit, ← add_assoc]
    calc _ ≤ ((Q : ℝ≥0∞) + 1) * εCA ν (L / ℓ) 𝔽 + ((Q : ℝ≥0∞) + 1) * εLU (μ' + μ'')
          (tabCA q ℓ).card 𝔽 + ((Q + 1 : ℕ) : ℝ≥0∞) * (((μ' + 1 : ℕ) : ℝ≥0∞) / F) :=
          add_le_add (add_le_add hE (by simpa [εLU] using hL2)) le_rfl
      _ = _ := by push_cast; ring
  rw [ksAdvT_caArg, ksAdv_caInner ca cp enc]
  calc _ ≤ ∑' pp, Pr[= pp | setup] *
        (Pr[fun rr => rr.1.2.2.1 = true ∧ ¬ cp.R pp (ca.caLSt pp rr.1.1 rr.1.2.1) rr.1.2.2.2.2 |
            FS.runH (caExp ca cp enc E P pp) ∅ []] +
          ((FS.rerunAdv (caExp ca cp enc E P pp) (caOutA ca cp enc E P pp)).toOuterMeasure
              (FS.DiffRuns (caOutA ca cp enc E P pp)) +
            ((FS.rerunAdv (caExp ca cp enc E P pp) (caOutAB ca cp enc E P pp)).toOuterMeasure
                (FS.DiffRuns (caOutAB ca cp enc E P pp)) + C))) :=
        ENNReal.tsum_le_tsum fun pp => mul_le_mul' le_rfl
          (caFail_le ca cp enc Sh hℓd hd hL hν hL' h2 γ henc hoff hRel hpre hlkU hζU E P Q hQ pp)
    _ = ∑' pp, Pr[= pp | setup] *
          Pr[fun rr => rr.1.2.2.1 = true ∧ ¬ cp.R pp (ca.caLSt pp rr.1.1 rr.1.2.1) rr.1.2.2.2.2 |
            FS.runH (caExp ca cp enc E P pp) ∅ []] +
        (∑' pp, Pr[= pp | setup] *
            (FS.rerunAdv (caExp ca cp enc E P pp) (caOutA ca cp enc E P pp)).toOuterMeasure
              (FS.DiffRuns (caOutA ca cp enc E P pp)) +
          (∑' pp, Pr[= pp | setup] *
              (FS.rerunAdv (caExp ca cp enc E P pp) (caOutAB ca cp enc E P pp)).toOuterMeasure
                (FS.DiffRuns (caOutAB ca cp enc E P pp)) +
            ∑' pp, Pr[= pp | setup] * C)) := by
        simp_rw [mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add]
    _ ≤ _ := by
        refine (add_le_add le_rfl (add_le_add hDA (add_le_add hDB (hCs.trans hCb)))).trans
          (le_of_eq ?_)
        ring

end Thm

end CALLA.CP
