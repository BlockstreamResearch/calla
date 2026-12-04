import CALLA.CP.Argument
import CALLA.Hyper.HStmt
import CALLA.Hyper.Rounds
import CALLA.Hyper.LookupSound
import CALLA.FS.Rounds

/-! # The lookup argument over a commit-then-prove LNP22 (`fig:sc-protocol`, `app:lookup-ni`)

`fig:sc-protocol` with LNP22 as the black box of `section:lnp22` (`CPArg`):

1. the prover commits to `x` (`t_A`), samples the lookup coins (the masks of `ẑ` and the Libra
   mask `G`), and commits to `m_u ++ e` (`t_B`), where `e` holds them (`writeE`);
2. `(λ, ξ, ε)` is the hash of the challenge query `(𝕩, t_A, t_B, σ_G)`, and `ζ_j` that of the round
   query `(𝕩, t_A, t_B, σ_G, (λ, ξ, ε), s_0, ζ_0, …, s_{j−1}, ζ_{j−1}, s_j)` (`pfx`): the statement,
   `cm`, `σ_G` and the transcript so far, including the earlier challenges (no `pp`, as the rest of
   the formalization; for one `Setup`, `H(pp, ·)` is again a random oracle);
3. the round polynomials are sent by their `#𝒯 + 3` coefficients (`scProve`); the proof also carries
   the challenges, which the verifier checks against `H` (`askAll`), as Lean's Fiat–Shamir layer
   does; they are determined by the rest of the proof. It reads the polynomials as a fixed strategy
   (`stratOf`);
4. LNP22 proves `x_0'(ζ, v, g)` for `cm`.

The outer queries are `enc` of `LuIn` values; the argument's `D` is `Set.range enc`. -/

namespace CALLA.CP

open Hyper LNP22 MvPolynomial OracleComp OracleSpec ENNReal

/-- **The lookup argument's fixed parameters**: the basis of `𝔽`, the table `𝒯`, the layout and
slots (round polynomials of degree `#𝒯 + 2`), and the decoders of `(λ, ξ, ε)` and of each `ζ_j`. -/
structure LuParams (Y 𝔽 : Type) [Field 𝔽] (q : ℕ) [Algebra (ZMod q) 𝔽] (d μ κ N n' kF J : ℕ) where
  bF : Module.Basis (Fin kF) (ZMod q) 𝔽
  tab : Finset (ZMod q)
  hp : HParams q d μ κ N n' kF (tab.card + 2)
  lk : Y → (Fin J → 𝔽) × (Fin μ → 𝔽) × 𝔽ˣ
  ζ : Y → 𝔽

/-- **The outer hash inputs** (`app:lookup-ni`): the statement, `t_A`, `t_B`, `σ_G`, the challenge
`(λ, ξ, ε)` (`none` for the challenge query), and the round polynomials sent so far with the
challenges of the rounds before (`none` for the rest). -/
abbrev LuIn (S TA TB 𝔽 : Type) [Field 𝔽] (μ D J : ℕ) :=
  S × TA × TB × 𝔽 × Option ((Fin J → 𝔽) × (Fin μ → 𝔽) × 𝔽ˣ) ×
    (Fin μ → Option ((Fin (D + 1) → 𝔽) × Option 𝔽))

/-- **A lookup proof**: `cm`, `σ_G`, the round polynomials by their coefficients, `(v, g)`, the
challenges (which the verifier checks against `H`), and the rest of LNP22's proof. -/
structure LuProof (TA TB 𝔽 Pi : Type) [Field 𝔽] (μ D J : ℕ) where
  tA : TA
  tB : TB
  σG : 𝔽
  sc : Fin μ → Fin (D + 1) → 𝔽
  v : 𝔽
  g : 𝔽
  ch : (Fin J → 𝔽) × (Fin μ → 𝔽) × 𝔽ˣ
  ζ : Fin μ → 𝔽
  πi : Pi

/-- The transcript of the rounds up to round `j`, as round `j` hashes it: the polynomials `s_i` with
the challenges `ζ_i` for `i < j`, and `s_j`. -/
def pfx {𝔽 : Type} {μ D : ℕ} (sc : Fin μ → Fin (D + 1) → 𝔽) (ζ : Fin μ → 𝔽) (j : Fin μ) :
    Fin μ → Option ((Fin (D + 1) → 𝔽) × Option 𝔽) :=
  fun i => if i < j then some (sc i, some (ζ i)) else if i = j then some (sc i, none) else none

/-- **A round's input determines the round, its polynomial and the earlier challenges.** -/
theorem pfx_inj {𝔽 : Type} {μ D : ℕ} {sc sc' : Fin μ → Fin (D + 1) → 𝔽} {ζ ζ' : Fin μ → 𝔽}
    {i i' : Fin μ} (h : pfx sc ζ i = pfx sc' ζ' i') :
    i = i' ∧ sc i = sc' i ∧ ∀ k, k < i → ζ k = ζ' k := by
  have hi := congrFun h i
  simp only [pfx, lt_self_iff_false, ↓reduceIte] at hi
  have hii : i = i' := by
    by_cases h1 : i < i'
    · rw [if_pos h1] at hi; simp at hi
    · by_cases h2 : i = i'
      · exact h2
      · rw [if_neg h1, if_neg h2] at hi; simp at hi
  subst hii
  simp only [lt_self_iff_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true] at hi
  refine ⟨rfl, hi, fun k hk => ?_⟩
  have hk' := congrFun h k
  simp only [pfx, hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hk'
  exact hk'.2

/-- The polynomials sent by their coefficients, as a strategy. -/
noncomputable def scStrat {𝔽 : Type} [Field 𝔽] {μ D : ℕ} (sc : Fin μ → Fin (D + 1) → 𝔽) :
    Strategy 𝔽 μ :=
  stratOf fun j => polyOf (sc j)

variable {X Y : Type} [DecidableEq X] [SampleableType Y]

section Rounds

variable {𝔽 : Type} [Field 𝔽] {μ D : ℕ}

/-- **The honest sum-check rounds** (`fig:sc-protocol`), the first `j` of them: round `i` sends the
coefficients of the strategy's polynomial along the challenges so far, then `ζ_i` is the decoded
hash of `inp` of the polynomials up to `i`. -/
noncomputable def scProve (P : Strategy 𝔽 μ)
    (inp : (Fin μ → Option ((Fin (D + 1) → 𝔽) × Option 𝔽)) → X)
    (ζd : Y → 𝔽) : ℕ → OracleComp (spec X Y) ((Fin μ → Fin (D + 1) → 𝔽) × (Fin μ → 𝔽))
  | 0 => pure (fun _ _ => 0, fun _ => 0)
  | j + 1 => do
    let a ← scProve P inp ζd j
    if h : j < μ then
      let sc' := Function.update a.1 ⟨j, h⟩ (coeffsOf D (roundsAlong P a.2 ⟨j, h⟩))
      let y ← FS.hashQ (inp (pfx sc' a.2 ⟨j, h⟩))
      pure (sc', Function.update a.2 ⟨j, h⟩ (ζd y))
    else pure a

/-- **The verifier's queries**, the first `j` of them: the answers at the points `pts i`. -/
noncomputable def askAll (pts : Fin μ → X) : ℕ → OracleComp (spec X Y) (Fin μ → Option Y)
  | 0 => pure fun _ => none
  | j + 1 => do
    let ys ← askAll pts j
    if h : j < μ then
      let y ← FS.hashQ (pts ⟨j, h⟩)
      pure (Function.update ys ⟨j, h⟩ (some y))
    else pure ys

end Rounds

section Arg

variable {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] [Fact q.Prime] {kF : ℕ}
  {μ κ N n' κA m nr n s k N₀ M K J : ℕ}
  {PP Wit' TA TB Pi Tape S₁ S₂ : Type}

/-- The lookup statements. -/
abbrev LuStmt (R 𝔽 : Type) [CommRing R] [Field 𝔽] (q d κA m nr n n' s k N₀ M K N J : ℕ) :=
  HStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J

/-- The commit-then-prove LNP22 that the lookup argument uses: `x`, the long message `m_u ++ e`,
and the statements `x_0'`. -/
abbrev LuCP (R : Type) [CommRing R] (d κA m nr n n' s k N₀ M K kF : ℕ)
    (PP Wit' TA TB Pi X Y Tape S₁ S₂ : Type) :=
  CPArg PP (Fin m → R) (Fin (n + n') → R) (LNP22.Stmt R d κA m nr (n + n') s k N₀ (M + (kF + kF)) K)
    Wit' TA TB Pi X Y Tape S₁ S₂

variable (lp : LuParams Y 𝔽 q d μ κ N n' kF J)
  (cp : LuCP R d κA m nr n n' s k N₀ M K kF PP Wit' TA TB Pi X Y Tape S₁ S₂)
  (enc : LuIn (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) TA TB 𝔽 μ (lp.tab.card + 2) J → X)
  [SampleableType (LCoin 𝔽 q μ κ (lp.tab.card + 2))]

/-- The honest sum-check polynomial `Q + εG` for the witness `(x, m_u)`, the lookup coins and the
challenge. -/
noncomputable def luPoly (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) (w : (Fin m → R) × (Fin n → R))
    (lc : LCoin 𝔽 q μ κ (lp.tab.card + 2)) (lam : Fin J → 𝔽) (ξ : Fin μ → 𝔽) (ε : 𝔽) :
    MvPolynomial (Fin μ) 𝔽 :=
  lookQ lp.hp.L lp.tab lp.hp.α₀ (zOf Rg (x.luOf lp.tab) w.1 w.2) lc.1
      (batchφ lam (x.luOf lp.tab).φ) ξ + C ε * libra lc.2.1 lc.2.2

/-- The honest prover's state between the stages: the statement and witness, and the lookup
coins. -/
abbrev LuSt (R 𝔽 : Type) [CommRing R] [Field 𝔽] (q d κA m nr n n' s k N₀ M K N J μ κ D : ℕ) :=
  (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J × ((Fin m → R) × (Fin n → R))) × LCoin 𝔽 q μ κ D

/-- **Stage `m`** of the honest prover: sample the lookup coins, and commit to `m_u ++ e` with `e`
holding them. -/
noncomputable def luChB (σ : LuSt R 𝔽 q d κA m nr n n' s k N₀ M K N J μ κ (lp.tab.card + 2)) :
    OracleComp (spec X Y) ((Fin (n + n') → R) ×
      LuSt R 𝔽 q d κA m nr n n' s k N₀ M K N J μ κ (lp.tab.card + 2)) := do
  let lc ← $ᵗ (LCoin 𝔽 q μ κ (lp.tab.card + 2))
  pure (Fin.append σ.1.2.2 (writeE Rg lp.bF lp.hp lc.1 lc.2.1 lc.2.2), (σ.1, lc))

/-- The lookup rounds' data: `σ_G`, the round polynomials, `(v, g)`, the challenges `ζ` and
`(λ, ξ, ε)`. -/
abbrev LuData (𝔽 : Type) [Field 𝔽] (μ D J : ℕ) :=
  𝔽 × (Fin μ → Fin (D + 1) → 𝔽) × 𝔽 × 𝔽 × (Fin μ → 𝔽) × ((Fin J → 𝔽) × (Fin μ → 𝔽) × 𝔽ˣ)

/-- **The lookup rounds** of the honest prover, after `cm`: `σ_G`, the challenge query, the
sum-check, `(v, g)`; it returns LNP22's statement `x_0'(ζ, v, g)` and the data. -/
noncomputable def luChC (σ : LuSt R 𝔽 q d κA m nr n n' s k N₀ M K N J μ κ (lp.tab.card + 2))
    (tA : TA) (tB : TB) :
    OracleComp (spec X Y) (LNP22.Stmt R d κA m nr (n + n') s k N₀ (M + (kF + kF)) K ×
      LuData 𝔽 μ (lp.tab.card + 2) J) := do
  let x := σ.1.1
  let w := σ.1.2
  let lc := σ.2
  let σG := hsum (libra lc.2.1 lc.2.2)
  let ylk ← FS.hashQ (enc (x, tA, tB, σG, none, fun _ => none))
  let ch := lp.lk ylk
  let a ← scProve (honest (luPoly Rg lp x w lc ch.1 ch.2.1 ch.2.2))
    (fun pf => enc (x, tA, tB, σG, some ch, pf)) lp.ζ μ
  let v := eval a.2 (lp.hp.L.ztil (zOf Rg (x.luOf lp.tab) w.1 w.2) lc.1 lp.hp.α₀)
  let g := eval a.2 (libra lc.2.1 lc.2.2)
  pure (x0' Rg lp.bF lp.hp (x.luOf lp.tab) x.pp' a.2 v g, (σG, a.1, v, g, a.2, ch))

/-- **The honest prover** (`fig:sc-protocol`), with the tape of the commit-then-prove LNP22: commit
to `x`, then `luChB`, commit to `m_u ++ e`, then `luChC`, then LNP22's proof. -/
noncomputable def luProve (pp : PP) (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
    (w : (Fin m → R) × (Fin n → R)) (t : Tape) :
    OracleComp (spec X Y) (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) := do
  let c₁ := cp.commitA pp w.1 t
  let b ← luChB Rg lp ((x, w), Classical.arbitrary _)
  let c₂ := cp.commitB pp c₁.2 b.1
  let c ← luChC Rg lp enc b.2 c₁.1 c₂.1
  let πi ← cp.prove pp c₂.2 c.1
  pure ⟨c₁.1, c₂.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.2, c.2.2.2.2.2.1, πi⟩

open Classical in
/-- **The verifier's outer checks**: the carried challenges are the hashes of their inputs, and the
sum-check and the final check pass (`Accepts`). -/
noncomputable def luOuter (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
    (π : LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) : OracleComp (spec X Y) Bool := do
  let ylk ← FS.hashQ (enc (x, π.tA, π.tB, π.σG, none, fun _ => none))
  let ys ← askAll (fun j => enc (x, π.tA, π.tB, π.σG, some π.ch, pfx π.sc π.ζ j)) μ
  pure (decide (lp.lk ylk = π.ch ∧ (∀ j, (ys j).map lp.ζ = some (π.ζ j)) ∧
    Accepts lp.hp.L lp.tab (x.luOf lp.tab).φ (x.luOf lp.tab).H π.σG π.ch.1 π.ch.2.1 π.ch.2.2
      (scStrat π.sc) π.ζ π.v π.g))

/-- **The verifier** (`app:lookup-ni`): it runs LNP22's verifier on `x_0'(ζ, v, g)` for `cm`, then
the outer checks (`luOuter`). LNP22's verifier comes first, so that the run up to its verdict is
LNP22's knowledge-soundness game. -/
noncomputable def luVerify (pp : PP) (x : LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J)
    (π : LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) : OracleComp (spec X Y) Bool := do
  let ok ← cp.verify pp (π.tA, π.tB, x0' Rg lp.bF lp.hp (x.luOf lp.tab) x.pp' π.ζ π.v π.g) π.πi
  let b ← luOuter lp enc x π
  pure (b && ok)

/-- **The lookup argument** for `R_LU(γ)` (`thm:lookup`), honest on a family `fam` of statements
and the witnesses of `R_LU(1)`. -/
noncomputable def luArg (γ : ℝ) (hγ : 1 ≤ γ) (fam : PP → LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J → Prop) :
    TArgument PP (LuStmt R 𝔽 q d κA m nr n n' s k N₀ M K N J) ((Fin m → R) × (Fin n → R))
      (LuProof TA TB 𝔽 Pi μ (lp.tab.card + 2) J) X Y Tape where
  R _ x w := RelLU Rg γ (x.luOf lp.tab) w.1 w.2
  Rh pp x w := fam pp x ∧ RelLU Rg 1 (x.luOf lp.tab) w.1 w.2
  Rh_sub _ _ _ h := ⟨h.2.1.of_one Rg hγ, h.2.2⟩
  tapeD := cp.tapeD
  prove pp x w t := luProve Rg lp cp enc pp x w t
  verify pp x π := luVerify Rg lp cp enc pp x π

end Arg

end CALLA.CP
