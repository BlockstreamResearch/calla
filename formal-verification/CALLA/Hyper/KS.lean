import CALLA.Hyper.HyperLNP22
import CALLA.LNP22.KS

/-! # Knowledge soundness of one HyperLNP22 attempt (`app:lookup-ks`)

The generic extraction bound (`LNP22.TreeSpec.extract_bound`) for HyperLNP22 (`fig:sc-protocol`
around `fig:lnp22`), one attempt (an abort is a rejection).

* **The rounds, in the paper's order.**
  - `cm` (it holds the masks and `G`) is LNP22's first message;
  - then `R` and the `z_i`;
  - then the lookup rounds: `λ, ξ, ε`, the sum-check, `ζ`, and `v, g` (LNP22's mid-rounds).
    `σ_G` is sent before `λ`; `fig:sc-protocol` sends it with the commitment, and letting it depend
    on `R` covers this too;
  - then LNP22's `ψ, p̂, ϑ, …, c` on the statement `x_0'(ζ, v, g)`.
* **The cheating prover** (`HyperProver`) is an LNP22 prover (`KSProver`) whose mid-rounds are
  the lookup rounds, together with `σ_G`, a sum-check strategy and `v, g`. Its LNP22 statement is
  `x_0'(ζ, v, g)` (`eff`).
* **The tree interpretation** (`hyperSpec`) is LNP22's at `eff`. An opening outside the bad sets
  is a witness of `R_LU(γ)` (`hyperSpec_sound`): `rel_at` gives an opening of `x_0'(ζ, v, g)`,
  which `hyper_extract` turns into a witness of `R_LU(γ)` or a lookup bad event (`LookBad`). -/

open ENNReal Matrix CALLA.LNP22

namespace CALLA.Hyper

variable {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)

/-! ## The lookup bad event -/

section LookBad

variable [Fact q.Prime] {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] {μ κ N J : ℕ}
  (L : Layout μ κ N) (𝒯 : Finset (ZMod q)) (α₀ : ZMod q) (z : Fin N → ZMod q)
  (r : (Fin κ → Bool) → ZMod q) (φ : Fin J → Fin N → ZMod q → 𝔽) (H : Fin J → 𝔽)
  (g₀ : 𝔽) (gs : Fin μ → Fin (𝒯.card + 2) → 𝔽) (σG : 𝔽)

/-- **The lookup bad event**: the lookup constraints fail, and `BadLam`, `BadXi`, `BadEps` or
`Lucky` holds. It is a superset of the disjunction of `lookup_cases` (which adds the negation of
the previous event to each case): the sequential union bound (`prob_lookBad_le`) supplies those
negations itself. -/
def LookBad (lam : Fin J → 𝔽) (ξ : Fin μ → 𝔽) (ε : 𝔽) (P : Strategy 𝔽 μ) (ζ : Fin μ → 𝔽) :
    Prop :=
  ¬ LookupOK 𝒯 z φ H ∧ (BadLam 𝒯 z φ H lam ∨ BadXi L 𝒯 α₀ z r φ H lam ξ ∨
    BadEps L 𝒯 α₀ z r φ H g₀ gs σG lam ξ ε ∨ Lucky L 𝒯 α₀ z r φ H g₀ gs σG lam ξ ε P ζ)

end LookBad

/-! ## The cheating prover -/

/-- The challenges of the lookup rounds, `(λ, ξ, ε, ζ)`. -/
abbrev HMid (𝔽 : Type) [Field 𝔽] (J μ : ℕ) := (Fin J → 𝔽) × (Fin μ → 𝔽) × 𝔽ˣ × (Fin μ → 𝔽)

/-- **A cheating HyperLNP22 prover**, deterministic given its coins `ω`:
- `lnp`, an LNP22 prover whose mid-rounds are the lookup rounds. Its constraints are not used:
  `eff` sets them to those of `x_0'(ζ, v, g)`;
- `σG`, before `λ` (it may depend on `R`);
- `strat`, the sum-check strategy, after `R` and `(λ, ξ, ε)`;
- `v` and `g`, after `ζ`. -/
structure HyperProver (R 𝔽 : Type) [Field 𝔽] (q d κA m nr n n' s k N₀ M K kF J μ : ℕ)
    (mi : Fin K → ℕ) (Ω : Type) where
  lnp : KSProver R q d κA m nr (n + n') s k N₀ (M + (kF + kF)) K mi Ω Unit (HMid 𝔽 J μ)
  σG : Ω → RCh d K mi → 𝔽
  strat : Ω → RCh d K mi → (Fin J → 𝔽) → (Fin μ → 𝔽) → 𝔽ˣ → Strategy 𝔽 μ
  v : Ω → RCh d K mi → HMid 𝔽 J μ → 𝔽
  g : Ω → RCh d K mi → HMid 𝔽 J μ → 𝔽

/-- The lookup rounds' challenges, in order: `λ`, `ξ`, `ε ∈ 𝔽ˣ`, `ζ`, each uniform. -/
noncomputable def midP (𝔽 : Type) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] (J μ : ℕ) :
    PMF (HMid 𝔽 J μ) :=
  (PMF.uniformOfFintype (Fin J → 𝔽)).bind fun lam =>
    ((PMF.uniformOfFintype (Fin μ → 𝔽)).bind fun ξ =>
      ((PMF.uniformOfFintype 𝔽ˣ).bind fun ε =>
        (PMF.uniformOfFintype (Fin μ → 𝔽)).map (ε, ·)).map (ξ, ·)).map (lam, ·)

/-- The lookup error of `prob_lookBad_le` for a table of `T` elements:
`1/#𝔽 + μ/#𝔽 + 1/(#𝔽 − 1) + μ(T + 2)/#𝔽`, at most `(μT + 3μ + 3)/#𝔽` (`err_le`). -/
noncomputable def lookErr (𝔽 : Type) [Fintype 𝔽] (μ T : ℕ) : ℝ≥0∞ :=
  1 / Fintype.card 𝔽 + μ / Fintype.card 𝔽 + 1 / ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞) +
    ((μ * (T + 2) : ℕ) : ℝ≥0∞) / Fintype.card 𝔽

/-! ## The bound of the lookup bad event -/

section LookBound

variable [Fact q.Prime] {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
  {μ κ N J : ℕ}
  (L : Layout μ κ N) (𝒯 : Finset (ZMod q)) (α₀ : ZMod q) (z : Fin N → ZMod q)
  (r : (Fin κ → Bool) → ZMod q) (φ : Fin J → Fin N → ZMod q → 𝔽) (H : Fin J → 𝔽)
  (g₀ : 𝔽) (gs : Fin μ → Fin (𝒯.card + 2) → 𝔽) (σG : 𝔽)

/-- **The lookup bad event is unlikely** (`app:lookup-ks`), for any sum-check strategy
chosen after `(λ, ξ, ε)`: the four bounds of `LookupSound.lean`, one round at a time. -/
theorem prob_lookBad_le [SampleableType 𝔽]
    (Ps : (Fin J → 𝔽) → (Fin μ → 𝔽) → 𝔽ˣ → Strategy 𝔽 μ) :
    (midP 𝔽 J μ).toOuterMeasure {x | LookBad L 𝒯 α₀ z r φ H g₀ gs σG x.1 x.2.1 x.2.2.1
        (Ps x.1 x.2.1 x.2.2.1) x.2.2.2} ≤ lookErr 𝔽 μ 𝒯.card := by
  by_cases hok : LookupOK 𝒯 z φ H
  · have h0 : {x : HMid 𝔽 J μ | LookBad L 𝒯 α₀ z r φ H g₀ gs σG x.1 x.2.1 x.2.2.1
        (Ps x.1 x.2.1 x.2.2.1) x.2.2.2} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => hx.1 hok
    rw [h0]
    simp
  have hset : {x : HMid 𝔽 J μ | LookBad L 𝒯 α₀ z r φ H g₀ gs σG x.1 x.2.1 x.2.2.1
      (Ps x.1 x.2.1 x.2.2.1) x.2.2.2} =
      {x | BadLam 𝒯 z φ H x.1 ∨ (BadXi L 𝒯 α₀ z r φ H x.1 x.2.1 ∨
        (BadEps L 𝒯 α₀ z r φ H g₀ gs σG x.1 x.2.1 x.2.2.1 ∨
          Lucky L 𝒯 α₀ z r φ H g₀ gs σG x.1 x.2.1 x.2.2.1 (Ps x.1 x.2.1 x.2.2.1) x.2.2.2))} := by
    ext x
    simp only [Set.mem_setOf_eq, LookBad, hok, not_false_eq_true, true_and]
  rw [hset, lookErr, add_assoc, add_assoc]
  set n𝔽 := Fintype.card 𝔽
  refine seq_union_le (PMF.uniformOfFintype (Fin J → 𝔽))
    (fun _ => (PMF.uniformOfFintype (Fin μ → 𝔽)).bind fun ξ =>
      ((PMF.uniformOfFintype 𝔽ˣ).bind fun ε => (PMF.uniformOfFintype (Fin μ → 𝔽)).map (ε, ·)).map
        (ξ, ·))
    (fun lam => BadLam 𝒯 z φ H lam)
    (fun lam y => BadXi L 𝒯 α₀ z r φ H lam y.1 ∨ (BadEps L 𝒯 α₀ z r φ H g₀ gs σG lam y.1 y.2.1 ∨
      Lucky L 𝒯 α₀ z r φ H g₀ gs σG lam y.1 y.2.1 (Ps lam y.1 y.2.1) y.2.2))
    (1 / n𝔽) (μ / n𝔽 + (1 / ((n𝔽 - 1 : ℕ) : ℝ≥0∞) + ((μ * (𝒯.card + 2) : ℕ) : ℝ≥0∞) / n𝔽)) ?_
    fun lam hl => ?_
  · rw [← probEvent_uniform]
    exact prob_badLam_le 𝒯 z φ H hok
  refine seq_union_le (PMF.uniformOfFintype (Fin μ → 𝔽))
    (fun _ => (PMF.uniformOfFintype 𝔽ˣ).bind fun ε => (PMF.uniformOfFintype (Fin μ → 𝔽)).map (ε, ·))
    (fun ξ => BadXi L 𝒯 α₀ z r φ H lam ξ)
    (fun ξ y => BadEps L 𝒯 α₀ z r φ H g₀ gs σG lam ξ y.1 ∨
      Lucky L 𝒯 α₀ z r φ H g₀ gs σG lam ξ y.1 (Ps lam ξ y.1) y.2)
    (μ / n𝔽) (1 / ((n𝔽 - 1 : ℕ) : ℝ≥0∞) + ((μ * (𝒯.card + 2) : ℕ) : ℝ≥0∞) / n𝔽) ?_
    fun ξ hx => ?_
  · rw [← probEvent_uniform]
    exact prob_badXi_le L 𝒯 α₀ z r φ H lam hl
  refine seq_union_le (PMF.uniformOfFintype 𝔽ˣ) (fun _ => PMF.uniformOfFintype (Fin μ → 𝔽))
    (fun ε => BadEps L 𝒯 α₀ z r φ H g₀ gs σG lam ξ ε)
    (fun ε ζ => Lucky L 𝒯 α₀ z r φ H g₀ gs σG lam ξ ε (Ps lam ξ ε) ζ)
    (1 / ((n𝔽 - 1 : ℕ) : ℝ≥0∞)) (((μ * (𝒯.card + 2) : ℕ) : ℝ≥0∞) / n𝔽) ?_ fun ε he => ?_
  · rw [← probEvent_uniform]
    exact prob_badEps_le L 𝒯 α₀ z r φ H g₀ gs σG lam ξ hx
  · rw [← probEvent_uniform]
    exact prob_lucky_le L 𝒯 α₀ z r φ H g₀ gs σG lam ξ ε he (Ps lam ξ ε)

end LookBound

section Spec

variable [Fact q.Prime] {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽] {kF : ℕ}
  (bF : Module.Basis (Fin kF) (ZMod q) 𝔽) {μ κ N n' κA m nr n s k N₀ M K J : ℕ}
  (st : LUStmt R 𝔽 q d κA m nr n s k N₀ M K N J) (hp : HParams q d μ κ N n' kF (st.tab.card + 2))
  (pp₀ : PP R κA m nr (n + n') s k)

/-- The LNP22 statement of HyperLNP22 with the public parameters `pp₀`, before `A`, `A_ρ` and
`(ζ, v, g)` are set. -/
noncomputable abbrev hst₀ : Stmt R d κA m nr (n + n') s k N₀ (M + (kF + kF)) K :=
  x0' Rg bF hp st pp₀ 0 0 0

variable {Ω : Type} (P : HyperProver R 𝔽 q d κA m nr n n' s k N₀ M K kF J μ st.x0.mi Ω)
  (AAof : Ω → Matrix (Fin κA) (Fin m) R × Matrix (Fin κA) (Fin nr) R)

/-- **The LNP22 prover of the run**: its constraints are those of `x_0'(ζ, v, g)`, with the
prover's `v` and `g`. -/
noncomputable def eff :
    KSProver R q d κA m nr (n + n') s k N₀ (M + (kF + kF)) K (hst₀ Rg bF st hp pp₀).mi Ω Unit
      (HMid 𝔽 J μ) :=
  { P.lnp with
    fF := fun ω _ Rc mid => (x0' Rg bF hp st pp₀ mid.2.2.2 (P.v ω Rc mid) (P.g ω Rc mid)).f
    FF := fun ω _ Rc mid => (x0' Rg bF hp st pp₀ mid.2.2.2 (P.v ω Rc mid) (P.g ω Rc mid)).F }

/-- The statement of the run is `x_0'(ζ, v, g)`, with `A`, `A_ρ` from the coins. -/
theorem stP_eff (ω : Ω) (pre : Unit) (Rc : RCh d K st.x0.mi) (mid : HMid 𝔽 J μ) :
    stP (hst₀ Rg bF st hp pp₀) (eff Rg bF st hp pp₀ P) AAof ω pre Rc mid =
      x0' Rg bF hp st { pp₀ with A := (AAof ω).1, Aρ := (AAof ω).2 } mid.2.2.2 (P.v ω Rc mid)
        (P.g ω Rc mid) :=
  rfl

/-- The long message of an opening `(x̄, ρ̄)`: `t_B − B ρ̄` at the message coordinates. It does not
depend on the challenges. -/
def hlong (ω : Ω) (o : (Fin m → R) × (Fin nr → R)) : Fin (n + n') → R :=
  fun i => (P.lnp.tB ω () - pp₀.B *ᵥ o.2) (Sum.inl i)

/-- `m_u`: the first `n` coordinates of the long message. -/
def hmu (ω : Ω) (o : (Fin m → R) × (Fin nr → R)) : Fin n → R :=
  fun i => hlong st pp₀ P ω o (Fin.castAdd n' i)

/-- `e`: the `n'` added coordinates of the long message. -/
def he (ω : Ω) (o : (Fin m → R) × (Fin nr → R)) : Fin n' → R :=
  fun i => hlong st pp₀ P ω o (Fin.natAdd n i)

omit [NeZero d] [Algebra (ZMod q) R] [Fact q.Prime] [Algebra (ZMod q) 𝔽] in
/-- `m_u` and `e` make up the long message. -/
theorem append_hmu_he (ω : Ω) (o : (Fin m → R) × (Fin nr → R)) :
    Fin.append (hmu st pp₀ P ω o) (he st pp₀ P ω o) = hlong st pp₀ P ω o :=
  Fin.append_castAdd_natAdd

/-- The witness read from an opening is `(x̄, t_B − B ρ̄)`. -/
theorem witAt_eff (ω : Ω) (π : KPx R q d k N₀ (M + (kF + kF)) K st.x0.mi Unit (HMid 𝔽 J μ))
    (o : (Fin m → R) × (Fin nr → R)) :
    witAt (hst₀ Rg bF st hp pp₀) (eff Rg bF st hp pp₀ P) AAof ω π o = (o.1, hlong st pp₀ P ω o) :=
  rfl

/-- The verifier accepts the lookup rounds: every round of the sum-check, and the final check with
the prover's `v` and `g`. -/
def luAcc (ω : Ω) (π : KPx R q d k N₀ (M + (kF + kF)) K st.x0.mi Unit (HMid 𝔽 J μ)) : Prop :=
  Accepts hp.L st.tab st.φ st.H (P.σG ω π.2.1) π.2.2.1.1 π.2.2.1.2.1 π.2.2.1.2.2.1
    (P.strat ω π.2.1 π.2.2.1.1 π.2.2.1.2.1 π.2.2.1.2.2.1) π.2.2.1.2.2.2 (P.v ω π.2.1 π.2.2.1)
    (P.g ω π.2.1 π.2.2.1)

/-- The lookup bad event at an opening: `LookBad` for the opening's `z`, masks and `G`, and the
prover's `σ_G` and strategy. -/
def luBad (ω : Ω) (o : (Fin m → R) × (Fin nr → R)) (Rc : RCh d K st.x0.mi) (mid : HMid 𝔽 J μ) :
    Prop :=
  LookBad hp.L st.tab hp.α₀ (zOf Rg st o.1 (hmu st pp₀ P ω o)) (maskOf Rg hp (he st pp₀ P ω o))
    st.φ st.H (gOf Rg bF hp (he st pp₀ P ω o) none)
    (fun i j => gOf Rg bF hp (he st pp₀ P ω o) (some (i, j))) (P.σG ω Rc) mid.1 mid.2.1 mid.2.2.1
    (P.strat ω Rc mid.1 mid.2.1 mid.2.2.1) mid.2.2.2

/-- **The bad sets of HyperLNP22**, in the order of their challenges: `R`, then the lookup rounds,
then `ψ`, then `ϑ`. -/
def hyperBad (γ : ℝ) (ω : Ω) (o : (Fin m → R) × (Fin nr → R))
    (π : KPx R q d k N₀ (M + (kF + kF)) K st.x0.mi Unit (HMid 𝔽 J μ)) : Prop :=
  RBad Rg (hst₀ Rg bF st hp pp₀) ⟨o.1, o.2⟩ (P.lnp.tB ω ()) γ π.2.1 ∨
    luBad Rg bF st hp pp₀ P ω o π.2.1 π.2.2.1 ∨
    ψBad Rg (stP (hst₀ Rg bF st hp pp₀) (eff Rg bF st hp pp₀ P) AAof ω π.1 π.2.1 π.2.2.1)
      ⟨o.1, o.2⟩ (P.lnp.tB ω ()) (P.lnp.tp ω ()) π.2.1 (P.lnp.zs ω () π.2.1) π.2.2.2.1 ∨
    ϑBad Rg (stP (hst₀ Rg bF st hp pp₀) (eff Rg bF st hp pp₀ P) AAof ω π.1 π.2.1 π.2.2.1)
      ⟨o.1, o.2⟩ (P.lnp.tB ω ()) (P.lnp.tp ω ()) π.2.1 (P.lnp.zs ω () π.2.1) π.2.2.2.1
      (P.lnp.phat ω () π.2.1 π.2.2.1 π.2.2.2.1) π.2.2.2.2

variable (C : Finset R)

/-- **HyperLNP22's tree interpretation**: the verifier accepts the lookup rounds and LNP22 on
`x_0'(ζ, v, g)`; the trees are LNP22's; a witness is a witness of `R_LU(γ)`, and a solution an MSIS
solution for `[A ‖ A_ρ]`. -/
noncomputable def hyperSpec (γ η : ℝ) :
    TreeSpec Ω (KPx R q d k N₀ (M + (kF + kF)) K st.x0.mi Unit (HMid 𝔽 J μ)) C
      ((Fin m → R) × (Fin nr → R)) (Fin m ⊕ Fin nr → R) ((Fin m → R) × (Fin n → R)) where
  Acc ω π c := luAcc st hp P ω π ∧
    accAt Rg (hst₀ Rg bF st hp pp₀) (eff Rg bF st hp pp₀ P) AAof ω π c.1
  interp ω π cs := interpAt (hst₀ Rg bF st hp pp₀) (eff Rg bF st hp pp₀ P) ω π fun i => (cs i).1
  two ω π cs π' cs' := twoAt (hst₀ Rg bF st hp pp₀) (eff Rg bF st hp pp₀ P) ω π (fun i => (cs i).1)
    π' fun i => (cs' i).1
  wit ω _ o := (o.1, hmu st pp₀ P ω o)
  Bad := hyperBad Rg bF st hp pp₀ P AAof γ
  IsSol ω u := IsMSIS Rg (βks (hst₀ Rg bF st hp pp₀) η) (fromCols (AAof ω).1 (AAof ω).2) u
  IsWit _ w := RelLU Rg γ st w.1 w.2

/-- **HyperLNP22 is extractable**: the three conditions of the generic bound hold, for a challenge
set of self-conjugate elements with invertible and short differences. -/
theorem hyperSpec_sound [NeZero q] (γ : ℝ) {η : ℝ} (hη : 0 ≤ η) (hstar : ∀ c ∈ C, Rg.star c = c)
    (hunit : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → IsUnit (c - c'))
    (hshort : ∀ c ∈ C, ∀ c' ∈ C, ShortMul Rg η (c - c')) :
    (hyperSpec Rg bF st hp pp₀ P AAof C γ η).Sound where
  h_in _ _ cs _ hv h :=
    interpAt_inl Rg (hst₀ Rg bF st hp pp₀) (eff Rg bF st hp pp₀ P) AAof hη hshort
      (fun i => (cs i).2) (fun i => (hv.2 i).2) h
  h_two _ _ cs _ cs' _ _ hv hv' hi hi' hne :=
    twoAt_isMSIS Rg (hst₀ Rg bF st hp pp₀) (eff Rg bF st hp pp₀ P) AAof hη hunit hshort
      (fun i => (cs i).2) (fun i => (cs' i).2) (Subtype.val_injective.comp hv.1)
      (Subtype.val_injective.comp hv'.1) (fun i => (hv.2 i).2) (fun i => (hv'.2 i).2) hi hi' hne
  h_wit ω π cs o hv hi hb := by
    obtain ⟨hR, hlu, hψ, hϑ⟩ : ¬ RBad Rg (hst₀ Rg bF st hp pp₀) ⟨o.1, o.2⟩ (P.lnp.tB ω ()) γ π.2.1 ∧
        ¬ luBad Rg bF st hp pp₀ P ω o π.2.1 π.2.2.1 ∧ _ ∧ _ := by
      simpa only [TreeSpec.Bad, hyperSpec, hyperBad, not_or] using hb
    have hbad : ¬ badAt Rg (hst₀ Rg bF st hp pp₀) (eff Rg bF st hp pp₀ P) AAof γ ω o π := by
      rintro (h | h | h)
      · exact hR ((RBad_stAt Rg _ _ _ _ _ _ _ _).mp h)
      · exact hψ h
      · exact hϑ h
    have h := rel_at Rg (hst₀ Rg bF st hp pp₀) (eff Rg bF st hp pp₀ P) AAof γ hstar hunit
      (fun i => (cs i).2) (Subtype.val_injective.comp hv.1) (fun i => (hv.2 i).2) hi hbad
    rw [stP_eff, witAt_eff, ← append_hmu_he] at h
    rcases hyper_extract Rg bF γ st hp _ _ _ _ (P.σG ω π.2.1) _ _ _ _ _ _ _ h (hv.2 0).1 with h' | h'
    · exact h'
    · exact (hlu ⟨h'.1, h'.2.imp_right (Or.imp And.right (Or.imp And.right And.right))⟩).elim

end Spec

/-! ## Knowledge soundness of one attempt -/

section KS

variable [Fintype R] [DecidableEq R] [Fact q.Prime] {𝔽 : Type} [Field 𝔽] [Algebra (ZMod q) 𝔽]
  [Fintype 𝔽] [DecidableEq 𝔽] {kF : ℕ} (bF : Module.Basis (Fin kF) (ZMod q) 𝔽)
  {μ κ N n' κA m nr n s k N₀ M K J : ℕ}
  (st : LUStmt R 𝔽 q d κA m nr n s k N₀ M K N J) (hp : HParams q d μ κ N n' kF (st.tab.card + 2))
  (pp₀ : PP R κA m nr (n + n') s k) {Ω' : Type}
  (μΩ' : Matrix (Fin κA) (Fin m) R × Matrix (Fin κA) (Fin nr) R → PMF Ω')
  (P : HyperProver R 𝔽 q d κA m nr n n' s k N₀ M K kF J μ st.x0.mi
    ((Matrix (Fin κA) (Fin m) R × Matrix (Fin κA) (Fin nr) R) × Ω'))
  (C : Finset R) [Nonempty C] (sampRP : PMF (RCh d K st.x0.mi))

/-- The challenges before `c`, in order: `R` from its sampler, the lookup rounds (`midP`), then `ψ`
and `ϑ` uniform. -/
noncomputable def hyperPx [NeZero q] :
    PMF (KPx R q d k N₀ (M + (kF + kF)) K st.x0.mi Unit (HMid 𝔽 J μ)) :=
  sampRP.bind fun Rc => (midP 𝔽 J μ).bind fun mid =>
    (PMF.uniformOfFintype (PsiCh q k (M + (kF + kF)) K)).bind fun ψ =>
      (PMF.uniformOfFintype (ThetaCh R N₀ k)).map fun ϑ => ((), Rc, mid, ψ, ϑ)

/-- **The bad sets of HyperLNP22** (`joint`): for every coins and every opening, the earlier
challenges are bad with probability at most `K·ε_proj + q^{−k} + B/#R` (LNP22's) plus the lookup
error.
`R`, the lookup rounds, `ψ` and `ϑ` are bounded in this order, by the sequential union bound. -/
theorem hyperBad_le [NeZero q] [SampleableType R] [SampleableType 𝔽]
    (sampR : ProbComp (RCh d K st.x0.mi)) (hRP : 𝒟[sampR] = liftM sampRP) (γ : ℝ) (ε : ℝ≥0∞)
    (hproj : ∀ i, Projection q ((fun Rc => Rc i) <$> sampR) ε)
    (hγ : ∀ i, 2 * st.x0.σi i * Real.sqrt (512 / 26) ≤ γ * st.x0.bound i)
    (hq : ∀ i, γ * st.x0.bound i < q / (41 * (st.x0.mi i * d))) (B : ℕ)
    (hB : ∀ a : R, a ≠ 0 → ∀ b : R, (Finset.univ.filter fun x : R => x * a = b).card ≤ B)
    (ω : (Matrix (Fin κA) (Fin m) R × Matrix (Fin κA) (Fin nr) R) × Ω')
    (o : (Fin m → R) × (Fin nr → R)) :
    (hyperPx st sampRP).toOuterMeasure {π | hyperBad Rg bF st hp pp₀ P Prod.fst γ ω o π} ≤
      K * ε + ((q : ℝ≥0∞) ^ k)⁻¹ + B / Fintype.card R + lookErr 𝔽 μ st.tab.card := by
  set Q : PMF (PsiCh q k (M + (kF + kF)) K × ThetaCh R N₀ k) :=
    (PMF.uniformOfFintype (PsiCh q k (M + (kF + kF)) K)).bind fun ψ =>
      (PMF.uniformOfFintype (ThetaCh R N₀ k)).map (ψ, ·)
  set T : PMF (HMid 𝔽 J μ × PsiCh q k (M + (kF + kF)) K × ThetaCh R N₀ k) :=
    (midP 𝔽 J μ).bind fun mid => Q.map (mid, ·)
  have hP : hyperPx st sampRP = (sampRP.bind fun Rc => T.map (Rc, ·)).map
      (fun x => ((), x.1, x.2.1, x.2.2.1, x.2.2.2)) := by
    simp only [hyperPx, T, Q, PMF.map_bind, PMF.map_comp]
    rfl
  have hset : (fun x : RCh d K st.x0.mi × HMid 𝔽 J μ × PsiCh q k (M + (kF + kF)) K × ThetaCh R N₀ k =>
      (((), x.1, x.2.1, x.2.2.1, x.2.2.2) :
        KPx R q d k N₀ (M + (kF + kF)) K st.x0.mi Unit (HMid 𝔽 J μ))) ⁻¹'
      {π | hyperBad Rg bF st hp pp₀ P Prod.fst γ ω o π} =
      {x | RBad Rg (hst₀ Rg bF st hp pp₀) ⟨o.1, o.2⟩ (P.lnp.tB ω ()) γ x.1 ∨
        (luBad Rg bF st hp pp₀ P ω o x.1 x.2.1 ∨
          (ψBad Rg (stP (hst₀ Rg bF st hp pp₀) (eff Rg bF st hp pp₀ P) Prod.fst ω () x.1 x.2.1)
              ⟨o.1, o.2⟩ (P.lnp.tB ω ()) (P.lnp.tp ω ()) x.1 (P.lnp.zs ω () x.1) x.2.2.1 ∨
            ϑBad Rg (stP (hst₀ Rg bF st hp pp₀) (eff Rg bF st hp pp₀ P) Prod.fst ω () x.1 x.2.1)
              ⟨o.1, o.2⟩ (P.lnp.tB ω ()) (P.lnp.tp ω ()) x.1 (P.lnp.zs ω () x.1) x.2.2.1
              (P.lnp.phat ω () x.1 x.2.1 x.2.2.1) x.2.2.2))} := rfl
  rw [hP, PMF.toOuterMeasure_map_apply, hset]
  refine (seq_union_le sampRP (fun _ => T)
    (fun Rc => RBad Rg (hst₀ Rg bF st hp pp₀) ⟨o.1, o.2⟩ (P.lnp.tB ω ()) γ Rc)
    (fun Rc y => luBad Rg bF st hp pp₀ P ω o Rc y.1 ∨
      (ψBad Rg (stP (hst₀ Rg bF st hp pp₀) (eff Rg bF st hp pp₀ P) Prod.fst ω () Rc y.1)
          ⟨o.1, o.2⟩ (P.lnp.tB ω ()) (P.lnp.tp ω ()) Rc (P.lnp.zs ω () Rc) y.2.1 ∨
        ϑBad Rg (stP (hst₀ Rg bF st hp pp₀) (eff Rg bF st hp pp₀ P) Prod.fst ω () Rc y.1)
          ⟨o.1, o.2⟩ (P.lnp.tB ω ()) (P.lnp.tp ω ()) Rc (P.lnp.zs ω () Rc) y.2.1
          (P.lnp.phat ω () Rc y.1 y.2.1) y.2.2))
    (K * ε) (lookErr 𝔽 μ st.tab.card + (((q : ℝ≥0∞) ^ k)⁻¹ + B / Fintype.card R)) ?_
    fun Rc _ => ?_).trans (le_of_eq (by ring))
  · rw [← probEvent_eq_toOuterMeasure sampR sampRP hRP]
    exact prob_RBad_le Rg (hst₀ Rg bF st hp pp₀) ⟨o.1, o.2⟩ (P.lnp.tB ω ()) γ ε sampR hproj hγ hq
  refine seq_union_le (midP 𝔽 J μ) (fun _ => Q) (fun mid => luBad Rg bF st hp pp₀ P ω o Rc mid)
    (fun mid y =>
      ψBad Rg (stP (hst₀ Rg bF st hp pp₀) (eff Rg bF st hp pp₀ P) Prod.fst ω () Rc mid)
          ⟨o.1, o.2⟩ (P.lnp.tB ω ()) (P.lnp.tp ω ()) Rc (P.lnp.zs ω () Rc) y.1 ∨
        ϑBad Rg (stP (hst₀ Rg bF st hp pp₀) (eff Rg bF st hp pp₀ P) Prod.fst ω () Rc mid)
          ⟨o.1, o.2⟩ (P.lnp.tB ω ()) (P.lnp.tp ω ()) Rc (P.lnp.zs ω () Rc) y.1
          (P.lnp.phat ω () Rc mid y.1) y.2)
    (lookErr 𝔽 μ st.tab.card) (((q : ℝ≥0∞) ^ k)⁻¹ + B / Fintype.card R) ?_ fun mid _ => ?_
  · exact prob_lookBad_le hp.L st.tab hp.α₀ _ _ st.φ st.H _ _ (P.σG ω Rc) (P.strat ω Rc)
  refine seq_union_le (PMF.uniformOfFintype (PsiCh q k (M + (kF + kF)) K))
    (fun _ => PMF.uniformOfFintype (ThetaCh R N₀ k))
    (fun ψ => ψBad Rg (stP (hst₀ Rg bF st hp pp₀) (eff Rg bF st hp pp₀ P) Prod.fst ω () Rc mid)
      ⟨o.1, o.2⟩ (P.lnp.tB ω ()) (P.lnp.tp ω ()) Rc (P.lnp.zs ω () Rc) ψ)
    (fun ψ ϑ => ϑBad Rg (stP (hst₀ Rg bF st hp pp₀) (eff Rg bF st hp pp₀ P) Prod.fst ω () Rc mid)
      ⟨o.1, o.2⟩ (P.lnp.tB ω ()) (P.lnp.tp ω ()) Rc (P.lnp.zs ω () Rc) ψ
      (P.lnp.phat ω () Rc mid ψ) ϑ)
    (((q : ℝ≥0∞) ^ k)⁻¹) (B / Fintype.card R) ?_ fun ψ _ => ?_
  · rw [← probEvent_uniform]
    exact prob_ψBad_le Rg _ _ _ _ _ _
  · rw [← probEvent_uniform]
    exact prob_ϑBad_le Rg B hB _ _ _ _ _ _ _ _

variable [NeZero q] (γ η : ℝ)

/-- **The MSIS adversary from the first reduction**: split the matrix into `(A, A_ρ)`, sample the
rest of the coins, find one tree, and output its kernel vector. -/
noncomputable def hyperRed₁ (Mt : Matrix (Fin κA) (Fin m ⊕ Fin nr) R) :
    PMF (Option (Fin m ⊕ Fin nr → R)) :=
  (μΩ' (colsEquiv Mt)).bind fun ω' =>
    (hyperSpec Rg bF st hp pp₀ P Prod.fst C γ η).red₁ (hyperPx st sampRP) (colsEquiv Mt, ω')

/-- **The MSIS adversary from the second reduction**: the same, with two trees. -/
noncomputable def hyperRed₂ (Mt : Matrix (Fin κA) (Fin m ⊕ Fin nr) R) :
    PMF (Option (Fin m ⊕ Fin nr → R)) :=
  (μΩ' (colsEquiv Mt)).bind fun ω' =>
    (hyperSpec Rg bF st hp pp₀ P Prod.fst C γ η).red₂ (hyperPx st sampRP) (colsEquiv Mt, ω')

theorem hyperRed₁Game_eq :
    (hyperSpec Rg bF st hp pp₀ P Prod.fst C γ η).red₁Game (ksΩ μΩ') (hyperPx st sampRP) true =
      msisAdv Rg (βks (hst₀ Rg bF st hp pp₀) η) (hyperRed₁ Rg bF st hp pp₀ μΩ' P C sampRP γ η) :=
  game_eq_msis Rg (hst₀ Rg bF st hp pp₀) μΩ' η _

theorem hyperRed₂Game_eq :
    (hyperSpec Rg bF st hp pp₀ P Prod.fst C γ η).red₂Game (ksΩ μΩ') (hyperPx st sampRP) true =
      msisAdv Rg (βks (hst₀ Rg bF st hp pp₀) η) (hyperRed₂ Rg bF st hp pp₀ μΩ' P C sampRP γ η) :=
  game_eq_msis Rg (hst₀ Rg bF st hp pp₀) μΩ' η _

/-- **Knowledge soundness of one HyperLNP22 attempt** (`app:lookup-ks`, interactive, one
attempt). Suppose:
- the matrices `(A, A_ρ)` are uniform;
- the last challenge is uniform on a set `C` of self-conjugate elements with invertible and short
  differences;
- `R` comes from a sampler whose marginals satisfy the projection lemma with error `ε_proj`
  (the Lean `ε`);
- the lookup challenges `λ`, `ξ`, `ε ∈ 𝔽 ∖ {0}`, `ζ`, and `ψ`, `ϑ` are uniform.

Then a prover accepted with probability `ε_acc` yields, through the explicit extractor, a witness
of `R_LU(γ)` with probability at least `ε_acc − 2/#C − (K·ε_proj + q^{−k} + B/#R + lookErr) −
Adv^MSIS(hyperRed₁) − θ − Adv^MSIS(hyperRed₂)/θ`, for every `θ > 0`. -/
theorem hyper_ks [SampleableType R] [SampleableType 𝔽] (hη : 0 ≤ η)
    (hstar : ∀ c ∈ C, Rg.star c = c) (hunit : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → IsUnit (c - c'))
    (hshort : ∀ c ∈ C, ∀ c' ∈ C, ShortMul Rg η (c - c')) (sampR : ProbComp (RCh d K st.x0.mi))
    (hRP : 𝒟[sampR] = liftM sampRP) (ε : ℝ≥0∞)
    (hproj : ∀ i, Projection q ((fun Rc => Rc i) <$> sampR) ε)
    (hγ : ∀ i, 2 * st.x0.σi i * Real.sqrt (512 / 26) ≤ γ * st.x0.bound i)
    (hq : ∀ i, γ * st.x0.bound i < q / (41 * (st.x0.mi i * d))) (B : ℕ)
    (hB : ∀ a : R, a ≠ 0 → ∀ b : R, (Finset.univ.filter fun x : R => x * a = b).card ≤ B)
    (θ : ℝ≥0∞) (hθ : θ ≠ 0) (hθt : θ ≠ ⊤) :
    (hyperSpec Rg bF st hp pp₀ P Prod.fst C γ η).accGame (ksΩ μΩ') (hyperPx st sampRP) true ≤
      (hyperSpec Rg bF st hp pp₀ P Prod.fst C γ η).extGame (ksΩ μΩ') (hyperPx st sampRP) true +
        2 / Fintype.card C +
        (K * ε + ((q : ℝ≥0∞) ^ k)⁻¹ + B / Fintype.card R + lookErr 𝔽 μ st.tab.card) +
        msisAdv Rg (βks (hst₀ Rg bF st hp pp₀) η) (hyperRed₁ Rg bF st hp pp₀ μΩ' P C sampRP γ η) +
        θ + msisAdv Rg (βks (hst₀ Rg bF st hp pp₀) η)
          (hyperRed₂ Rg bF st hp pp₀ μΩ' P C sampRP γ η) / θ := by
  rw [← hyperRed₁Game_eq, ← hyperRed₂Game_eq]
  exact (hyperSpec Rg bF st hp pp₀ P Prod.fst C γ η).extract_bound
    (hyperSpec_sound Rg bF st hp pp₀ P Prod.fst C γ hη hstar hunit hshort) (ksΩ μΩ')
    (hyperPx st sampRP) _
    (fun ω o => hyperBad_le Rg bF st hp pp₀ P sampRP sampR hRP γ ε hproj hγ hq B hB ω o) θ hθ hθt

/-- **Knowledge soundness of one HyperLNP22 attempt, over the reals**, at the best `θ`:
`ε_acc ≤ Pr[E outputs a witness of R_LU(γ)] + 2/#C + (K·ε_proj + q^{−k} + B/#R + (μ#𝒯 + 3μ + 3)/#𝔽) +
Adv^MSIS(hyperRed₁) + 2 √Adv^MSIS(hyperRed₂)`. -/
theorem hyper_ks_real [SampleableType R] [SampleableType 𝔽] (hη : 0 ≤ η)
    (hstar : ∀ c ∈ C, Rg.star c = c) (hunit : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → IsUnit (c - c'))
    (hshort : ∀ c ∈ C, ∀ c' ∈ C, ShortMul Rg η (c - c')) (sampR : ProbComp (RCh d K st.x0.mi))
    (hRP : 𝒟[sampR] = liftM sampRP) (ε : ℝ) (hε : 0 ≤ ε)
    (hproj : ∀ i, Projection q ((fun Rc => Rc i) <$> sampR) (ENNReal.ofReal ε))
    (hγ : ∀ i, 2 * st.x0.σi i * Real.sqrt (512 / 26) ≤ γ * st.x0.bound i)
    (hq : ∀ i, γ * st.x0.bound i < q / (41 * (st.x0.mi i * d))) (B : ℕ)
    (hB : ∀ a : R, a ≠ 0 → ∀ b : R, (Finset.univ.filter fun x : R => x * a = b).card ≤ B) :
    ((hyperSpec Rg bF st hp pp₀ P Prod.fst C γ η).accGame (ksΩ μΩ') (hyperPx st sampRP)
        true).toReal ≤
      ((hyperSpec Rg bF st hp pp₀ P Prod.fst C γ η).extGame (ksΩ μΩ') (hyperPx st sampRP)
          true).toReal + 2 / Fintype.card C +
        (K * ε + ((q : ℝ) ^ k)⁻¹ + B / Fintype.card R +
          ((μ * st.tab.card + 3 * μ + 3 : ℕ) : ℝ) / Fintype.card 𝔽) +
        (msisAdv Rg (βks (hst₀ Rg bF st hp pp₀) η)
          (hyperRed₁ Rg bF st hp pp₀ μΩ' P C sampRP γ η)).toReal +
        2 * Real.sqrt (msisAdv Rg (βks (hst₀ Rg bF st hp pp₀) η)
          (hyperRed₂ Rg bF st hp pp₀ μΩ' P C sampRP γ η)).toReal := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hR0 : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hF0 : (0 : ℝ) < Fintype.card 𝔽 := by exact_mod_cast Fintype.card_pos
  have hβ0 : 0 ≤ K * ε + ((q : ℝ) ^ k)⁻¹ + B / Fintype.card R +
      ((μ * st.tab.card + 3 * μ + 3 : ℕ) : ℝ) / Fintype.card 𝔽 := by positivity
  have heq : (K : ℝ≥0∞) * ENNReal.ofReal ε + ((q : ℝ≥0∞) ^ k)⁻¹ + B / Fintype.card R +
      ((μ * st.tab.card + 3 * μ + 3 : ℕ) : ℝ≥0∞) / Fintype.card 𝔽 =
      ENNReal.ofReal (K * ε + ((q : ℝ) ^ k)⁻¹ + B / Fintype.card R +
        ((μ * st.tab.card + 3 * μ + 3 : ℕ) : ℝ) / Fintype.card 𝔽) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
      (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_inv_of_pos (pow_pos hq0 k), ENNReal.ofReal_pow hq0.le, ENNReal.ofReal_natCast,
      ENNReal.ofReal_div_of_pos hR0, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      ENNReal.ofReal_div_of_pos hF0, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have h := (hyperSpec Rg bF st hp pp₀ P Prod.fst C γ η).extract_bound_real
    (hyperSpec_sound Rg bF st hp pp₀ P Prod.fst C γ hη hstar hunit hshort) (ksΩ μΩ')
    (hyperPx st sampRP) _ hβ0 fun ω o =>
      (hyperBad_le Rg bF st hp pp₀ P sampRP sampR hRP γ _ hproj hγ hq B hB ω o).trans
        ((add_le_add le_rfl (err_le st.tab Fintype.one_lt_card)).trans (le_of_eq heq))
  rwa [hyperRed₁Game_eq, hyperRed₂Game_eq] at h

end KS

end CALLA.Hyper
