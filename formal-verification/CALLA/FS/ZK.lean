import CALLA.FS.Transform
import CALLA.FS.Cache
import CALLA.FS.Views

/-! # The Fiat–Shamir simulator and the HVZK advantage

- **The simulator** (`fsSim`).
  - It reads a tape of `T` simulator coins with a fixed law.
  - It takes the first accepted simulated view `(tr, ys)` and programs `H` at `(i, preOf … tr i)`
    with `ys i`, overwriting (`programC`).
  - It never gives up: every collision is paid on the real side (`FS/ZKProof.lean`).
- **The HVZK advantage of one attempt** (`hvzkAdv`, a `PMF` game).
  - A chooser picks the public parameters, the statement and the witness, or `inl` for no attempt.
  - The distinguisher sees the chooser's data `a` and either the real view (`FSProt.realView`) or
    the simulated one.
- **Core's game, read as a `PMF`.**
  - `chooserOf` is `Setup` followed by the adversary's `choose` from the empty cache, as a `PMF`
    (`probT`, `Core/GameTools.lean`). A failure (which never happens) or a non-honest pair gives
    `inl`.
  - The continuations are `PMF Bool`s (`boolOf`). `probOutput_bind_probT` is the bridge. -/

open OracleComp OracleSpec ENNReal

namespace CALLA.FS

/-! ## The first accepted view of a tape -/

/-- The first accepted of `T` views, in order. -/
def firstOf {V : Type} : (T : ℕ) → (Fin T → Option V) → Option V
  | 0, _ => none
  | T + 1, v => (v 0).or (firstOf T (Fin.tail v))

/-- The first accepted view of independent coins is `firstD` of one coin's view. -/
theorem firstOf_law {S V : Type} (sD : PMF S) (f : S → Option V) :
    ∀ T, (pmfPi fun _ : Fin T => sD).map (fun sc => firstOf T fun j => f (sc j)) =
      firstD (sD.map f) T
  | 0 => by
    simp only [pmfPi, firstOf, firstD]
    exact PMF.pure_map _ _
  | T + 1 => by
    rw [show pmfPi (fun _ : Fin (T + 1) => sD) = sD.bind fun c =>
        (pmfPi fun _ : Fin T => sD).map (fun t => (Fin.cons c t : Fin (T + 1) → S)) from rfl,
      firstD, ← firstOf_law sD f T, PMF.map_bind, PMF.bind_map]
    congr 1; funext c
    simp only [PMF.map_comp, Function.comp_def, firstOf, Fin.cons_zero]
    rfl

/-! ## The simulator -/

section Sim

variable {PP Stmt Wit Coin Tr X X₀ Y : Type} {r : ℕ} [DecidableEq X] [SampleableType Y]
  [Inhabited Y] (P : FSProt PP Stmt Wit Coin Tr X X₀ Y r)

omit [SampleableType Y] [Inhabited Y] in
/-- The cache `s` programmed with an accepted view `(tr, ys)`: round `i`'s point
`(i, preOf … tr i)` holds `ys i`, overwriting. -/
def FSProt.programC (s : (hSpec (Fin r × X) Y).QueryCache) (pp : PP) (x : Stmt) :
    Option (Tr × (Fin r → Y)) → (hSpec (Fin r × X) Y).QueryCache
  | none => s
  | some (tr, ys) => fun z => if z.2 = P.preOf pp x tr z.1 then some (ys z.1) else s z

/-- **The Fiat–Shamir simulator**: the first accepted simulated view of the tape, `H` programmed
at its points, and its transcript. -/
noncomputable def fsSim {SCoin : Type} (simAtt : PP → Stmt → SCoin → Option (Tr × (Fin r → Y)))
    (T : ℕ) : TSimulator PP Stmt (Option Tr) (Fin r × X) Y (Fin T → SCoin) :=
  fun pp x sc => StateT.mk fun s =>
    pure ((firstOf T fun j => simAtt pp x (sc j)).map Prod.fst,
      P.programC s pp x (firstOf T fun j => simAtt pp x (sc j)))

/-! ## The HVZK advantage of one attempt -/

/-- **The HVZK advantage of one attempt.** The chooser picks `(pp, x, w)` and data `a`, or `inl`
for no attempt (then `D₀`). The distinguisher `D` sees the chooser's outcome and the real view, or
the simulated view with a coin from `simCD`. -/
noncomputable def hvzkAdv [Fintype Y] [Nonempty Y] {SCoin E A : Type} (simCD : PMF SCoin)
    (simAtt : PP → Stmt → SCoin → Option (Tr × (Fin r → Y)))
    (chooser : PMF (E ⊕ ((PP × Stmt × Wit) × A))) (D₀ : E → PMF Bool)
    (D : (PP × Stmt × Wit) × A → Option (Tr × (Fin r → Y)) → PMF Bool) : ℝ :=
  |((chooser.bind (Sum.elim D₀ fun o =>
      (P.realView o.1.1 o.1.2.1 o.1.2.2).bind (D o))) true).toReal -
    ((chooser.bind (Sum.elim D₀ fun o =>
      (simCD.map (simAtt o.1.1 o.1.2.1)).bind (D o))) true).toReal|

/-! ## Core's game, as a `PMF` -/

/-- `Setup`, then the adversary's choice from the empty cache. -/
noncomputable def chooseRun (setup : ProbComp PP)
    (B : ZKAdv PP Stmt Wit (Option Tr) (Fin r × X) Y) :
    ProbComp (PP × (Stmt × Wit × B.St) × (hSpec (Fin r × X) Y).QueryCache) := do
  let pp ← setup
  let z ← (runRO (B.choose pp)).run ∅
  pure (pp, z)

/-- The chooser's data beyond `(pp, x, w)`: the adversary's state and the cache after `choose`. -/
abbrev ChData (B : ZKAdv PP Stmt Wit (Option Tr) (Fin r × X) Y) :=
  B.St × (hSpec (Fin r × X) Y).QueryCache

open Classical in
/-- **The chooser of Core's game**: `Setup` and `choose`, as a `PMF`. A non-honest pair (or a
failure, which never happens) gives `inl`. -/
noncomputable def chooserOf (setup : ProbComp PP) (Rh : PP → Stmt → Wit → Prop)
    (B : ZKAdv PP Stmt Wit (Option Tr) (Fin r × X) Y) :
    PMF (Unit ⊕ ((PP × Stmt × Wit) × ChData (Wit := Wit) (r := r) B)) :=
  (probT (chooseRun setup B)).map fun o => match o with
    | none => Sum.inl ()
    | some (pp, (x, w, st), s₁) =>
      if Rh pp x w then Sum.inr ((pp, x, w), (st, s₁)) else Sum.inl ()

/-- The guess phase after the view `o`: from the cache after `choose`, programmed with `o`. -/
noncomputable def FSProt.guessK (B : ZKAdv PP Stmt Wit (Option Tr) (Fin r × X) Y)
    (a : (PP × Stmt × Wit) × ChData (Wit := Wit) (r := r) B) (o : Option (Tr × (Fin r → Y))) :
    PMF Bool :=
  boolOf (probT ((runRO (B.guess a.2.1 (o.map Prod.fst))).run'
    (P.programC a.2.2 a.1.1 a.1.2.1 o)))

/-- The real prover with the tape `t`, then the guess phase. -/
noncomputable def FSProt.realCont (B : ZKAdv PP Stmt Wit (Option Tr) (Fin r × X) Y) (T : ℕ)
    (a : (PP × Stmt × Wit) × ChData (Wit := Wit) (r := r) B) (t : Fin T → Coin) : PMF Bool :=
  boolOf (probT ((runRO (fsLoop P a.1.1 a.1.2.1 a.1.2.2 T t >>= B.guess a.2.1)).run' a.2.2))

/-- **The distinguisher of the `k`-th hybrid step**: `k` simulated attempts before the view, and
`T − 1 − k` real ones after it, then the guess phase. -/
noncomputable def FSProt.hybD [Fintype Y] [Nonempty Y] {SCoin : Type} (simCD : PMF SCoin)
    (simAtt : PP → Stmt → SCoin → Option (Tr × (Fin r → Y)))
    (B : ZKAdv PP Stmt Wit (Option Tr) (Fin r × X) Y) (T k : ℕ)
    (a : (PP × Stmt × Wit) × ChData (Wit := Wit) (r := r) B) :
    Option (Tr × (Fin r → Y)) → PMF Bool :=
  hybK (simCD.map (simAtt a.1.1 a.1.2.1)) (P.realView a.1.1 a.1.2.1 a.1.2.2) (P.guessK B a) T k

/-! ## The bridges -/

variable (setup : ProbComp PP) (R Rh : PP → Stmt → Wit → Prop)
  (hsub : ∀ pp x w, Rh pp x w → R pp x w) (T : ℕ) (B : ZKAdv PP Stmt Wit (Option Tr) (Fin r × X) Y)

open Classical in
theorem fsArg_zkGameRealT_eq (t : Fin T → Coin) :
    Pr[= true | zkGameRealT setup (fsArg P R Rh hsub T) B t] =
      Pr[= true | chooseRun setup B >>= fun p => if Rh p.1 p.2.1.1 p.2.1.2.1 then
        (runRO (fsLoop P p.1 p.2.1.1 p.2.1.2.1 T t >>= B.guess p.2.1.2.2)).run' p.2.2
        else pure false] := by
  congr 1
  simp only [zkGameRealT, game, chooseRun, StateT.run'_eq, StateT.run_bind, bind_assoc, map_bind,
    pure_bind]
  rw [show StateT.run (liftM setup : RO (Fin r × X) Y PP) ∅ = setup >>= fun pp => pure (pp, ∅)
    from rfl]
  simp only [bind_assoc, pure_bind]
  congr 1; funext pp
  congr 1; funext z
  rcases Classical.em (Rh pp z.1.1 z.1.2.1) with h | h
  · simp [h, runRO_bind, StateT.run_bind, fsArg]
  · simp [h, fsArg]

open Classical in
theorem fsArg_zkGameSimT_eq {SCoin : Type} (simAtt : PP → Stmt → SCoin → Option (Tr × (Fin r → Y)))
    (sc : Fin T → SCoin) :
    Pr[= true | zkGameSimT setup (fsArg P R Rh hsub T) (fsSim P simAtt T) B sc] =
      Pr[= true | chooseRun setup B >>= fun p => if Rh p.1 p.2.1.1 p.2.1.2.1 then
        (runRO (B.guess p.2.1.2.2
          ((firstOf T fun j => simAtt p.1 p.2.1.1 (sc j)).map Prod.fst))).run'
          (P.programC p.2.2 p.1 p.2.1.1 (firstOf T fun j => simAtt p.1 p.2.1.1 (sc j)))
        else pure false] := by
  congr 1
  simp only [zkGameSimT, game, chooseRun, StateT.run'_eq, StateT.run_bind, bind_assoc, map_bind,
    pure_bind]
  rw [show StateT.run (liftM setup : RO (Fin r × X) Y PP) ∅ = setup >>= fun pp => pure (pp, ∅)
    from rfl]
  simp only [bind_assoc, pure_bind]
  congr 1; funext pp
  congr 1; funext z
  rcases Classical.em (Rh pp z.1.1 z.1.2.1) with h | h
  · simp [h, fsSim, fsArg]
  · simp [h, fsArg]

/-- **The real game as a `PMF`**: the chooser, then the tape and the real prover with the guess
phase. -/
theorem mixPr_real_eq :
    mixPr (fsArg P R Rh hsub T).tapeD (zkGameRealT setup (fsArg P R Rh hsub T) B) true =
      ((chooserOf setup Rh B).bind (Sum.elim (fun _ => PMF.pure false) fun o =>
        (pmfPi fun _ : Fin T => P.coinD).bind (P.realCont B T o))) true := by
  classical
  unfold mixPr
  simp_rw [fsArg_zkGameRealT_eq, probOutput_bind_probT]
  rw [← PMF.bind_apply, PMF.bind_comm, chooserOf, PMF.bind_map]
  congr 2
  funext o
  rcases o with _ | ⟨pp, ⟨x, w, st⟩, s₁⟩
  · simp [PMF.bind_const]
  · rcases Classical.em (Rh pp x w) with h | h
    · simp [h]
      rfl
    · simp [h, boolOf_probT_pure, PMF.bind_const]

/-- **The simulated game as a `PMF`**: the chooser, then the first accepted of `T` simulated views
and the guess phase. -/
theorem mixPr_sim_eq {SCoin : Type} (simCD : PMF SCoin)
    (simAtt : PP → Stmt → SCoin → Option (Tr × (Fin r → Y))) :
    mixPr (pmfPi fun _ : Fin T => simCD)
        (zkGameSimT setup (fsArg P R Rh hsub T) (fsSim P simAtt T) B) true =
      ((chooserOf setup Rh B).bind (Sum.elim (fun _ => PMF.pure false) fun o =>
        (firstD (simCD.map (simAtt o.1.1 o.1.2.1)) T).bind (P.guessK B o))) true := by
  classical
  unfold mixPr
  simp_rw [fsArg_zkGameSimT_eq, probOutput_bind_probT]
  rw [← PMF.bind_apply, PMF.bind_comm, chooserOf, PMF.bind_map]
  congr 2
  funext o
  rcases o with _ | ⟨pp, ⟨x, w, st⟩, s₁⟩
  · simp [PMF.bind_const]
  · rcases Classical.em (Rh pp x w) with h | h
    · simp only [Function.comp_apply, h, if_true, Option.elim_some, Sum.elim_inr]
      rw [← firstOf_law simCD (simAtt pp x) T, PMF.bind_map]
      rfl
    · simp [h, boolOf_probT_pure, PMF.bind_const]

omit [Inhabited Y] in
/-- **Hop C**: replacing the `T` real views by simulated ones costs the `T` HVZK advantages of the
hybrid steps. -/
theorem hybrids_le [Fintype Y] [Nonempty Y] {SCoin : Type} (simCD : PMF SCoin)
    (simAtt : PP → Stmt → SCoin → Option (Tr × (Fin r → Y))) :
    |(((chooserOf setup Rh B).bind (Sum.elim (fun _ => PMF.pure false) fun o =>
        (firstD (P.realView o.1.1 o.1.2.1 o.1.2.2) T).bind (P.guessK B o))) true).toReal -
      (((chooserOf setup Rh B).bind (Sum.elim (fun _ => PMF.pure false) fun o =>
        (firstD (simCD.map (simAtt o.1.1 o.1.2.1)) T).bind (P.guessK B o))) true).toReal| ≤
      ∑ k ∈ Finset.range T, hvzkAdv P simCD simAtt (chooserOf setup Rh B) (fun _ => PMF.pure false)
        (P.hybD simCD simAtt B T k) :=
  hybrid_mix_le (chooserOf setup Rh B) (fun _ => PMF.pure false)
    (fun o => simCD.map (simAtt o.1.1 o.1.2.1)) (fun o => P.realView o.1.1 o.1.2.1 o.1.2.2)
    (P.guessK B) T

end Sim

section RealView

variable {PP Stmt Wit Coin Tr X X₀ Y : Type} {r : ℕ} [Fintype Y] [Nonempty Y]
  (P : FSProt PP Stmt Wit Coin Tr X X₀ Y r)

/-- The real view is one attempt with fresh answers, the answers attached when it is accepted. -/
theorem FSProt.realView_eq_map (pp : PP) (x : Stmt) (w : Wit) :
    P.realView pp x w = (P.idealAtt pp x w).map fun o => o.1.map (·, o.2) := by
  rw [FSProt.realView_eq, FSProt.idealAtt, PMF.map_bind]
  congr 1; funext c
  rw [PMF.map_comp]
  rfl

end RealView

end CALLA.FS
