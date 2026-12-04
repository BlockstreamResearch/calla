import CALLA.FS.KSPrep
import CALLA.FS.Table
import CALLA.LNP22.Rewind

/-! # The knowledge record and the replay extractor

Knowledge soundness of the chained transform (`FS/KS.lean`) needs, of the protocol, what its
interactive extraction proof provides: a **knowledge record** (`KSRec`).

- **The last round** `ℓ` is where trees are built. Its answers decode to a challenge `c ∈ C` through
  an equivalence `Y ≃ C × Z`.
- **The extraction.** Three accepted proofs with the same last input and distinct challenges (a
  valid tree, `ValidTree`) give a solution of a hard problem (`inl`) or an opening (`inr`).
- **Binding.** Two valid trees with the same root and different openings give a solution.
- **Witnesses.** An opening whose earlier answers avoid the bad sets gives a witness.

**The extractor** (`fsExt`) is a Core `Extractor`.
0. It scans only a gated proof (`gateOK`): one whose verifier points are all in the prover's log
   with the answers it carries, and whose check holds. Such a proof is really accepted, which
   bounds the expected number of continuations.
1. It replays the prover, then the verifier, from the log followed by the verifier's entries
   (`verEntries`), up to the first fresh query to the proof's last point `p`. For a gated proof
   every verifier point is already in the log, so the replay stops within the prover's part.
2. It scans the challenges in a uniformly random order. Each visited challenge gets a fresh `z` and
   a fresh continuation from that context, until two more runs are accepted at `p` (ACK21).
3. It interprets the tree. -/

open OracleComp OracleSpec ENNReal

namespace CALLA.FS

section Rec

variable {PP Stmt Wit Coin Tr X X₀ Y : Type} {r : ℕ} (P : FSProt PP Stmt Wit Coin Tr X X₀ Y r)

/-- **A valid tree** at the last round `ℓ`: three accepted chained proofs with the same last input
and pairwise distinct decoded challenges. -/
def ValidTree {C Z : Type} (ℓ : Fin r) (eY : Y ≃ C × Z) (pp : PP) (x : Stmt)
    (ts : Fin 3 → Tr × (Fin r → Y)) : Prop :=
  (∀ k, P.chain.check pp x (ts k).2 (ts k) = true) ∧
    (∀ k k', P.chain.preOf pp x (ts k) ℓ = P.chain.preOf pp x (ts k') ℓ) ∧
    Function.Injective fun k => (eY ((ts k).2 ℓ)).1

/-- **The knowledge record** of a staged protocol, for the relation `R`. -/
structure KSRec [Fintype Y] [Nonempty Y] (R : PP → Stmt → Wit → Prop) (C Z Op Sol : Type) where
  /-- The last round, where trees are built. -/
  ℓ : Fin r
  /-- Its answers decode to a challenge and the rest. -/
  eY : Y ≃ C × Z
  /-- The statements a prover may output. -/
  Good : PP → Stmt → Prop
  /-- All rounds of one transcript have the same root (first message). -/
  root_preOf : ∀ pp x (t : Tr × (Fin r → Y)) i,
    P.root (P.chain.preOf pp x t i).1 = P.root (P.chain.preOf pp x t ℓ).1
  /-- The last input binds the statement. -/
  stmt_bind : ∀ pp x x' (t t' : Tr × (Fin r → Y)),
    P.chain.preOf pp x t ℓ = P.chain.preOf pp x' t' ℓ → x = x'
  /-- A tree's solution or opening. -/
  extract : PP → Stmt → (Fin 3 → Tr × (Fin r → Y)) → Sol ⊕ Op
  /-- The solution from two trees with the same root. -/
  two : PP → Stmt → (Fin 3 → Tr × (Fin r → Y)) → Stmt → (Fin 3 → Tr × (Fin r → Y)) → Sol
  /-- The witness of an opening, read off the tree it came from (e.g. the short parts of a
  relaxed opening). -/
  wit : PP → Stmt → (Fin 3 → Tr × (Fin r → Y)) → Op → Wit
  /-- The bad answers of an earlier round's input, for an opening. -/
  Bad : PP → Op → Fin r × (X × (Fin r → Option Y)) → Y → Prop
  /-- The hard problem. -/
  IsSol : PP → Sol → Prop
  /-- A bound on the bad sets. -/
  ε : ℝ≥0∞
  hBad : ∀ pp o z, (PMF.uniformOfFintype Y).toOuterMeasure {y | Bad pp o z y} ≤ ε
  h_in : ∀ pp x ts s, Good pp x → ValidTree P ℓ eY pp x ts → extract pp x ts = Sum.inl s →
    IsSol pp s
  h_two : ∀ pp x ts x' ts' o o', Good pp x → Good pp x' → ValidTree P ℓ eY pp x ts →
    ValidTree P ℓ eY pp x' ts' →
    P.root (P.chain.preOf pp x (ts 0) ℓ).1 = P.root (P.chain.preOf pp x' (ts' 0) ℓ).1 →
    extract pp x ts = Sum.inr o → extract pp x' ts' = Sum.inr o' → o ≠ o' →
    IsSol pp (two pp x ts x' ts')
  h_wit : ∀ pp x ts o, Good pp x → ValidTree P ℓ eY pp x ts → extract pp x ts = Sum.inr o →
    (∀ i : Fin r, i < ℓ → ¬ Bad pp o (i, P.chain.preOf pp x (ts 0) i) ((ts 0).2 i)) →
    R pp x (wit pp x ts o)

end Rec

/-! ## Scanning in `ProbComp` -/

section ScanM

variable {C T : Type}

/-- The lazy scan, as a computation: each visited entry is drawn when visited, until `k` are
accepted. -/
noncomputable def scanM (get : C → ProbComp (Option T)) : List C → ℕ → ProbComp (List (C × T))
  | [], _ => pure []
  | _ :: _, 0 => pure []
  | c :: l, k + 1 => do
      let o ← get c
      match o with
      | some t => (fun u => (c, t) :: u) <$> scanM get l k
      | none => scanM get l (k + 1)

/-- A computation's law, its failure folded into `none`. -/
noncomputable def lawO {α : Type} (g : ProbComp (Option α)) : PMF (Option α) :=
  (probT g).map Option.join

theorem probT_map {α β : Type} (f : α → β) (g : ProbComp α) :
    probT (f <$> g) = (probT g).map (Option.map f) := by
  rw [← bind_pure_comp, probT_bind, PMF.map]
  congr 1; funext o
  rcases o with _ | a
  · rfl
  · simp [probT_pure]

/-- **The scan's law is the lazy `PMF` scan** of the entries' laws. -/
theorem probT_scanM (get : C → ProbComp (Option T)) :
    ∀ (l : List C) (k : ℕ), probT (scanM get l k) = (scanL (fun c => lawO (get c)) l k).map some
  | [], _ => by simp [scanM, scanL, probT_pure, PMF.pure_map]
  | _ :: _, 0 => by simp [scanM, scanL, probT_pure, PMF.pure_map]
  | c :: l, k + 1 => by
    simp only [scanM, scanL, probT_bind, lawO, PMF.bind_map]
    rw [PMF.map_bind]
    refine bind_congr_support _ fun o ho => ?_
    rcases o with _ | _ | t
    · exact absurd ho (by rw [PMF.mem_support_iff, probT_none]; simp)
    · simp only [Option.elim_some, Function.comp_apply, Option.join, Option.bind]
      exact probT_scanM get l (k + 1)
    · simp only [Option.elim_some, Function.comp_apply, Option.join, Option.bind, id]
      rw [probT_map, probT_scanM get l k, PMF.map_comp, PMF.map_comp]
      rfl

end ScanM

/-! ## The replay extractor -/

section Ext

variable {PP Stmt Wit Coin Tr X X₀ Y : Type} {r : ℕ} [DecidableEq X] [DecidableEq Y]
  [SampleableType Y] [Inhabited Y] [Fintype Y] [Nonempty Y]
  (P : FSProt PP Stmt Wit Coin Tr X X₀ Y r)

/-- **The combined run**: the prover, then the verifier on its output. -/
noncomputable def ksMain
    (Pv : Prover PP Stmt (Option (Tr × (Fin r → Y))) (Fin r × (X × (Fin r → Option Y))) Y)
    (pp : PP) :
    OracleComp (spec (Fin r × (X × (Fin r → Option Y))) Y)
      ((Stmt × Option (Tr × (Fin r → Y))) × Bool) :=
  Pv pp >>= fun o => fsVerify P.chain pp o.1 o.2 >>= fun ok => pure (o, ok)

open Classical in
/-- The proof of a run accepted with its last input at `p` (round `ℓ`), if any. -/
noncomputable def accAt (ℓ : Fin r) (p : X × (Fin r → Option Y)) (pp : PP)
    (res : (Stmt × Option (Tr × (Fin r → Y))) × Bool) : Option (Tr × (Fin r → Y)) :=
  match res with
  | ((x', some t'), true) => if P.chain.preOf pp x' t' ℓ = p then some t' else none
  | _ => none

omit [DecidableEq Y] [SampleableType Y] [Fintype Y] [Nonempty Y] in
/-- The verifier's rounds query `H` at most `k` times. -/
theorem askRounds_queryBound {X' : Type} [DecidableEq X'] (g : Fin r → (Fin r → Y) → X') :
    ∀ k, IsQueryBoundP (askRounds g k) IsHQuery k
  | 0 => by simp [askRounds]
  | k + 1 => by
    simp only [askRounds]
    refine isQueryBoundP_bind (askRounds_queryBound g k) fun ys _ => ?_
    split_ifs with h
    · exact (isQueryBoundP_query_bind_iff (spec := spec (Fin r × X') Y) _ _ _ _).mpr
        ⟨Or.inr Nat.one_pos, fun _ => isQueryBoundP_pure _ _ _⟩
    · exact isQueryBoundP_pure _ _ _

omit [SampleableType Y] [Fintype Y] [Nonempty Y] in
/-- **The combined run** queries `H` at most `Q + r` times when the prover does at most `Q`. -/
theorem ksMain_queryBound
    (Pv : Prover PP Stmt (Option (Tr × (Fin r → Y))) (Fin r × (X × (Fin r → Option Y))) Y)
    (pp : PP) (Q : ℕ) (hQ : IsQueryBoundP (Pv pp) IsHQuery Q) :
    IsQueryBoundP (ksMain P Pv pp) IsHQuery (Q + r) := by
  refine isQueryBoundP_bind hQ fun o _ => ?_
  refine (isQueryBoundP_bind (n := r) (m := 0) ?_ fun _ _ => isQueryBoundP_pure _ _ _).mono
    (by omega)
  rcases o with ⟨x, _ | t⟩
  · exact isQueryBoundP_pure _ _ _
  · simp only [fsVerify]
    exact (isQueryBoundP_bind (m := 0) (askRounds_queryBound _ r)
      fun _ _ => isQueryBoundP_pure _ _ _).mono (by omega)

variable {R : PP → Stmt → Wit → Prop} {C Z Op Sol : Type} [Fintype C] [Nonempty C]
  [DecidableEq C] [Fintype Z] [Nonempty Z] [SampleableType Z] [Inhabited Wit]

/-- One scanned challenge `c`: a fresh `z`, then the continuation from the context, read as an
acceptance at the same last input. The original challenge `c₀` is skipped. -/
noncomputable def scanEntry (K : KSRec P R C Z Op Sol) (pp : PP) (x : Stmt)
    (t : Tr × (Fin r → Y))
    (ctx : Ctx (Fin r × (X × (Fin r → Option Y))) Y ((Stmt × Option (Tr × (Fin r → Y))) × Bool))
    (c : C) : ProbComp (Option (Tr × (Fin r → Y))) :=
  if c = (K.eY (t.2 K.ℓ)).1 then pure none else do
    let z ← $ᵗ Z
    let res ← resume ctx (K.eY.symm (c, z))
    pure (accAt P K.ℓ (P.chain.preOf pp x t K.ℓ) pp res.1)

/-- The tree from the scan's finds, when it found two. -/
def twoOf {T : Type} (t : T) (found : List (C × T)) : Option (Fin 3 → T) :=
  match found with
  | [(_, t₁), (_, t₂)] => some ![t, t₁, t₂]
  | _ => none

omit [Fintype C] [Nonempty C] [DecidableEq C] in
theorem twoOf_eq_none {T : Type} (t : T) (found : List (C × T)) :
    twoOf t found = none ↔ found.length ≠ 2 := by
  rcases found with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp [twoOf]

/-- **The found tree, from a history**: replay it to the first fresh query to the proof's last
point, then scan the challenges in a uniformly random order until two more accepted runs. -/
noncomputable def fsTreeFrom (K : KSRec P R C Z Op Sol)
    (Pv : Prover PP Stmt (Option (Tr × (Fin r → Y))) (Fin r × (X × (Fin r → Option Y))) Y)
    (pp : PP) (x : Stmt) (t : Tr × (Fin r → Y))
    (hist : QueryLog (spec (Fin r × (X × (Fin r → Option Y))) Y)) :
    ProbComp (Option (Fin 3 → Tr × (Fin r → Y))) :=
  match replayTo (K.ℓ, P.chain.preOf pp x t K.ℓ) hist (ksMain P Pv pp) ∅ [] with
  | none => pure none
  | some ctx => do
    let σ ← (letI := SampleableType.ofFintype (Equiv.Perm C); $ᵗ (Equiv.Perm C))
    let found ← scanM (scanEntry P K pp x t ctx) (LNP22.permList σ) 2
    pure (twoOf t found)

/-- **The gate**: every point the verifier queries is in the prover's log with the answer the
proof carries, and the check holds. A gated proof is accepted by the real verifier. -/
def gateOK (pp : PP) (x : Stmt) (t : Tr × (Fin r → Y))
    (log : QueryLog (spec (Fin r × (X × (Fin r → Option Y))) Y)) : Prop :=
  (∀ i : Fin r, (⟨Sum.inr (i, P.chain.preOf pp x t i), t.2 i⟩ :
    (q : (spec (Fin r × (X × (Fin r → Option Y))) Y).Domain) ×
      (spec (Fin r × (X × (Fin r → Option Y))) Y).Range q) ∈ log) ∧
    P.chain.check pp x t.2 t = true

open Classical in
/-- **The found tree**: for a gated proof, from the prover's log followed by the verifier's entries
of the proof. -/
noncomputable def fsTree (K : KSRec P R C Z Op Sol)
    (Pv : Prover PP Stmt (Option (Tr × (Fin r → Y))) (Fin r × (X × (Fin r → Option Y))) Y)
    (pp : PP) (x : Stmt) (π : Option (Tr × (Fin r → Y)))
    (log : QueryLog (spec (Fin r × (X × (Fin r → Option Y))) Y)) :
    ProbComp (Option (Fin 3 → Tr × (Fin r → Y))) :=
  match π with
  | none => pure none
  | some t =>
    if gateOK P pp x t log then fsTreeFrom P K Pv pp x t (log ++ verEntries P pp x t)
    else pure none

/-- The witness read from a found tree: `wit` of its opening, `default` otherwise. -/
noncomputable def witOfTree (K : KSRec P R C Z Op Sol) (pp : PP) (x : Stmt) :
    Option (Fin 3 → Tr × (Fin r → Y)) → Wit
  | some ts => match K.extract pp x ts with
    | Sum.inr o => K.wit pp x ts o
    | Sum.inl _ => default
  | none => default

/-- **The replay extractor**: the found tree's witness, for a gated proof. -/
noncomputable def fsExt (K : KSRec P R C Z Op Sol) :
    Extractor PP Stmt Wit (Option (Tr × (Fin r → Y))) (Fin r × (X × (Fin r → Option Y))) Y :=
  fun Pv pp x π log => witOfTree P K pp x <$> fsTree P K Pv pp x π log

end Ext

end CALLA.FS
