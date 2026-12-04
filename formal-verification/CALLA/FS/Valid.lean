import CALLA.FS.Tree
import CALLA.FS.Root

/-! # Found trees are valid

Every tree the extractor finds on a real accepted run is a valid tree (`treeOf_valid`). It is three
accepted chained proofs with the same statement and last input, and three distinct decoded
challenges. This is what the record's extraction, binding and witness fields consume.

- **The scan's finds** (`mem_support_scanM`) are distinct entries of the scanned list, each found
  by its continuation.
- **A cached point's fresh context** (`fresh_ctx`): a point a real run cached has a context in
  `upTo`'s support, from which the run resumed.
- **The scanned runs are real runs** (`mem_support_runH_of_resume`), accepted at the same last
  input. So they have the same statement (`stmt_bind`), and the challenge they were run with.
- **The prover's output** (`ksMain_out`): an accepted run's statement is one the prover can
  output, so the record's `Good` applies. -/

open OracleComp OracleSpec ENNReal

namespace CALLA.FS

/-- **The scan's finds** are a sublist of the scanned list, each found by its continuation. -/
theorem mem_support_scanM {C T : Type} (get : C → ProbComp (Option T)) :
    ∀ (l : List C) (k : ℕ) (found : List (C × T)), found ∈ support (scanM get l k) →
      (found.map Prod.fst).Sublist l ∧ ∀ e ∈ found, some e.2 ∈ support (get e.1)
  | [], _, found, h => by
    simp only [scanM, support_pure, Set.mem_singleton_iff] at h
    subst h; simp
  | _ :: _, 0, found, h => by
    simp only [scanM, support_pure, Set.mem_singleton_iff] at h
    subst h; simp
  | c :: l, k + 1, found, h => by
    simp only [scanM, support_bind, Set.mem_iUnion₂] at h
    obtain ⟨o, ho, h⟩ := h
    rcases o with _ | t
    · obtain ⟨hs, he⟩ := mem_support_scanM get l (k + 1) found h
      exact ⟨hs.cons c, he⟩
    · simp only [support_map, Set.mem_image] at h
      obtain ⟨found', hf, rfl⟩ := h
      obtain ⟨hs, he⟩ := mem_support_scanM get l k found' hf
      refine ⟨by simpa using hs.cons_cons c, fun e he' => ?_⟩
      rcases List.mem_cons.mp he' with rfl | he'
      · exact ho
      · exact he e he'

section Runs

variable {X Y : Type} [DecidableEq X] [SampleableType Y]

/-- **A run's output is a possible output** of the computation. -/
theorem runH_mem_support {α : Type} (oa : OracleComp (spec X Y) α) :
    ∀ (s : (hSpec X Y).QueryCache) (h : QueryLog (spec X Y))
      (z : α × (hSpec X Y).QueryCache × QueryLog (spec X Y)), z ∈ support (runH oa s h) →
        z.1 ∈ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s h z hz
    rw [runH_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; simp
  | query_bind t k ih =>
    intro s h z hz
    rw [support_bind, Set.mem_iUnion₂]
    rcases t with n | x
    · rw [runH_inl, support_bind, Set.mem_iUnion₂] at hz
      obtain ⟨u, -, hz⟩ := hz
      exact ⟨u, (mem_support_liftM_iff _ _).mpr ⟨u, rfl⟩, ih u s _ z hz⟩
    · cases hs : s x with
      | some y =>
        rw [runH_inr_some x k s h y hs] at hz
        exact ⟨y, (mem_support_liftM_iff _ _).mpr ⟨y, rfl⟩, ih y s _ z hz⟩
      | none =>
        rw [runH_inr_none x k s h hs, support_bind, Set.mem_iUnion₂] at hz
        obtain ⟨u, -, hz⟩ := hz
        exact ⟨u, (mem_support_liftM_iff _ _).mpr ⟨u, rfl⟩, ih u _ _ z hz⟩

/-- **A cached point's fresh context**: a point a real run (from `∅`) cached was freshly queried
at a context in `upTo`'s support, from which the run resumed with its cached answer. -/
theorem fresh_ctx {α : Type} (oa : OracleComp (spec X Y) α)
    (z : α × (hSpec X Y).QueryCache × QueryLog (spec X Y)) (hz : z ∈ support (runH oa ∅ []))
    (p : X) (y : Y) (hp : z.2.1 p = some y) :
    ∃ j c, Sum.inr c ∈ support (upTo j oa ∅ []) ∧ z ∈ support (resume c y) ∧ c.pt = p ∧
      replayN j z.2.2 oa ∅ [] = some (c, y) := by
  obtain ⟨L₀, hL₀, j, c', y', hR, hpt, hy⟩ :=
    exists_replayN_of_new oa ∅ [] z hz p rfl (by rw [hp]; simp)
  rw [hp] at hy
  obtain rfl := Option.some_injective _ hy
  rw [List.nil_append] at hL₀
  rw [← hL₀] at hR
  have hz' := hz
  rw [mem_support_iff_of_evalDist_eq (runH_eq_upTo oa j ∅ []), support_bind,
    Set.mem_iUnion₂] at hz'
  obtain ⟨o, ho, hzo⟩ := hz'
  rcases o with r₀ | c
  · obtain ⟨L₁, hH, hR'⟩ := replayN_done oa j ∅ [] r₀ ho
    rw [Sum.elim_inl, support_pure, Set.mem_singleton_iff] at hzo
    subst hzo
    rw [hH, List.nil_append, hR'] at hR
    simp at hR
  · simp only [Sum.elim_inr, support_bind, Set.mem_iUnion₂] at hzo
    obtain ⟨y'', -, hzr⟩ := hzo
    obtain ⟨L, hL, hR''⟩ := replayN_resume oa j ∅ [] c ho y'' z hzr
    rw [List.nil_append] at hL
    rw [← hL, hR] at hR''
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some_injective _ hR'')
    exact ⟨j, c', ho, hzr, hpt, hR⟩

end Runs

section Game

variable {PP Stmt Wit Coin Tr X X₀ Y : Type} {r : ℕ} [DecidableEq X] [DecidableEq Y]
  [SampleableType Y] [Inhabited Y] [Fintype Y] [Nonempty Y]
  (P : FSProt PP Stmt Wit Coin Tr X X₀ Y r)

omit [Fintype Y] [Nonempty Y] in
/-- **An accepted combined run** passes the check with the answers its proof carries, and its
statement and proof are a possible output of the prover. -/
theorem ksMain_out
    (Pv : Prover PP Stmt (Option (Tr × (Fin r → Y))) (Fin r × (X × (Fin r → Option Y))) Y)
    (pp : PP) (z) (hz : z ∈ support (runH (ksMain P Pv pp) ∅ [])) :
    z.1.1 ∈ support (Pv pp) ∧ ∀ x t, z.1 = ((x, some t), true) →
      P.chain.check pp x t.2 t = true := by
  refine ⟨?_, fun x t h1 => ?_⟩
  · have h := runH_mem_support _ _ _ z hz
    rw [ksMain, support_bind, Set.mem_iUnion₂] at h
    obtain ⟨o, ho, h⟩ := h
    simp only [support_bind, Set.mem_iUnion₂, support_pure, Set.mem_singleton_iff] at h
    obtain ⟨ok, -, h⟩ := h
    rw [h]; exact ho
  · rw [ksMain, mem_support_iff_of_evalDist_eq (runH_bind _ _ _ _), support_bind,
      Set.mem_iUnion₂] at hz
    obtain ⟨r₁, -, hz⟩ := hz
    rw [mem_support_iff_of_evalDist_eq (runH_bind _ _ _ _), support_bind, Set.mem_iUnion₂] at hz
    obtain ⟨r₂, hr₂, hz⟩ := hz
    rw [runH_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp only [Prod.mk.injEq] at h1
    obtain ⟨h11, hok⟩ := h1
    have hπ : r₁.1.2 = some t := by rw [h11]
    have hx : r₁.1.1 = x := by rw [h11]
    rw [hπ] at hr₂
    simp only [fsVerify] at hr₂
    rw [mem_support_iff_of_evalDist_eq (runH_bind _ _ _ _), support_bind,
      Set.mem_iUnion₂] at hr₂
    obtain ⟨w, -, hr₂⟩ := hr₂
    rw [runH_pure, support_pure, Set.mem_singleton_iff] at hr₂
    rw [hr₂] at hok
    have hck := (FSProt.chain_check_iff P pp _ _ t).mp hok
    rw [← hx, ← hck.1]
    exact hok

omit [SampleableType Y] [Inhabited Y] [Fintype Y] [Nonempty Y] in
/-- An acceptance at a last input is an accepted run with that input. -/
theorem accAt_eq_some (ℓ : Fin r) (p : X × (Fin r → Option Y)) (pp : PP)
    (o : (Stmt × Option (Tr × (Fin r → Y))) × Bool) (t' : Tr × (Fin r → Y))
    (h : accAt P ℓ p pp o = some t') :
    ∃ x', o = ((x', some t'), true) ∧ P.chain.preOf pp x' t' ℓ = p := by
  rcases o with ⟨⟨x', _ | t''⟩, _ | _⟩ <;> simp only [accAt, reduceCtorEq] at h
  split_ifs at h with he
  obtain rfl := Option.some_injective _ h
  exact ⟨x', rfl, he⟩

variable {R : PP → Stmt → Wit → Prop} {C Z Op Sol : Type} [Fintype C] [Nonempty C]
  [DecidableEq C] [Fintype Z] [Nonempty Z] [SampleableType Z] [Inhabited Wit]

omit [Fintype C] [Nonempty C] [Fintype Z] [Nonempty Z] [Inhabited Wit] in
/-- **A scanned find**: run from a real context at the proof's last input, with another
challenge, it is accepted with the same statement and last input, and that challenge. -/
theorem scanned_valid (K : KSRec P R C Z Op Sol)
    (Pv : Prover PP Stmt (Option (Tr × (Fin r → Y))) (Fin r × (X × (Fin r → Option Y))) Y)
    (pp : PP) (x : Stmt) (t : Tr × (Fin r → Y)) (j : ℕ)
    (c : Ctx (Fin r × (X × (Fin r → Option Y))) Y ((Stmt × Option (Tr × (Fin r → Y))) × Bool))
    (hc : Sum.inr c ∈ support (upTo j (ksMain P Pv pp) ∅ []))
    (hpt : c.pt = (K.ℓ, P.chain.preOf pp x t K.ℓ)) (c' : C) (t' : Tr × (Fin r → Y))
    (h : some t' ∈ support (scanEntry P K pp x t c c')) :
    c' ≠ (K.eY (t.2 K.ℓ)).1 ∧ P.chain.check pp x t'.2 t' = true ∧
      P.chain.preOf pp x t' K.ℓ = P.chain.preOf pp x t K.ℓ ∧ (K.eY (t'.2 K.ℓ)).1 = c' := by
  unfold scanEntry at h
  split_ifs at h with hc'
  · simp at h
  simp only [support_bind, Set.mem_iUnion₂, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨zz, -, res, hres, hacc⟩ := h
  obtain ⟨x', hres1, hpre⟩ := accAt_eq_some P K.ℓ _ pp res.1 t' hacc.symm
  have hx : x' = x := K.stmt_bind pp x' x t' t hpre
  subst hx
  have hrun := mem_support_runH_of_resume _ j ∅ [] c hc _ res hres
  obtain ⟨-, hck⟩ := ksMain_out P Pv pp res hrun
  obtain ⟨x'', t'', h1, hC⟩ := ksMain_accept P Pv pp res hrun (by rw [hres1])
  rw [hres1] at h1
  simp only [Prod.mk.injEq, Option.some.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨-, hy⟩ := resume_replay _ j ∅ [] c hc _ res hres
  refine ⟨hc', hck _ _ hres1, hpre, ?_⟩
  have h2 := hC K.ℓ
  rw [hpre, ← hpt, hy] at h2
  rw [← Option.some_injective _ h2]
  simp

omit [Fintype C] [Nonempty C] [DecidableEq C] in
theorem twoOf_eq_some {T : Type} (t : T) (found : List (C × T)) (ts : Fin 3 → T)
    (h : twoOf t found = some ts) :
    ∃ c₁ t₁ c₂ t₂, found = [(c₁, t₁), (c₂, t₂)] ∧ ts = ![t, t₁, t₂] := by
  rcases found with _ | ⟨⟨c₁, t₁⟩, _ | ⟨⟨c₂, t₂⟩, _ | ⟨a, l⟩⟩⟩ <;> simp [twoOf] at h
  exact ⟨c₁, t₁, c₂, t₂, rfl, h.symm⟩

omit [Nonempty C] [Fintype Z] [Nonempty Z] [Inhabited Wit] in
/-- **Found trees are valid**: on a real accepted run, a found tree starts with the run's proof,
and is a valid tree at its statement. -/
theorem treeOf_valid (K : KSRec P R C Z Op Sol)
    (Pv : Prover PP Stmt (Option (Tr × (Fin r → Y))) (Fin r × (X × (Fin r → Option Y))) Y)
    (pp : PP) (z) (hz : z ∈ support (runH (ksMain P Pv pp) ∅ []))
    (ts : Fin 3 → Tr × (Fin r → Y)) (hts : some ts ∈ support (treeOf P K Pv pp z)) :
    ∃ x t, z.1 = ((x, some t), true) ∧ ts 0 = t ∧ ValidTree P K.ℓ K.eY pp x ts := by
  obtain ⟨⟨⟨x, π⟩, ok⟩, cz, hzl⟩ := z
  rcases π with _ | t
  · simp [treeOf] at hts
  rcases ok with _ | _
  · simp [treeOf] at hts
  refine ⟨x, t, rfl, ?_⟩
  obtain ⟨x₀, t₀, h1, hC⟩ := ksMain_accept P Pv pp _ hz rfl
  simp only [Prod.mk.injEq, Option.some.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨j, c, hc, hzres, hpt, -⟩ :=
    fresh_ctx (ksMain P Pv pp) _ hz (K.ℓ, P.chain.preOf pp x t K.ℓ) _ (hC K.ℓ)
  obtain ⟨⟨L, hL, hRT⟩, -⟩ := resume_replay _ j ∅ [] c hc _ _ hzres
  rw [List.nil_append] at hL
  simp only at hL
  change some ts ∈ support (fsTreeFrom P K Pv pp x t hzl) at hts
  rw [fsTreeFrom, ← hpt, hL, hRT] at hts
  simp only [support_bind, Set.mem_iUnion₂, support_pure, Set.mem_singleton_iff] at hts
  obtain ⟨σ, -, found, hfound, hts⟩ := hts
  obtain ⟨c₁, t₁, c₂, t₂, rfl, rfl⟩ := twoOf_eq_some t found ts hts.symm
  obtain ⟨hsub, hget⟩ := mem_support_scanM _ _ _ _ hfound
  have hnd : ([c₁, c₂] : List C).Nodup := (LNP22.permList_nodup σ).sublist (by simpa using hsub)
  have hne : c₁ ≠ c₂ := by simpa using hnd
  obtain ⟨h₁, hck₁, hp₁, hd₁⟩ := scanned_valid P K Pv pp x t j c hc hpt c₁ t₁
    (hget (c₁, t₁) (by simp))
  obtain ⟨h₂, hck₂, hp₂, hd₂⟩ := scanned_valid P K Pv pp x t j c hc hpt c₂ t₂
    (hget (c₂, t₂) (by simp))
  have hck₀ := (ksMain_out P Pv pp _ hz).2 x t rfl
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact hck₀
    · exact hck₁
    · exact hck₂
  · intro k k'
    have hk : ∀ k : Fin 3, P.chain.preOf pp x (![t, t₁, t₂] k) K.ℓ =
        P.chain.preOf pp x t K.ℓ := by
      intro k
      fin_cases k
      · rfl
      · exact hp₁
      · exact hp₂
    rw [hk k, hk k']
  · intro k k' hkk
    fin_cases k <;> fin_cases k' <;>
      simp_all [Ne.symm h₁, Ne.symm h₂, Ne.symm hne]

end Game

end CALLA.FS
