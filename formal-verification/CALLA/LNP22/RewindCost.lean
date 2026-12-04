import CALLA.LNP22.Extract

/-! # The extractor's expected number of prover runs (ACK21)

Knowledge soundness needs an efficient extractor: the MSIS terms of the bounds are meaningful only
if the reductions running it are efficient. The formalization models no running time. It counts
the substance instead: the number of prover runs, that is evaluations of the acceptance predicate
`A` at a last challenge.

- **The algorithm** (`scanStop`). Go through the other last challenges in the order `σ`, evaluate
  `A` on each, and stop at the second acceptance. It returns the accepted challenges and the
  number of evaluations.
- **It is `scan`** (`scan_eq_scanStop`). `findTree`'s `scan` outputs the same pair, so the count is
  the cost of the algorithm the extractor runs.
- **The count** (`scanRuns_eq_card`). A challenge is examined iff fewer than two accepted
  challenges precede it.
- **Symmetry** (`sum_rank_lt_two_eq`). In a uniformly random order, all elements of a set `S` have
  the same chance to be among its first two. At most two are, so each has chance at most
  `2/#S`.
- **The bound** (`findTreeRuns_expect_le`).
  - With `a` accepted challenges out of `N`, the scan examines at most `2N/a` challenges in
    expectation (`sum_scanRuns_le`: `2 + (N − a)·2/a`), and at most `N − 1` always.
  - The first run always happens; the scan happens with probability `a/N`. So the total is at
    most `1 + (a/N)·(2N/a) = 3`.
  - So the extractor and `red₁` run the prover at most `3` times in expectation, and `red₂` at
    most `6` (`red₂Runs_expect_le`).
- **The link to the algorithms** (`findTreeCost`). The joint law of `findTree`'s output and its
  count has marginals `findTree` and `findTreeRuns` (`findTreeCost_fst`, `findTreeCost_snd`).
  `extractor`, `red₁` and `red₂` are post-processings of it (`TreeSpec.extractor_eq_cost`,
  `red₁_eq_cost`, `red₂_eq_cost`).
- **Locality** (`scanStop_congr`). The scan's result depends on `A` only on the challenges it
  examines. -/

open ENNReal Finset

namespace CALLA.LNP22

/-! ## The early-stopping scan -/

section Stop

variable {α : Type} (A : α → Prop) [DecidablePred A]

/-- **The early-stopping scan**: evaluate `A` on the elements of `l` in order and stop at the
`k`-th acceptance. Returns the accepted elements and the number of evaluations. -/
def scanStop : ℕ → List α → List α × ℕ
  | 0, _ => ([], 0)
  | _ + 1, [] => ([], 0)
  | k + 1, a :: l =>
    if A a then ((a :: (scanStop k l).1), (scanStop k l).2 + 1)
    else ((scanStop (k + 1) l).1, (scanStop (k + 1) l).2 + 1)

/-- Its output: the first `k` accepted elements. -/
theorem scanStop_fst : ∀ (k : ℕ) (l : List α), (scanStop A k l).1 = (l.filter A).take k
  | 0, l => by simp [scanStop]
  | _ + 1, [] => by simp [scanStop]
  | k + 1, a :: l => by
    by_cases h : A a
    · simp [scanStop, h, scanStop_fst k l]
    · simp [scanStop, h, scanStop_fst (k + 1) l]

/-- **Its number of evaluations**, for a list sorted by an injective key `f`: the elements with
fewer than `k` accepted ones before them. -/
theorem scanStop_snd {β : Type} [LinearOrder β] (f : α → β) [DecidableEq α] :
    ∀ (k : ℕ) (l : List α), l.Pairwise (fun x y => f x < f y) →
      (scanStop A k l).2 =
        (l.toFinset.filter fun x => (l.toFinset.filter fun y => A y ∧ f y < f x).card < k).card
  | 0, l, _ => by simp [scanStop]
  | _ + 1, [], _ => by simp [scanStop]
  | k + 1, a :: l, hs => by
    have ha : ∀ y ∈ l, f a < f y := fun y hy => List.rel_of_pairwise_cons hs hy
    have hl := hs.of_cons
    have hna : a ∉ l := fun h => lt_irrefl _ (ha a h)
    have hcount : ∀ x ∈ l, ((insert a l.toFinset).filter fun y => A y ∧ f y < f x).card =
        (if A a then 1 else 0) + (l.toFinset.filter fun y => A y ∧ f y < f x).card := by
      intro x hx
      rw [Finset.filter_insert]
      by_cases h : A a
      · rw [if_pos ⟨h, ha x hx⟩, Finset.card_insert_of_notMem (by simp [hna]), if_pos h]
        ring
      · rw [if_neg (fun h' => h h'.1), if_neg h, zero_add]
    have ha0 : ((insert a l.toFinset).filter fun y => A y ∧ f y < f a).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy ⟨_, hlt⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact lt_irrefl _ hlt
      · exact lt_asymm hlt (ha y (List.mem_toFinset.mp hy))
    rw [List.toFinset_cons, Finset.filter_insert, if_pos (by rw [ha0]; omega),
      Finset.card_insert_of_notMem (by simp [hna])]
    have key : (l.toFinset.filter fun x =>
        ((insert a l.toFinset).filter fun y => A y ∧ f y < f x).card < k + 1) =
        l.toFinset.filter fun x =>
          (l.toFinset.filter fun y => A y ∧ f y < f x).card < (if A a then k else k + 1) := by
      refine Finset.filter_congr fun x hx => ?_
      rw [hcount x (List.mem_toFinset.mp hx)]
      split_ifs <;> omega
    rw [key]
    by_cases h : A a
    · simp only [scanStop, h, if_true]
      rw [scanStop_snd f k l hl]
    · simp only [scanStop, h, if_false]
      rw [scanStop_snd f (k + 1) l hl]

/-- **Locality**: the scan's result depends on `A` only on the elements it examines. -/
theorem scanStop_congr (A' : α → Prop) [DecidablePred A'] :
    ∀ (k : ℕ) (l : List α), (∀ x ∈ l.take (scanStop A k l).2, (A x ↔ A' x)) →
      scanStop A' k l = scanStop A k l
  | 0, l, _ => by simp [scanStop]
  | _ + 1, [], _ => by simp [scanStop]
  | k + 1, a :: l, h => by
    have ha : A a ↔ A' a := h a (by
      by_cases hA : A a <;> simp [scanStop, hA])
    by_cases hA : A a
    · have hA' : A' a := ha.mp hA
      have ih := scanStop_congr A' k l (fun x hx => h x (by
        simp only [scanStop, hA, if_true, List.take_succ_cons]; exact List.mem_cons_of_mem _ hx))
      simp [scanStop, hA, hA', ih]
    · have hA' : ¬ A' a := fun h' => hA (ha.mpr h')
      have ih := scanStop_congr A' (k + 1) l (fun x hx => h x (by
        simp only [scanStop, hA, if_false, List.take_succ_cons]; exact List.mem_cons_of_mem _ hx))
      simp [scanStop, hA, hA', ih]

end Stop

/-! ## The scan of `findTree` -/

section Scan

variable {Ch : Type} [Fintype Ch] [DecidableEq Ch]

/-- The position of `c` in the order `σ`. -/
noncomputable def permPos (σ : Equiv.Perm Ch) (c : Ch) : Fin (Fintype.card Ch) :=
  Fintype.equivFin Ch (σ.symm c)

omit [DecidableEq Ch] in
theorem permList_pairwise (σ : Equiv.Perm Ch) :
    (permList σ).Pairwise fun x y => permPos σ x < permPos σ y := by
  unfold permList
  rw [List.pairwise_map]
  refine (List.pairwise_lt_finRange _).imp fun {i j} h => ?_
  simpa [permPos] using h

open scoped Classical in
/-- **The prover runs of the scan**: the other challenges examined, up to and including the second
extra acceptance. -/
noncomputable def scanRuns (A : Ch → Prop) (c₀ : Ch) (σ : Equiv.Perm Ch) : ℕ :=
  (scanStop A 2 ((permList σ).filter fun c => decide (c ≠ c₀))).2

open scoped Classical in
/-- **The scan is the early-stopping algorithm**: `scan`'s output is that of `scanStop`, which
evaluates `A` only on the challenges it examines. -/
theorem scan_eq_scanStop (A : Ch → Prop) (c₀ : Ch) (σ : Equiv.Perm Ch) :
    scan A c₀ σ =
      match (scanStop A 2 ((permList σ).filter fun c => decide (c ≠ c₀))).1 with
      | c₁ :: c₂ :: _ => some (c₁, c₂)
      | _ => none := by
  rw [scanStop_fst, List.filter_filter]
  unfold scan
  have : (List.filter (fun c => decide (A c) && decide (c ≠ c₀)) (permList σ)) =
      List.filter (fun c => decide (c ≠ c₀ ∧ A c)) (permList σ) :=
    List.filter_congr fun c _ => by simp [and_comm]
  rw [this]
  rcases List.filter (fun c => decide (c ≠ c₀ ∧ A c)) (permList σ) with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rfl

open scoped Classical in
/-- **The count**: a challenge other than `c₀` is examined iff fewer than two accepted challenges
other than `c₀` precede it. -/
theorem scanRuns_eq_card (A : Ch → Prop) (c₀ : Ch) (σ : Equiv.Perm Ch) :
    scanRuns A c₀ σ = ((univ.erase c₀).filter fun x =>
      ((univ.erase c₀).filter fun y => A y ∧ permPos σ y < permPos σ x).card < 2).card := by
  unfold scanRuns
  rw [scanStop_snd A (permPos σ) 2 _ ((permList_pairwise σ).filter _)]
  have hset : ((permList σ).filter fun c => decide (c ≠ c₀)).toFinset = univ.erase c₀ := by
    ext c; simp [mem_permList]
  rw [hset]

end Scan

/-! ## Symmetry, and the expected count -/

section Bound

variable {Ch : Type} [Fintype Ch] [DecidableEq Ch]

omit [DecidableEq Ch] in
theorem permPos_injective (σ : Equiv.Perm Ch) : Function.Injective (permPos σ) := fun x y h => by
  simpa [permPos] using h

/-- **At most two elements of `S` have fewer than two elements of `S` before them.** -/
theorem card_rank_lt_two_le (S : Finset Ch) (σ : Equiv.Perm Ch) :
    (S.filter fun x => (S.filter fun y => permPos σ y < permPos σ x).card < 2).card ≤ 2 := by
  have hinj : Set.InjOn (fun x => (S.filter fun y => permPos σ y < permPos σ x).card)
      (S.filter fun x => (S.filter fun y => permPos σ y < permPos σ x).card < 2 : Finset Ch) := by
    intro x hx y hy hxy
    by_contra hne
    have hlt : ∀ {u v : Ch}, u ∈ S → permPos σ u < permPos σ v →
        (S.filter fun y => permPos σ y < permPos σ u).card < (S.filter fun y => permPos σ y < permPos σ v).card := by
      intro u v hu huv
      refine Finset.card_lt_card ⟨fun y hy => ?_, fun h => ?_⟩
      · rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.trans huv⟩
      · have := h (Finset.mem_filter.mpr ⟨hu, huv⟩)
        exact lt_irrefl _ (Finset.mem_filter.mp this).2
    have hxS := (Finset.mem_filter.mp hx).1
    have hyS := (Finset.mem_filter.mp hy).1
    rcases lt_or_gt_of_ne (fun h => hne (permPos_injective σ h)) with h | h
    · exact absurd hxy (ne_of_lt (hlt hxS h))
    · exact absurd hxy (ne_of_gt (hlt hyS h))
  calc _ ≤ (Finset.range 2).card := Finset.card_le_card_of_injOn _
          (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2) hinj
    _ = 2 := Finset.card_range 2

omit [DecidableEq Ch] in
theorem permPos_swap_mul (σ : Equiv.Perm Ch) [DecidableEq Ch] (x s y : Ch) :
    permPos (Equiv.swap x s * σ) y = permPos σ (Equiv.swap x s y) := by
  simp [permPos, Equiv.Perm.mul_def, Equiv.symm_swap]

/-- **Symmetry**: in a uniformly random order, `x` and `s` of `S` are equally likely to be among
the first two of `S`. -/
theorem sum_rank_lt_two_eq (S : Finset Ch) {x s : Ch} (hx : x ∈ S) (hs : s ∈ S) :
    (∑ σ : Equiv.Perm Ch, if (S.filter fun y => permPos σ y < permPos σ x).card < 2 then 1 else 0 : ℕ) =
      ∑ σ : Equiv.Perm Ch, if (S.filter fun y => permPos σ y < permPos σ s).card < 2 then 1 else 0 := by
  rw [← Equiv.sum_comp (Equiv.mulLeft (Equiv.swap x s))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hS : ∀ y, Equiv.swap x s y ∈ S ↔ y ∈ S := fun y => by
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · subst h1; exact ⟨fun _ => hx, fun _ => hs⟩
    · subst h2; exact ⟨fun _ => hs, fun _ => hx⟩
    · exact Iff.rfl
  have hcard : (S.filter fun y => permPos (Equiv.mulLeft (Equiv.swap x s) σ) y <
      permPos (Equiv.mulLeft (Equiv.swap x s) σ) x).card =
      (S.filter fun y => permPos σ y < permPos σ s).card := by
    refine Finset.card_equiv (Equiv.swap x s) fun y => ?_
    simp only [Equiv.coe_mulLeft, permPos_swap_mul, Equiv.swap_apply_left, Finset.mem_filter, hS]
  rw [hcard]

open scoped Classical in
/-- **The expected count, per last challenge `c₀`**: with `g` accepted challenges other than
`c₀`, `(g + 1)·Σ_σ scanRuns ≤ 2·N·#Perm`. -/
theorem sum_scanRuns_le (A : Ch → Prop) (c₀ : Ch) :
    (((univ.erase c₀).filter A).card + 1) * ∑ σ : Equiv.Perm Ch, scanRuns A c₀ σ ≤
      2 * Fintype.card Ch * Fintype.card (Equiv.Perm Ch) := by
  set O := univ.erase c₀
  set G := O.filter A
  set P := Fintype.card (Equiv.Perm Ch)
  set ind : Ch → Equiv.Perm Ch → ℕ := fun x σ =>
    if (G.filter fun y => permPos σ y < permPos σ x).card < 2 then 1 else 0
  have hruns : ∀ σ, scanRuns A c₀ σ = ∑ x ∈ O, ind x σ := fun σ => by
    rw [scanRuns_eq_card, Finset.card_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [ind, G, Finset.filter_filter]
    rfl
  -- the accepted ones: at most two per order
  have hgood : ∀ σ, ∑ x ∈ G, ind x σ ≤ 2 := fun σ => by
    rw [← Finset.card_filter]; exact card_rank_lt_two_le G σ
  -- a rejected one: by symmetry over `insert x G`
  have hbad : ∀ x ∈ O, x ∉ G → (G.card + 1) * ∑ σ, ind x σ ≤ 2 * P := by
    intro x _ hxG
    set S := insert x G
    have hrank : ∀ σ, ind x σ =
        if (S.filter fun y => permPos σ y < permPos σ x).card < 2 then 1 else 0 := fun σ => by
      simp only [ind, S, Finset.filter_insert, lt_irrefl, if_false]
    have hsym : ∀ s ∈ S, (∑ σ : Equiv.Perm Ch, ind x σ) =
        ∑ σ : Equiv.Perm Ch, if (S.filter fun y => permPos σ y < permPos σ s).card < 2 then 1 else 0 :=
      fun s hs => by
        simp_rw [hrank]
        exact sum_rank_lt_two_eq S (Finset.mem_insert_self x G) hs
    calc (G.card + 1) * ∑ σ, ind x σ = ∑ s ∈ S, ∑ σ, ind x σ := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_insert_of_notMem hxG]
      _ = ∑ s ∈ S, ∑ σ : Equiv.Perm Ch,
            (if (S.filter fun y => permPos σ y < permPos σ s).card < 2 then 1 else 0 : ℕ) :=
          Finset.sum_congr rfl hsym
      _ = ∑ σ : Equiv.Perm Ch, (S.filter fun s => (S.filter fun y =>
            permPos σ y < permPos σ s).card < 2).card := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun σ _ => (Finset.card_filter _ _).symm
      _ ≤ ∑ _σ : Equiv.Perm Ch, 2 := Finset.sum_le_sum fun σ _ => card_rank_lt_two_le S σ
      _ = 2 * P := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hO : O.card + 1 = Fintype.card Ch := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have : 0 < Fintype.card Ch := Fintype.card_pos_iff.mpr ⟨c₀⟩
    omega
  have hGO : G ⊆ O := Finset.filter_subset _ _
  have h1 : (∑ σ, ∑ x ∈ O, ind x σ) =
      (∑ σ, ∑ x ∈ G, ind x σ) + ∑ x ∈ O \ G, ∑ σ, ind x σ := by
    rw [Finset.sum_comm, ← Finset.sum_sdiff hGO, add_comm,
      Finset.sum_comm (s := G) (t := (univ : Finset (Equiv.Perm Ch)))]
  have hfirst : (∑ σ, ∑ x ∈ G, ind x σ) ≤ 2 * P :=
    calc (∑ σ, ∑ x ∈ G, ind x σ) ≤ ∑ _σ : Equiv.Perm Ch, 2 :=
          Finset.sum_le_sum fun σ _ => hgood σ
      _ = 2 * P := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  calc (G.card + 1) * ∑ σ, scanRuns A c₀ σ
      = (G.card + 1) * (∑ σ, ∑ x ∈ G, ind x σ) +
          ∑ x ∈ O \ G, (G.card + 1) * ∑ σ, ind x σ := by
        simp_rw [hruns]
        rw [h1, mul_add, Finset.mul_sum (s := O \ G)]
    _ ≤ (G.card + 1) * (2 * P) + ∑ x ∈ O \ G, 2 * P :=
        add_le_add (Nat.mul_le_mul_left _ hfirst) (Finset.sum_le_sum fun x hx =>
          hbad x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2)
    _ = 2 * P * (G.card + 1 + (O \ G).card) := by
        rw [Finset.sum_const, smul_eq_mul]; ring
    _ = 2 * Fintype.card Ch * P := by
        rw [Finset.card_sdiff_of_subset hGO]
        have := Finset.card_le_card hGO
        rw [← hO]
        have h2 : G.card + 1 + (O.card - G.card) = O.card + 1 := by omega
        rw [h2]; ring

end Bound

/-! ## Expected prover runs -/

section Runs

/-- The mean of a law on `ℕ`. -/
noncomputable def pmfMean (p : PMF ℕ) : ℝ≥0∞ := ∑' k, p k * k

theorem pmfMean_map {α : Type} (p : PMF α) (f : α → ℕ) : pmfMean (p.map f) = ∑' a, p a * f a :=
  tsum_map_mul p f fun k => (k : ℝ≥0∞)

theorem pmfMean_bind {α : Type} (p : PMF α) (f : α → PMF ℕ) :
    pmfMean (p.bind f) = ∑' a, p a * pmfMean (f a) := by
  unfold pmfMean
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  simp_rw [mul_assoc]
  rw [ENNReal.tsum_mul_left]

variable {Px Ch : Type} [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]

open scoped Classical in
/-- **The prover runs of one `findTree`**: the run on `c₀`, then the scan if it is accepted. -/
noncomputable def treeRuns (A : Ch → Prop) (c₀ : Ch) (σ : Equiv.Perm Ch) : ℕ :=
  1 + if A c₀ then scanRuns A c₀ σ else 0

/-- **The law of the number of prover runs of `findTree μP A`**: the prefix, `c₀` and `σ` sampled
as `findTree` does. The scan's order `σ` is drawn even when `c₀` is rejected, which does not
change the law of the count. -/
noncomputable def findTreeRuns (μP : PMF Px) (A : Px → Ch → Prop) : PMF ℕ :=
  μP.bind fun π => (PMF.uniformOfFintype (Ch × Equiv.Perm Ch)).map fun cs =>
    treeRuns (A π) cs.1 cs.2

omit [Nonempty Ch] in
open scoped Classical in
/-- **Per prefix**: `Σ_{c₀, σ} runs ≤ 3·N·#Perm`. -/
theorem sum_treeRuns_le (A : Ch → Prop) :
    ∑ c₀, ∑ σ : Equiv.Perm Ch, treeRuns A c₀ σ ≤
      3 * (Fintype.card Ch * Fintype.card (Equiv.Perm Ch)) := by
  set N := Fintype.card Ch
  set P := Fintype.card (Equiv.Perm Ch)
  set good := (univ : Finset Ch).filter A
  set X : Ch → ℕ := fun c₀ => ∑ σ : Equiv.Perm Ch, scanRuns A c₀ σ
  have hX : ∀ c₀ ∈ good, good.card * X c₀ ≤ 2 * N * P := fun c₀ hc => by
    have h := sum_scanRuns_le A c₀
    have hcard : ((univ.erase c₀).filter A).card + 1 = good.card := by
      rw [Finset.filter_erase, Finset.card_erase_of_mem hc]
      have : 0 < good.card := Finset.card_pos.mpr ⟨c₀, hc⟩
      omega
    rwa [hcard] at h
  have hgood : ∑ c₀ ∈ good, X c₀ ≤ 2 * N * P := by
    rcases Nat.eq_zero_or_pos good.card with h0 | hpos
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; exact Nat.zero_le _
    · refine Nat.le_of_mul_le_mul_left ?_ hpos
      calc good.card * ∑ c₀ ∈ good, X c₀ = ∑ c₀ ∈ good, good.card * X c₀ := Finset.mul_sum _ _ _
        _ ≤ ∑ _c₀ ∈ good, 2 * N * P := Finset.sum_le_sum hX
        _ = good.card * (2 * N * P) := by rw [Finset.sum_const, smul_eq_mul]
  calc ∑ c₀, ∑ σ : Equiv.Perm Ch, treeRuns A c₀ σ
      = ∑ c₀ : Ch, (P + if A c₀ then X c₀ else 0) := by
        refine Finset.sum_congr rfl fun c₀ _ => ?_
        simp only [treeRuns, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          smul_eq_mul, mul_one, X]
        split_ifs <;> simp [P]
    _ = N * P + ∑ c₀ ∈ good, X c₀ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          Finset.sum_ite, Finset.sum_const_zero, add_zero]
    _ ≤ N * P + 2 * N * P := Nat.add_le_add_left hgood _
    _ = 3 * (N * P) := by ring

/-- **ACK21: `findTree` runs the prover at most `3` times in expectation**, for every prover
(every acceptance predicate `A`) and every law of the earlier challenges. -/
theorem findTreeRuns_expect_le (μP : PMF Px) (A : Px → Ch → Prop) :
    pmfMean (findTreeRuns μP A) ≤ 3 := by
  rw [findTreeRuns, pmfMean_bind]
  have hper : ∀ π, pmfMean ((PMF.uniformOfFintype (Ch × Equiv.Perm Ch)).map fun cs =>
      treeRuns (A π) cs.1 cs.2) ≤ 3 := fun π => by
    rw [pmfMean_map, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply]
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    have hcard : (Fintype.card (Ch × Equiv.Perm Ch) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have hle : (∑ c₀, ∑ σ : Equiv.Perm Ch, (treeRuns (A π) c₀ σ : ℝ≥0∞)) ≤
        3 * (Fintype.card (Ch × Equiv.Perm Ch) : ℝ≥0∞) := by
      rw [Fintype.card_prod]
      exact_mod_cast sum_treeRuns_le (A π)
    calc (Fintype.card (Ch × Equiv.Perm Ch) : ℝ≥0∞)⁻¹ *
          ∑ c₀, ∑ σ : Equiv.Perm Ch, (treeRuns (A π) c₀ σ : ℝ≥0∞)
        ≤ (Fintype.card (Ch × Equiv.Perm Ch) : ℝ≥0∞)⁻¹ *
            (3 * (Fintype.card (Ch × Equiv.Perm Ch) : ℝ≥0∞)) := mul_le_mul' le_rfl hle
      _ = 3 := by
          rw [mul_comm 3, ← mul_assoc, ENNReal.inv_mul_cancel hcard (ENNReal.natCast_ne_top _),
            one_mul]
  calc ∑' π, μP π * _ ≤ ∑' π, μP π * 3 := ENNReal.tsum_le_tsum fun π => mul_le_mul' le_rfl (hper π)
    _ = 3 := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **The prover runs of `red₂`**: two independent `findTree`s. -/
noncomputable def red₂Runs (μP : PMF Px) (A : Px → Ch → Prop) : PMF ℕ :=
  (findTreeRuns μP A).bind fun k₁ => (findTreeRuns μP A).map (k₁ + ·)

/-- **`red₂` runs the prover at most `6` times in expectation.** The extractor and `red₁` run one
`findTree`, so at most `3` (`findTreeRuns_expect_le`). -/
theorem red₂Runs_expect_le (μP : PMF Px) (A : Px → Ch → Prop) : pmfMean (red₂Runs μP A) ≤ 6 := by
  have hp := findTreeRuns_expect_le μP A
  have hinner : ∀ k₁ : ℕ, pmfMean ((findTreeRuns μP A).map (k₁ + ·)) =
      k₁ + pmfMean (findTreeRuns μP A) := fun k₁ => by
    rw [pmfMean_map, pmfMean]
    simp_rw [Nat.cast_add, mul_add]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [red₂Runs, pmfMean_bind]
  simp_rw [hinner, mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  calc ∑' k, findTreeRuns μP A k * (k : ℝ≥0∞) + pmfMean (findTreeRuns μP A) =
        pmfMean (findTreeRuns μP A) + pmfMean (findTreeRuns μP A) := rfl
    _ ≤ 3 + 3 := add_le_add hp hp
    _ = 6 := by norm_num

/-! ## The link to `findTree`, the extractor and the reductions -/

open scoped Classical in
/-- `findTree` with the order `σ` drawn up front, as `findTreeRuns` draws it. -/
theorem findTree_eq_prod (μP : PMF Px) (A : Px → Ch → Prop) :
    findTree μP A = μP.bind fun π => (PMF.uniformOfFintype (Ch × Equiv.Perm Ch)).map fun cs =>
      if A π cs.1 then (scan (A π) cs.1 cs.2).map fun cc => (π, ![cs.1, cc.1, cc.2]) else none := by
  unfold findTree
  congr 1; funext π
  ext t
  rw [PMF.bind_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c₀ _ => ?_
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod]
  have hinv : ((Fintype.card Ch : ℝ≥0∞) * Fintype.card (Equiv.Perm Ch))⁻¹ =
      (Fintype.card Ch : ℝ≥0∞)⁻¹ * (Fintype.card (Equiv.Perm Ch) : ℝ≥0∞)⁻¹ :=
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))
  by_cases hA : A π c₀
  · simp only [hA, if_true]
    rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [PMF.uniformOfFintype_apply, Nat.cast_mul, hinv]
    split_ifs <;> simp
  · simp only [hA, if_false]
    by_cases ht : t = none
    · subst ht
      simp only [PMF.pure_apply, if_true, mul_one, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Nat.cast_mul, hinv]
      rw [mul_comm ((Fintype.card Ch : ℝ≥0∞)⁻¹), ← mul_assoc,
        ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
        one_mul]
    · simp [PMF.pure_apply, ht]

open scoped Classical in
/-- **`findTree` with its count**: the joint law of the output and the number of prover runs. -/
noncomputable def findTreeCost (μP : PMF Px) (A : Px → Ch → Prop) :
    PMF (Option (Px × (Fin 3 → Ch)) × ℕ) :=
  μP.bind fun π => (PMF.uniformOfFintype (Ch × Equiv.Perm Ch)).map fun cs =>
    ((if A π cs.1 then (scan (A π) cs.1 cs.2).map fun cc => (π, ![cs.1, cc.1, cc.2]) else none),
      treeRuns (A π) cs.1 cs.2)

theorem findTreeCost_fst (μP : PMF Px) (A : Px → Ch → Prop) :
    (findTreeCost μP A).map Prod.fst = findTree μP A := by
  rw [findTree_eq_prod, findTreeCost, PMF.map_bind]
  simp_rw [PMF.map_comp]
  rfl

theorem findTreeCost_snd (μP : PMF Px) (A : Px → Ch → Prop) :
    (findTreeCost μP A).map Prod.snd = findTreeRuns μP A := by
  rw [findTreeCost, findTreeRuns, PMF.map_bind]
  simp_rw [PMF.map_comp]
  rfl

/-- **`red₂` with its count**: two independent runs of `findTree`, with the sum of their counts. -/
noncomputable def red₂Cost (μP : PMF Px) (A : Px → Ch → Prop) :
    PMF ((Option (Px × (Fin 3 → Ch)) × Option (Px × (Fin 3 → Ch))) × ℕ) :=
  (findTreeCost μP A).bind fun t₁ => (findTreeCost μP A).map fun t₂ => ((t₁.1, t₂.1), t₁.2 + t₂.2)

theorem red₂Cost_snd (μP : PMF Px) (A : Px → Ch → Prop) :
    (red₂Cost μP A).map Prod.snd = red₂Runs μP A := by
  rw [red₂Cost, red₂Runs, ← findTreeCost_snd, PMF.map_bind, PMF.bind_map]
  congr 1; funext t₁
  rw [Function.comp_apply, PMF.map_comp, PMF.map_comp]
  rfl

/-- **The extractor runs one `findTree`**: it post-processes `findTreeCost`'s output. -/
theorem TreeSpec.extractor_eq_cost {Ω Op Sol Wit : Type}
    (S : TreeSpec Ω Px Ch Op Sol Wit) (μP : PMF Px) (ω : Ω) :
    S.extractor μP ω = ((findTreeCost μP (S.Acc ω)).map Prod.fst).map (S.witOf ω) := by
  rw [findTreeCost_fst]; rfl

/-- **`red₁` runs one `findTree`**. -/
theorem TreeSpec.red₁_eq_cost {Ω Op Sol Wit : Type}
    (S : TreeSpec Ω Px Ch Op Sol Wit) (μP : PMF Px) (ω : Ω) :
    S.red₁ μP ω = ((findTreeCost μP (S.Acc ω)).map Prod.fst).map (S.solOf ω) := by
  rw [findTreeCost_fst]; rfl

/-- **`red₂` runs two `findTree`s**: it post-processes `red₂Cost`'s output. -/
theorem TreeSpec.red₂_eq_cost {Ω Op Sol Wit : Type} [DecidableEq Op]
    (S : TreeSpec Ω Px Ch Op Sol Wit) (μP : PMF Px) (ω : Ω) :
    S.red₂ μP ω = ((red₂Cost μP (S.Acc ω)).map Prod.fst).map fun tt => S.twoOf ω tt.1 tt.2 := by
  rw [red₂Cost, PMF.map_bind, PMF.map_bind, TreeSpec.red₂, ← findTreeCost_fst, PMF.bind_map]
  congr 1; funext t₁
  rw [Function.comp_apply, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  rfl

end Runs

end CALLA.LNP22
