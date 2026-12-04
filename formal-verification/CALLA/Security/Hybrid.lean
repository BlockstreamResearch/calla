import CALLA.Core.Scheme

/-! # Slots and hybrid value lists for the confidentiality proof

The proof of confidentiality (`app:security`) indexes all inputs and outputs of the game jointly
by slots. A slot carries its sign `σ`, whether it is *hidden* (the adversary does not receive its
opening: every input, and every output whose two values differ), and its pair of values.

`hyb b k` is the list of values of `Game_{1,k}`: the first `k` hidden slots commit to `v⋆`, the
others to their `b`-side value. `hybAll b` replaces every hidden slot, which is `Game₂`.
`hidIdx k` is the position of the `(k+1)`-st hidden slot, the only slot in which `Game_{1,k}`
and `Game_{1,k+1}` differ; it is past the end of the list when fewer than `k + 1` slots are
hidden. -/

namespace CALLA

variable {Id Rand : Type} [DecidableEq Id]

/-- A slot: its sign `σ`, whether it is hidden, and its pair of values. -/
abbrev Slot (Id : Type) := Bool × Bool × (Val Id × Val Id)

/-- The slots of a confidentiality challenge: the inputs, all hidden, then the outputs, hidden
when their two values differ. -/
def slots (ins outs : List (Val Id × Val Id)) : List (Slot Id) :=
  ins.map (fun p => (false, true, p)) ++ outs.map (fun p => (true, decide (p.1 ≠ p.2), p))

/-- The values of `Game_{1,k}`: the first `k` hidden slots hold `vS`. -/
def hyb (b : Bool) (vS : Val Id) : ℕ → List (Slot Id) → List (Val Id)
  | _, [] => []
  | k, s :: l =>
    if s.2.1 then
      match k with
      | 0 => pick b s.2.2 :: hyb b vS 0 l
      | k + 1 => vS :: hyb b vS k l
    else pick b s.2.2 :: hyb b vS k l

/-- The values of `Game₂`: every hidden slot holds `vS`. -/
def hybAll (b : Bool) (vS : Val Id) (l : List (Slot Id)) : List (Val Id) :=
  l.map fun s => if s.2.1 then vS else pick b s.2.2

/-- The number of hidden slots. -/
def nHid (l : List (Slot Id)) : ℕ := l.countP (·.2.1)

/-- The position of the `(k+1)`-st hidden slot, or `l.length` if there is none. -/
def hidIdx : ℕ → List (Slot Id) → ℕ
  | _, [] => 0
  | k, s :: l =>
    if s.2.1 then
      match k with
      | 0 => 0
      | k + 1 => hidIdx k l + 1
    else hidIdx k l + 1

/-- The openings of the slots that are not hidden, in order: what the adversary receives. -/
def revealedS (l : List (Slot Id)) (ops : Wit Id Rand) : Wit Id Rand :=
  ((l.zip ops).filter fun x => !x.1.2.1).map Prod.snd

omit [DecidableEq Id] in
theorem hyb_zero (b : Bool) (vS : Val Id) (l : List (Slot Id)) :
    hyb b vS 0 l = l.map fun s => pick b s.2.2 := by
  induction l with
  | nil => rfl
  | cons s l ih => by_cases h : s.2.1 <;> simp [hyb, h, ih]

omit [DecidableEq Id] in
theorem hyb_of_nHid_le (b : Bool) (vS : Val Id) (l : List (Slot Id)) (k : ℕ)
    (hk : nHid l ≤ k) : hyb b vS k l = hybAll b vS l := by
  induction l generalizing k with
  | nil => rfl
  | cons s l ih =>
    by_cases h : s.2.1
    · simp only [nHid, List.countP_cons, h, if_true] at hk
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp [hyb, hybAll, h, ih k (by simpa [nHid] using hk)]
    · simp only [nHid, List.countP_cons, h] at hk
      simp [hyb, hybAll, h, ih k (by simpa [nHid] using hk)]

omit [DecidableEq Id] in
theorem hybAll_indep (vS : Val Id) (l : List (Slot Id))
    (h : ∀ s ∈ l, s.2.1 = false → s.2.2.1 = s.2.2.2) :
    hybAll false vS l = hybAll true vS l := by
  refine List.map_congr_left fun s hs => ?_
  by_cases hh : s.2.1
  · simp [hh]
  · simp [hh, pick, h s hs (by simpa using hh)]

omit [DecidableEq Id] in
/-- One hybrid step changes exactly the `(k+1)`-st hidden slot, to `vS`. -/
theorem hyb_succ (b : Bool) (vS : Val Id) (k : ℕ) (l : List (Slot Id)) :
    hyb b vS (k + 1) l = (hyb b vS k l).set (hidIdx k l) vS := by
  induction l generalizing k with
  | nil => rfl
  | cons s l ih =>
    by_cases h : s.2.1
    · cases k with
      | zero => simp [hyb, hidIdx, h, hyb_zero]
      | succ k => simp [hyb, hidIdx, h, ih k]
    · simp [hyb, hidIdx, h, ih k]

omit [DecidableEq Id] in
theorem length_hyb (b : Bool) (vS : Val Id) (k : ℕ) (l : List (Slot Id)) :
    (hyb b vS k l).length = l.length := by
  induction l generalizing k with
  | nil => rfl
  | cons s l ih =>
    by_cases h : s.2.1
    · cases k <;> simp [hyb, h, ih]
    · simp [hyb, h, ih]

omit [DecidableEq Id] in
/-- The slot at `hidIdx k l`, when it exists, is hidden. -/
theorem hidden_of_hidIdx (k : ℕ) (l : List (Slot Id)) (h : hidIdx k l < l.length) :
    (l[hidIdx k l]'h).2.1 = true := by
  induction l generalizing k with
  | nil => simp [hidIdx] at h
  | cons s l ih =>
    by_cases hs : s.2.1
    · cases k with
      | zero => simp [hidIdx, hs]
      | succ k =>
        simp only [hidIdx, hs, if_true] at h ⊢
        simpa using ih k (by simpa using h)
    · simp only [hidIdx, hs] at h ⊢
      simpa using ih k (by simpa using h)

omit [DecidableEq Id] in
/-- Changing the opening of a hidden slot does not change what the adversary receives. -/
theorem revealedS_set (l : List (Slot Id)) (ops : Wit Id Rand) (j : ℕ) (o : Val Id × Rand)
    (hj : ∀ h : j < l.length, (l[j]'h).2.1 = true) :
    revealedS l (ops.set j o) = revealedS l ops := by
  induction l generalizing ops j with
  | nil => simp [revealedS]
  | cons s l ih =>
    cases ops with
    | nil => simp
    | cons o' os =>
      cases j with
      | zero =>
        have hs : s.2.1 = true := hj (by simp)
        simp [revealedS, hs]
      | succ j =>
        have := ih os j (fun h => hj (Nat.succ_lt_succ h))
        by_cases hs : s.2.1 <;> simp_all [revealedS]

theorem nHid_slots_le (ins outs : List (Val Id × Val Id)) :
    nHid (slots ins outs) ≤ ins.length + outs.length := by
  calc nHid (slots ins outs) ≤ (slots ins outs).length := List.countP_le_length
    _ = ins.length + outs.length := by simp [slots]

/-- In `slots`, a slot that is not hidden is an output whose two values agree. -/
theorem slots_not_hidden (ins outs : List (Val Id × Val Id)) :
    ∀ s ∈ slots ins outs, s.2.1 = false → s.2.2.1 = s.2.2.2 := by
  intro s hs hh
  simp only [slots, List.mem_append, List.mem_map] at hs
  rcases hs with ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩
  · simp at hh
  · simpa using hh

/-- The openings revealed in the slot view are those of `def:confidentiality`. -/
theorem revealedS_slots (ins outs : List (Val Id × Val Id)) (insOps outOps : Wit Id Rand)
    (hlen : insOps.length = ins.length) :
    revealedS (slots ins outs) (insOps ++ outOps) = revealed outs outOps := by
  have hl : (ins.map fun p => ((false, true, p) : Slot Id)).length = insOps.length := by
    simp [hlen]
  simp only [revealedS, slots, List.zip_append hl, List.filter_append, List.map_append]
  have h1 : ((ins.map fun p => ((false, true, p) : Slot Id)).zip insOps).filter
      (fun x => !x.1.2.1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨p, -, hp⟩ := List.mem_map.1 (List.of_mem_zip hx).1
    simp [← hp]
  rw [h1, List.map_nil, List.nil_append, revealed, List.zip_map_left, List.filter_map, List.map_map]
  congr 1
  congr 1
  funext x
  simp [Function.comp]

omit [DecidableEq Id] in
/-- Every value of `Game_{1,k}` is `vS` or the `b`-side value of a slot. -/
theorem mem_hyb (b : Bool) (vS : Val Id) :
    ∀ (k : ℕ) (l : List (Slot Id)) (v : Val Id), v ∈ hyb b vS k l →
      v = vS ∨ ∃ s ∈ l, v = pick b s.2.2
  | _, [], v, h => by simp [hyb] at h
  | k, s :: l, v, h => by
    by_cases hs : s.2.1
    · cases k with
      | zero =>
        simp only [hyb, hs, if_true, List.mem_cons] at h
        rcases h with rfl | h
        · exact Or.inr ⟨s, by simp, rfl⟩
        · rcases mem_hyb b vS 0 l v h with h | ⟨s', hs', h⟩
          · exact Or.inl h
          · exact Or.inr ⟨s', by simp [hs'], h⟩
      | succ k =>
        simp only [hyb, hs, if_true, List.mem_cons] at h
        rcases h with rfl | h
        · exact Or.inl rfl
        · rcases mem_hyb b vS k l v h with h | ⟨s', hs', h⟩
          · exact Or.inl h
          · exact Or.inr ⟨s', by simp [hs'], h⟩
    · rw [Bool.not_eq_true] at hs
      simp only [hyb, hs, Bool.false_eq_true, if_false, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inr ⟨s, by simp, rfl⟩
      · rcases mem_hyb b vS k l v h with h | ⟨s', hs', h⟩
        · exact Or.inl h
        · exact Or.inr ⟨s', by simp [hs'], h⟩

end CALLA
