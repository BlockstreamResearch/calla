import CALLA.Security.Hybrid
import CALLA.Core.GameTools
import VCVio.OracleComp.QueryTracking.SubSpec

/-! # Confidentiality of `thm:generic` (`thm:generic`, confidentiality)

The proof follows `app:security` (Confidentiality) with the games of `fig:conf-hybrids`:

* `Game₀ = Conf^b` with a real proof (`confGameWith` with `A.prove`),
* `Game₁` with a simulated proof (`confGame1`),
* the intermediate games `Game_{1,k}` (`hybGame b k`), in which the first `k` hidden slots commit
  to `v⋆ = (0, id⋆)`, starting from `Game_{1,0} = Game₁`,
* `Game₂` (`hybGameAll b`), in which every hidden slot commits to `v⋆`; it does not depend on `b`.

The reductions sample the bit `b` themselves and output `b xor r` for the bit `r` of `𝒜`:
`zkRed` against zero-knowledge and `hideRed` against hiding, which also samples a step
`k < ν` and embeds its challenge in the `(k+1)`-st hidden slot. -/

open OracleComp OracleSpec ENNReal

namespace CALLA

variable {PP Id Rand Cm Proof X Y : Type} [DecidableEq Id] [DecidableEq X] [SampleableType Y]

/-- `v⋆ = (0, id⋆)`, a valid value. -/
def vStar (idStar : Id) : Val Id := (0, idStar)

section Games

variable (setup : ProbComp PP) (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
  (𝒜 : ConfAdv PP Id Cm Proof X Y Rand)

open scoped Classical in
/-- `Conf^b` with `Spend` written out and the proof taken from `prf`. -/
noncomputable def confGameWith (prf : PP → Stmt Cm → Wit Id Rand → RO X Y Proof) (b : Bool) :
    ProbComp Bool :=
  game (do
    let pp ← (liftM setup : RO X Y PP)
    let r ← runRO (𝒜.choose pp)
    if ConfOK L r.1 r.2.1 then
      let insOps ← (liftM (sampleOps C (r.1.map (pick b))) : RO X Y (Wit Id Rand))
      let outOps ← (liftM (sampleOps C (r.2.1.map (pick b))) : RO X Y (Wit Id Rand))
      let π ← prf pp (stmtOf (commitAll C pp insOps) (commitAll C pp outOps)) (insOps ++ outOps)
      runRO (𝒜.guess r.2.2 (commitAll C pp insOps, commitAll C pp outOps, π)
        (revealed r.2.1 outOps))
    else pure false)

/-- `Game₁`: `Conf^b` with a simulated proof. -/
noncomputable def confGame1 (sim : Simulator PP (Stmt Cm) Proof X Y) (b : Bool) : ProbComp Bool :=
  confGameWith setup C L 𝒜 (fun pp x _ => sim pp x) b

open scoped Classical in
/-- The slot view of `Game₁`-like games: all slots are committed to `vals`, the proof is
simulated, and `𝒜` receives the openings of the slots that are not hidden. -/
noncomputable def slotGame (sim : Simulator PP (Stmt Cm) Proof X Y)
    (vals : List (Slot Id) → List (Val Id)) : ProbComp Bool :=
  game (do
    let pp ← (liftM setup : RO X Y PP)
    let r ← runRO (𝒜.choose pp)
    if ConfOK L r.1 r.2.1 then
      let ops ← (liftM (sampleOps C (vals (slots r.1 r.2.1))) : RO X Y (Wit Id Rand))
      let cms := commitAll C pp ops
      let π ← sim pp (stmtOf (cms.take r.1.length) (cms.drop r.1.length))
      runRO (𝒜.guess r.2.2 (cms.take r.1.length, cms.drop r.1.length, π)
        (revealedS (slots r.1 r.2.1) ops))
    else pure false)

/-- `Game_{1,k}`: the first `k` hidden slots commit to `v⋆`. -/
noncomputable def hybGame (sim : Simulator PP (Stmt Cm) Proof X Y) (vS : Val Id) (b : Bool)
    (k : ℕ) : ProbComp Bool :=
  slotGame setup C L 𝒜 sim (hyb b vS k)

/-- `Game₂`: every hidden slot commits to `v⋆`. -/
noncomputable def hybGameAll (sim : Simulator PP (Stmt Cm) Proof X Y) (vS : Val Id) (b : Bool) :
    ProbComp Bool :=
  slotGame setup C L 𝒜 sim (hybAll b vS)

end Games

/-! ## The reductions -/

section Reductions

variable (C : Commitment PP (Val Id) Rand Cm) (L : ℕ) (𝒜 : ConfAdv PP Id Cm Proof X Y Rand)

open scoped Classical in
/-- `𝓑₁` against zero-knowledge. It plays `Game₀`/`Game₁` for a bit `b` of its own and submits
the transaction's statement and witness. If an assert fails it submits the empty pair, which is
honest, and returns `b`, as `b xor 0` for the failed game. -/
noncomputable def zkRed : ZKAdv PP (Stmt Cm) (Wit Id Rand) Proof X Y where
  St := Bool × Option (𝒜.St × List (Val Id × Val Id) × List Cm × List Cm × Wit Id Rand)
  choose pp := do
    let b ← liftComp ($ᵗ Bool) (spec X Y)
    let r ← 𝒜.choose pp
    if ConfOK L r.1 r.2.1 then
      let insOps ← liftComp (sampleOps C (r.1.map (pick b))) (spec X Y)
      let outOps ← liftComp (sampleOps C (r.2.1.map (pick b))) (spec X Y)
      return (stmtOf (commitAll C pp insOps) (commitAll C pp outOps), insOps ++ outOps,
        (b, some (r.2.2, r.2.1, commitAll C pp insOps, commitAll C pp outOps, outOps)))
    else return ([], [], (b, none))
  guess
    | (b, none), _ => pure b
    | (b, some (st, outs, cin, cout, outOps)), π => do
      let r ← 𝒜.guess st (cin, cout, π) (revealed outs outOps)
      pure (xor b r)

variable (sim : Simulator PP (Stmt Cm) Proof X Y) (ν : ℕ) (vS : Val Id)

open scoped Classical in
/-- `𝓑₂` against hiding. It samples a bit `b` and a step `k < ν`, plays `Game_{1,k}` with the
challenge commitment in the `(k+1)`-st hidden slot, submitting that slot's value and `v⋆`. When
fewer than `k + 1` slots are hidden, the step is void: it submits `(v⋆, v⋆)`, and the
commitment lands past the end of the list. It runs `𝒜`, `Sim` and the random oracle itself,
carrying the oracle's cache from the first phase to the second. -/
noncomputable def hideRed : HideAdv PP (Val Id) Cm where
  St := Bool × Option (PP × ℕ × 𝒜.St × List (Val Id × Val Id) × List (Val Id × Val Id) ×
    (hSpec X Y).QueryCache)
  choose pp := do
    let b ← $ᵗ Bool
    let k ← $[0..ν - 1]
    let (r, c) ← (runRO (𝒜.choose pp)).run ∅
    if ConfOK L r.1 r.2.1 then
      let l := slots r.1 r.2.1
      return ((hyb b vS k l).getD (hidIdx k l) vS, vS,
        (b, some (pp, (k : ℕ), r.2.2, r.1, r.2.1, c)))
    else return (vS, vS, (b, none))
  guess
    | (b, none), _ => pure b
    | (b, some (pp, k, st, ins, outs, c)), cm => do
      let l := slots ins outs
      let ops ← sampleOps C (hyb b vS k l)
      let cms := (commitAll C pp ops).set (hidIdx k l) cm
      let (π, c') ← (sim pp (stmtOf (cms.take ins.length) (cms.drop ins.length))).run c
      let (r, _) ← (runRO (𝒜.guess st (cms.take ins.length, cms.drop ins.length, π)
        (revealedS l ops))).run c'
      pure (xor b r)

end Reductions

/-! ## Facts about the games -/

omit [DecidableEq Id] in
/-- Sampling openings for two lists of values one after the other. -/
theorem sampleOps_append (C : Commitment PP (Val Id) Rand Cm) (a c : List (Val Id)) :
    sampleOps C (a ++ c) = (do let x ← sampleOps C a; let y ← sampleOps C c; pure (x ++ y)) := by
  simp [sampleOps, List.mapM_append]

/-- When the asserts of `Conf` pass, the transaction of side `b` is an honest pair. -/
theorem conf_honest (C : Commitment PP (Val Id) Rand Cm) (L : ℕ) (pp : PP) (b : Bool)
    (ins outs : List (Val Id × Val Id)) (hok : ConfOK L ins outs)
    (i : Wit Id Rand) (hi : i ∈ support (sampleOps C (ins.map (pick b))))
    (o : Wit Id Rand) (ho : o ∈ support (sampleOps C (outs.map (pick b))))
    (hM : ∀ v, Valid L v → C.M v) :
    RCAh C L pp (stmtOf (commitAll C pp i) (commitAll C pp o)) (i ++ o) := by
  obtain ⟨hi1, hi2⟩ := mem_support_sampleOps C _ i hi
  have hvalid : ∀ p ∈ ins ++ outs, Valid L (pick b p) := fun p hp => by
    cases b
    · exact (hok.1 p hp).1
    · exact (hok.1 p hp).2
  have hix : ∀ x ∈ i, Valid L x.1 := fun x hx => by
    have : x.1 ∈ i.map Prod.fst := List.mem_map_of_mem hx
    rw [hi1] at this
    obtain ⟨p, hp, hpx⟩ := List.mem_map.1 this
    rw [← hpx]; exact hvalid p (List.mem_append_left _ hp)
  have key := spend_witness_honest C L pp (i.map fun x => (C.com pp x.1 x.2, x))
    (outs.map (pick b)) ?_ ?_ ?_ hM o ho
  · simpa [commitAll, Function.comp_def] using key
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact ⟨hM _ (hix x hx), rfl, hi2 x hx⟩
  · intro v hv
    simp only [List.map_map, Function.comp_def, List.mem_append, List.mem_map] at hv
    rcases hv with ⟨x, hx, rfl⟩ | ⟨p, hp, rfl⟩
    · have : x.1 ∈ i.map Prod.fst := List.mem_map_of_mem hx
      rw [hi1] at this
      obtain ⟨p, hp, hpx⟩ := List.mem_map.1 this
      rw [← hpx]; exact hvalid p (List.mem_append_left _ hp)
    · exact hvalid p (List.mem_append_right _ hp)
  · have h1 : (i.map fun x => (C.com pp x.1 x.2, x)).map (fun p => (false, p.2.1)) =
        ins.map (fun p => (false, pick b p)) := by
      rw [List.map_map]
      have := congrArg (List.map (fun v => (false, v))) hi1
      simpa [Function.comp_def, List.map_map] using this
    rw [h1, List.map_map]
    cases b
    · simpa [sideEntries, Function.comp_def] using hok.2.1
    · simpa [sideEntries, Function.comp_def] using hok.2.2

omit [DecidableEq Id] [DecidableEq X] [SampleableType Y] in
/-- Overwriting a slot with fresh randomness is sampling with the new value in that slot. -/
theorem evalDist_sampleOps_set (C : Commitment PP (Val Id) Rand Cm) (v : Val Id) :
    ∀ (vals : List (Val Id)) (j : ℕ),
      𝒟[do let ρ ← C.χ; let ops ← sampleOps C vals; pure (ops.set j (v, ρ))] =
        𝒟[sampleOps C (vals.set j v)]
  | [], j => by
    refine evalDist_ext fun y => ?_
    simp [sampleOps]
  | v0 :: vs, 0 => by
    refine evalDist_ext fun y => ?_
    simp only [sampleOps, List.mapM_cons, List.set_cons_zero, bind_assoc, bind_map_left,
      pure_bind]
    refine probOutput_bind_congr' _ y fun ρ => ?_
    simp [probOutput_bind_const]
  | v0 :: vs, j + 1 => by
    have ih := evalDist_sampleOps_set C v vs j
    simp only [sampleOps, List.mapM_cons, List.set_cons_succ, bind_assoc, bind_map_left,
      pure_bind] at ih ⊢
    rw [evalDist_bind_bind_swap]
    refine evalDist_bind_congr' _ fun ρ0 => ?_
    have : 𝒟[C.χ >>= fun ρ => vs.mapM (fun v => (v, ·) <$> C.χ) >>= fun ops =>
          (pure ((v0, ρ0) :: ops.set j (v, ρ)) : ProbComp _)] =
        𝒟[(C.χ >>= fun ρ => vs.mapM (fun v => (v, ·) <$> C.χ) >>= fun ops =>
          (pure (ops.set j (v, ρ)) : ProbComp _)) >>= fun os => (pure ((v0, ρ0) :: os) : ProbComp _)] := by
      simp
    rw [this, evalDist_bind, ih, ← evalDist_bind]

omit [DecidableEq X] [SampleableType Y] in
/-- In the slots of a challenge, `Game₂`'s values do not depend on `b`. -/
theorem hybAll_slots (vS : Val Id) (ins outs : List (Val Id × Val Id)) :
    hybAll false vS (slots ins outs) = hybAll true vS (slots ins outs) :=
  hybAll_indep vS _ (slots_not_hidden ins outs)

omit [DecidableEq Id] [DecidableEq X] [SampleableType Y] in
/-- Writing back the element at `j` (or the default, past the end) changes nothing. -/
theorem list_set_getElem?_getD_self {α : Type} (l : List α) (j : ℕ) (d : α) :
    l.set j (l[j]?.getD d) = l := by
  by_cases h : j < l.length
  · rw [List.getElem?_eq_getElem h, Option.getD_some, List.set_getElem_self]
  · exact List.set_eq_of_length_le (by omega)

omit [DecidableEq X] [SampleableType Y] in
/-- The value that `𝓑₂` submits for its slot is valid when the asserts pass and `v⋆` is valid. -/
theorem hyb_getD_valid (L : ℕ) (b : Bool) (vS : Val Id) (hvS : Valid L vS) (k j : ℕ)
    (ins outs : List (Val Id × Val Id)) (hok : ConfOK L ins outs) :
    Valid L ((hyb b vS k (slots ins outs)).getD j vS) := by
  have hv : ∀ v ∈ hyb b vS k (slots ins outs), Valid L v := fun v hv => by
    rcases mem_hyb b vS k _ v hv with rfl | ⟨s, hs, rfl⟩
    · exact hvS
    · simp only [slots, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;> cases b
      · exact (hok.1 p (List.mem_append_left _ hp)).1
      · exact (hok.1 p (List.mem_append_left _ hp)).2
      · exact (hok.1 p (List.mem_append_right _ hp)).1
      · exact (hok.1 p (List.mem_append_right _ hp)).2
  simp only [List.getD_eq_getElem?_getD]
  cases h : (hyb b vS k (slots ins outs))[j]? with
  | none => exact hvS
  | some v => exact hv v (List.mem_of_getElem? h)

/-! ## The game hops -/

section Hops

variable (setup : ProbComp PP) (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
  (A : Argument PP (Stmt Cm) (Wit Id Rand) Proof X Y) (𝒜 : ConfAdv PP Id Cm Proof X Y Rand)
  (sim : Simulator PP (Stmt Cm) Proof X Y)

/-- `Game₀` is `Conf^b` with `Spend` written out. -/
theorem confGame_eq_with (b : Bool) :
    confGame setup C L A 𝒜 b = confGameWith setup C L 𝒜 (fun pp x w => runRO (A.prove pp x w)) b := by
  have hl : ∀ {α : Type} (p : ProbComp α),
      simulateQ (roImpl (X := X) (Y := Y)) (liftComp p (spec X Y)) = (liftM p : RO X Y α) :=
    fun p => runRO_liftComp_eq p
  simp only [confGame, confGameWith, spend, runRO, simulateQ_bind, simulateQ_pure, hl,
    List.map_map, bind_assoc, pure_bind, Function.comp_def, List.map_id']
  rfl

/-- `Game_{1,0} = Game₁`. -/
theorem hybGame_zero (vS : Val Id) (b : Bool) :
    𝒟[hybGame setup C L 𝒜 sim vS b 0] = 𝒟[confGame1 setup C L 𝒜 sim b] := by
  unfold hybGame slotGame confGame1 confGameWith
  apply evalDist_game_congr
  intro pp r s
  by_cases hok : ConfOK L r.1 r.2.1
  · simp only [hok, if_true, run'_liftM_bind, hyb_zero]
    have hs : (slots r.1 r.2.1).map (fun s => pick b s.2.2) =
        r.1.map (pick b) ++ r.2.1.map (pick b) := by simp [slots, Function.comp_def]
    rw [hs, sampleOps_append]
    simp only [bind_assoc, pure_bind]
    refine evalDist_bind_congr fun x hx => evalDist_bind_congr' _ fun y => ?_
    have hlen : (commitAll C pp x).length = r.1.length := by
      have := congrArg List.length (mem_support_sampleOps C _ x hx).1
      simpa [commitAll] using this
    have hlen' : x.length = r.1.length := by simpa [commitAll] using hlen
    simp only [commitAll, List.map_append] at hlen ⊢
    rw [List.take_left' hlen, List.drop_left' hlen, revealedS_slots _ _ _ _ hlen']
  · simp [hok]

/-- Past the number of hidden slots, `Game_{1,k}` is `Game₂`. -/
theorem hybGame_of_le (vS : Val Id) (b : Bool) (ν : ℕ)
    (hν : ∀ pp, ∀ r ∈ support (𝒜.choose pp), r.1.length + r.2.1.length ≤ ν) (k : ℕ)
    (hk : ν ≤ k) : 𝒟[hybGame setup C L 𝒜 sim vS b k] = 𝒟[hybGameAll setup C L 𝒜 sim vS b] := by
  unfold hybGame hybGameAll slotGame
  apply evalDist_game_congr_runRO
  intro pp r hr s
  rw [hyb_of_nHid_le b vS _ k ((nHid_slots_le _ _).trans ((hν pp r hr).trans hk))]

/-- `Game₂` does not depend on `b`: here both transactions have the same shape and are both
balanced, and the slots that `𝒜` can open carry equal values. -/
theorem hybGameAll_indep (vS : Val Id) :
    hybGameAll setup C L 𝒜 sim vS false = hybGameAll setup C L 𝒜 sim vS true := by
  simp only [hybGameAll, slotGame, hybAll_slots]

/-- The game of `𝓑₁` mixes `Game₀` (real proofs) or `Game₁` (simulated proofs) over its bit. It
needs the argument's honest pairs only for at most `ν` entries, which bounds `𝒜`'s transactions. -/
theorem zkGame_zkRed (ν : ℕ)
    (hν : ∀ pp, ∀ r ∈ support (𝒜.choose pp), r.1.length + r.2.1.length ≤ ν)
    (hRh : ∀ pp x w, x.length ≤ ν → RCAh C L pp x w → A.Rh pp x w)
    (hM : ∀ v, Valid L v → C.M v) (b' : Bool) :
    𝒟[zkGame setup A sim (zkRed C L 𝒜) b'] =
      𝒟[do let b ← $ᵗ Bool
           let r ← (if b' then confGame1 setup C L 𝒜 sim b else confGame setup C L A 𝒜 b)
           pure (xor b r)] := by
  have hR : ∀ b, (if b' then confGame1 setup C L 𝒜 sim b else confGame setup C L A 𝒜 b) =
      confGameWith setup C L 𝒜
        (fun pp x w => if b' then sim pp x else runRO (A.prove pp x w)) b := by
    intro b; cases b' <;> simp [confGame1, confGame_eq_with]
  simp only [hR]
  have hl : ∀ {α : Type} (p : ProbComp α),
      simulateQ (roImpl (X := X) (Y := Y)) (liftComp p (spec X Y)) = (liftM p : RO X Y α) :=
    fun p => runRO_liftComp_eq p
  simp only [zkGame, zkRed, confGameWith, game, runRO, simulateQ_bind, hl, StateT.run'_eq,
    StateT.run_bind, map_bind, run_liftM, bind_map_left, bind_assoc]
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun b => evalDist_bind_congr' _ fun pp =>
    evalDist_bind_congr fun z hz => ?_
  have hzν := hν pp z.1 (mem_support_runRO_run _ _ _ hz)
  by_cases hok : ConfOK L z.1.1 z.1.2.1
  · simp only [hok, if_true, simulateQ_bind, simulateQ_pure, hl, StateT.run_bind, run_liftM,
      bind_map_left, bind_assoc, StateT.run_pure, pure_bind]
    refine evalDist_bind_congr fun i hi => evalDist_bind_congr fun o ho => ?_
    have hil := congrArg List.length (mem_support_sampleOps C _ i hi).1
    have hol := congrArg List.length (mem_support_sampleOps C _ o ho).1
    simp only [List.length_map] at hil hol
    have hlen : (stmtOf (commitAll C pp i) (commitAll C pp o)).length ≤ ν := by
      simp only [stmtOf, commitAll, List.length_append, List.length_map, hil, hol]
      exact hzν
    rw [if_pos (hRh _ _ _ hlen (conf_honest C L pp b z.1.1 z.1.2.1 hok i hi o ho hM))]
    cases b' <;> simp [StateT.run_bind, map_bind]
  · have h0 : A.Rh pp [] [] := hRh _ _ _ (Nat.zero_le _) ⟨.nil, fun id => by simp [entries]⟩
    simp only [hok, if_false, simulateQ_pure, StateT.run_pure, pure_bind, h0, if_true]
    refine evalDist_ext fun y => ?_
    cases b' <;> simp

open scoped Classical in
/-- **The lost coin of `𝓑₁`**: the probability (with result `true`) that an assert fails, the empty
pair that `𝓑₁` then submits is not honest, and its coin is `true`. The game of `𝓑₁` outputs `false`
in that case, whatever the proof, so it is the same for real and simulated proofs. -/
noncomputable def zkVoid : ProbComp Bool := do
  let b ← $ᵗ Bool
  let pp ← setup
  let z ← (runRO (𝒜.choose pp)).run ∅
  if ConfOK L z.1.1 z.1.2.1 ∨ A.Rh pp [] [] then pure false else pure b

/-- **The game of `𝓑₁` mixes `Game₀` or `Game₁` over its bit**, for an argument whose honest pairs
cover the lengths in `P`: up to the lost coin `zkVoid`, which is the same for both games. -/
theorem zkGame_zkRed_void (P : ℕ → Prop)
    (hP : ∀ pp, ∀ r ∈ support (𝒜.choose pp), P (r.1.length + r.2.1.length))
    (hRh : ∀ pp x w, P x.length → RCAh C L pp x w → A.Rh pp x w)
    (hM : ∀ v, Valid L v → C.M v) (b' : Bool) :
    Pr[= true | zkGame setup A sim (zkRed C L 𝒜) b'] + Pr[= true | zkVoid setup L A 𝒜] =
      Pr[= true | do
        let b ← $ᵗ Bool
        let r ← (if b' then confGame1 setup C L 𝒜 sim b else confGame setup C L A 𝒜 b)
        pure (xor b r)] := by
  have hR : ∀ b, (if b' then confGame1 setup C L 𝒜 sim b else confGame setup C L A 𝒜 b) =
      confGameWith setup C L 𝒜
        (fun pp x w => if b' then sim pp x else runRO (A.prove pp x w)) b := by
    intro b; cases b' <;> simp [confGame1, confGame_eq_with]
  simp only [hR]
  have hl : ∀ {α : Type} (p : ProbComp α),
      simulateQ (roImpl (X := X) (Y := Y)) (liftComp p (spec X Y)) = (liftM p : RO X Y α) :=
    fun p => runRO_liftComp_eq p
  rw [probOutput_def, probOutput_def, probOutput_def]
  simp only [zkGame, zkRed, zkVoid, confGameWith, game, runRO, simulateQ_bind, hl, StateT.run'_eq,
    StateT.run_bind, map_bind, run_liftM, bind_map_left, bind_assoc]
  rw [evalDist_bind_bind_swap]
  simp only [← probOutput_def]
  refine probOutput_bind_add _ _ _ _ _ fun b _ => probOutput_bind_add _ _ _ _ _ fun pp _ =>
    probOutput_bind_add _ _ _ _ _ fun z hz => ?_
  have hv : Pr[= true | (pure false : ProbComp Bool)] = 0 := by simp
  have hzP := hP pp z.1 (mem_support_runRO_run _ _ _ hz)
  by_cases hok : ConfOK L z.1.1 z.1.2.1
  · simp only [hok, true_or, if_true, simulateQ_bind, simulateQ_pure, hl, StateT.run_bind,
      run_liftM, bind_map_left, bind_assoc, StateT.run_pure, pure_bind]
    rw [hv, add_zero, probOutput_def, probOutput_def]
    congr 1
    refine evalDist_bind_congr fun i hi => evalDist_bind_congr fun o ho => ?_
    have hil := congrArg List.length (mem_support_sampleOps C _ i hi).1
    have hol := congrArg List.length (mem_support_sampleOps C _ o ho).1
    simp only [List.length_map] at hil hol
    have hlen : P (stmtOf (commitAll C pp i) (commitAll C pp o)).length := by
      simp only [stmtOf, commitAll, List.length_append, List.length_map, hil, hol]
      exact hzP
    rw [if_pos (hRh _ _ _ hlen (conf_honest C L pp b z.1.1 z.1.2.1 hok i hi o ho hM))]
    cases b' <;> simp [StateT.run_bind, map_bind]
  · by_cases hr : A.Rh pp [] []
    · simp only [hok, hr, if_false, or_true, if_true, simulateQ_pure, StateT.run_pure, pure_bind]
      rw [hv, add_zero]
      cases b' <;> simp
    · simp only [hok, hr, if_false, or_self, simulateQ_pure, StateT.run_pure, pure_bind]
      cases b' <;> cases b <;> simp

/-- The game of `𝓑₂` mixes the neighbouring hybrids `Game_{1,k}` and `Game_{1,k+1}`. -/
theorem hideGame_hideRed (ν : ℕ) (vS : Val Id) (hM : ∀ v, Valid L v → C.M v)
    (hvS : Valid L vS) (β : Bool) :
    𝒟[hideGame setup C (hideRed C L 𝒜 sim ν vS) β] =
      𝒟[do let b ← $ᵗ Bool
           let k ← $[0..ν - 1]
           let r ← hybGame setup C L 𝒜 sim vS b (k + β.toNat)
           pure (xor b r)] := by
  simp only [hideGame, hideRed, hybGame, slotGame, game, StateT.run'_eq, StateT.run_bind,
    run_liftM, bind_map_left, bind_assoc, map_bind]
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun b => ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun k => evalDist_bind_congr' _ fun pp =>
    evalDist_bind_congr' _ fun z => ?_
  by_cases hok : ConfOK L z.1.1 z.1.2.1
  · simp only [hok, if_true, pure_bind, run_liftM, bind_map_left, StateT.run_bind, bind_assoc]
    have hm := hM _ (hyb_getD_valid L b vS hvS (↑k) (hidIdx (↑k) (slots z.1.1 z.1.2.1)) _ _ hok)
    simp only [hm, hM _ hvS, and_self, if_true]
    set l := slots z.1.1 z.1.2.1
    set j := hidIdx (↑k) l
    set mβ := if β = true then vS else (hyb b vS (↑k) l).getD j vS
    let F : Wit Id Rand → ProbComp Bool := fun ops => do
      let πc ← (sim pp (stmtOf ((commitAll C pp ops).take z.1.1.length)
        ((commitAll C pp ops).drop z.1.1.length))).run z.2
      let a ← (runRO (𝒜.guess z.1.2.2 ((commitAll C pp ops).take z.1.1.length,
        (commitAll C pp ops).drop z.1.1.length, πc.1) (revealedS l ops))).run πc.2
      pure (b ^^ a.1)
    have hset : (hyb b vS (↑k) l).set j mβ = hyb b vS (↑k + β.toNat) l := by
      cases β
      · simp [mβ, list_set_getElem?_getD_self]
      · simp [mβ, j, hyb_succ]
    have hL : 𝒟[C.χ >>= fun ρ => sampleOps C (hyb b vS (↑k) l) >>= fun ops =>
          (sim pp (stmtOf (((commitAll C pp ops).set j (C.com pp mβ ρ)).take z.1.1.length)
            (((commitAll C pp ops).set j (C.com pp mβ ρ)).drop z.1.1.length))).run z.2 >>= fun πc =>
          (runRO (𝒜.guess z.1.2.2 (((commitAll C pp ops).set j (C.com pp mβ ρ)).take z.1.1.length,
            ((commitAll C pp ops).set j (C.com pp mβ ρ)).drop z.1.1.length, πc.1)
            (revealedS l ops))).run πc.2 >>= fun a => (pure (b ^^ a.1) : ProbComp Bool)] =
        𝒟[(C.χ >>= fun ρ => sampleOps C (hyb b vS (↑k) l) >>= fun ops =>
          (pure (ops.set j (mβ, ρ)) : ProbComp _)) >>= F] := by
      simp only [bind_assoc, pure_bind]
      refine evalDist_bind_congr' _ fun ρ => evalDist_bind_congr' _ fun ops => ?_
      have hc : (commitAll C pp ops).set j (C.com pp mβ ρ) = commitAll C pp (ops.set j (mβ, ρ)) := by
        simp [commitAll, List.map_set]
      have hr : revealedS l (ops.set j (mβ, ρ)) = revealedS l ops :=
        revealedS_set l ops j _ (fun h => hidden_of_hidIdx _ l h)
      simp only [F, hc, hr]
    rw [hL, evalDist_bind, evalDist_sampleOps_set, hset, ← evalDist_bind]
  · refine evalDist_ext fun y => ?_
    simp [hok, hM _ hvS]

end Hops

/-! ## The bound -/

/-- Sanity check: with no inputs and outputs there is nothing to distinguish. -/
theorem confAdv_zero_of_empty (setup : ProbComp PP) (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
    (A : Argument PP (Stmt Cm) (Wit Id Rand) Proof X Y) (𝒜 : ConfAdv PP Id Cm Proof X Y Rand)
    (h : ∀ pp, ∀ r ∈ support (𝒜.choose pp), r.1 = [] ∧ r.2.1 = []) :
    confAdv setup C L A 𝒜 = 0 := by
  have : 𝒟[confGame setup C L A 𝒜 false] = 𝒟[confGame setup C L A 𝒜 true] := by
    rw [confGame_eq_with, confGame_eq_with]
    unfold confGameWith
    apply evalDist_game_congr_runRO
    intro pp r hr s
    obtain ⟨h1, h2⟩ := h pp r hr
    simp [h1, h2]
  simp [confAdv, ProbComp.boolDistAdvantage, evalDist_ext_iff.mp this true]

/-- **The hiding reduction's advantage**: `Adv^Hide_{𝓑₂} = |c₀ − c₁| / (2ν)`, where `c_b` is the
probability that `Game₁` (simulated proofs) outputs `true` with bit `b`. -/
theorem hideAdv_hideRed_eq (setup : ProbComp PP) (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
    (𝒜 : ConfAdv PP Id Cm Proof X Y Rand) (hM : ∀ v, Valid L v → C.M v)
    (sim : Simulator PP (Stmt Cm) Proof X Y) (ν : ℕ) (hν0 : 0 < ν)
    (hν : ∀ pp, ∀ r ∈ support (𝒜.choose pp), r.1.length + r.2.1.length ≤ ν) (vS : Val Id)
    (hvS : Valid L vS) :
    hideAdv setup C (hideRed C L 𝒜 sim ν vS) =
      |(Pr[= true | confGame1 setup C L 𝒜 sim false]).toReal -
        (Pr[= true | confGame1 setup C L 𝒜 sim true]).toReal| / (2 * ν) := by
  set c : Bool → ℝ := fun b => (Pr[= true | confGame1 setup C L 𝒜 sim b]).toReal with hc
  set h : Bool → ℕ → ℝ := fun b k => (Pr[= true | hybGame setup C L 𝒜 sim vS b k]).toReal with hh
  set d : ℝ := (Pr[= true | hybGameAll setup C L 𝒜 sim vS false]).toReal with hd
  have hh0 : ∀ b, h b 0 = c b := fun b => by
    simp only [hh, hc, evalDist_ext_iff.mp (hybGame_zero setup C L 𝒜 sim vS b) true]
  have hhν : ∀ b, h b ν = d := fun b => by
    simp only [hh, hd, evalDist_ext_iff.mp (hybGame_of_le setup C L 𝒜 sim vS b ν hν ν le_rfl) true]
    cases b
    · rfl
    · rw [hybGameAll_indep]
  have hS : ∀ β : Bool, (Pr[= true | hideGame setup C (hideRed C L 𝒜 sim ν vS) β]).toReal =
      ((∑ k ∈ Finset.range ν, h false (k + β.toNat)) / ν +
        (1 - (∑ k ∈ Finset.range ν, h true (k + β.toNat)) / ν)) / 2 := fun β => by
    rw [evalDist_ext_iff.mp (hideGame_hideRed setup C L 𝒜 sim ν vS hM hvS β) true]
    have := probOutput_coin_xor_toReal (fun b => do
      let k ← $[0..ν - 1]; hybGame setup C L 𝒜 sim vS b (k + β.toNat))
    simp only [bind_assoc] at this
    rw [this, probOutput_uniformFin_bind_toReal (ν - 1)
        (fun k => hybGame setup C L 𝒜 sim vS false (k + β.toNat)),
      probOutput_uniformFin_bind_toReal (ν - 1)
        (fun k => hybGame setup C L 𝒜 sim vS true (k + β.toNat)), Nat.sub_add_cancel hν0]
    have hc : ((ν - 1 : ℕ) : ℝ) + 1 = ν := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hc]
  have htel : ∀ b, (∑ k ∈ Finset.range ν, h b (k + (false : Bool).toNat)) / ν -
      (∑ k ∈ Finset.range ν, h b (k + (true : Bool).toNat)) / ν = (c b - d) / ν := fun b => by
    rw [← sub_div, ← Finset.sum_sub_distrib]
    simp only [Bool.toNat_false, Bool.toNat_true, add_zero]
    rw [Finset.sum_range_sub' (fun k => h b k), hh0, hhν]
  simp only [hideAdv, ProbComp.boolDistAdvantage, hS]
  have hν' : (0 : ℝ) < ν := by exact_mod_cast hν0
  rw [show ∀ x y z w : ℝ, (x + (1 - y)) / 2 - (z + (1 - w)) / 2 = ((x - z) - (y - w)) / 2 by
    intros; ring, htel, htel, ← sub_div, abs_div, abs_div, abs_two, abs_of_pos hν']
  rw [show c false - d - (c true - d) = c false - c true by ring]
  field_simp
  rfl

/-- `conf_bound` for `0 < ν`. -/
theorem conf_bound_pos (setup : ProbComp PP) (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
    (A : Argument PP (Stmt Cm) (Wit Id Rand) Proof X Y) (𝒜 : ConfAdv PP Id Cm Proof X Y Rand)
    (hRh : ∀ pp x w, RCAh C L pp x w → A.Rh pp x w) (hM : ∀ v, Valid L v → C.M v)
    (sim : Simulator PP (Stmt Cm) Proof X Y) (ν : ℕ) (hν0 : 0 < ν)
    (hν : ∀ pp, ∀ r ∈ support (𝒜.choose pp), r.1.length + r.2.1.length ≤ ν) (vS : Val Id)
    (hvS : Valid L vS) :
    confAdv setup C L A 𝒜 ≤
      2 * (zkAdv setup A sim (zkRed C L 𝒜) + ν * hideAdv setup C (hideRed C L 𝒜 sim ν vS)) := by
  set a : Bool → ℝ := fun b => (Pr[= true | confGame setup C L A 𝒜 b]).toReal with ha
  set c : Bool → ℝ := fun b => (Pr[= true | confGame1 setup C L 𝒜 sim b]).toReal with hc
  set d : ℝ := (Pr[= true | hybGameAll setup C L 𝒜 sim vS false]).toReal with hd
  have hzk : zkAdv setup A sim (zkRed C L 𝒜) = |(a false - c false) - (a true - c true)| / 2 := by
    simp only [zkAdv, ProbComp.boolDistAdvantage,
      evalDist_ext_iff.mp (zkGame_zkRed setup C L A 𝒜 sim ν hν (fun _ _ _ _ h => hRh _ _ _ h) hM _)
        true,
      probOutput_coin_xor_toReal]
    simp only [Bool.false_eq_true, if_false, if_true, ha, hc]
    rw [show ∀ x y z w : ℝ, (x + (1 - y)) / 2 - (z + (1 - w)) / 2 = ((x - z) - (y - w)) / 2 by
      intros; ring, abs_div, abs_two]
  have hhide : hideAdv setup C (hideRed C L 𝒜 sim ν vS) =
      |(c false - d) - (c true - d)| / (2 * ν) := by
    rw [hideAdv_hideRed_eq setup C L 𝒜 hM sim ν hν0 hν vS hvS]
    congr 2
    ring
  have hconf : confAdv setup C L A 𝒜 = |a false - a true| := rfl
  have hν' : (0 : ℝ) < ν := by exact_mod_cast hν0
  rw [hconf, hzk, hhide]
  calc |a false - a true|
      = |((a false - c false) - (a true - c true)) + ((c false - d) - (c true - d))| := by
        congr 1; ring
    _ ≤ |(a false - c false) - (a true - c true)| + |(c false - d) - (c true - d)| :=
        abs_add_le _ _
    _ = 2 * (|(a false - c false) - (a true - c true)| / 2 +
          ν * (|(c false - d) - (c true - d)| / (2 * ν))) := by
        field_simp

/-- **Confidentiality** (`thm:generic`, confidentiality; `app:security`). For every adversary whose
two
transactions have at most `ν` inputs and outputs in total, and every simulator,
`Adv^Conf ≤ 2 (Adv^ZK_{𝓑₁} + ν · Adv^Hide_{𝓑₂})` for the explicit reductions `𝓑₁ = zkRed` and
`𝓑₂ = hideRed`. The hypothesis `hRh` says that the argument's honest pairs include
`R_CA^χ`, as for `argCA`; `hM` that the commitment's message space contains the valid values;
and `vS = v⋆` is a valid value, so that `𝓑₂` only submits messages in that space. -/
theorem conf_bound (setup : ProbComp PP) (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
    (A : Argument PP (Stmt Cm) (Wit Id Rand) Proof X Y) (𝒜 : ConfAdv PP Id Cm Proof X Y Rand)
    (hRh : ∀ pp x w, RCAh C L pp x w → A.Rh pp x w) (hM : ∀ v, Valid L v → C.M v)
    (sim : Simulator PP (Stmt Cm) Proof X Y) (ν : ℕ)
    (hν : ∀ pp, ∀ r ∈ support (𝒜.choose pp), r.1.length + r.2.1.length ≤ ν)
    (vS : Val Id) (hvS : Valid L vS) :
    confAdv setup C L A 𝒜 ≤
      2 * (zkAdv setup A sim (zkRed C L 𝒜) + ν * hideAdv setup C (hideRed C L 𝒜 sim ν vS)) := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν0
  · have h0 : confAdv setup C L A 𝒜 = 0 := confAdv_zero_of_empty setup C L A 𝒜 fun pp r hr => by
      have := hν pp r hr
      exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
    rw [h0]
    have : 0 ≤ zkAdv setup A sim (zkRed C L 𝒜) := abs_nonneg _
    simp; positivity
  · exact conf_bound_pos setup C L A 𝒜 hRh hM sim ν hν0 hν vS hvS

/-- `𝓑₂` submits only valid values when `v⋆` is valid, so its messages lie in the commitment's
message space whenever that contains the valid values (`hM`). -/
theorem hideRed_valid (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
    (𝒜 : ConfAdv PP Id Cm Proof X Y Rand) (sim : Simulator PP (Stmt Cm) Proof X Y) (ν : ℕ)
    (vS : Val Id) (hvS : Valid L vS) (pp : PP) :
    ∀ z ∈ support ((hideRed C L 𝒜 sim ν vS).choose pp), Valid L z.1 ∧ Valid L z.2.1 := by
  intro z hz
  simp only [hideRed, support_bind] at hz
  obtain ⟨b, -, hz⟩ := Set.mem_iUnion₂.1 hz
  obtain ⟨k, -, hz⟩ := Set.mem_iUnion₂.1 hz
  obtain ⟨rc, -, hz⟩ := Set.mem_iUnion₂.1 hz
  split_ifs at hz with hok
  · simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hyb_getD_valid L b vS hvS _ _ _ _ hok, hvS⟩
  · simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hvS, hvS⟩

omit [DecidableEq X] [SampleableType Y] in
/-- `𝓑₁`'s first phase makes exactly the `H`-queries of `𝒜`'s first phase. -/
theorem zkRed_choose_queryBound (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
    (𝒜 : ConfAdv PP Id Cm Proof X Y Rand) (Q₁ : ℕ)
    (h₁ : ∀ pp, IsQueryBoundP (𝒜.choose pp) IsHQuery Q₁) :
    ∀ pp, IsQueryBoundP ((zkRed C L 𝒜).choose pp) IsHQuery Q₁ := by
  intro pp
  simp only [zkRed]
  refine (isQueryBoundP_bind (n := 0) (m := Q₁ + 0) (liftComp_isQueryBoundP_H _) fun b _ =>
    isQueryBoundP_bind (n := Q₁) (m := 0) (h₁ pp) fun r _ => ?_).mono (by simp)
  split_ifs
  · exact (isQueryBoundP_bind (n := 0) (m := 0 + 0) (liftComp_isQueryBoundP_H _) fun _ _ =>
      isQueryBoundP_bind (n := 0) (m := 0) (liftComp_isQueryBoundP_H _) fun _ _ =>
        isQueryBoundP_pure _ _ _).mono (by simp)
  · exact isQueryBoundP_pure _ _ _

omit [DecidableEq X] [SampleableType Y] in
/-- `𝓑₁` makes exactly the `H`-queries of `𝒜` in each phase (`thm:generic`: "makes at most `Q`
queries to `H`"). -/
theorem zkRed_queryBound (C : Commitment PP (Val Id) Rand Cm) (L : ℕ)
    (𝒜 : ConfAdv PP Id Cm Proof X Y Rand) (Q₁ Q₂ : ℕ) (h₁ : ∀ pp, IsQueryBoundP (𝒜.choose pp) IsHQuery Q₁)
    (h₂ : ∀ st tx o, IsQueryBoundP (𝒜.guess st tx o) IsHQuery Q₂) :
    (∀ pp, IsQueryBoundP ((zkRed C L 𝒜).choose pp) IsHQuery Q₁) ∧
      (∀ st π, IsQueryBoundP ((zkRed C L 𝒜).guess st π) IsHQuery Q₂) := by
  refine ⟨zkRed_choose_queryBound C L 𝒜 Q₁ h₁, fun st π => ?_⟩
  obtain ⟨b, _ | ⟨st', outs, cin, cout, outOps⟩⟩ := st
  · simp [zkRed]
  · simp only [zkRed]
    refine (isQueryBoundP_bind (m := 0) (h₂ _ _ _) fun r _ => ?_).mono (by simp)
    simp

end CALLA
