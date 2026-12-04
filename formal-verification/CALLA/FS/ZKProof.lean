import CALLA.FS.ZKReal

/-! # Zero-knowledge of the Fiat–Shamir transform

`fs_zk`: `zkAdvT ≤ (T·Q₁ + C(T,2) + T·Q₂)·γ + Σ_{k<T} hvzkAdv (chooserOf B) (D_k)`.

- `Q₁` and `Q₂` bound the adversary's queries to `H` in its two phases.
- `γ` bounds the probability of an attempt's first message on the adversary's honest choices.
- The `D_k` are explicit distinguishers (`FSProt.hybD`).

**The proof**, per outcome `((pp, x, w), (st, s₁))` of the chooser (`outcome_le`):
- **Hop A** (`FS/ZKReal.lean`). On a fresh tape, the real prover is the ideal run. The non-fresh
  tapes cost `(T·Q₁ + C(T,2))·γ`: the cache after `choose` holds at most `Q₁` points
  (`runRO_new_card_le`).
- **Hop B.** The ideal run's cache is the programmed one, plus the aborted attempts' points
  (`idealRunC_cache`). So the guess phase runs the same from both caches until it queries an
  aborted attempt's point (`runRO_agree_le`). By the aborted-roots lemma, that costs `T·Q₂·γ`.
- **Hop C** (`hybrids_le`). The `T` hybrids, at the cost `Σ_k hvzkAdv`; the last game is the
  simulator's (`mixPr_sim_eq`). -/

open OracleComp OracleSpec ENNReal

namespace CALLA.FS

variable {PP Stmt Wit Coin Tr X X₀ Y : Type} {r : ℕ} [DecidableEq X] [SampleableType Y]
  [Inhabited Y] [DecidableEq X₀] (P : FSProt PP Stmt Wit Coin Tr X X₀ Y r)

section Outcome

variable (pp : PP) (x : Stmt) (w : Wit) {St : Type} (guess : St → Option Tr →
  OracleComp (spec (Fin r × X) Y) Bool) (st : St) (s₁ : (hSpec (Fin r × X) Y).QueryCache) (T : ℕ)

/-- On a fresh tape, the real game is the ideal run followed by the guess phase. -/
theorem FSProt.real_fresh_eq (S : Finset X₀) (hs : P.RootsIn s₁ S) (t : Fin T → Coin)
    (ht : P.FreshT pp x w T S t) :
    Pr[= true | (runRO (fsLoop P pp x w T t >>= guess st)).run' s₁] =
      ∑' q, Pr[= q | P.idealRunC pp x w T t s₁] *
        Pr[= true | (runRO (guess st (q.1.map Prod.fst))).run' q.2.2] := by
  rw [run'_runRO_bind, P.fsLoop_fresh_eq pp x w T t s₁ S hs ht, bind_map_left,
    probOutput_bind_eq_tsum]

/-- The guess phase after the view `o`, from the programmed cache. -/
noncomputable def FSProt.guessProb (o : Option (Tr × (Fin r → Y))) : ℝ≥0∞ :=
  Pr[= true | (runRO (guess st (o.map Prod.fst))).run' (P.programC s₁ pp x o)]

/-- The probability that the guess phase after `o` caches a point whose first message is in `rs`. -/
noncomputable def FSProt.abortHitProb (o : Option (Tr × (Fin r → Y))) (rs : List X₀) : ℝ≥0∞ :=
  Pr[HitsD {z : Fin r × X | P.root z.2 ∈ rs} |
    (runRO (guess st (o.map Prod.fst))).run (P.programC s₁ pp x o)]

/-- **Hop B, for one outcome of the ideal run**: from the ideal cache and from the programmed cache,
the guess phase differs only if it queries an aborted attempt's point. -/
theorem FSProt.hopB_le (S : Finset X₀) (hs : P.RootsIn s₁ S) (t : Fin T → Coin)
    (ht : P.FreshT pp x w T S t) (q) (hq : q ∈ support (P.idealRunC pp x w T t s₁)) :
    Pr[= true | (runRO (guess st (q.1.map Prod.fst))).run' q.2.2] ≤
        P.guessProb pp x guess st s₁ q.1 + P.abortHitProb pp x guess st s₁ q.1 q.2.1 ∧
      P.guessProb pp x guess st s₁ q.1 ≤
        Pr[= true | (runRO (guess st (q.1.map Prod.fst))).run' q.2.2] +
          P.abortHitProb pp x guess st s₁ q.1 q.2.1 := by
  obtain ⟨ha, hb, -, -⟩ := P.idealRunC_cache pp x w T t s₁ S hs ht q hq
  exact runRO_agree_le _ {z : Fin r × X | P.root z.2 ∈ q.2.1} q.2.2 (P.programC s₁ pp x q.1)
    (fun z hz => ha z hz) (fun z hz => hb z hz) true

/-- The guess phase's run after `o`, paired with `o`: the continuation of the aborted-roots
lemma. -/
noncomputable def FSProt.runG (o : Option (Tr × (Fin r → Y))) :
    PMF (Option (Tr × (Fin r → Y)) × Option (Bool × (hSpec (Fin r × X) Y).QueryCache)) :=
  (probT ((runRO (guess st (o.map Prod.fst))).run (P.programC s₁ pp x o))).map fun w0 => (o, w0)

/-- The guess phase caches a new point, absent from the programmed cache, with first message `z`. -/
def FSProt.HitNew
    (wp : Option (Tr × (Fin r → Y)) × Option (Bool × (hSpec (Fin r × X) Y).QueryCache))
    (z : X₀) : Prop :=
  ∃ wv z', wp.2 = some wv ∧ wv.2 z' ≠ none ∧ P.programC s₁ pp x wp.1 z' = none ∧ P.root z'.2 = z

open Classical in
/-- On a fresh tape, hitting an aborted attempt's point is hitting a new point. -/
theorem FSProt.abortHitProb_le (S : Finset X₀) (hs : P.RootsIn s₁ S) (t : Fin T → Coin)
    (ht : P.FreshT pp x w T S t) (q) (hq : q ∈ support (P.idealRunC pp x w T t s₁)) :
    P.abortHitProb pp x guess st s₁ q.1 q.2.1 ≤ ∑' wp, P.runG pp x guess st s₁ q.1 wp *
      (if ∃ z ∈ q.2.1, P.HitNew pp x s₁ wp z then 1 else 0) := by
  obtain ⟨-, hb, -, -⟩ := P.idealRunC_cache pp x w T t s₁ S hs ht q hq
  rw [FSProt.abortHitProb, probEvent_eq_tsum_ite, FSProt.runG, tsum_map_mul,
    tsum_option _ ENNReal.summable, probT_none, zero_mul, zero_add]
  refine ENNReal.tsum_le_tsum fun wv => ?_
  rw [probT_some]
  split_ifs with h1 h2 h2
  · simp
  · obtain ⟨z', hz', hne⟩ := h1
    exact absurd ⟨P.root z'.2, hz', wv, z', rfl, hne, hb z' hz', rfl⟩ h2
  · simp
  · simp

omit [Inhabited Y] in
open Classical in
/-- **The aborted attempts' points are hit with probability at most `T·Q₂·γ`.** -/
theorem FSProt.hit_le [Fintype Y] [Nonempty Y] (Q₂ : ℕ) (γ : ℝ≥0∞)
    (hγ : ∀ z, (P.coinD.map (P.first pp x w)) z ≤ γ)
    (hQ₂ : ∀ π, IsQueryBoundP (guess st π) IsHQuery Q₂) :
    ∑' p, idealLoop (P.attD pp x w) T p * ∑' wp, P.runG pp x guess st s₁ p.1 wp *
      (if ∃ z ∈ p.2, P.HitNew pp x s₁ wp z then 1 else 0) ≤ T * Q₂ * γ := by
  refine aborted_roots_le (P.attD pp x w) (P.runG pp x guess st s₁) (P.HitNew pp x s₁) Q₂ γ
    (fun z => by rw [P.attD_map_snd]; exact hγ z) (fun o wp hwp => ?_) T
  rw [FSProt.runG, PMF.support_map] at hwp
  obtain ⟨w0, hw0, rfl⟩ := hwp
  rcases w0 with _ | wv
  · exact absurd (probT_none _) ((PMF.mem_support_iff _ _).mp hw0)
  · have hmem : wv ∈ support ((runRO (guess st (o.map Prod.fst))).run (P.programC s₁ pp x o)) := by
      have := (PMF.mem_support_iff _ _).mp hw0
      rw [probT_some] at this
      exact (probOutput_pos_iff (mx := (runRO (guess st (o.map Prod.fst))).run
        (P.programC s₁ pp x o)) (x := wv)).mp (pos_iff_ne_zero.mpr this)
    obtain ⟨N, hN, hnew⟩ := runRO_new_card_le _ Q₂ (hQ₂ _) _ wv hmem
    refine ⟨N.image fun z' => P.root z'.2, Finset.card_image_le.trans hN, fun z hz => ?_⟩
    obtain ⟨wv', z', e, hne, hnone, hroot⟩ := hz
    simp only [Option.some.injEq] at e
    subst e
    exact Finset.mem_image.mpr ⟨z', hnew z' hne hnone, hroot⟩

/-- The real game on the tape `t`. -/
noncomputable def FSProt.realProb (t : Fin T → Coin) : ℝ≥0∞ :=
  Pr[= true | (runRO (fsLoop P pp x w T t >>= guess st)).run' s₁]

/-- The ideal run on the tape `t`, then the guess phase from the programmed cache. -/
noncomputable def FSProt.idealProb (t : Fin T → Coin) : ℝ≥0∞ :=
  ∑' q, Pr[= q | P.idealRunC pp x w T t s₁] * P.guessProb pp x guess st s₁ q.1

open Classical in
/-- The guess phase after the view `p.1` hits a new point with a first message in `p.2`. -/
noncomputable def FSProt.newHitProb (p : Option (Tr × (Fin r → Y)) × List X₀) : ℝ≥0∞ :=
  ∑' wp, P.runG pp x guess st s₁ p.1 wp * (if ∃ z ∈ p.2, P.HitNew pp x s₁ wp z then 1 else 0)

/-- The ideal run on the tape `t`, then the hit event. -/
noncomputable def FSProt.idealHitProb (t : Fin T → Coin) : ℝ≥0∞ :=
  ∑' q, Pr[= q | P.idealRunC pp x w T t s₁] * P.newHitProb pp x guess st s₁ (q.1, q.2.1)

open Classical in
/-- `1` on the tapes that are not fresh. -/
noncomputable def FSProt.notFresh (S : Finset X₀) (t : Fin T → Coin) : ℝ≥0∞ :=
  if P.FreshT pp x w T S t then 0 else 1

/-- **One tape**: the real and the ideal game differ by the hit event, or by `1` on a tape that is
not fresh. -/
theorem FSProt.tape_step (S : Finset X₀) (hs : P.RootsIn s₁ S) (t : Fin T → Coin) :
    P.realProb pp x w guess st s₁ T t ≤ P.idealProb pp x w guess st s₁ T t +
        P.idealHitProb pp x w guess st s₁ T t + P.notFresh pp x w T S t ∧
      P.idealProb pp x w guess st s₁ T t ≤ P.realProb pp x w guess st s₁ T t +
        P.idealHitProb pp x w guess st s₁ T t + P.notFresh pp x w T S t := by
  rcases Classical.em (P.FreshT pp x w T S t) with ht | ht
  · rw [FSProt.notFresh, if_pos ht, add_zero, add_zero, FSProt.realProb,
      P.real_fresh_eq pp x w guess st s₁ T S hs t ht, FSProt.idealProb, FSProt.idealHitProb,
      ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    simp_rw [← mul_add]
    exact ⟨tsum_probOutput_mul_le _ _ _ fun q hq =>
        ((P.hopB_le pp x w guess st s₁ T S hs t ht q hq).1).trans
          (add_le_add le_rfl (P.abortHitProb_le pp x w guess st s₁ T S hs t ht q hq)),
      tsum_probOutput_mul_le _ _ _ fun q hq =>
        ((P.hopB_le pp x w guess st s₁ T S hs t ht q hq).2).trans
          (add_le_add le_rfl (P.abortHitProb_le pp x w guess st s₁ T S hs t ht q hq))⟩
  · rw [FSProt.notFresh, if_neg ht]
    exact ⟨probOutput_le_one.trans le_add_self,
      (tsum_probOutput_mul_le_one _ _ fun q => probOutput_le_one).trans le_add_self⟩

/-- **One outcome of the chooser.** The real game, and the ideal game of `T` attempts with fresh
answers and the first accepted view programmed, differ by at most `(T·Q₁ + C(T,2) + T·Q₂)·γ` in
each direction. -/
theorem FSProt.outcome_le [Fintype Y] [Nonempty Y] (Q₁ Q₂ : ℕ) (γ : ℝ≥0∞)
    (hγ : ∀ z, (P.coinD.map (P.first pp x w)) z ≤ γ)
    (hQ₂ : ∀ π, IsQueryBoundP (guess st π) IsHQuery Q₂)
    (S : Finset X₀) (hs : P.RootsIn s₁ S) (hS : S.card ≤ Q₁) :
    ∑' t, pmfPi (fun _ : Fin T => P.coinD) t * P.realProb pp x w guess st s₁ T t ≤
        ∑' p, idealLoop (P.attD pp x w) T p * P.guessProb pp x guess st s₁ p.1 +
          ((T * Q₁ + T.choose 2 + T * Q₂ : ℕ) : ℝ≥0∞) * γ ∧
      ∑' p, idealLoop (P.attD pp x w) T p * P.guessProb pp x guess st s₁ p.1 ≤
        ∑' t, pmfPi (fun _ : Fin T => P.coinD) t * P.realProb pp x w guess st s₁ T t +
          ((T * Q₁ + T.choose 2 + T * Q₂ : ℕ) : ℝ≥0∞) * γ := by
  have hI : ∑' t, pmfPi (fun _ : Fin T => P.coinD) t * P.idealProb pp x w guess st s₁ T t =
      ∑' p, idealLoop (P.attD pp x w) T p * P.guessProb pp x guess st s₁ p.1 :=
    P.idealRunC_law pp x w T s₁ fun p => P.guessProb pp x guess st s₁ p.1
  have hH : ∑' t, pmfPi (fun _ : Fin T => P.coinD) t * P.idealHitProb pp x w guess st s₁ T t ≤
      T * Q₂ * γ := by
    rw [show ∑' t, pmfPi (fun _ : Fin T => P.coinD) t * P.idealHitProb pp x w guess st s₁ T t =
        ∑' p, idealLoop (P.attD pp x w) T p * P.newHitProb pp x guess st s₁ p from
      P.idealRunC_law pp x w T s₁ (P.newHitProb pp x guess st s₁)]
    exact P.hit_le pp x w guess st s₁ T Q₂ γ hγ hQ₂
  have hN : ∑' t, pmfPi (fun _ : Fin T => P.coinD) t * P.notFresh pp x w T S t ≤
      ((T * S.card + T.choose 2 : ℕ) : ℝ≥0∞) * γ :=
    P.tape_not_fresh_le pp x w γ hγ T S.card S le_rfl
  have herr : T * Q₂ * γ + ((T * S.card + T.choose 2 : ℕ) : ℝ≥0∞) * γ ≤
      ((T * Q₁ + T.choose 2 + T * Q₂ : ℕ) : ℝ≥0∞) * γ := by
    have hle : (T * S.card + T.choose 2 + T * Q₂ : ℕ) ≤ T * Q₁ + T.choose 2 + T * Q₂ := by
      have := Nat.mul_le_mul_left T hS; omega
    calc T * Q₂ * γ + ((T * S.card + T.choose 2 : ℕ) : ℝ≥0∞) * γ =
          ((T * S.card + T.choose 2 + T * Q₂ : ℕ) : ℝ≥0∞) * γ := by push_cast; ring
      _ ≤ _ := by gcongr
  have hsum : ∀ (F G : (Fin T → Coin) → ℝ≥0∞), (∀ t, F t ≤ G t +
      P.idealHitProb pp x w guess st s₁ T t + P.notFresh pp x w T S t) →
      ∑' t, pmfPi (fun _ : Fin T => P.coinD) t * F t ≤
        ∑' t, pmfPi (fun _ : Fin T => P.coinD) t * G t +
          ((T * Q₁ + T.choose 2 + T * Q₂ : ℕ) : ℝ≥0∞) * γ := by
    intro F G hFG
    refine (ENNReal.tsum_le_tsum fun t => mul_le_mul_right (hFG t) _).trans ?_
    simp_rw [mul_add]
    rw [ENNReal.tsum_add, ENNReal.tsum_add, add_assoc]
    exact add_le_add le_rfl ((add_le_add hH hN).trans herr)
  rw [← hI]
  exact ⟨hsum _ _ fun t => (P.tape_step pp x w guess st s₁ T S hs t).1,
    hsum _ _ fun t => (P.tape_step pp x w guess st s₁ T S hs t).2⟩

end Outcome

/-! ## Integrating over the chooser -/

variable (setup : ProbComp PP) (R Rh : PP → Stmt → Wit → Prop)
  (hsub : ∀ pp x w, Rh pp x w → R pp x w) (T : ℕ) (B : ZKAdv PP Stmt Wit (Option Tr) (Fin r × X) Y)

omit [Inhabited Y] [DecidableEq X₀] in
/-- An attempted outcome of the chooser comes from `Setup` and `choose`, with an honest pair. -/
theorem mem_support_chooserOf {o : (PP × Stmt × Wit) × ChData (Wit := Wit) (r := r) B}
    (ho : Sum.inr o ∈ (chooserOf setup Rh B).support) :
    o.1.1 ∈ support setup ∧
      ((o.1.2.1, o.1.2.2, o.2.1), o.2.2) ∈ support ((runRO (B.choose o.1.1)).run ∅) ∧
      Rh o.1.1 o.1.2.1 o.1.2.2 := by
  classical
  rw [chooserOf, PMF.support_map] at ho
  obtain ⟨o₀, h₀, he⟩ := ho
  rcases o₀ with _ | ⟨pp, ⟨x, w, st⟩, s₁⟩
  · exact absurd he (by simp)
  · simp only at he
    split_ifs at he with hR
    · simp only [Sum.inr.injEq] at he
      subst he
      have hpos := (PMF.mem_support_iff _ _).mp h₀
      rw [probT_some] at hpos
      have hmem := (probOutput_pos_iff (mx := chooseRun setup B)
        (x := (pp, (x, w, st), s₁))).mp (pos_iff_ne_zero.mpr hpos)
      simp only [chooseRun, support_bind, Set.mem_iUnion₂, support_pure,
        Set.mem_singleton_iff] at hmem
      obtain ⟨pp', hpp, z, hz, e⟩ := hmem
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨hpp, hz, hR⟩

omit [DecidableEq X₀] in
/-- **Zero-knowledge of the Fiat–Shamir transform with `T` restarts** (`def:zero-knowledge`
for `fsArg`).
- The adversary makes at most `Q₁` queries to `H` in `choose` and `Q₂` in `guess`.
- `γ` bounds the probability of an attempt's first message on the adversary's honest choices.
- The simulator `fsSim` runs the attempt simulator `simAtt` on its tape.

Then `Adv^ZK ≤ (T·Q₁ + C(T,2) + T·Q₂)·γ + Σ_{k<T} hvzkAdv`, the HVZK advantages of the explicit
distinguishers `hybD … k` against the chooser `chooserOf`. -/
theorem fs_zk [Fintype Y] [Nonempty Y] {SCoin : Type} (simCD : PMF SCoin)
    (simAtt : PP → Stmt → SCoin → Option (Tr × (Fin r → Y))) (Q₁ Q₂ : ℕ) (γ : ℝ≥0∞)
    (hγt : γ ≠ ⊤) (hQ₁ : ∀ pp, IsQueryBoundP (B.choose pp) IsHQuery Q₁)
    (hQ₂ : ∀ st π, IsQueryBoundP (B.guess st π) IsHQuery Q₂)
    (hγ : ∀ pp ∈ support setup, ∀ z ∈ support ((runRO (B.choose pp)).run ∅),
      Rh pp z.1.1 z.1.2.1 → ∀ c, (P.coinD.map (P.first pp z.1.1 z.1.2.1)) c ≤ γ) :
    zkAdvT setup (fsArg P R Rh hsub T) (pmfPi fun _ => simCD) (fsSim P simAtt T) B ≤
      (((T * Q₁ + T.choose 2 + T * Q₂ : ℕ) : ℝ≥0∞) * γ).toReal +
        ∑ k ∈ Finset.range T, hvzkAdv P simCD simAtt (chooserOf setup Rh B)
          (fun _ => PMF.pure false) (P.hybD simCD simAtt B T k) := by
  classical
  set err : ℝ≥0∞ := ((T * Q₁ + T.choose 2 + T * Q₂ : ℕ) : ℝ≥0∞) * γ
  have herr : err ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hγt
  set μ := chooserOf setup Rh B
  set G0 := (μ.bind (Sum.elim (fun _ => PMF.pure false) fun o =>
    (pmfPi fun _ : Fin T => P.coinD).bind (P.realCont B T o))) true
  set G1 := (μ.bind (Sum.elim (fun _ => PMF.pure false) fun o =>
    (firstD (P.realView o.1.1 o.1.2.1 o.1.2.2) T).bind (P.guessK B o))) true
  set G2 := (μ.bind (Sum.elim (fun _ => PMF.pure false) fun o =>
    (firstD (simCD.map (simAtt o.1.1 o.1.2.1)) T).bind (P.guessK B o))) true
  -- Hops A and B, per outcome.
  have hout : ∀ o, Sum.inr o ∈ μ.support →
      ((pmfPi fun _ : Fin T => P.coinD).bind (P.realCont B T o)) true ≤
          ((firstD (P.realView o.1.1 o.1.2.1 o.1.2.2) T).bind (P.guessK B o)) true + err ∧
        ((firstD (P.realView o.1.1 o.1.2.1 o.1.2.2) T).bind (P.guessK B o)) true ≤
          ((pmfPi fun _ : Fin T => P.coinD).bind (P.realCont B T o)) true + err := by
    intro o ho
    obtain ⟨hpp, hz, hR⟩ := mem_support_chooserOf setup Rh B ho
    obtain ⟨N, hN, hnew⟩ := runRO_new_card_le _ Q₁ (hQ₁ o.1.1) ∅ _ hz
    have hroots : P.RootsIn o.2.2 (N.image fun z => P.root z.2) := fun z y hzy =>
      Finset.mem_image.mpr ⟨z, hnew z (by rw [hzy]; simp) rfl, rfl⟩
    have h := P.outcome_le o.1.1 o.1.2.1 o.1.2.2 B.guess o.2.1 o.2.2 T Q₁ Q₂ γ
      (hγ o.1.1 hpp _ hz hR) (hQ₂ o.2.1) _ hroots (Finset.card_image_le.trans hN)
    have hreal : ((pmfPi fun _ : Fin T => P.coinD).bind (P.realCont B T o)) true =
        ∑' t, pmfPi (fun _ : Fin T => P.coinD) t *
          P.realProb o.1.1 o.1.2.1 o.1.2.2 B.guess o.2.1 o.2.2 T t := by
      rw [PMF.bind_apply]
      exact tsum_congr fun t => by rw [FSProt.realCont, boolOf_probT_true]; rfl
    have hideal : ((firstD (P.realView o.1.1 o.1.2.1 o.1.2.2) T).bind (P.guessK B o)) true =
        ∑' p, idealLoop (P.attD o.1.1 o.1.2.1 o.1.2.2) T p *
          P.guessProb o.1.1 o.1.2.1 B.guess o.2.1 o.2.2 p.1 := by
      rw [PMF.bind_apply, FSProt.realView, ← idealLoop_fst, tsum_map_mul]
      exact tsum_congr fun p => by rw [FSProt.guessK, boolOf_probT_true]; rfl
    rw [hreal, hideal]
    exact h
  have h01 : |G0.toReal - G1.toReal| ≤ err.toReal := by
    have a := bind_elim_le μ (fun _ => PMF.pure false) _ _ err fun o ho => (hout o ho).1
    have b := bind_elim_le μ (fun _ => PMF.pure false) _ _ err fun o ho => (hout o ho).2
    have f0 : G0 ≠ ⊤ := PMF.apply_ne_top _ _
    have f1 : G1 ≠ ⊤ := PMF.apply_ne_top _ _
    have a' := (ENNReal.toReal_le_toReal f0 (ENNReal.add_ne_top.mpr ⟨f1, herr⟩)).mpr a
    have b' := (ENNReal.toReal_le_toReal f1 (ENNReal.add_ne_top.mpr ⟨f0, herr⟩)).mpr b
    rw [ENNReal.toReal_add f1 herr] at a'
    rw [ENNReal.toReal_add f0 herr] at b'
    rw [abs_sub_le_iff]; constructor <;> linarith
  have h12 := hybrids_le P setup Rh T B simCD simAtt
  rw [zkAdvT, mixPr_real_eq, mixPr_sim_eq]
  calc |G0.toReal - G2.toReal| ≤ |G0.toReal - G1.toReal| + |G1.toReal - G2.toReal| :=
        abs_sub_le _ _ _
    _ ≤ _ := add_le_add h01 h12

end CALLA.FS
