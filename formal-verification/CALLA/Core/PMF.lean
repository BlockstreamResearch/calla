import Mathlib.Probability.ProbabilityMassFunction.Constructions
import ToMathlib.Probability.ProbabilityMassFunction.TotalVariation

/-! # Finite products of distributions, and sums against them

- `pmfPi`: the independent product of `K` distributions, with its mass (`pmfPi_apply`), its
  marginals (`pmfPi_map_eval`) and independence (`pmfPi_prod`).
- `tsum_map_mul` and `tsum_bind_mul`: a sum against the image or the bind of a distribution.
- Distances: a bind's distance is at most the kernels' average (`etvDist_bind_left_le`,
  `etvDist_bind_le_of_le`, `etvDist_bind_le_of_le_on`, `etvDist_bind_le_of_eq_off`), maps
  (`etvDist_map_le'`), and products (`etvDist_pmfPi_le`, `pmfPi_map`).
- `pmfPiF`: the independent product over any finite index. `fiberD`: the conditional law on a
  fibre, with the disintegration `map_bind_fiberD`. -/

namespace CALLA

open ENNReal

/-! ## Finite products of distributions -/

/-- The independent product of `K` distributions, coordinate by coordinate. -/
noncomputable def pmfPi {α : Type} {K : ℕ} (p : Fin K → PMF α) : PMF (Fin K → α) :=
  match K, p with
  | 0, _ => PMF.pure (fun i => Fin.elim0 i)
  | K + 1, p => (p 0).bind fun x =>
      (pmfPi (Fin.tail p)).map (fun w => (Fin.cons x w : Fin (K + 1) → α))

open Classical in
private theorem map_cons_apply' {α : Type} {K : ℕ} (p : PMF (Fin K → α)) (x : α)
    (z : Fin (K + 1) → α) :
    p.map (fun w => (Fin.cons x w : Fin (K + 1) → α)) z =
      if z 0 = x then p (Fin.tail z) else 0 := by
  classical
  rw [PMF.map_apply]
  split_ifs with h
  · rw [tsum_eq_single (Fin.tail z)]
    · rw [if_pos]; rw [← h, Fin.cons_self_tail]
    · intro a ha
      rw [if_neg]
      intro hz; apply ha; rw [hz, Fin.tail_cons]
  · refine ENNReal.tsum_eq_zero.mpr fun a => ?_
    rw [if_neg]
    intro hz; apply h; rw [hz, Fin.cons_zero]

/-- The mass of a product is the product of the masses. -/
theorem pmfPi_apply {K : ℕ} {α : Type} (p : Fin K → PMF α) (a : Fin K → α) :
    pmfPi p a = ∏ i, p i (a i) := by
  induction K with
  | zero =>
    simp only [pmfPi, Finset.univ_eq_empty, Finset.prod_empty]
    rw [PMF.pure_apply, if_pos (Subsingleton.elim _ _)]
  | succ K ih =>
    simp only [pmfPi]
    rw [PMF.bind_apply, tsum_eq_single (a 0)]
    · rw [map_cons_apply', if_pos rfl, ih, Fin.prod_univ_succ]
      rfl
    · intro x hx
      rw [map_cons_apply', if_neg (Ne.symm hx), mul_zero]

/-- `PMF.map_const` with a `fun` in place of `Function.const`, the form `simp` meets. -/
theorem map_fun_const {α β : Type} (p : PMF α) (b : β) : p.map (fun _ => b) = PMF.pure b :=
  PMF.map_const p b

/-- The marginal of one coordinate of a product. -/
theorem pmfPi_map_eval {K : ℕ} {α : Type} (p : Fin K → PMF α) (i : Fin K) :
    (pmfPi p).map (fun a => a i) = p i := by
  induction K with
  | zero => exact i.elim0
  | succ K ih =>
    simp only [pmfPi]
    rw [PMF.map_bind]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp_rw [PMF.map_comp]
      simp only [Function.comp_def, Fin.cons_zero, map_fun_const]
      exact PMF.bind_pure _
    · simp_rw [PMF.map_comp]
      simp only [Function.comp_def, Fin.cons_succ]
      rw [PMF.bind_const, ih]
      rfl

/-! ## Independence -/

open Classical in
/-- Independent coordinates: the probability that every coordinate lies in its set is the product. -/
theorem pmfPi_prod {K : ℕ} {α : Type} (p : Fin K → PMF α) (S : Fin K → Set α) :
    (pmfPi p).toOuterMeasure {a | ∀ i, a i ∈ S i} = ∏ i, (p i).toOuterMeasure (S i) := by
  induction K with
  | zero =>
    simp only [pmfPi, Finset.univ_eq_empty, Finset.prod_empty, IsEmpty.forall_iff,
      Set.setOf_true]
    exact (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)
  | succ K ih =>
    simp only [pmfPi]
    rw [PMF.toOuterMeasure_bind_apply, Fin.prod_univ_succ]
    have hx : ∀ x, ((pmfPi (Fin.tail p)).map fun w => (Fin.cons x w : Fin (K + 1) → α)).toOuterMeasure
        {a | ∀ i, a i ∈ S i} = (S 0).indicator (fun _ => ∏ j : Fin K, (p j.succ).toOuterMeasure (S j.succ)) x := by
      intro x
      rw [PMF.toOuterMeasure_map_apply, Set.indicator_apply]
      split_ifs with h0
      · have : (fun w => (Fin.cons x w : Fin (K + 1) → α)) ⁻¹' {a | ∀ i, a i ∈ S i} =
            {w | ∀ j, w j ∈ (fun j => S j.succ) j} := by
          ext w; simp [Fin.forall_fin_succ, h0]
        rw [this, ih]
        rfl
      · have : (fun w => (Fin.cons x w : Fin (K + 1) → α)) ⁻¹' {a | ∀ i, a i ∈ S i} = ∅ := by
          ext w; simp [Fin.forall_fin_succ, h0]
        rw [this, MeasureTheory.measure_empty]
    simp_rw [hx]
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    congr 1; ext x
    rw [Set.indicator_apply, Set.indicator_apply]
    split_ifs <;> simp

/-! ## Sums against a distribution -/

theorem tsum_map_mul {α β : Type} (p : PMF α) (f : α → β) (h : β → ℝ≥0∞) :
    ∑' b, (p.map f) b * h b = ∑' a, p a * h (f a) := by
  classical
  simp only [PMF.map_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (f a)]
  · rw [if_pos rfl]
  · intro b hb; rw [if_neg hb, zero_mul]

theorem tsum_bind_mul {α β : Type} (p : PMF α) (f : α → PMF β) (h : β → ℝ≥0∞) :
    ∑' b, (p.bind f) b * h b = ∑' a, p a * ∑' b, f a b * h b := by
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun b => by rw [mul_assoc]

/-! ## Distances -/

/-- The same prior and two kernels: the distance is at most the average distance of the kernels. -/
theorem etvDist_bind_left_le {α β : Type} (p : PMF α) (f g : α → PMF β) :
    (p.bind f).etvDist (p.bind g) ≤ ∑' a, p a * (f a).etvDist (g a) := by
  have hrhs : (∑' a, p a * (f a).etvDist (g a)) =
      (∑' a, p a * ∑' b, ENNReal.absDiff ((f a) b) ((g a) b)) / 2 := by
    simp only [PMF.etvDist, div_eq_mul_inv, ← ENNReal.tsum_mul_right, mul_assoc]
  rw [PMF.etvDist, hrhs]
  refine ENNReal.div_le_div_right ?_ 2
  simp only [PMF.bind_apply]
  calc ∑' y, ENNReal.absDiff (∑' x, p x * (f x) y) (∑' x, p x * (g x) y)
      ≤ ∑' y, ∑' x, ENNReal.absDiff (p x * (f x) y) (p x * (g x) y) :=
        ENNReal.tsum_le_tsum fun y => ENNReal.absDiff_tsum_le _ _
    _ ≤ ∑' y, ∑' x, p x * ENNReal.absDiff ((f x) y) ((g x) y) :=
        ENNReal.tsum_le_tsum fun y => ENNReal.tsum_le_tsum fun x => by
          simpa [mul_comm] using ENNReal.absDiff_mul_right_le ((f x) y) ((g x) y) (p x)
    _ = ∑' x, ∑' y, p x * ENNReal.absDiff ((f x) y) ((g x) y) := ENNReal.tsum_comm
    _ = ∑' x, p x * ∑' y, ENNReal.absDiff ((f x) y) ((g x) y) := by
        simp_rw [ENNReal.tsum_mul_left]

/-- If every pair of kernels is within `c`, so are the binds. -/
theorem etvDist_bind_le_of_le {α β : Type} (p : PMF α) (f g : α → PMF β) (c : ℝ≥0∞)
    (h : ∀ a, (f a).etvDist (g a) ≤ c) : (p.bind f).etvDist (p.bind g) ≤ c :=
  (etvDist_bind_left_le p f g).trans <| (ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl (h a)).trans
    (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])

/-- If every pair of kernels on the support is within `c`, so are the binds. -/
theorem etvDist_bind_le_of_le_on {α β : Type} (p : PMF α) (f g : α → PMF β) (c : ℝ≥0∞)
    (h : ∀ a ∈ p.support, (f a).etvDist (g a) ≤ c) : (p.bind f).etvDist (p.bind g) ≤ c := by
  refine (etvDist_bind_left_le p f g).trans <| (ENNReal.tsum_le_tsum fun a => ?_).trans
    (show ∑' a, p a * c ≤ c by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  by_cases ha : p a = 0
  · simp [ha]
  · exact mul_le_mul' le_rfl (h a ((PMF.mem_support_iff _ _).mpr ha))

/-- `(p.bind f)` and `(p.bind g)` differ at most by the probability of the set outside which
`f = g`. -/
theorem etvDist_bind_le_of_eq_off {α β : Type} (p : PMF α) (f g : α → PMF β) (S : Set α)
    (h : ∀ a ∉ S, f a = g a) : (p.bind f).etvDist (p.bind g) ≤ p.toOuterMeasure S := by
  refine (etvDist_bind_left_le p f g).trans ?_
  rw [PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ S
  · rw [Set.indicator_of_mem ha]
    exact (mul_le_mul' le_rfl (PMF.etvDist_le_one _ _)).trans (mul_one _).le
  · rw [Set.indicator_of_notMem ha, h a ha, PMF.etvDist_self, mul_zero]

/-- Post-processing by a function does not increase the distance. -/
theorem etvDist_map_le' {α β : Type} (f : α → β) (p q : PMF α) :
    (p.map f).etvDist (q.map f) ≤ p.etvDist q := by
  simpa only [PMF.monad_map_eq_map] using PMF.etvDist_map_le f p q

/-- Kernels that agree on the support of the prior give the same bind. -/
theorem bind_congr_support {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff _ _).mpr ha)]

/-- The distances of the coordinates of independent products add up. -/
theorem etvDist_pmfPi_le {α : Type} : ∀ {K : ℕ} (p p' : Fin K → PMF α),
    (pmfPi p).etvDist (pmfPi p') ≤ ∑ i, (p i).etvDist (p' i)
  | 0, p, p' => by simp [pmfPi]
  | K + 1, p, p' => by
    simp only [pmfPi]
    calc _ ≤ ((p 0).bind fun x => (pmfPi (Fin.tail p)).map (fun w => (Fin.cons x w : Fin (K + 1) → α))).etvDist
            ((p' 0).bind fun x => (pmfPi (Fin.tail p)).map (fun w => (Fin.cons x w : Fin (K + 1) → α))) +
          ((p' 0).bind fun x => (pmfPi (Fin.tail p)).map (fun w => (Fin.cons x w : Fin (K + 1) → α))).etvDist
            ((p' 0).bind fun x => (pmfPi (Fin.tail p')).map (fun w => (Fin.cons x w : Fin (K + 1) → α))) :=
          PMF.etvDist_triangle _ _ _
      _ ≤ (p 0).etvDist (p' 0) + ∑ i : Fin K, (p i.succ).etvDist (p' i.succ) :=
          add_le_add (PMF.etvDist_bind_right_le _ _ _) (etvDist_bind_le_of_le _ _ _ _ fun x =>
            (etvDist_map_le' _ _ _).trans (etvDist_pmfPi_le (Fin.tail p) (Fin.tail p')))
      _ = _ := (Fin.sum_univ_succ (fun i => (p i).etvDist (p' i))).symm

/-- A coordinatewise map of an independent product. -/
theorem pmfPi_map {α β : Type} : ∀ {K : ℕ} (p : Fin K → PMF α) (f : Fin K → α → β),
    (pmfPi p).map (fun a i => f i (a i)) = pmfPi fun i => (p i).map (f i)
  | 0, p, f => by
    simp only [pmfPi, PMF.pure_map]
    congr 1; funext i; exact i.elim0
  | K + 1, p, f => by
    simp only [pmfPi]
    rw [PMF.map_bind, PMF.bind_map]
    congr 1; funext x
    have ih := pmfPi_map (Fin.tail p) (fun i => f i.succ)
    rw [PMF.map_comp, Function.comp_apply, show (Fin.tail fun i => (p i).map (f i)) =
      fun i => (Fin.tail p i).map (f i.succ) from rfl, ← ih, PMF.map_comp]
    congr 1; funext w
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-! ## Products over a finite index, and fibres -/

/-- The independent product over a finite index, through an enumeration of the index. -/
noncomputable def pmfPiF {V α : Type} [Fintype V] (p : V → PMF α) : PMF (V → α) :=
  (pmfPi fun j => p ((Fintype.equivFin V).symm j)).map fun a v => a (Fintype.equivFin V v)

/-- The marginals of `pmfPiF`. -/
theorem pmfPiF_map_eval {V α : Type} [Fintype V] (p : V → PMF α) (v : V) :
    (pmfPiF p).map (fun a => a v) = p v := by
  rw [pmfPiF, PMF.map_comp]
  have h := pmfPi_map_eval (fun j => p ((Fintype.equivFin V).symm j)) (Fintype.equivFin V v)
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- Maps that agree on the support give the same image. -/
theorem map_congr_support {α β : Type} (p : PMF α) {f g : α → β}
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g :=
  bind_congr_support p fun a ha => congrArg PMF.pure (h a ha)

open Classical in
/-- `μ` conditioned on the fibre `f⁻¹ b`; `μ` itself if the fibre is null. -/
noncomputable def fiberD {α β : Type} (μ : PMF α) (f : α → β) (b : β) : PMF α :=
  if h : ∃ a ∈ f ⁻¹' {b}, a ∈ μ.support then μ.filter (f ⁻¹' {b}) h else μ

/-- **Disintegration along `f`**: draw `f a`, then `a` from its fibre. -/
theorem map_bind_fiberD {α β : Type} (μ : PMF α) (f : α → β) :
    (μ.map f).bind (fiberD μ f) = μ := by
  classical
  ext a
  rw [PMF.bind_apply, tsum_eq_single (f a)]
  · by_cases ha : μ a = 0
    · rw [ha]
      unfold fiberD
      split_ifs with h
      · rw [PMF.filter_apply, Set.indicator_apply, if_pos (show a ∈ f ⁻¹' {f a} from rfl), ha,
          zero_mul, mul_zero]
      · rw [ha, mul_zero]
    · have h : ∃ a' ∈ f ⁻¹' {f a}, a' ∈ μ.support := ⟨a, rfl, (PMF.mem_support_iff _ _).mpr ha⟩
      have hS : (μ.map f) (f a) = ∑' a', (f ⁻¹' {f a}).indicator μ a' := by
        rw [PMF.map_apply]
        refine tsum_congr fun a' => ?_
        rw [Set.indicator_apply]
        simp only [Set.mem_preimage, Set.mem_singleton_iff, eq_comm]
      have hpos : (μ.map f) (f a) ≠ 0 := (PMF.mem_support_iff _ _).mp (by
        rw [PMF.support_map]
        exact ⟨a, (PMF.mem_support_iff _ _).mpr ha, rfl⟩)
      have htop : (μ.map f) (f a) ≠ ⊤ := PMF.apply_ne_top _ _
      unfold fiberD
      rw [dif_pos h, PMF.filter_apply, Set.indicator_apply,
        if_pos (show a ∈ f ⁻¹' {f a} from rfl), ← hS,
        mul_comm (μ a), ← mul_assoc, ENNReal.mul_inv_cancel hpos htop, one_mul]
  · intro b hb
    unfold fiberD
    split_ifs with h
    · rw [PMF.filter_apply, Set.indicator_apply, if_neg (fun e => hb e.symm), zero_mul, mul_zero]
    · have : (μ.map f) b = 0 := by
        by_contra hne
        have hm := (PMF.mem_support_iff _ _).mpr hne
        rw [PMF.support_map] at hm
        obtain ⟨a', ha', rfl⟩ := hm
        exact h ⟨a', rfl, ha'⟩
      rw [this, zero_mul]

/-- A draw from the fibre of a reachable `b` lies in it. -/
theorem eq_of_mem_support_fiberD {α β : Type} {μ : PMF α} {f : α → β} {b : β} {a : α}
    (hb : b ∈ (μ.map f).support) (ha : a ∈ (fiberD μ f b).support) : f a = b := by
  classical
  rw [PMF.support_map] at hb
  obtain ⟨a', ha', rfl⟩ := hb
  have h : ∃ x ∈ f ⁻¹' {f a'}, x ∈ μ.support := ⟨a', rfl, ha'⟩
  unfold fiberD at ha
  rw [dif_pos h, PMF.support_filter] at ha
  exact ha.1

/-! ## Sums and mixtures -/

/-- A translate's mass is a mass. -/
theorem map_add_left_apply_le {G : Type} [AddGroup G] (μ : PMF G) (a t : G) (γ : ℝ≥0∞)
    (h : ∀ x, μ x ≤ γ) : (μ.map (a + ·)) t ≤ γ := by
  classical
  rw [PMF.map_apply, tsum_eq_single (-a + t)]
  · rw [if_pos (add_neg_cancel_left a t).symm]; exact h _
  · intro b hb
    rw [if_neg]
    intro e; apply hb; rw [e, neg_add_cancel_left]

/-- A coarser view is no less likely. -/
theorem map_apply_le_map_comp {α β γ : Type} (μ : PMF α) (f : α → β) (g : β → γ) (z : β) :
    (μ.map f) z ≤ (μ.map (g ∘ f)) (g z) := by
  rw [← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  exact MeasureTheory.measure_mono fun c (hc : f c = z) =>
    show g (f c) = g z by rw [hc]

/-- An average of bounded masses is bounded. -/
theorem toOuterMeasure_bind_le_of_le {α β : Type} (μ : PMF α) (g : α → PMF β) (E : Set β)
    (c : ℝ≥0∞) (h : ∀ a ∈ μ.support, (g a).toOuterMeasure E ≤ c) :
    (μ.bind g).toOuterMeasure E ≤ c := by
  rw [PMF.toOuterMeasure_bind_apply]
  calc ∑' a, μ a * (g a).toOuterMeasure E ≤ ∑' a, μ a * c := ENNReal.tsum_le_tsum fun a => by
        rcases eq_or_ne (μ a) 0 with ha | ha
        · rw [ha, zero_mul, zero_mul]
        · exact mul_le_mul_right (h a ((PMF.mem_support_iff _ _).mpr ha)) _
    _ = c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem tsum_pmf_pure_mul {α : Type} (a : α) (f : α → ℝ≥0∞) :
    ∑' p, (PMF.pure a) p * f p = f a := by
  rw [tsum_eq_single a]
  · rw [PMF.pure_apply_self, one_mul]
  · intro p hp; rw [PMF.pure_apply_of_ne _ _ hp, zero_mul]

theorem tsum_mul_tsum_comm {α β : Type} (μ : α → ℝ≥0∞) (ν : β → ℝ≥0∞) (K : α → β → ℝ≥0∞) :
    ∑' a, μ a * ∑' b, ν b * K a b = ∑' b, ν b * ∑' a, μ a * K a b := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => by ring

/-- A bound on the `inr` branch of a mixture integrates. -/
theorem bind_elim_le {E Z : Type} (μ : PMF (E ⊕ Z)) (D₀ : E → PMF Bool) (F G : Z → PMF Bool)
    (c : ℝ≥0∞) (h : ∀ z, Sum.inr z ∈ μ.support → F z true ≤ G z true + c) :
    (μ.bind (Sum.elim D₀ F)) true ≤ (μ.bind (Sum.elim D₀ G)) true + c := by
  rw [PMF.bind_apply, PMF.bind_apply]
  calc ∑' o, μ o * (Sum.elim D₀ F o) true ≤ ∑' o, μ o * ((Sum.elim D₀ G o) true + c) :=
        ENNReal.tsum_le_tsum fun o => by
          rcases eq_or_ne (μ o) 0 with h0 | h0
          · rw [h0, zero_mul, zero_mul]
          refine mul_le_mul_right ?_ _
          rcases o with e | z
          · exact le_self_add
          · exact h z ((PMF.mem_support_iff _ _).mpr h0)
    _ = _ := by
        simp_rw [mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end CALLA
