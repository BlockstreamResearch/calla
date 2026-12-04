import CALLA.TCom.Basic

/-! # Binding of `TCom` (`prop:tcom`)

A collision of two binary inputs that vanish outside `k` positions gives a nonzero vector `e`
with entries in `{0, ±1}`, vanishing outside those positions, and with `V e = 0`. A nonzero such
`e` has an entry `±1`, a unit for every `q`, so `V e` is uniform for uniform `V` and vanishes with
probability `q^{-h}`. A union bound over the at most `3^k` candidates gives `3^k q^{-h}`.

For the commitment, two openings of one commitment to different messages give such a collision
whose message part is nonzero, so `Adv^Bind ≤ 3^{a+n} q^{-h}` for every adversary, even
unbounded: the binding is statistical. -/

open OracleComp OracleSpec ENNReal Matrix Finset

namespace CALLA.TCom

/-! ## Probability tools -/

/-- An event after `my` that is impossible unless `E` holds for the first value has probability
at most that of `E`. -/
theorem probEvent_bind_le_probEvent {α β : Type} (mx : ProbComp α) (my : α → ProbComp β)
    (E : α → Prop) (E' : β → Prop) (h : ∀ x ∈ support mx, ¬ E x → Pr[E' | my x] = 0) :
    Pr[E' | mx >>= my] ≤ Pr[E | mx] := by
  classical
  rw [probEvent_bind_eq_tsum, probEvent_eq_tsum_ite]
  refine ENNReal.tsum_le_tsum fun x => ?_
  split_ifs with hE
  · exact mul_le_of_le_one_right' probEvent_le_one
  · by_cases hx : x ∈ support mx
    · simp [h x hx hE]
    · simp [probOutput_eq_zero_of_not_mem_support hx]

variable {q : ℕ}

/-! ## A uniform matrix times a vector with a unit entry -/

/-- `V ↦ V e` is onto when `e` has a unit entry. -/
theorem mulVec_surjective {h c : ℕ} (e : Fin c → ZMod q) (he : ∃ j, IsUnit (e j)) :
    Function.Surjective (fun V : Matrix (Fin h) (Fin c) (ZMod q) => V *ᵥ e) := by
  classical
  obtain ⟨j, u, hu⟩ := he
  intro t
  refine ⟨Matrix.of fun i k => if k = j then t i * ↑u⁻¹ else 0, ?_⟩
  ext i
  simp [Matrix.mulVec, dotProduct, ite_mul, ← hu]

/-- `Pr[V e = t] = q^{-h}` for uniform `V` and `e` with a unit entry. -/
theorem probEvent_mulVec_eq [NeZero q] {h c : ℕ} (e : Fin c → ZMod q) (he : ∃ j, IsUnit (e j))
    (t : Fin h → ZMod q) :
    Pr[fun V => V *ᵥ e = t | $ᵗ Matrix (Fin h) (Fin c) (ZMod q)] = ((q : ℝ≥0∞) ^ h)⁻¹ := by
  classical
  rw [probEvent_uniformSample]
  have hsurj := mulVec_surjective (h := h) e he
  have hfib : ∀ t', #{V : Matrix (Fin h) (Fin c) (ZMod q) | V *ᵥ e = t'} =
      #{V : Matrix (Fin h) (Fin c) (ZMod q) | V *ᵥ e = t} := fun t' =>
    AddMonoidHom.card_fiber_eq_of_mem_range (Matrix.mulVec.addMonoidHomLeft e) (hsurj t')
      (hsurj t)
  have hcard : Fintype.card (Matrix (Fin h) (Fin c) (ZMod q)) =
      q ^ h * #{V : Matrix (Fin h) (Fin c) (ZMod q) | V *ᵥ e = t} := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun V => V *ᵥ e)
      (t := univ) (fun _ _ => mem_univ _)]
    simp only [hfib, sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      smul_eq_mul]
  have hpos : #{V : Matrix (Fin h) (Fin c) (ZMod q) | V *ᵥ e = t} ≠ 0 := by
    obtain ⟨V, hV⟩ := hsurj t
    exact (Finset.card_pos.mpr ⟨V, by simpa using hV⟩).ne'
  rw [hcard, Nat.cast_mul, Nat.cast_pow, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by exact_mod_cast hpos)), mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hpos) (by simp), mul_one]

/-! ## Differences of binary vectors -/

variable {c : ℕ}

/-- Binary vectors over `ZMod q` that vanish outside `S`. -/
def Supported (S : Finset (Fin c)) : Set (Fin c → ZMod q) :=
  {x | (∀ j, x j = 0 ∨ x j = 1) ∧ ∀ j ∉ S, x j = 0}

/-- The ternary value of a pattern digit: `0 ↦ 0`, `1 ↦ 1`, `2 ↦ -1`. -/
def tern (k : Fin 3) : ZMod q := if k = 0 then 0 else if k = 1 then 1 else -1

/-- The vector with ternary pattern `p` on `S` and zeros outside. -/
def ofPattern (S : Finset (Fin c)) (p : S → Fin 3) : Fin c → ZMod q :=
  fun j => if hj : j ∈ S then tern (p ⟨j, hj⟩) else 0

/-- The candidate differences `e ∈ {0, ±1}^S` of two vectors of `Supported S`. -/
noncomputable def diffs (S : Finset (Fin c)) : Finset (Fin c → ZMod q) :=
  (univ : Finset (S → Fin 3)).image (ofPattern S)

theorem card_diffs_le (S : Finset (Fin c)) : #(diffs (q := q) S) ≤ 3 ^ #S :=
  card_image_le.trans (by simp)

theorem sub_mem_diffs {S : Finset (Fin c)} {x x' : Fin c → ZMod q} (hx : x ∈ Supported S)
    (hx' : x' ∈ Supported S) : x - x' ∈ diffs S := by
  classical
  refine mem_image.mpr ⟨fun j => if x j = x' j then 0 else if x j = 1 then 1 else 2,
    mem_univ _, funext fun j => ?_⟩
  by_cases hj : j ∈ S
  · simp only [ofPattern, hj, dite_true, Pi.sub_apply]
    rcases hx.1 j with h0 | h1 <;> rcases hx'.1 j with h0' | h1' <;>
      (simp_all [tern]; try (intro h01; simp [← h01]))
  · simp [ofPattern, hj, hx.2 j hj, hx'.2 j hj]

theorem exists_isUnit_of_mem_diffs {S : Finset (Fin c)} {e : Fin c → ZMod q}
    (he : e ∈ diffs S) (hne : e ≠ 0) : ∃ j, IsUnit (e j) := by
  obtain ⟨p, -, rfl⟩ := mem_image.mp he
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  refine ⟨j, ?_⟩
  by_cases hjS : j ∈ S
  · simp only [ofPattern, hjS, dite_true, Pi.zero_apply, tern] at hj ⊢
    split_ifs at hj ⊢
    · exact absurd rfl hj
    · exact isUnit_one
    · exact isUnit_one.neg
  · simp [ofPattern, hjS] at hj

/-! ## `prop:tcom` -/

/-- **`prop:tcom`**: a uniform `V ∈ ℤ_q^{h×c}` is injective on the binary vectors that
vanish outside `S`, except with probability at most `3^{|S|} q^{-h}`. -/
theorem probEvent_not_injOn_le [NeZero q] {h : ℕ} (S : Finset (Fin c)) :
    Pr[fun V => ¬ Set.InjOn (fun x => V *ᵥ x) (Supported (q := q) S) |
      $ᵗ Matrix (Fin h) (Fin c) (ZMod q)] ≤ 3 ^ #S / (q : ℝ≥0∞) ^ h := by
  classical
  calc _ ≤ Pr[fun V => ∃ e ∈ (diffs (q := q) S).filter (· ≠ 0), V *ᵥ e = 0 |
          $ᵗ Matrix (Fin h) (Fin c) (ZMod q)] := by
        refine probEvent_mono fun V _ hV => ?_
        simp only [Set.InjOn, not_forall] at hV
        obtain ⟨x, hx, x', hx', hVx, hne⟩ := hV
        exact ⟨x - x', mem_filter.mpr ⟨sub_mem_diffs hx hx', sub_ne_zero.mpr hne⟩,
          by rw [mulVec_sub, hVx, sub_self]⟩
    _ ≤ ∑ e ∈ (diffs (q := q) S).filter (· ≠ 0),
          Pr[fun V => V *ᵥ e = 0 | $ᵗ Matrix (Fin h) (Fin c) (ZMod q)] :=
        probEvent_exists_finset_le_sum _ _ _
    _ = ∑ e ∈ (diffs (q := q) S).filter (· ≠ 0), ((q : ℝ≥0∞) ^ h)⁻¹ := by
        refine sum_congr rfl fun e he => ?_
        obtain ⟨he, hne⟩ := mem_filter.mp he
        exact probEvent_mulVec_eq e (exists_isUnit_of_mem_diffs he hne) 0
    _ ≤ 3 ^ #S / (q : ℝ≥0∞) ^ h := by
        rw [sum_const, nsmul_eq_mul, div_eq_mul_inv]
        gcongr
        exact_mod_cast (card_filter_le _ _).trans (card_diffs_le S)

/-! ## Binding of the commitment -/

variable {h a n : ℕ} {P' Msg : Type}

theorem bin_mem_supported (x : Fin c → Bool) : bin (q := q) x ∈ Supported univ :=
  ⟨fun j => by by_cases hx : x j <;> simp [bin, hx], fun j hj => absurd (mem_univ j) hj⟩

theorem bin_injective (hq : 1 < q) : Function.Injective (bin (q := q) (ι := Fin c)) := by
  haveI : Fact (1 < q) := ⟨hq⟩
  intro x y hxy
  funext j
  have := congrFun hxy j
  cases hx : x j <;> cases hy : y j <;> simp_all [bin]

/-- Two openings of one commitment to different messages give `V_X e_X = V_ρ e_ρ` for a
nonzero `e_X ∈ {0, ±1}^a` and some `e_ρ ∈ {0, ±1}^n`. -/
def Collides (pp : PP q h a n P') : Prop :=
  ∃ eX ∈ (diffs (q := q) (univ : Finset (Fin a))).filter (· ≠ 0),
    ∃ eρ ∈ diffs (q := q) (univ : Finset (Fin n)), pp.1 *ᵥ eX = pp.2.1 *ᵥ eρ

/-- `Pr[V_X e_X = V_ρ e_ρ] ≤ q^{-h}` over the setup, for `e_X` with a unit entry. -/
theorem probEvent_collision_le [NeZero q] (setup' : ProbComp P') (eX : Fin a → ZMod q)
    (heX : ∃ j, IsUnit (eX j)) (eρ : Fin n → ZMod q) :
    Pr[fun pp : PP q h a n P' => pp.1 *ᵥ eX = pp.2.1 *ᵥ eρ | setup h a n setup'] ≤
      ((q : ℝ≥0∞) ^ h)⁻¹ := by
  refine probEvent_bind_le_of_forall_le fun Vρ _ => ?_
  calc _ ≤ Pr[fun VX => VX *ᵥ eX = Vρ *ᵥ eρ | $ᵗ Matrix (Fin h) (Fin a) (ZMod q)] :=
        probEvent_bind_le_probEvent _ _ _ _ fun VX _ hVX =>
          probEvent_eq_zero fun pp hpp => by
            simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hpp
            obtain ⟨p, -, rfl⟩ := hpp
            exact hVX
    _ = _ := probEvent_mulVec_eq eX heX _

/-- **Binding of `TCom`** (`prop:tcom` and the remark after it): if the encoding is
injective on `ℳ`, every adversary, even unbounded, has `Adv^Bind ≤ 3^{a+n} q^{-h}`. -/
theorem bindAdv_le [NeZero q] (hq : 1 < q) (setup' : ProbComp P') (enc : Msg → Fin a → Bool)
    (M : Msg → Prop) (henc : ∀ m m', M m → M m' → enc m = enc m' → m = m')
    (B : BindAdv (PP q h a n P') Msg (Fin n → Bool) (Fin h → ZMod q)) :
    bindAdv (setup h a n setup') (commitment enc M) B ≤ 3 ^ (a + n) / (q : ℝ≥0∞) ^ h := by
  classical
  calc bindAdv _ _ B ≤ Pr[Collides | setup h a n setup'] := by
        unfold bindAdv bindGame
        rw [← probEvent_eq_eq_probOutput]
        refine probEvent_bind_le_probEvent _ _ _ _ fun pp _ hpp => probEvent_eq_zero ?_
        intro r hr hrt
        simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hr
        obtain ⟨o, -, rfl⟩ := hr
        rcases o with _ | ⟨cm, ⟨m₀, ρ₀⟩, ⟨m₁, ρ₁⟩⟩
        · simp [bindWin] at hrt
        · simp only [bindWin, decide_eq_true_eq] at hrt
          obtain ⟨⟨hM₀, hcm₀, -⟩, ⟨hM₁, hcm₁, -⟩, hne⟩ := hrt
          have hencne : enc m₀ ≠ enc m₁ := fun he => hne (henc _ _ hM₀ hM₁ he)
          refine hpp ⟨bin (enc m₀) - bin (enc m₁), mem_filter.mpr
            ⟨sub_mem_diffs (bin_mem_supported _) (bin_mem_supported _),
              sub_ne_zero.mpr fun he => hencne (bin_injective hq he)⟩,
            bin ρ₁ - bin ρ₀, sub_mem_diffs (bin_mem_supported _) (bin_mem_supported _), ?_⟩
          have hcm : com pp (enc m₀) ρ₀ = com pp (enc m₁) ρ₁ := hcm₀.symm.trans hcm₁
          simp only [com] at hcm
          rw [mulVec_sub, mulVec_sub]
          linear_combination hcm
    _ ≤ ∑ e ∈ ((diffs (q := q) (univ : Finset (Fin a))).filter (· ≠ 0)) ×ˢ
          diffs (q := q) (univ : Finset (Fin n)),
          Pr[fun pp : PP q h a n P' => pp.1 *ᵥ e.1 = pp.2.1 *ᵥ e.2 | setup h a n setup'] := by
        refine (probEvent_mono fun pp _ hpp => ?_).trans (probEvent_exists_finset_le_sum _ _ _)
        obtain ⟨eX, heX, eρ, heρ, hE⟩ := hpp
        exact ⟨(eX, eρ), mem_product.mpr ⟨heX, heρ⟩, hE⟩
    _ ≤ ∑ _e ∈ ((diffs (q := q) (univ : Finset (Fin a))).filter (· ≠ 0)) ×ˢ
          diffs (q := q) (univ : Finset (Fin n)), ((q : ℝ≥0∞) ^ h)⁻¹ := by
        refine sum_le_sum fun e he => ?_
        obtain ⟨he₁, -⟩ := mem_product.mp he
        obtain ⟨he₁, hne⟩ := mem_filter.mp he₁
        exact probEvent_collision_le setup' e.1 (exists_isUnit_of_mem_diffs he₁ hne) e.2
    _ ≤ 3 ^ (a + n) / (q : ℝ≥0∞) ^ h := by
        rw [sum_const, nsmul_eq_mul, div_eq_mul_inv]
        gcongr
        have h₁ := (card_filter_le (diffs (q := q) (univ : Finset (Fin a))) (· ≠ 0)).trans
          (card_diffs_le (q := q) (univ : Finset (Fin a)))
        have h₂ := card_diffs_le (q := q) (univ : Finset (Fin n))
        simp only [card_univ, Fintype.card_fin] at h₁ h₂
        rw [card_product, pow_add]
        exact_mod_cast Nat.mul_le_mul h₁ h₂

end CALLA.TCom
