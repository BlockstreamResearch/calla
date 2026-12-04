import CALLA.Arith.Basic
import CALLA.TCom.Instance

/-! # The paper's `TCom` on `R_q^N` (`def:tcom`)

The paper defines `TCom(x) := ct(V* x)` for `V ∈ R_q^{h × N}` and any `x ∈ R_q^N`, which is
`V · coef(x)` for `V` read as a matrix in `ℤ_q^{h × Nd}` (`tcom_eq_ct`). The arithmetized relations
apply it to witnesses that are not yet known to be binary, so it is defined here on all inputs;
`FPP` holds this full `V` with the parameters `P'` of the rest of the scheme.

* `ctCom` commits to an amount (its bit polynomial) with `m` binary blinder polynomials, `caCom`
  also to a `256`-bit identifier, in `256/d` binary polynomials.
* `ctCom_agree`, `caCom_agree`: on honest inputs these are the existing truncated `TCom.com` of
  `CALLA/TCom`, with `V_X` and `V_ρ` the columns of `V` at the coefficients that honest inputs can
  make nonzero (`restrictCT`, `restrictCA`). -/

open Matrix OracleComp CALLA.LNP22

namespace CALLA.Arith

variable {q d : ℕ} [NeZero d] [Fact (1 < q)]

/-- Public parameters with the paper's full `V ∈ ℤ_q^{h × (ι × d)}`. -/
abbrev FPP (q h : ℕ) (ι : Type) (d : ℕ) (P' : Type) := Matrix (Fin h) (ι × Fin d) (ZMod q) × P'

/-- `TCom(x) = V · coef(x)` (`subsec:ct-circuits`). -/
noncomputable def tcom {h : ℕ} {ι : Type} [Fintype ι] (V : Matrix (Fin h) (ι × Fin d) (ZMod q))
    (x : ι → Rq q d) : Fin h → ZMod q :=
  V *ᵥ fun p => coefs (x p.1) p.2

/-- The matrix over `ℤ_q` of a matrix over `R_q`: column `(i, j)` holds coefficient `j`. -/
noncomputable def matOf {h : ℕ} {ι : Type} (W : Matrix (Fin h) ι (Rq q d)) :
    Matrix (Fin h) (ι × Fin d) (ZMod q) :=
  fun r p => coefs (W r p.1) p.2

/-- **`TCom(x) := ct(V* x)`**, the paper's definition (`def:tcom`). -/
theorem tcom_eq_ct {h : ℕ} {ι : Type} [Fintype ι] (W : Matrix (Fin h) ι (Rq q d))
    (x : ι → Rq q d) : tcom (matOf W) x = fun r => ct (∑ i, star (W r i) * x i) := by
  funext r
  simp only [tcom, matOf, mulVec, dotProduct, Fintype.sum_prod_type]
  rw [show ct (∑ i, star (W r i) * x i) = ∑ i, ct (star (W r i) * x i) from
    (negacyclic q d).ct_sum _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (ct_star_mul_eq (W r i) (x i)).symm

/-! ## Blinders -/

/-- Binary polynomials from bits. -/
noncomputable def binR {m : ℕ} (b : Fin m → Fin d → Bool) : Fin m → Rq q d :=
  fun i => ofCoefs fun j => if b i j then 1 else 0

/-- `χ`: uniform binary blinders `(ℤ_2[T]^{<d})^m`. -/
noncomputable def χR (m : ℕ) : ProbComp (Fin m → Rq q d) :=
  binR <$> ($ᵗ (Fin m → Fin d → Bool))

theorem isBin_binR {m : ℕ} (b : Fin m → Fin d → Bool) (i : Fin m) :
    IsBin d (binR (q := q) b i) := by
  intro j
  simp only [binR, coefs_ofCoefs]
  exact ⟨fun _ => by split_ifs <;> simp, fun h => absurd j.2 (by omega)⟩

theorem mem_support_χR {m : ℕ} {ρ : Fin m → Rq q d} (h : ρ ∈ support (χR (q := q) m)) :
    ∀ i, IsBin d (ρ i) := by
  rw [χR, support_map] at h
  obtain ⟨b, _, rfl⟩ := h
  exact isBin_binR b

/-! ## The value commitments -/

/-- `TCom` committing to an amount `u` (its bit polynomial) and `m` blinder polynomials. -/
noncomputable def ctCom (h L m : ℕ) (P' : Type) :
    Commitment (FPP q h (Option (Fin m)) d P') (Val Unit) (Fin m → Rq q d) (Fin h → ZMod q) where
  M := Valid L
  com pp v ρ := tcom pp.1 fun o => o.elim (bitPoly L v.1) ρ
  χ := χR m
  χbar ρ := ∀ i, IsBin d (ρ i)
  supp_sub _ h := mem_support_χR h

/-- `TCom` committing to an amount, a `256`-bit identifier in `256/d` blocks and `m` blinders. -/
noncomputable def caCom (h L m : ℕ) (P' : Type) :
    Commitment (FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d P') (Val (Fin 256 → Bool))
      (Fin m → Rq q d) (Fin h → ZMod q) where
  M := Valid L
  com pp v ρ := tcom pp.1 fun o => o.elim (bitPoly L v.1) (Sum.elim (fun k => idPoly v.2 k) ρ)
  χ := χR m
  χbar ρ := ∀ i, IsBin d (ρ i)
  supp_sub _ h := mem_support_χR h

/-! ## Agreement with the truncated `TCom` -/

/-- Flattened blinder bits, in the order of `finProdFinEquiv`. -/
def flatten {m : ℕ} (b : Fin m → Fin d → Bool) : Fin (m * d) → Bool :=
  fun k => b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- The blinder columns of `V`, in the order of `flatten`. -/
def restrictρ {h m : ℕ} {ι : Type} (o : Fin m → ι) (V : Matrix (Fin h) (ι × Fin d) (ZMod q)) :
    Matrix (Fin h) (Fin (m * d)) (ZMod q) :=
  fun r k => V r (o (finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)

/-- The truncated parameters of `ctCom`: the amount columns `j < L`, then all blinder columns. -/
def restrictCT {h L m : ℕ} {P' : Type} (hL : L ≤ d) (pp : FPP q h (Option (Fin m)) d P') :
    TCom.PP q h (L + 0) (m * d) P' :=
  (fun r j => pp.1 r (none, Fin.castLE hL j), restrictρ some pp.1, pp.2)

omit [NeZero d] in
theorem sum_castLE {M : Type} [AddCommMonoid M] {L : ℕ} (hL : L ≤ d) (g : Fin d → M)
    (hg : ∀ j : Fin d, L ≤ (j : ℕ) → g j = 0) :
    ∑ j, g j = ∑ i : Fin L, g (Fin.castLE hL i) := by
  rw [show (∑ i : Fin L, g (Fin.castLE hL i)) = ∑ j ∈ Finset.univ.map (Fin.castLEEmb hL), g j from
    (Finset.sum_map Finset.univ (Fin.castLEEmb hL) g).symm]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hg j ?_).symm
  by_contra hlt
  exact hj (Finset.mem_map.mpr ⟨⟨j, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)

theorem sum_blinders {h m : ℕ} {ι : Type} (o : Fin m → ι) (V : Matrix (Fin h) (ι × Fin d) (ZMod q))
    (b : Fin m → Fin d → Bool) (r : Fin h) :
    ∑ i, ∑ j, V r (o i, j) * coefs (binR (q := q) b i) j =
      (restrictρ o V *ᵥ TCom.bin (flatten b)) r := by
  simp only [mulVec, dotProduct, restrictρ, TCom.bin, flatten, binR, coefs_ofCoefs]
  rw [← Fintype.sum_prod_type', ← (finProdFinEquiv (m := m) (n := d)).symm.sum_comp]
  refine Fintype.sum_congr _ _ fun p => ?_
  simp

theorem sum_amount {h L u : ℕ} {ι : Type} (hL : L ≤ d) (o : ι)
    (V : Matrix (Fin h) (ι × Fin d) (ZMod q)) (r : Fin h) :
    ∑ j, V r (o, j) * coefs (bitPoly (q := q) L u) j =
      ∑ i : Fin L, V r (o, Fin.castLE hL i) * TCom.bin (fun i : Fin L => u.testBit i) i := by
  rw [sum_castLE hL _ fun j hj => by simp [bitPoly, show ¬ (j : ℕ) < L by omega]]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [bitPoly, TCom.bin, i.2]

/-- **Agreement** of `ctCom` with the truncated `TCom` on honest inputs. -/
theorem ctCom_agree {h L m : ℕ} {P' : Type} (hL : L ≤ d) (pp : FPP q h (Option (Fin m)) d P')
    (v : Val Unit) (b : Fin m → Fin d → Bool) :
    (ctCom h L m P').com pp v (binR b) =
      TCom.com (restrictCT hL pp) (TCom.valEnc L (fun _ => Fin.elim0) v) (flatten b) := by
  funext r
  simp only [ctCom, tcom, TCom.com, restrictCT, Pi.add_apply]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_option, Option.elim]
  congr 1
  · rw [sum_amount hL]
    simp only [TCom.valEnc, TCom.bin, Fin.sum_univ_add, Fin.append_left, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
    rfl
  · exact sum_blinders some pp.1 b r

/-- The truncated parameters of `caCom`: amount columns `j < L`, identifier columns, blinders. -/
def restrictCA {h L m : ℕ} {P' : Type} (hL : L ≤ d) (hd : d ∣ 256)
    (pp : FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d P') : TCom.PP q h (L + 256) (m * d) P' :=
  (fun r => Fin.addCases (fun j : Fin L => pp.1 r (none, Fin.castLE hL j))
      (fun k : Fin 256 => pp.1 r (some (Sum.inl ⟨k / d, Nat.div_lt_div_of_lt_of_dvd hd k.2⟩),
        ⟨k % d, Nat.mod_lt _ (NeZero.pos d)⟩)),
    restrictρ (fun i => some (Sum.inr i)) pp.1, pp.2)

theorem sum_id {h : ℕ} {ι : Type} (hd : d ∣ 256) (o : Fin (256 / d) → ι)
    (V : Matrix (Fin h) (ι × Fin d) (ZMod q)) (id : Fin 256 → Bool) (r : Fin h) :
    ∑ k : Fin (256 / d), ∑ j, V r (o k, j) * coefs (idPoly (q := q) id k) j =
      ∑ k : Fin 256, V r (o ⟨k / d, Nat.div_lt_div_of_lt_of_dvd hd k.2⟩,
        ⟨k % d, Nat.mod_lt _ (NeZero.pos d)⟩) * TCom.bin id k := by
  have h256 : 256 / d * d = 256 := Nat.div_mul_cancel hd
  let e : Fin (256 / d) × Fin d ≃ Fin 256 := finProdFinEquiv.trans (finCongr h256)
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun kb _ => Finset.sum_congr rfl fun j _ => ?_
  have hv : ((e (kb, j)) : ℕ) = j + d * kb := rfl
  have hlt : (kb : ℕ) * d + j < 256 := by
    have := (e (kb, j)).2; rw [hv] at this; linarith
  have hdiv : ((e (kb, j)) : ℕ) / d = kb := by
    rw [hv, Nat.add_mul_div_left _ _ (NeZero.pos d), Nat.div_eq_of_lt j.2, zero_add]
  have hmod : ((e (kb, j)) : ℕ) % d = j := by
    rw [hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
  rw [idPoly_coef _ _ _ hlt]
  simp only [TCom.bin]
  have hk : (⟨(kb : ℕ) * d + j, hlt⟩ : Fin 256) = e (kb, j) := by
    ext; rw [hv]; ring
  have ho : (⟨((e (kb, j)) : ℕ) / d, Nat.div_lt_div_of_lt_of_dvd hd (e (kb, j)).2⟩ : Fin (256 / d)) =
      kb := Fin.ext hdiv
  have hj : (⟨((e (kb, j)) : ℕ) % d, Nat.mod_lt _ (NeZero.pos d)⟩ : Fin d) = j := Fin.ext hmod
  rw [ho, hj, hk]

/-- **Agreement** of `caCom` with the truncated `TCom` on honest inputs (`idEnc := id`). -/
theorem caCom_agree {h L m : ℕ} {P' : Type} (hL : L ≤ d) (hd : d ∣ 256)
    (pp : FPP q h (Option (Fin (256 / d) ⊕ Fin m)) d P') (v : Val (Fin 256 → Bool))
    (b : Fin m → Fin d → Bool) :
    (caCom h L m P').com pp v (binR b) =
      TCom.com (restrictCA hL hd pp) (TCom.valEnc L _root_.id v) (flatten b) := by
  funext r
  simp only [caCom, tcom, TCom.com, restrictCA, Pi.add_apply]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_option, Option.elim,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [← add_assoc]
  congr 1
  · rw [sum_amount hL, sum_id hd]
    simp only [TCom.valEnc, TCom.bin, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      Fin.addCases_left, Fin.addCases_right, _root_.id]
  · exact sum_blinders (fun i => some (Sum.inr i)) pp.1 b r

/-- The bits of binary blinders. -/
noncomputable def unbin {m : ℕ} (ρ : Fin m → Rq q d) : Fin m → Fin d → Bool :=
  fun i j => decide (coefs (ρ i) j = 1)

/-- **A binary blinder is `binR` of its bits.** -/
theorem binR_unbin {m : ℕ} {ρ : Fin m → Rq q d} (hρ : ∀ i, IsBin d (ρ i)) :
    binR (unbin ρ) = ρ := by
  funext i
  refine ext_coefs fun j => ?_
  simp only [binR, unbin, coefs_ofCoefs, decide_eq_true_eq]
  split_ifs with h1
  · exact h1.symm
  · exact (((hρ i) j).1 j.2).resolve_right h1 |>.symm

/-- `χ̄ ⊆ supp χ`: every binary blinder is honest, so general and honest openings of `ctCom` and
`caCom` coincide (`χ̄ = supp χ`, as in `subsec:ct-circuits`). -/
theorem mem_support_χR_of {m : ℕ} {ρ : Fin m → Rq q d} (hρ : ∀ i, IsBin d (ρ i)) :
    ρ ∈ support (χR (q := q) (d := d) m) := by
  rw [χR, support_map]
  exact ⟨unbin ρ, by simp, binR_unbin hρ⟩

end CALLA.Arith
