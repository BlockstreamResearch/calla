import CALLA.Core.Commitment

/-! # Morphisms of commitments

A commitment `C` on `setup` maps to a commitment `C'` on `setup'` (`CommitMorph`) when:
- `setup` is `setup'` followed by an extension `ext` of the parameters, which `restr` undoes;
- `C`'s commitments are `C'`'s at the restricted parameters, through a map `g` of the randomness,
  on every general opening;
- `g` sends `C`'s honest randomness to `C'`'s law.

Then binding and hiding transfer: every binding adversary against `C` gives one against `C'` with at
least its advantage (`bindAdv_le_morph`). Every hiding adversary against `C` gives one against `C'`
with the same advantage (`hideAdv_eq_morph`). Both reductions draw `ext` themselves.
-/

open OracleComp ENNReal

namespace CALLA

variable {PP PP' Msg Rand Rand' Cm : Type}

/-- **A morphism of commitments** from `C` on `setup` to `C'` on `setup'`. -/
structure CommitMorph (C : Commitment PP Msg Rand Cm) (C' : Commitment PP' Msg Rand' Cm)
    (setup : ProbComp PP) (setup' : ProbComp PP') where
  /-- The restriction of the parameters. -/
  restr : PP → PP'
  /-- The map of the randomness. -/
  g : Rand → Rand'
  /-- The extension of the parameters: the reductions draw it. -/
  ext : PP' → ProbComp PP
  law : ∀ pp, Pr[= pp | setup] = Pr[= pp | setup' >>= ext]
  restr_ext : ∀ p', ∀ pp ∈ support (ext p'), restr pp = p'
  M_eq : ∀ m, C.M m ↔ C'.M m
  com_eq : ∀ pp m ρ, C.χbar ρ → C.com pp m ρ = C'.com (restr pp) m (g ρ)
  χbar_g : ∀ ρ, C.χbar ρ → C'.χbar (g ρ)
  χ_law : ∀ ρ', Pr[= ρ' | g <$> C.χ] = Pr[= ρ' | C'.χ]

variable {C : Commitment PP Msg Rand Cm} {C' : Commitment PP' Msg Rand' Cm}
  {setup : ProbComp PP} {setup' : ProbComp PP'} (f : CommitMorph C C' setup setup')

/-- The binding adversary against `C'`: extend the parameters, run `𝓑`, map the randomness. -/
def bindMorph (B : BindAdv PP Msg Rand Cm) : BindAdv PP' Msg Rand' Cm :=
  fun p' => do
    let pp ← f.ext p'
    let o ← B pp
    return o.map fun z => (z.1, (z.2.1.1, f.g z.2.1.2), (z.2.2.1, f.g z.2.2.2))

/-- The hiding adversary against `C'`: extend the parameters, then run `𝓑`. -/
def hideMorph (B : HideAdv PP Msg Cm) : HideAdv PP' Msg Cm where
  St := B.St
  choose p' := f.ext p' >>= B.choose
  guess := B.guess

/-- A win against `C` maps to a win against `C'` at the restricted parameters. -/
theorem bindWin_morph {pp : PP} {p' : PP'} (hp : f.restr pp = p')
    (o : Option (Cm × (Msg × Rand) × (Msg × Rand))) (h : bindWin C pp o) :
    bindWin C' p' (o.map fun z => (z.1, (z.2.1.1, f.g z.2.1.2), (z.2.2.1, f.g z.2.2.2))) := by
  subst hp
  rcases o with _ | ⟨cm, ⟨m₀, ρ₀⟩, ⟨m₁, ρ₁⟩⟩
  · exact h.elim
  · obtain ⟨⟨hM₀, hc₀, hb₀⟩, ⟨hM₁, hc₁, hb₁⟩, hne⟩ := h
    exact ⟨⟨(f.M_eq _).mp hM₀, hc₀.trans (f.com_eq _ _ _ hb₀), f.χbar_g _ hb₀⟩,
      ⟨(f.M_eq _).mp hM₁, hc₁.trans (f.com_eq _ _ _ hb₁), f.χbar_g _ hb₁⟩, hne⟩

/-- A game on `setup` is the game on `setup'` followed by the extension. -/
theorem evalDist_setup_bind {β : Type} (k : PP → ProbComp β) :
    𝒟[setup >>= k] = 𝒟[setup' >>= fun p' => f.ext p' >>= k] := by
  have hS : 𝒟[setup] = 𝒟[setup' >>= f.ext] := evalDist_ext f.law
  rw [← bind_assoc, evalDist_bind, hS, ← evalDist_bind]

/-- **Binding transfers**: `Adv^Bind_𝓑(C) ≤ Adv^Bind_{bindMorph 𝓑}(C')`. -/
theorem bindAdv_le_morph (B : BindAdv PP Msg Rand Cm) :
    bindAdv setup C B ≤ bindAdv setup' C' (bindMorph f B) := by
  classical
  unfold bindAdv bindGame
  rw [probOutput_def, evalDist_setup_bind f, ← probOutput_def]
  simp only [bindMorph, bind_assoc, pure_bind]
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  refine ENNReal.tsum_le_tsum fun p' => mul_le_mul_right ?_ _
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  refine ENNReal.tsum_le_tsum fun pp => ?_
  by_cases hpp : pp ∈ support (f.ext p')
  · refine mul_le_mul_right ?_ _
    rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
    refine ENNReal.tsum_le_tsum fun o => mul_le_mul_right ?_ _
    by_cases hw : bindWin C pp o
    · simp [hw, bindWin_morph f (f.restr_ext p' pp hpp) o hw]
    · simp [hw]
  · simp [probOutput_eq_zero_of_not_mem_support hpp]

/-- The honest commitment to `m` under `C` is `C'`'s, at the restricted parameters. -/
theorem evalDist_commit_morph {pp : PP} {p' : PP'} (hp : f.restr pp = p') (m : Msg)
    (k : Cm → ProbComp Bool) :
    𝒟[C.χ >>= fun ρ => k (C.com pp m ρ)] = 𝒟[C'.χ >>= fun ρ' => k (C'.com p' m ρ')] := by
  have h1 : 𝒟[C.χ >>= fun ρ => k (C.com pp m ρ)] =
      𝒟[C.χ >>= fun ρ => k (C'.com p' m (f.g ρ))] :=
    evalDist_bind_congr fun ρ hρ => by rw [f.com_eq pp m ρ (C.supp_sub ρ hρ), hp]
  rw [h1, ← bind_map_left f.g C.χ (fun ρ' => k (C'.com p' m ρ')), evalDist_bind, evalDist_bind,
    evalDist_ext f.χ_law]

/-- **Hiding transfers**: `Adv^Hide_𝓑(C) = Adv^Hide_{hideMorph 𝓑}(C')`. -/
theorem hideAdv_eq_morph (B : HideAdv PP Msg Cm) :
    hideAdv setup C B = hideAdv setup' C' (hideMorph f B) := by
  classical
  have hg : ∀ b, 𝒟[hideGame setup C B b] = 𝒟[hideGame setup' C' (hideMorph f B) b] := by
    intro b
    unfold hideGame
    rw [evalDist_setup_bind f]
    simp only [hideMorph, bind_assoc]
    refine evalDist_bind_congr' _ fun p' => evalDist_bind_congr fun pp hpp =>
      evalDist_bind_congr' _ fun r => ?_
    obtain ⟨m₀, m₁, st⟩ := r
    simp only [f.M_eq]
    split_ifs
    all_goals first | exact evalDist_commit_morph f (f.restr_ext p' pp hpp) _ _ | rfl
  simp only [hideAdv, ProbComp.boolDistAdvantage, probOutput_def, hg]

end CALLA
