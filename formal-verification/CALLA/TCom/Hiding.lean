import CALLA.TCom.Basic
import CALLA.Core.GameTools

/-! # Hiding of `TCom`: the knapsack problem (`prop:tcom`)

`TCom(x, ρ) = V_X x + V_ρ ρ`, and for uniform `V_ρ` and binary uniform `ρ` the term `V_ρ ρ` is
a sample of the decisional knapsack problem: distinguishing `(V_ρ, V_ρ ρ)` from `(V_ρ, t)` for
uniform `t`. Against a uniform `t`, the commitment is uniform whatever the message.

The reduction `knapRed` flips a bit `b`, samples `V_X` and the other parameters, runs the hiding
adversary on `V_X x_b + t` and outputs `b xor r`; on messages outside `ℳ`, where both hiding games
return `false`, it outputs `b`. Then `Adv^Hide = 2 · Adv^Knap` exactly. The step from the
knapsack problem to LWE (`prop:tcom`) is in `CALLA.TCom.Duality`. -/

open OracleComp OracleSpec ENNReal Matrix

namespace CALLA.TCom

variable {q : ℕ} [NeZero q] {h a n : ℕ} {P' Msg : Type}

/-! ## The knapsack problem -/

/-- An adversary against the knapsack problem. -/
abbrev KnapAdv (q h n : ℕ) := Matrix (Fin h) (Fin n) (ZMod q) × (Fin h → ZMod q) → ProbComp Bool

/-- The knapsack game: `(V_ρ, V_ρ ρ)` for binary uniform `ρ` if `real`, else `(V_ρ, t)` for
uniform `t`. -/
def knapGame (D : KnapAdv q h n) (real : Bool) : ProbComp Bool := do
  let Vρ ← $ᵗ Matrix (Fin h) (Fin n) (ZMod q)
  let t ← if real then (fun ρ => Vρ *ᵥ bin ρ) <$> ($ᵗ (Fin n → Bool))
    else $ᵗ (Fin h → ZMod q)
  D (Vρ, t)

/-- `Adv^Knap_𝓓 = |Pr[real] − Pr[uniform]|`. -/
noncomputable def knapAdv (D : KnapAdv q h n) : ℝ :=
  (knapGame D true).boolDistAdvantage (knapGame D false)

/-! ## The reduction -/

open scoped Classical in
/-- The adversary against the knapsack problem built from a hiding adversary. It decides `ℳ`
(classically here; `u < 2^L` for values). -/
noncomputable def knapRed (setup' : ProbComp P') (enc : Msg → Fin a → Bool) (M : Msg → Prop)
    (B : HideAdv (PP q h a n P') Msg (Fin h → ZMod q)) : KnapAdv q h n := fun z => do
  let b ← $ᵗ Bool
  let VX ← $ᵗ Matrix (Fin h) (Fin a) (ZMod q)
  let p ← setup'
  let (m₀, m₁, st) ← B.choose (VX, z.1, p)
  if M m₀ ∧ M m₁ then
    let r ← B.guess st (VX *ᵥ bin (enc (if b then m₁ else m₀)) + z.2)
    pure (xor b r)
  else pure b

open scoped Classical in
/-- The hiding adversary against a uniform commitment. -/
noncomputable def unifGame (setup' : ProbComp P') (M : Msg → Prop)
    (B : HideAdv (PP q h a n P') Msg (Fin h → ZMod q)) : ProbComp Bool := do
  let pp ← setup h a n setup'
  let (m₀, m₁, st) ← B.choose pp
  if M m₀ ∧ M m₁ then
    let t ← $ᵗ (Fin h → ZMod q)
    B.guess st t
  else pure false

/-! ## Distribution tools -/

/-- A uniform sample that is not used can be dropped. -/
theorem evalDist_uniform_bind_const {α β : Type} [SampleableType α] (my : ProbComp β) :
    𝒟[($ᵗ α) >>= fun _ => my] = 𝒟[my] := by
  refine evalDist_ext fun y => ?_
  rw [probOutput_bind_const]
  simp

/-- A uniform sample can be translated. -/
theorem evalDist_uniform_bind_add_left {α β : Type} [SampleableType α] [AddGroup α] (c : α)
    (F : α → ProbComp β) :
    𝒟[($ᵗ α) >>= fun t => F (c + t)] = 𝒟[($ᵗ α) >>= F] := by
  rw [show (($ᵗ α) >>= fun t => F (c + t)) = ((c + ·) <$> ($ᵗ α)) >>= F by
    simp [bind_map_left], evalDist_bind, evalDist_add_left_uniform, ← evalDist_bind]

/-- `evalDist_uniform_bind_add_left` for the last step of a bit-flip reduction. -/
theorem evalDist_uniform_bind_ite_add {α : Type} [SampleableType α] [AddGroup α] (c : Prop)
    {_ : Decidable c} (G : α → ProbComp Bool) (c₀ : α) (b : Bool) :
    𝒟[($ᵗ α) >>= fun x => if c then G x >>= fun r => (pure (xor b r) : ProbComp Bool)
        else pure b] =
      𝒟[($ᵗ α) >>= fun x => if c then G (c₀ + x) >>= fun r => (pure (xor b r) : ProbComp Bool)
        else pure b] :=
  (evalDist_uniform_bind_add_left c₀
    (fun x => if c then G x >>= fun r => (pure (xor b r) : ProbComp Bool) else pure b)).symm

/-- Outputting `b xor r` after a branch that samples first and otherwise returns `false`. -/
theorem evalDist_ite_bind_xor {α : Type} [SampleableType α] (c : Prop) [Decidable c]
    (F : α → ProbComp Bool) (b : Bool) :
    𝒟[(if c then ($ᵗ α) >>= F else pure false) >>= fun r => (pure (xor b r) : ProbComp Bool)] =
      𝒟[($ᵗ α) >>= fun x => if c then F x >>= fun r => (pure (xor b r) : ProbComp Bool)
        else pure b] := by
  split_ifs
  · simp only [bind_assoc]
  · simp only [pure_bind, Bool.xor_false]
    exact (evalDist_uniform_bind_const _).symm

/-! ## The two worlds of the knapsack game -/

variable (setup' : ProbComp P') (enc : Msg → Fin a → Bool) (M : Msg → Prop)
  (B : HideAdv (PP q h a n P') Msg (Fin h → ZMod q))

open scoped Classical in
/-- With real samples, `knapRed` mixes the two hiding games over its bit. -/
theorem knapGame_real :
    𝒟[knapGame (knapRed setup' enc M B) true] =
      𝒟[do let b ← $ᵗ Bool
           let r ← hideGame (setup h a n setup') (commitment enc M) B b
           pure (xor b r)] := by
  simp only [knapGame, knapRed, hideGame, setup, commitment, com, if_true, bind_map_left,
    bind_assoc, pure_bind]
  symm
  refine (evalDist_bind_congr' _ fun b => evalDist_bind_congr' _ fun Vρ =>
    evalDist_bind_congr' _ fun VX => evalDist_bind_congr' _ fun p =>
    evalDist_bind_congr' _ fun z => evalDist_ite_bind_xor _ _ b).trans ?_
  -- draw `ρ` right after `V_ρ`, then the bit after `ρ`
  refine (evalDist_bind_congr' _ fun b => evalDist_bind_congr' _ fun Vρ =>
    evalDist_bind_congr' _ fun VX => evalDist_bind_congr' _ fun p =>
    evalDist_bind_bind_swap (B.choose (VX, Vρ, p)) ($ᵗ (Fin n → Bool)) _).trans ?_
  refine (evalDist_bind_congr' _ fun b => evalDist_bind_congr' _ fun Vρ =>
    evalDist_bind_congr' _ fun VX =>
    evalDist_bind_bind_swap setup' ($ᵗ (Fin n → Bool)) _).trans ?_
  refine (evalDist_bind_congr' _ fun b => evalDist_bind_congr' _ fun Vρ =>
    evalDist_bind_bind_swap ($ᵗ Matrix (Fin h) (Fin a) (ZMod q)) ($ᵗ (Fin n → Bool)) _).trans ?_
  refine (evalDist_bind_bind_swap ($ᵗ Bool) ($ᵗ Matrix (Fin h) (Fin n) (ZMod q)) _).trans ?_
  exact evalDist_bind_congr' _ fun Vρ => evalDist_bind_bind_swap ($ᵗ Bool) ($ᵗ (Fin n → Bool)) _

open scoped Classical in
/-- With uniform samples, the commitment is uniform, so `knapRed` outputs a fair bit xor the
result of `unifGame`, which does not depend on the bit. -/
theorem knapGame_unif :
    𝒟[knapGame (knapRed setup' enc M B) false] =
      𝒟[do let b ← $ᵗ Bool
           let r ← unifGame setup' M B
           pure (xor b r)] := by
  simp only [knapGame, knapRed, unifGame, setup, Bool.false_eq_true, if_false, bind_assoc,
    pure_bind]
  symm
  refine (evalDist_bind_congr' _ fun b => evalDist_bind_congr' _ fun Vρ =>
    evalDist_bind_congr' _ fun VX => evalDist_bind_congr' _ fun p =>
    evalDist_bind_congr' _ fun z => evalDist_ite_bind_xor _ _ b).trans ?_
  -- the uniform `t` stands for `V_X x_b + t`
  refine Eq.trans (b := 𝒟[do
      let b ← $ᵗ Bool
      let Vρ ← $ᵗ Matrix (Fin h) (Fin n) (ZMod q)
      let VX ← $ᵗ Matrix (Fin h) (Fin a) (ZMod q)
      let p ← setup'
      let z ← B.choose (VX, Vρ, p)
      let x ← $ᵗ (Fin h → ZMod q)
      if M z.1 ∧ M z.2.1 then do
          let r ← B.guess z.2.2 (VX *ᵥ bin (enc (if b = true then z.2.1 else z.1)) + x)
          pure (b ^^ r)
        else pure b]) ?_ ?_
  · refine evalDist_bind_congr' _ fun b => evalDist_bind_congr' _ fun Vρ =>
      evalDist_bind_congr' _ fun VX => evalDist_bind_congr' _ fun p =>
      evalDist_bind_congr' _ fun z => ?_
    exact evalDist_uniform_bind_ite_add (α := Fin h → ZMod q) _ (B.guess z.2.2) _ b
  -- draw `t` right after `V_ρ`, then the bit after `t`
  refine (evalDist_bind_congr' _ fun b => evalDist_bind_congr' _ fun Vρ =>
    evalDist_bind_congr' _ fun VX => evalDist_bind_congr' _ fun p =>
    evalDist_bind_bind_swap (B.choose (VX, Vρ, p)) ($ᵗ (Fin h → ZMod q)) _).trans ?_
  refine (evalDist_bind_congr' _ fun b => evalDist_bind_congr' _ fun Vρ =>
    evalDist_bind_congr' _ fun VX =>
    evalDist_bind_bind_swap setup' ($ᵗ (Fin h → ZMod q)) _).trans ?_
  refine (evalDist_bind_congr' _ fun b => evalDist_bind_congr' _ fun Vρ =>
    evalDist_bind_bind_swap ($ᵗ Matrix (Fin h) (Fin a) (ZMod q)) ($ᵗ (Fin h → ZMod q))
      _).trans ?_
  refine (evalDist_bind_bind_swap ($ᵗ Bool) ($ᵗ Matrix (Fin h) (Fin n) (ZMod q)) _).trans ?_
  exact evalDist_bind_congr' _ fun Vρ =>
    evalDist_bind_bind_swap ($ᵗ Bool) ($ᵗ (Fin h → ZMod q)) _

/-- **`prop:tcom`**: `Adv^Hide = 2 · Adv^Knap` for the reduction `knapRed`. -/
theorem hideAdv_eq_two_mul_knapAdv :
    hideAdv (setup h a n setup') (commitment enc M) B = 2 * knapAdv (knapRed setup' enc M B) := by
  have hr := probOutput_coin_xor_toReal
    (fun b => hideGame (setup h a n setup') (commitment enc M) B b)
  have hu := probOutput_coin_xor_toReal (fun _ => unifGame setup' M B)
  simp only [knapAdv, hideAdv, ProbComp.boolDistAdvantage,
    evalDist_ext_iff.mp (knapGame_real setup' enc M B) true,
    evalDist_ext_iff.mp (knapGame_unif setup' enc M B) true, hr, hu]
  rw [show ∀ x y u : ℝ, (x + (1 - y)) / 2 - (u + (1 - u)) / 2 = (x - y) / 2 by
    intros; ring, abs_div, abs_two]
  ring

end CALLA.TCom
