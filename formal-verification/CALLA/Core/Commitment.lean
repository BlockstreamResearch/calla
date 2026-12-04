import CALLA.Core.Oracle
import VCVio.CryptoFoundations.SecExp

/-! # Commitment schemes (`app:def-commitments`)

A commitment is a deterministic function of a message in the message space `ℳ` and the
randomness. An honest sender samples the randomness from `χ`; an opening may use any randomness in
the general set `χ̄ ⊇ supp(χ)`. Binding is stated for general openings, hiding for honest ones;
both only involve messages in `ℳ`.

The setup is not part of the scheme: the paper's `Com`, argument and confidential assets scheme
share one `Setup`, which every game below takes as a parameter. -/

open OracleComp OracleSpec ENNReal

namespace CALLA

/-- A commitment scheme with its honest distribution `χ` and general set `χ̄`
(`def:commitment`). -/
structure Commitment (PP Msg Rand Cm : Type) where
  /-- The message space `ℳ`. -/
  M : Msg → Prop
  /-- `Com(m; ρ)`, deterministic; only its values on `ℳ` matter. -/
  com : PP → Msg → Rand → Cm
  /-- The honest distribution of the randomness. -/
  χ : ProbComp Rand
  /-- The general set of randomnesses that an opening may use. -/
  χbar : Rand → Prop
  /-- `χ̄ ⊇ supp(χ)`. -/
  supp_sub : ∀ ρ ∈ support χ, χbar ρ

variable {PP Msg Rand Cm : Type}

namespace Commitment

/-- `op ∈ 𝒪̄_cm`: a general (valid) opening of `cm` (`def:commitment`). -/
def ValidOpening (C : Commitment PP Msg Rand Cm) (pp : PP) (cm : Cm) (op : Msg × Rand) : Prop :=
  C.M op.1 ∧ cm = C.com pp op.1 op.2 ∧ C.χbar op.2

/-- `op ∈ 𝒪_cm`: an honest opening of `cm`, with randomness in the support of `χ`
(`def:commitment`). -/
def HonestOpening (C : Commitment PP Msg Rand Cm) (pp : PP) (cm : Cm) (op : Msg × Rand) : Prop :=
  C.M op.1 ∧ cm = C.com pp op.1 op.2 ∧ op.2 ∈ support C.χ

theorem HonestOpening.valid {C : Commitment PP Msg Rand Cm} {pp : PP} {cm : Cm}
    {op : Msg × Rand} (h : C.HonestOpening pp cm op) : C.ValidOpening pp cm op :=
  ⟨h.1, h.2.1, C.supp_sub _ h.2.2⟩

end Commitment

/-! ## Binding (`def:binding`) -/

/-- A binding adversary outputs a commitment with two openings, or gives up. -/
abbrev BindAdv (PP Msg Rand Cm : Type) :=
  PP → ProbComp (Option (Cm × (Msg × Rand) × (Msg × Rand)))

/-- The binding adversary wins with two valid openings of one commitment to different
messages (`def:binding`). -/
def bindWin (C : Commitment PP Msg Rand Cm) (pp : PP) :
    Option (Cm × (Msg × Rand) × (Msg × Rand)) → Prop
  | none => False
  | some (cm, o₀, o₁) => C.ValidOpening pp cm o₀ ∧ C.ValidOpening pp cm o₁ ∧ o₀.1 ≠ o₁.1

open scoped Classical in
/-- The binding game (`def:binding`). -/
noncomputable def bindGame (setup : ProbComp PP) (C : Commitment PP Msg Rand Cm)
    (B : BindAdv PP Msg Rand Cm) : ProbComp Bool := do
  let pp ← setup
  let o ← B pp
  return decide (bindWin C pp o)

/-- `Adv^Bind_𝓑` (`def:binding`). -/
noncomputable def bindAdv (setup : ProbComp PP) (C : Commitment PP Msg Rand Cm)
    (B : BindAdv PP Msg Rand Cm) : ℝ≥0∞ :=
  Pr[= true | bindGame setup C B]

/-! ## Hiding (`def:hiding`) -/

/-- A two-phase hiding adversary. -/
structure HideAdv (PP Msg Cm : Type) where
  St : Type
  choose : PP → ProbComp (Msg × Msg × St)
  guess : St → Cm → ProbComp Bool

open scoped Classical in
/-- `Hide^{b,𝓑}` (`def:hiding`): commit honestly to `m^⟨b⟩`; `false` if a message is not in
`ℳ`. -/
noncomputable def hideGame (setup : ProbComp PP) (C : Commitment PP Msg Rand Cm)
    (B : HideAdv PP Msg Cm) (b : Bool) : ProbComp Bool := do
  let pp ← setup
  let (m₀, m₁, st) ← B.choose pp
  if C.M m₀ ∧ C.M m₁ then
    let ρ ← C.χ
    B.guess st (C.com pp (if b then m₁ else m₀) ρ)
  else pure false

/-- `Adv^Hide_𝓑 = |Pr[Hide⁰ = 1] − Pr[Hide¹ = 1]|` (`def:hiding`). This is the paper's
distinguishing advantage, twice VCV-io's `hidingAdvantage`. -/
noncomputable def hideAdv (setup : ProbComp PP) (C : Commitment PP Msg Rand Cm)
    (B : HideAdv PP Msg Cm) : ℝ :=
  (hideGame setup C B false).boolDistAdvantage (hideGame setup C B true)

/-- Sanity check: an adversary that ignores the commitment has no advantage. -/
theorem hideAdv_eq_zero_of_guess_const (setup : ProbComp PP) (C : Commitment PP Msg Rand Cm)
    (B : HideAdv PP Msg Cm) (h : ∀ st c c', B.guess st c = B.guess st c') :
    hideAdv setup C B = 0 := by
  have : hideGame setup C B false = hideGame setup C B true := by
    simp only [hideGame]
    refine bind_congr fun pp => bind_congr fun r => ?_
    obtain ⟨m₀, m₁, st⟩ := r
    by_cases hm : C.M m₀ ∧ C.M m₁
    · simp only [hm, and_self, if_true]
      exact bind_congr fun ρ => h _ _ _
    · simp only [hm, if_false]
  simp [hideAdv, this, ProbComp.boolDistAdvantage]

end CALLA
