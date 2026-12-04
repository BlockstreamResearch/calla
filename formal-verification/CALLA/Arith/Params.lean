import CALLA.Arith.CA.Relation
import Mathlib.Tactic.NormNum.Prime

/-! # The arithmetization theorems at the implementation's parameters

The paper gives `q ≈ 2^34` (`sec:experiments`); the implementation fixes the rest. Its moduli are
primes `q = 2^34 + c ≡ 5 (mod 8)`, as `sec:preliminaries` requires; `qCALLA = 2^34 + 1245` is the
one of 95 of its 128 parameter sets, CT and CA. With `d = 128`, `τ = 64`-bit amounts (`L = 64`),
`γ = 1000` (`γ ≈ 10³`, of the plain-LNP22 mode), `m = 5` blinders with `h = 38` rows for CT and
`m = 6` with `h = 55` for CA, and `ℓ = 2` (`β = 4`), each theorem is instantiated, so its hypotheses
are met.

* `ctArith_params`: the arithmetization of `R_CT` without lookups, for transactions of at most `26`
  entries (the relations allow any number up to `ν`); `params_ct_limit`: its first condition fails
  at `27`
  entries. The margin at `26` is about `3%`, so the exact `q` matters; every modulus of the
  implementation lies between the two thresholds.
* `ctLUArith_params`, `caArith_params`: the lookup arithmetizations for at most `128` entries.
* `not_three_dvd`: `ℓ = 3`, which the implementation also uses, divides neither `d = 128` nor
  `L = 64`, so it is outside the lookup theorems (`ℓ = 4` is inside). -/

namespace CALLA.Arith

/-- **The implementation's modulus**: `2^34 + 1245`, prime and `≡ 5 (mod 8)`. -/
abbrev qCALLA : ℕ := 17179870429

instance fact_qCALLA_prime : Fact qCALLA.Prime := ⟨by norm_num⟩

instance fact_one_lt_qCALLA : Fact (1 < qCALLA) := ⟨by norm_num⟩

theorem qCALLA_mod_eight : qCALLA % 8 = 5 := by norm_num

theorem sqrt_64 : Real.sqrt 64 = 8 := by
  rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

noncomputable def ctArith_params :
    Arithmetization (RCT (q := qCALLA) (d := 128) (h := 38) (P' := Unit) 26 64 5) (RCTh 26 64 5)
      (RCT' 26 64 5 1000) (RCT' 26 64 5 1) :=
  ctArith (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; rw [sqrt_64]; norm_num)

theorem params_ct_limit :
    ¬ ((1000 : ℝ) ^ 2 * (27 : ℕ) * (5 : ℕ) * (128 : ℕ) + 1000 * (27 : ℕ) * (5 : ℕ) * (128 : ℕ) <
      (qCALLA : ℝ)) := by
  norm_num

noncomputable def ctLUArith_params :
    Arithmetization (RCT (q := qCALLA) (d := 128) (h := 38) (P' := Unit) 128 64 5)
      (RCTh 128 64 5) (RCTLU 128 64 5 2) (RCTLU 128 64 5 2) :=
  ctLUArith (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def caArith_params :
    Arithmetization (RCAν (q := qCALLA) (d := 128) (h := 55) (P' := Unit) 128 64 6)
      (RCAhν 128 64 6) (RCALU 128 64 6 2) (RCALU 128 64 6 2) :=
  caArith (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem not_three_dvd : ¬ 3 ∣ 128 ∧ ¬ 3 ∣ 64 := by decide

end CALLA.Arith
