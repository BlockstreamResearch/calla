import CALLA.FS.Rounds

/-! # The Fiat–Shamir transform with restarts

The non-interactive argument of `app:def-nizk` obtained from a staged protocol `P : FSProt …`:

- **The prover** (`fsLoop`) runs whole attempts, each with fresh coins from its tape, at most `T`
  times. An attempt queries `H` round by round (`askRounds`), with round `i` at
  `(i, P.pre pp x w c i ys)`. The first attempt that does not abort gives the proof `some tr`. If
  all `T` abort, the proof is `none`.
- **The verifier** (`fsVerify`) recomputes the hash inputs from the transcript, queries `H` there,
  and runs `P.check`. It rejects `none`.
- **The argument** (`fsArg`) is a `TArgument` whose tape is the `T` attempts' coins, drawn
  independently from `P.coinD`.

`FSProt.idealAtt` is one attempt with fresh uniform answers, independent of the coins. It is the
interactive attempt, and the completeness hypotheses (`FS/Complete.lean`) are stated about it. -/

open OracleComp OracleSpec ENNReal

namespace CALLA.FS

variable {PP Stmt Wit Coin Tr X X₀ Y : Type} {r : ℕ} [DecidableEq X] [SampleableType Y]
  [Inhabited Y] (P : FSProt PP Stmt Wit Coin Tr X X₀ Y r)

/-- The prover's restart loop over the coins `t` of `T` attempts. -/
noncomputable def fsLoop (pp : PP) (x : Stmt) (w : Wit) :
    (T : ℕ) → (Fin T → Coin) → OracleComp (spec (Fin r × X) Y) (Option Tr)
  | 0, _ => pure none
  | T + 1, t => do
    let ys ← askRounds (P.pre pp x w (t 0)) r
    match P.attempt pp x w (t 0) ys with
    | some tr => pure (some tr)
    | none => fsLoop pp x w T (Fin.tail t)

/-- The verifier: query `H` at the transcript's hash inputs, then check. -/
noncomputable def fsVerify (pp : PP) (x : Stmt) :
    Option Tr → OracleComp (spec (Fin r × X) Y) Bool
  | none => pure false
  | some tr => do
    let ys ← askRounds (fun i _ => P.preOf pp x tr i) r
    pure (P.check pp x ys tr)

/-- **The Fiat–Shamir argument** with at most `T` attempts, for `R` with honest pairs `Rh`. Its tape
is the attempts' coins. -/
noncomputable def fsArg (R Rh : PP → Stmt → Wit → Prop) (hsub : ∀ pp x w, Rh pp x w → R pp x w)
    (T : ℕ) : TArgument PP Stmt Wit (Option Tr) (Fin r × X) Y (Fin T → Coin) where
  R := R
  Rh := Rh
  Rh_sub := hsub
  tapeD := pmfPi fun _ => P.coinD
  prove pp x w t := fsLoop P pp x w T t
  verify := fsVerify P

omit [DecidableEq X] [SampleableType Y] in
/-- The verifier rejects the dummy proof. -/
theorem fsVerify_none (pp : PP) (x : Stmt) :
    fsVerify P pp x none = pure false := rfl

/-- One attempt with fresh uniform answers, independent of the coins: the output and the answers. -/
noncomputable def FSProt.idealAtt [Fintype Y] [Nonempty Y] (pp : PP) (x : Stmt) (w : Wit) :
    PMF (Option Tr × (Fin r → Y)) :=
  P.coinD.bind fun c => ansD.map fun ys => (P.attempt pp x w c ys, ys)

end CALLA.FS
