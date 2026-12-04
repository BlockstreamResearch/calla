import CALLA.Core.Tape
import CALLA.Core.PMF

/-! # Staged public-coin protocols with aborts

The input of the Fiat–Shamir transform (`FS/Transform.lean`): one attempt of an interactive
public-coin protocol, written as functions of the prover's coins and the verifier's challenges.
The challenges are the answers `ys : Fin r → Y` of the random oracle, one per round; each protocol
decodes its challenges from them.

- **The prover's hash inputs.** `pre pp x w c i ys` is the hash input of round `i`: the messages
  so far, with the public data. It reads only the answers of rounds `< i` (`Causal`).
- **The attempt.** `attempt pp x w c ys` is the transcript, or `none` if the prover aborts.
- **The verifier** recomputes the hash inputs from the transcript (`preOf`), and accepts if `check`
  holds with the answers at them. `preOf_attempt`: on an accepted attempt it recomputes the
  prover's.
- **The first message.** `root` reads the first message off a hash input, and every hash input of
  an attempt has the attempt's first message as root (`root_pre`). Two attempts whose hash inputs
  meet therefore have the same first message. This is how completeness bounds the cache hits
  between attempts (`FS/Complete.lean`). -/

namespace CALLA.FS

/-- `g i` reads only the answers of the rounds before `i`. -/
def Causal {r : ℕ} {Y X : Type} (g : Fin r → (Fin r → Y) → X) : Prop :=
  ∀ i ys ys', (∀ j, j < i → ys j = ys' j) → g i ys = g i ys'

/-- A public-coin protocol with aborts and `r` challenge rounds, as one staged attempt. -/
structure FSProt (PP Stmt Wit Coin Tr X X₀ Y : Type) (r : ℕ) where
  /-- The law of one attempt's coins. -/
  coinD : PMF Coin
  /-- The hash input of round `i`. -/
  pre : PP → Stmt → Wit → Coin → Fin r → (Fin r → Y) → X
  pre_causal : ∀ pp x w c, Causal (pre pp x w c)
  /-- The transcript of an attempt; `none` on abort. -/
  attempt : PP → Stmt → Wit → Coin → (Fin r → Y) → Option Tr
  /-- The verifier's hash input of round `i`, read off the transcript. -/
  preOf : PP → Stmt → Tr → Fin r → X
  preOf_attempt : ∀ pp x w c ys tr, attempt pp x w c ys = some tr →
    ∀ i, preOf pp x tr i = pre pp x w c i ys
  /-- The verifier's check, with the answers at its hash inputs. -/
  check : PP → Stmt → (Fin r → Y) → Tr → Bool
  /-- The first message of a hash input. -/
  root : X → X₀
  /-- The first message of an attempt. -/
  first : PP → Stmt → Wit → Coin → X₀
  root_pre : ∀ pp x w c i ys, root (pre pp x w c i ys) = first pp x w c

end CALLA.FS
