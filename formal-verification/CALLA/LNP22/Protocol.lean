import CALLA.LNP22.Scheme

/-! # The LNP22 protocol (`fig:lnp22`)

The honest prover is given as one function per round. Each round takes the witness, the prover's
random values, and only the challenges sent before it, so its type shows that it cannot depend on
later challenges:

1. `msg1`: `cm = (t_A, t_B)` with the masks `y_i` placed in `m_y`, and `t_p = B_p ρ + p`;
2. `msg2` (after `R_i`): `z_i = R_i coef(Π_i x) + y_i ∈ ℤ^256`;
3. `msg3` (after `ψ`): `p̂_i = p_i + Σ_j ψ_{i,j} F_j(w)`, over the user constant constraints and the
   `256 K` norm functions `⟨R_{i,j}*, Π_i x⟩ + ⟨1_{i,j}*, m⟩ − z_{i,j}`;
4. `msg4` (after `ϑ`): `t_y = A y + A_ρ y_ρ`, `t_Φ = B_Φ ρ + Φ₁`, `v = B_Φ y_ρ + Φ₀`;
5. `msg5` (after `c`): `z = c x + y`, `z_ρ = c ρ + y_ρ`.

Rejection sampling is modelled by the transcript of the accepted attempt: the random values are
those of that attempt. The verifier recomputes `z_m`, `z_w`, `z_p` and the data of `Φ` from public
values only, and accepts if the three equality checks and the three norm checks pass. -/

open Matrix

noncomputable section

namespace CALLA.LNP22

variable {R : Type} [CommRing R] {q d : ℕ} [NeZero d] [Algebra (ZMod q) R] (Rg : CTRing q d R)
  {κ m r n s k N M K : ℕ}

/-- The witness `(x, m_u, ρ)`. -/
structure Wit (R : Type) (m n r : ℕ) where
  x : Fin m → R
  mu : Fin n → R
  ρ : Fin r → R

/-- The prover's random values in the accepted attempt: the norm masks `y_i`, the pads `p`
(with `ct(p_i) = 0` for an honest prover), and the masks `y`, `y_ρ`. -/
structure Coins (R : Type) (m r k K : ℕ) where
  yi : Fin K → Fin 256 → ℤ
  p : Fin k → R
  y : Fin m → R
  yρ : Fin r → R

/-! ## Public functions of the statement and the challenges -/

section Public

variable (st : Stmt R d κ m r n s k N M K)

open Classical in
/-- The masks placed in `m_y`: coefficient `e` of `m_y t` is `y_i[j]` for `(t, e) = pos(i, j)`,
and `0` at the coefficients that are no mask's position. -/
def placeY (yi : Fin K → Fin 256 → ℤ) : Fin s → R :=
  fun t => Rg.coef.symm fun e =>
    if h : ∃ ij, st.pos ij = (t, e) then ((yi h.choose.1 h.choose.2 : ℤ) : ZMod q) else 0

theorem coef_placeY (yi : Fin K → Fin 256 → ℤ) (ij : Fin K × Fin 256) :
    Rg.coef (placeY Rg st yi (st.pos ij).1) (st.pos ij).2 = (yi ij.1 ij.2 : ZMod q) := by
  have h : ∃ ij', st.pos ij' = ((st.pos ij).1, (st.pos ij).2) := ⟨ij, rfl⟩
  simp only [placeY, LinearEquiv.apply_symm_apply]
  rw [dif_pos h, st.pos.injective h.choose_spec]

/-- The coefficients of `Π_i x`. -/
def coefPi (x : Fin m → R) (i : Fin K) : Fin (st.mi i) × Fin d → ZMod q :=
  fun ke => Rg.coef ((st.Pm i *ᵥ x) ke.1) ke.2

/-- `R_{i,j} ∈ R^{m_i}`, the ring vector whose coefficients are row `j` of `R_i`. -/
def rowPoly (Ri : (i : Fin K) → Matrix (Fin 256) (Fin (st.mi i) × Fin d) ℤ) (i : Fin K)
    (j : Fin 256) (l : Fin (st.mi i)) : R :=
  Rg.coef.symm fun e => ((Ri i j (l, e) : ℤ) : ZMod q)

/-- The norm function `⟨R_{i,j}*, Π_i x⟩ + ⟨1_{i,j}*, m⟩ − z_{i,j}`, linear in `w`. -/
def normFun (Ri : (i : Fin K) → Matrix (Fin 256) (Fin (st.mi i) × Fin d) ℤ)
    (z : Fin K → Fin 256 → ℤ) (ij : Fin K × Fin 256) : Quad (W m n s) R :=
  (0,
    Sum.elim
      (Sum.elim (Sum.elim (fun l => ∑ k, Rg.star (rowPoly Rg st Ri ij.1 ij.2 k) * st.Pm ij.1 k l) 0) 0)
      (Sum.elim (fun t => if t = (st.pos ij).1 then Rg.star (Rg.mono (st.pos ij).2) else 0) 0),
    -((z ij.1 ij.2 : ℤ) : R))

/-- All constant constraints: the user ones, then the norm functions. -/
def Fall (Ri : (i : Fin K) → Matrix (Fin 256) (Fin (st.mi i) × Fin d) ℤ)
    (z : Fin K → Fin 256 → ℤ) : Fin M ⊕ Fin K × Fin 256 → Quad (W m n s) R :=
  Sum.elim (fun j => liftU (st.F j)) (normFun Rg st Ri z)

/-- The data of `Φ`, without its pad term `⟨ϑ', p⟩`:
`Σ_i ϑ_i f_i + Σ_i ϑ_{N+i} (Σ_j ψ_{i,j} F_j − p̂_i)`. -/
def phiData (Ri : (i : Fin K) → Matrix (Fin 256) (Fin (st.mi i) × Fin d) ℤ)
    (ψ : Fin k → Fin M ⊕ Fin K × Fin 256 → ZMod q) (ϑ : Fin N ⊕ Fin k → R)
    (z : Fin K → Fin 256 → ℤ) (phat : Fin k → R) : Quad (W m n s) R :=
  (∑ i, ϑ (Sum.inl i) • liftU (st.f i)) +
    ∑ i, ϑ (Sum.inr i) • ((∑ j, ψ i j • Fall Rg st Ri z j) - (0, 0, phat i))

/-- `ϑ' = (ϑ_{N+1}, …, ϑ_{N+k})`, the coefficients of the pads in `Φ`. -/
def ϑp (ϑ : Fin N ⊕ Fin k → R) : Fin k → R := fun i => ϑ (Sum.inr i)

end Public

/-! ## The honest prover, round by round -/

section Prover

variable (st : Stmt R d κ m r n s k N M K) (wt : Wit R m n r) (co : Coins R m r k K)

/-- The long message with the masks placed: `m = (m_u, m_y)`. -/
def longMsg : L n s → R := Sum.elim wt.mu (placeY Rg st co.yi)

/-- The extended witness `w`. -/
def extWit : W m n s → R := ext Rg wt.x (longMsg Rg st wt co)

/-- Round 1: `cm = (t_A, t_B)` and `t_p`. -/
def msg1 : (Fin κ → R) × (L n s → R) × (Fin k → R) :=
  ((com st.pp wt.x (longMsg Rg st wt co) wt.ρ).1, (com st.pp wt.x (longMsg Rg st wt co) wt.ρ).2,
    st.pp.Bp *ᵥ wt.ρ + co.p)

variable (Ri : (i : Fin K) → Matrix (Fin 256) (Fin (st.mi i) × Fin d) ℤ)

/-- Round 2: `z_i = R_i coef(Π_i x) + y_i`, coefficients lifted to `(-q/2, q/2]`. -/
def msg2 : Fin K → Fin 256 → ℤ :=
  fun i => Ri i *ᵥ (fun ke => ZMod.valMinAbs (n := q) (coefPi Rg st wt.x i ke)) + co.yi i

variable (ψ : Fin k → Fin M ⊕ Fin K × Fin 256 → ZMod q)

/-- Round 3: `p̂_i = p_i + Σ_j ψ_{i,j} F_j(w)`. -/
def msg3 : Fin k → R :=
  fun i => co.p i + ∑ j, ψ i j • qeval (Fall Rg st Ri (msg2 Rg st wt co Ri) j) (extWit Rg st wt co)

variable (ϑ : Fin N ⊕ Fin k → R)

/-- The data of `Φ` the prover uses (from its own messages). -/
def proverPhi : Quad (W m n s) R :=
  phiData Rg st Ri ψ ϑ (msg2 Rg st wt co Ri) (msg3 Rg st wt co Ri ψ)

/-- `y_w = (y, y*, y_m, y_m*)` with `y_m = -B y_ρ`. -/
def maskW : W m n s → R := ext Rg co.y (-(st.pp.B *ᵥ co.yρ))

/-- `Φ₁ = wᵀ Q y_w + y_wᵀ Q w + ⟨a, y_w⟩ + ⟨ϑ', y_p⟩` with `y_p = -B_p y_ρ`. -/
def phi1 : R :=
  qcross (proverPhi Rg st wt co Ri ψ ϑ) (extWit Rg st wt co) (maskW Rg st co) +
    ϑp ϑ ⬝ᵥ -(st.pp.Bp *ᵥ co.yρ)

/-- `Φ₀ = y_wᵀ Q y_w`. -/
def phi0 : R := maskW Rg st co ⬝ᵥ (proverPhi Rg st wt co Ri ψ ϑ).1 *ᵥ maskW Rg st co

/-- Round 4: `t_y`, `t_Φ`, `v`. -/
def msg4 : (Fin κ → R) × R × R :=
  (st.pp.A *ᵥ co.y + st.pp.Aρ *ᵥ co.yρ, st.pp.BΦ ⬝ᵥ wt.ρ + phi1 Rg st wt co Ri ψ ϑ,
    st.pp.BΦ ⬝ᵥ co.yρ + phi0 Rg st wt co Ri ψ ϑ)

/-- Round 5: `z = c x + y`, `z_ρ = c ρ + y_ρ`. -/
def msg5 (c : R) : (Fin m → R) × (Fin r → R) := (c • wt.x + co.y, c • wt.ρ + co.yρ)

end Prover

/-! ## Transcripts and the verifier -/

/-- The prover's messages. -/
structure Transcript (R : Type) (κ m r n s k K : ℕ) where
  tA : Fin κ → R
  tB : L n s → R
  tp : Fin k → R
  zs : Fin K → Fin 256 → ℤ
  phat : Fin k → R
  ty : Fin κ → R
  tΦ : R
  v : R
  z : Fin m → R
  zρ : Fin r → R

/-- The verifier's challenges. -/
structure Chal (R : Type) (q d k N M K : ℕ) (mi : Fin K → ℕ) where
  Ri : (i : Fin K) → Matrix (Fin 256) (Fin (mi i) × Fin d) ℤ
  ψ : Fin k → Fin M ⊕ Fin K × Fin 256 → ZMod q
  ϑ : Fin N ⊕ Fin k → R
  c : R

variable (st : Stmt R d κ m r n s k N M K)

/-- The honest transcript. -/
def prove (wt : Wit R m n r) (co : Coins R m r k K) (ch : Chal R q d k N M K st.mi) :
    Transcript R κ m r n s k K where
  tA := (msg1 Rg st wt co).1
  tB := (msg1 Rg st wt co).2.1
  tp := (msg1 Rg st wt co).2.2
  zs := msg2 Rg st wt co ch.Ri
  phat := msg3 Rg st wt co ch.Ri ch.ψ
  ty := (msg4 Rg st wt co ch.Ri ch.ψ ch.ϑ).1
  tΦ := (msg4 Rg st wt co ch.Ri ch.ψ ch.ϑ).2.1
  v := (msg4 Rg st wt co ch.Ri ch.ψ ch.ϑ).2.2
  z := (msg5 wt co ch.c).1
  zρ := (msg5 wt co ch.c).2

/-- The verifier's equality checks. They use only the statement, the challenges and the
messages. -/
def eqChecks (ch : Chal R q d k N M K st.mi) (tr : Transcript R κ m r n s k K) : Prop :=
  (∀ i, Rg.ct (tr.phat i) = 0) ∧
    st.pp.A *ᵥ tr.z + st.pp.Aρ *ᵥ tr.zρ = ch.c • tr.tA + tr.ty ∧
    qveval (phiData Rg st ch.Ri ch.ψ ch.ϑ tr.zs tr.phat)
        (ext Rg tr.z (ch.c • tr.tB - st.pp.B *ᵥ tr.zρ)) ch.c +
      ch.c * (ϑp ch.ϑ ⬝ᵥ (ch.c • tr.tp - st.pp.Bp *ᵥ tr.zρ)) -
      (ch.c * tr.tΦ - st.pp.BΦ ⬝ᵥ tr.zρ) = tr.v

/-- The verifier's norm checks. -/
def normsOK (tr : Transcript R κ m r n s k K) : Prop :=
  (∀ i, inorm (tr.zs i) ≤ st.σi i * Real.sqrt 512) ∧
    cnorm Rg tr.z ≤ st.σ * Real.sqrt (2 * m * d) ∧ cnorm Rg tr.zρ ≤ st.σρ * Real.sqrt (2 * r * d)

/-- The verifier accepts. -/
def verify (ch : Chal R q d k N M K st.mi) (tr : Transcript R κ m r n s k K) : Prop :=
  normsOK Rg st tr ∧ eqChecks Rg st ch tr

end CALLA.LNP22

end
