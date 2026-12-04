import CALLA.Core.PMF

/-! # Resampling a coordinate of an independent product

The replay extractor (`FS/KS.lean`) scans challenges lazily: it runs a fresh continuation for each
challenge it visits. Its analysis pre-samples a table of continuations, one per challenge. Both
have the same law because every challenge is visited at most once. Here is the fact behind it.

- **Replacing one coordinate's law** (`pmfPi_update_bind`, `pmfPiF_update_bind`). Drawing a
  coordinate afresh from its own law leaves the product unchanged (`pmfPiF_resample`), and a
  function of the other coordinates does not see that law (`pmfPiF_update_map`).
- **Hence a coordinate is independent** of every function of the other coordinates
  (`pmfPiF_indep`). -/

open ENNReal

namespace CALLA

/-- **Replacing a coordinate**: drawing coordinate `i` of an independent product afresh from `q`
gives the product with `q` at `i`. -/
theorem pmfPi_update_bind {α : Type} : ∀ {K : ℕ} (p : Fin K → PMF α) (i : Fin K) (q : PMF α),
    (pmfPi p).bind (fun a => q.map (Function.update a i)) = pmfPi (Function.update p i q)
  | 0, _, i, _ => i.elim0
  | K + 1, p, i, q => by
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp only [pmfPi, PMF.bind_bind, PMF.bind_map, Function.update_self, Fin.tail_update_zero]
      have h : ∀ x (w : Fin K → α),
          q.map (Function.update (Fin.cons x w : Fin (K + 1) → α) 0) =
            q.map fun v => (Fin.cons v w : Fin (K + 1) → α) := by
        intro x w
        congr 1; funext v
        simp
      simp only [Function.comp_def, h]
      rw [PMF.bind_const]
      simp only [PMF.map]
      exact PMF.bind_comm _ _ _
    · simp only [pmfPi, PMF.bind_bind, PMF.bind_map, Fin.tail_update_succ]
      congr 1; funext x
      have h : ∀ (w : Fin K → α),
          q.map (Function.update (Fin.cons x w : Fin (K + 1) → α) i'.succ) =
            (q.map (Function.update w i')).map
              fun w' => (Fin.cons x w' : Fin (K + 1) → α) := by
        intro w
        rw [PMF.map_comp]
        congr 1; funext v
        simp [Fin.cons_update]
      simp only [Function.comp_def, h]
      rw [← PMF.map_bind, pmfPi_update_bind (Fin.tail p) i' q]

/-- **Resampling a coordinate** of an independent product leaves its law unchanged. -/
theorem pmfPi_resample {α : Type} {K : ℕ} (p : Fin K → PMF α) (i : Fin K) :
    (pmfPi p).bind (fun a => (p i).map (Function.update a i)) = pmfPi p := by
  rw [pmfPi_update_bind, Function.update_eq_self]

/-- **Replacing a coordinate** of `pmfPiF`. -/
theorem pmfPiF_update_bind {V α : Type} [Fintype V] [DecidableEq V] (p : V → PMF α) (c : V)
    (q : PMF α) :
    (pmfPiF p).bind (fun a => q.map (Function.update a c)) = pmfPiF (Function.update p c q) := by
  have h := pmfPi_update_bind (fun j => p ((Fintype.equivFin V).symm j)) (Fintype.equivFin V c) q
  have hp : (fun j => Function.update p c q ((Fintype.equivFin V).symm j)) =
      Function.update (fun j => p ((Fintype.equivFin V).symm j)) (Fintype.equivFin V c) q := by
    funext j
    by_cases hj : j = Fintype.equivFin V c
    · subst hj; simp
    · have hne : (Fintype.equivFin V).symm j ≠ c := fun e => hj (by rw [← e]; simp)
      rw [Function.update_of_ne hne, Function.update_of_ne hj]
  rw [pmfPiF, pmfPiF, hp, ← h, PMF.bind_map, PMF.map_bind]
  congr 1; funext a
  simp only [Function.comp_apply, PMF.map_comp]
  congr 1; funext v
  funext w
  simp only [Function.comp_apply, Function.update_apply]
  by_cases hw : w = c
  · subst hw; simp
  · have hne : (Fintype.equivFin V) w ≠ (Fintype.equivFin V) c :=
      fun h => hw ((Fintype.equivFin V).injective h)
    simp [hw, hne]

/-- **Resampling a coordinate** of `pmfPiF`. -/
theorem pmfPiF_resample {V α : Type} [Fintype V] [DecidableEq V] (p : V → PMF α) (c : V) :
    (pmfPiF p).bind (fun a => (p c).map (Function.update a c)) = pmfPiF p := by
  rw [pmfPiF_update_bind, Function.update_eq_self]

/-- **A function of the other coordinates** does not see the law of coordinate `c`. -/
theorem pmfPiF_update_map {V α β : Type} [Fintype V] [DecidableEq V] (p : V → PMF α) (c : V)
    (q : PMF α) (g : (V → α) → β) (hg : ∀ a v, g (Function.update a c v) = g a) :
    (pmfPiF (Function.update p c q)).map g = (pmfPiF p).map g := by
  rw [← pmfPiF_update_bind, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, hg, map_fun_const]
  rfl

/-- **A coordinate is independent** of every function of the other coordinates. -/
theorem pmfPiF_indep {V α β : Type} [Fintype V] [DecidableEq V] (p : V → PMF α) (c : V)
    (g : (V → α) → β) (hg : ∀ a v, g (Function.update a c v) = g a) :
    (pmfPiF p).map (fun a => (a c, g a)) = (p c).bind fun v => ((pmfPiF p).map g).map (v, ·) := by
  conv_lhs => rw [← pmfPiF_resample p c]
  rw [PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, Function.update_self, hg]
  simp only [PMF.map]
  exact PMF.bind_comm _ _ _

/-! ## Scanning lazily, and with a table -/

section Scan

variable {C T : Type}

/-- The table scan: the first `k` entries of `l` whose table entry is accepted (`some`). -/
def scanT (tbl : C → Option T) (l : List C) (k : ℕ) : List (C × T) :=
  (l.filterMap fun c => (tbl c).map (c, ·)).take k

/-- The lazy scan: each entry of `l` is drawn when it is visited, until `k` are accepted. -/
noncomputable def scanL (get : C → PMF (Option T)) : List C → ℕ → PMF (List (C × T))
  | [], _ => PMF.pure []
  | _ :: _, 0 => PMF.pure []
  | c :: l, k + 1 => (get c).bind fun o => match o with
    | some t => (scanL get l k).map ((c, t) :: ·)
    | none => scanL get l (k + 1)

theorem scanT_nil (tbl : C → Option T) (k : ℕ) : scanT tbl [] k = [] := by simp [scanT]

theorem scanT_zero (tbl : C → Option T) (l : List C) : scanT tbl l 0 = [] := by simp [scanT]

theorem scanT_cons (tbl : C → Option T) (c : C) (l : List C) (k : ℕ) :
    scanT tbl (c :: l) (k + 1) = match tbl c with
      | some t => (c, t) :: scanT tbl l k
      | none => scanT tbl l (k + 1) := by
  unfold scanT
  rw [List.filterMap_cons]
  cases tbl c <;> simp

theorem scanT_update [DecidableEq C] (tbl : C → Option T) (c : C) (v : Option T) (l : List C)
    (hc : c ∉ l) (k : ℕ) : scanT (Function.update tbl c v) l k = scanT tbl l k := by
  unfold scanT
  congr 1
  refine List.filterMap_congr fun c' hc' => ?_
  rw [Function.update_of_ne (fun e => hc (by rw [← e]; exact hc'))]

/-- **The lazy scan is the table scan**, for a list without repetitions. -/
theorem scanL_eq [Fintype C] [DecidableEq C] (get : C → PMF (Option T)) :
    ∀ (l : List C), l.Nodup → ∀ k, scanL get l k = (pmfPiF get).map (scanT · l k)
  | [], _, k => by
    simp only [scanL, scanT_nil]
    exact (map_fun_const _ _).symm
  | c :: l, hl, 0 => by
    simp only [scanL, scanT_zero]
    exact (map_fun_const _ _).symm
  | c :: l, hl, k + 1 => by
    have hc : c ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    have hsplit : (fun tbl : C → Option T => scanT tbl (c :: l) (k + 1)) =
        (fun z : Option T × (List (C × T) × List (C × T)) => match z.1 with
          | some t => (c, t) :: z.2.1
          | none => z.2.2) ∘
        (fun tbl => (tbl c, (scanT tbl l k, scanT tbl l (k + 1)))) := by
      funext tbl
      simp only [Function.comp_apply, scanT_cons]
    rw [hsplit, ← PMF.map_comp, pmfPiF_indep get c _
      (fun tbl v => by rw [scanT_update _ _ _ _ hc, scanT_update _ _ _ _ hc]), scanL, PMF.map_bind]
    congr 1; funext o
    rcases o with _ | t
    · dsimp only
      rw [scanL_eq get l hl' (k + 1), PMF.map_comp, PMF.map_comp]
      rfl
    · dsimp only
      rw [scanL_eq get l hl' k, PMF.map_comp, PMF.map_comp, PMF.map_comp]
      rfl

end Scan

end CALLA
