/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.HoleWalk

/-!
# Ladders: closed walks as sums of signed four-cycles (Keevash, §3.1, Step 2)

The paper writes a closed alternating walk of length `2m`, folded as
`x₁ … x_m y_m … y₁`, as the chain of signed four-cycles `x_i x_{i+1} y_{i+1} y_i` ("ladder"
with rungs `x_i y_i`).  The rungs are degenerate when `x_i = y_i`, and the repair proposed in
the paper ("we note that `1 < i < m`, `x_{i-1} ≠ y_{i-1}`, `x_{i+1} ≠ y_{i+1}` …") is not
correct in general: consecutive degenerate rungs can occur (an edge of weight `2` in `J¹` can be
traversed twice in the same direction).  We therefore use a ladder whose rungs pass through
auxiliary vertices `r_0, …, r_m`: with `x_i = w_i`, `y_i = w_{2m-i}`, every closed walk is the
signed sum of the `2m` four-cycles

  `Q¹_i = x_i x_{i+1} r_{i+1} r_i`,  `Q²_i = r_{i+1} y_{i+1} y_i r_i`  (sign `(-1)^i`, `i < m`),

for *any* choice of the `r_i` (`ladderOne_total`); the four-cycles are nondegenerate as soon as
`r_i ∉ {x_i, y_i, r_{i-1}}`.  The rung vertices are chosen at random in Step 2 together with
the apexes of the four-cycles, and every vertex occurrence of the walk lies in exactly two
four-cycles, every rung in at most four.

To describe the rung choices independently of the walks we use a small data structure:

* `Ladder V`: `R` rungs and `N` four-cycles; the corners of the four-cycles are either fixed
  vertices (`Sum.inl v`) or rung variables (`Sum.inr i`); `fb k` lists the corners that rung `k`
  must avoid; `sg j = ±1` is the sign of four-cycle `j`;
* `Ladder.total D r = ∑_j sg_j · cyc(corners of j)` for an assignment `r` of the rungs;
* `Ladder.WF`: well-formedness (forbidden sets of size `≤ 3` referring to earlier rungs, at most
  `4` occurrences of each rung, nondegenerate four-cycles for every valid assignment, `R ≤ N`);
* `Ladder.append`, `ladderOne W` and `Ladder.ofList Ws`.

Main result (`ofList_spec`): for a list of closed walks `Ws`, `Ladder.ofList Ws` is
well-formed, represents `∑_W walkSum W` for every rung assignment, has `N = ∑_W 2 m_W` and the
fixed vertex `v` occurs `∑_W 2 occ_W(v)` times as a corner.
-/

@[expose] public section

open Finset

namespace Keevash

namespace Hole

variable {V : Type*} [DecidableEq V]

/-- Evaluate a corner (a fixed vertex or a rung variable) under the rung assignment `r`. -/
def Corner.eval (r : ℕ → V) : V ⊕ ℕ → V := Sum.elim id r

/-- Shift the rung variables of a corner by `s`. -/
def Corner.shift (s : ℕ) : V ⊕ ℕ → V ⊕ ℕ := Sum.map id (· + s)

omit [DecidableEq V] in
theorem Corner.eval_shift (r : ℕ → V) (s : ℕ) (c : V ⊕ ℕ) :
    Corner.eval r (Corner.shift s c) = Corner.eval (fun i => r (i + s)) c := by
  cases c <;> rfl

/-- A family of signed four-cycles whose corners may refer to rung variables. -/
structure Ladder (V : Type*) where
  /-- number of rungs -/
  R : ℕ
  /-- number of four-cycles -/
  N : ℕ
  /-- the corners to be avoided by rung `k` -/
  fb : ℕ → Finset (V ⊕ ℕ)
  /-- the corners of four-cycle `j` -/
  cr : ℕ → Fin 4 → V ⊕ ℕ
  /-- the sign of four-cycle `j` -/
  sg : ℕ → ℤ

namespace Ladder

/-- A rung assignment is valid if every rung avoids its forbidden corners. -/
def Valid (D : Ladder V) (r : ℕ → V) : Prop :=
  ∀ k < D.R, ∀ c ∈ D.fb k, r k ≠ Corner.eval r c

/-- The `j`-th corner, evaluated. -/
def corner (D : Ladder V) (r : ℕ → V) (j : ℕ) (c : Fin 4) : V := Corner.eval r (D.cr j c)

/-- The signed sum of the four-cycles. -/
def total (D : Ladder V) (r : ℕ → V) : Finset V → ℤ :=
  ∑ j ∈ range D.N, D.sg j • cyc (D.corner r j 0) (D.corner r j 1) (D.corner r j 2)
    (D.corner r j 3)

/-- The number of occurrences of rung `k` as a corner. -/
def mult (D : Ladder V) (k : ℕ) : ℕ :=
  ∑ j ∈ range D.N, (univ.filter (fun c => D.cr j c = Sum.inr k)).card

/-- The number of occurrences of the fixed vertex `v` as a corner. -/
def fix (D : Ladder V) (v : V) : ℕ :=
  ∑ j ∈ range D.N, (univ.filter (fun c => D.cr j c = Sum.inl v)).card

/-- Well-formedness of a ladder. -/
structure WF (D : Ladder V) : Prop where
  fb_card : ∀ k, (D.fb k).card ≤ 3
  fb_lt : ∀ k, ∀ i, Sum.inr i ∈ D.fb k → i < k
  cr_lt : ∀ j < D.N, ∀ c i, D.cr j c = Sum.inr i → i < D.R
  sg_pm : ∀ j < D.N, D.sg j = 1 ∨ D.sg j = -1
  nondeg : ∀ r, D.Valid r → ∀ j < D.N, D.corner r j 0 ≠ D.corner r j 1 ∧
    D.corner r j 1 ≠ D.corner r j 2 ∧ D.corner r j 2 ≠ D.corner r j 3 ∧
    D.corner r j 3 ≠ D.corner r j 0
  mult_le : ∀ k, D.mult k ≤ 4
  R_le : D.R ≤ D.N

/-- The empty ladder. -/
def empty : Ladder V := ⟨0, 0, fun _ => ∅, fun _ _ => Sum.inr 0, fun _ => 1⟩

/-- Concatenation of two ladders (the rungs of the second are shifted). -/
def append (D E : Ladder V) : Ladder V where
  R := D.R + E.R
  N := D.N + E.N
  fb k := if k < D.R then D.fb k else (E.fb (k - D.R)).image (Corner.shift D.R)
  cr j c := if j < D.N then D.cr j c else Corner.shift D.R (E.cr (j - D.N) c)
  sg j := if j < D.N then D.sg j else E.sg (j - D.N)

variable {D E : Ladder V}

theorem valid_append_left {r : ℕ → V} (h : (D.append E).Valid r) : D.Valid r := by
  intro k hk c hc
  have := h k (by simp [append]; omega) c (by simp [append, hk, hc])
  exact this

theorem valid_append_right {r : ℕ → V} (h : (D.append E).Valid r) :
    E.Valid (fun i => r (i + D.R)) := by
  intro k hk c hc
  have := h (k + D.R) (by simp [append]; omega) (Corner.shift D.R c) (by
    simp only [append, show ¬ k + D.R < D.R by omega, ite_false, Nat.add_sub_cancel]
    exact mem_image_of_mem _ hc)
  rwa [Corner.eval_shift] at this

theorem corner_append_left (r : ℕ → V) {j : ℕ} (hj : j < D.N) (c : Fin 4) :
    (D.append E).corner r j c = D.corner r j c := by
  simp [corner, append, hj]

theorem corner_append_right (r : ℕ → V) (j : ℕ) (c : Fin 4) :
    (D.append E).corner r (D.N + j) c = E.corner (fun i => r (i + D.R)) j c := by
  simp [corner, append, Corner.eval_shift]

theorem total_append (r : ℕ → V) :
    (D.append E).total r = D.total r + E.total (fun i => r (i + D.R)) := by
  unfold total
  rw [show (D.append E).N = D.N + E.N from rfl, sum_range_add]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    have hs : (D.append E).sg j = D.sg j := by simp [append, hj']
    simp only [corner_append_left r hj', hs]
  · refine sum_congr rfl fun j _ => ?_
    have hs : (D.append E).sg (D.N + j) = E.sg j := by simp [append]
    simp only [corner_append_right r j, hs]

theorem fix_append (v : V) : (D.append E).fix v = D.fix v + E.fix v := by
  unfold fix
  rw [show (D.append E).N = D.N + E.N from rfl, sum_range_add]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    simp [append, mem_range.1 hj]
  · refine sum_congr rfl fun j _ => ?_
    congr 1
    refine filter_congr fun c _ => ?_
    simp only [append, show ¬ D.N + j < D.N by omega, ite_false, Nat.add_sub_cancel_left]
    cases E.cr j c <;> simp [Corner.shift]

theorem append_WF (hD : D.WF) (hE : E.WF) : (D.append E).WF where
  fb_card k := by
    simp only [append]
    split_ifs
    · exact hD.fb_card k
    · exact card_image_le.trans (hE.fb_card _)
  fb_lt k i hi := by
    simp only [append] at hi
    split_ifs at hi with hk
    · exact hD.fb_lt k i hi
    · obtain ⟨c, hc, hci⟩ := mem_image.1 hi
      cases c with
      | inl v => simp [Corner.shift] at hci
      | inr i' =>
        simp only [Corner.shift, Sum.map_inr, Sum.inr.injEq] at hci
        have := hE.fb_lt _ i' hc
        omega
  cr_lt j hj c i hci := by
    simp only [append] at hci hj ⊢
    split_ifs at hci with hjN
    · have := hD.cr_lt j hjN c i hci; omega
    · cases hc : E.cr (j - D.N) c with
      | inl v => rw [hc] at hci; simp [Corner.shift] at hci
      | inr i' =>
        rw [hc] at hci
        simp only [Corner.shift, Sum.map_inr, Sum.inr.injEq] at hci
        have := hE.cr_lt (j - D.N) (by omega) c i' hc
        omega
  sg_pm j hj := by
    simp only [append] at hj ⊢
    split_ifs with hjN
    · exact hD.sg_pm j hjN
    · exact hE.sg_pm _ (by omega)
  nondeg r hr j hj := by
    by_cases hjN : j < D.N
    · simp only [corner_append_left r hjN]
      exact hD.nondeg r (valid_append_left hr) j hjN
    · obtain ⟨j', rfl⟩ : ∃ j', j = D.N + j' := ⟨j - D.N, by omega⟩
      simp only [corner_append_right]
      exact hE.nondeg _ (valid_append_right hr) j' (by simp [append] at hj; omega)
  mult_le k := by
    unfold mult
    rw [show (D.append E).N = D.N + E.N from rfl, sum_range_add]
    by_cases hk : k < D.R
    · have h2 : ∀ j ∈ range E.N, (univ.filter (fun c => (D.append E).cr (D.N + j) c =
          Sum.inr k)).card = 0 := by
        intro j _
        rw [card_eq_zero, filter_eq_empty_iff]
        intro c _
        simp only [append, show ¬ D.N + j < D.N by omega, ite_false, Nat.add_sub_cancel_left]
        cases E.cr j c <;> simp [Corner.shift] <;> omega
      rw [sum_congr rfl h2, sum_const_zero, add_zero]
      have h1 : ∀ j ∈ range D.N, (univ.filter (fun c => (D.append E).cr j c =
          Sum.inr k)).card = (univ.filter (fun c => D.cr j c = Sum.inr k)).card := by
        intro j hj
        simp [append, mem_range.1 hj]
      rw [sum_congr rfl h1]
      exact hD.mult_le k
    · have h1 : ∀ j ∈ range D.N, (univ.filter (fun c => (D.append E).cr j c =
          Sum.inr k)).card = 0 := by
        intro j hj
        rw [card_eq_zero, filter_eq_empty_iff]
        intro c _ hc
        simp only [append, mem_range.1 hj, ite_true] at hc
        have := hD.cr_lt j (mem_range.1 hj) c k hc
        omega
      rw [sum_congr rfl h1, sum_const_zero, zero_add]
      have h2 : ∀ j ∈ range E.N, (univ.filter (fun c => (D.append E).cr (D.N + j) c =
          Sum.inr k)).card = (univ.filter (fun c => E.cr j c = Sum.inr (k - D.R))).card := by
        intro j _
        congr 1
        refine filter_congr fun c _ => ?_
        simp only [append, show ¬ D.N + j < D.N by omega, ite_false, Nat.add_sub_cancel_left]
        cases E.cr j c <;> simp [Corner.shift] <;> omega
      rw [sum_congr rfl h2]
      exact hE.mult_le _
  R_le := by
    simp only [append]
    have := hD.R_le; have := hE.R_le; omega

theorem empty_WF : (empty : Ladder V).WF where
  fb_card _ := by simp [empty]
  fb_lt _ _ h := by simp [empty] at h
  cr_lt _ hj := by simp [empty] at hj
  sg_pm _ hj := by simp [empty] at hj
  nondeg _ _ _ hj := by simp [empty] at hj
  mult_le _ := by simp [empty, mult]
  R_le := le_rfl

end Ladder

/-! ### The ladder of one closed walk -/

/-- The quadruple `(a, b, c, d)` as a function on `Fin 4`. -/
def quad {α : Type*} (a b c d : α) : Fin 4 → α := ![a, b, c, d]

section quad
variable {α : Type*} (a b c d : α)
@[simp] theorem quad_0 : quad a b c d 0 = a := rfl
@[simp] theorem quad_1 : quad a b c d 1 = b := rfl
@[simp] theorem quad_2 : quad a b c d 2 = c := rfl
@[simp] theorem quad_3 : quad a b c d 3 = d := rfl
end quad

/-- The ladder of the closed walk `W` with rungs `r_0, …, r_m`. -/
def ladderOne (W : Walk V) : Ladder V where
  R := W.m + 1
  N := 2 * W.m
  fb i := {Sum.inl (W.w i), Sum.inl (W.w (2 * W.m - i))} ∪
    (if 0 < i then {Sum.inr (i - 1)} else ∅)
  cr j := if j % 2 = 0 then
      quad (Sum.inl (W.w (j / 2))) (Sum.inl (W.w (j / 2 + 1))) (Sum.inr (j / 2 + 1))
        (Sum.inr (j / 2))
    else
      quad (Sum.inr (j / 2 + 1)) (Sum.inl (W.w (2 * W.m - (j / 2 + 1))))
        (Sum.inl (W.w (2 * W.m - j / 2))) (Sum.inr (j / 2))
  sg j := (-1) ^ (j / 2)

/-- `∑_{j < 2m} f j = ∑_{i < m} (f (2i) + f (2i + 1))`. -/
theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ j ∈ range (2 * m), f j = ∑ i ∈ range m, (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

/-- `∑_{k < 2m} f k = ∑_{i < m} (f i + f (2m - 1 - i))`. -/
theorem sum_range_fold {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ k ∈ range (2 * m), f k = ∑ i ∈ range m, (f i + f (2 * m - 1 - i)) := by
  rw [two_mul, sum_range_add, sum_add_distrib]
  congr 1
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  congr 1
  have := mem_range.1 hi
  omega

theorem neg_one_pow_fold {m i : ℕ} (hi : i < m) :
    (-1 : ℤ) ^ (2 * m - 1 - i) = -(-1) ^ i := by
  obtain ⟨t, ht⟩ : ∃ t, 2 * m - 1 - i = 2 * t + (i + 1) := ⟨m - 1 - i, by omega⟩
  rw [ht, pow_add, pow_mul]
  simp [pow_succ]

/-- The telescoping sum `∑_{i<m} (-1)^i (ρ_i + ρ_{i+1}) = ρ_0 - (-1)^m ρ_m`. -/
theorem sum_alt_pairs {M : Type*} [AddCommGroup M] (ρ : ℕ → M) (m : ℕ) :
    ∑ i ∈ range m, ((-1 : ℤ) ^ i) • (ρ i + ρ (i + 1)) = ρ 0 - ((-1 : ℤ) ^ m) • ρ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, pow_succ]
    simp only [smul_add, mul_neg, mul_one, neg_smul]
    abel

/-- **The ladder identity**: for every assignment `r` of the rungs, the signed sum of the
four-cycles of `ladderOne W` is the closed walk `W`. -/
theorem ladderOne_total {W : Walk V} (hW : W.IsClosed) (r : ℕ → V) :
    (ladderOne W).total r = W.sum := by
  set m := W.m
  set x : ℕ → V := W.w
  set y : ℕ → V := fun i => W.w (2 * m - i)
  set ρ : ℕ → Finset V → ℤ := fun i => ind {x i, r i} - ind {r i, y i}
  set E : ℕ → Finset V → ℤ := fun i => ind {x i, x (i + 1)} - ind {y (i + 1), y i}
  have hpair : ∀ i, (ladderOne W).sg (2 * i) • cyc ((ladderOne W).corner r (2 * i) 0)
      ((ladderOne W).corner r (2 * i) 1) ((ladderOne W).corner r (2 * i) 2)
      ((ladderOne W).corner r (2 * i) 3) +
      (ladderOne W).sg (2 * i + 1) • cyc ((ladderOne W).corner r (2 * i + 1) 0)
      ((ladderOne W).corner r (2 * i + 1) 1) ((ladderOne W).corner r (2 * i + 1) 2)
      ((ladderOne W).corner r (2 * i + 1) 3) =
      ((-1 : ℤ) ^ i) • (E i - (ρ i + ρ (i + 1))) := by
    intro i
    have h1 : (2 * i) / 2 = i := by omega
    have h2 : (2 * i + 1) / 2 = i := by omega
    have h3 : (2 * i) % 2 = 0 := by omega
    have h4 : (2 * i + 1) % 2 = 1 := by omega
    simp only [ladderOne, Ladder.corner, h1, h2, h3, h4, ite_true, one_ne_zero, ite_false,
      Corner.eval, quad_0, quad_1, quad_2, quad_3, Sum.elim_inl, Sum.elim_inr, id, cyc]
    rw [← smul_add]
    congr 1
    simp only [E, ρ, x, y]
    rw [pair_comm (r i) (W.w i), pair_comm (W.w (2 * m - i)) (r i),
      pair_comm (r (i + 1)) (r i)]
    abel
  rw [Ladder.total, show (ladderOne W).N = 2 * m from rfl, sum_range_two_mul,
    sum_congr rfl fun i _ => hpair i]
  simp only [smul_sub]
  rw [sum_sub_distrib, sum_alt_pairs ρ m]
  have hρ0 : ρ 0 = 0 := by
    simp only [ρ, x, y, Nat.sub_zero]
    rw [show 2 * m = 2 * W.m from rfl, hW.2.2, pair_comm (r 0) (W.w 0), sub_self]
  have hρm : ρ m = 0 := by
    simp only [ρ, x, y]
    rw [show 2 * m - m = m by omega, pair_comm (r m), sub_self]
  rw [hρ0, hρm, smul_zero, sub_zero, sub_zero]
  rw [Walk.sum, walkSum, sum_range_fold]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  simp only [E, x, y, smul_sub, neg_one_pow_fold hi', neg_smul]
  rw [show 2 * m - 1 - i + 1 = 2 * m - i by omega, show 2 * m - (i + 1) = 2 * m - 1 - i by omega]
  abel

theorem card_filter_fin4 {α : Type*} [DecidableEq α] (f : Fin 4 → α) (a : α) :
    (univ.filter (fun c => f c = a)).card =
      (if f 0 = a then 1 else 0) + (if f 1 = a then 1 else 0) + (if f 2 = a then 1 else 0) +
        (if f 3 = a then 1 else 0) := by
  rw [card_filter, Fin.sum_univ_four]

theorem ladderOne_fix {W : Walk V} (hW : W.IsClosed) (v : V) :
    (ladderOne W).fix v = 2 * W.occ v := by
  unfold Ladder.fix
  rw [show (ladderOne W).N = 2 * W.m from rfl, sum_range_two_mul]
  have hterm : ∀ i ∈ range W.m,
      (univ.filter (fun c => (ladderOne W).cr (2 * i) c = Sum.inl v)).card +
      (univ.filter (fun c => (ladderOne W).cr (2 * i + 1) c = Sum.inl v)).card =
      ((if W.w i = v then 1 else 0) + (if W.w (2 * W.m - 1 - i) = v then 1 else 0)) +
      ((if W.w (i + 1) = v then 1 else 0) + (if W.w (2 * W.m - 1 - i + 1) = v then 1 else 0)) := by
    intro i hi
    have hi' := mem_range.1 hi
    have h1 : (2 * i) / 2 = i := by omega
    have h2 : (2 * i + 1) / 2 = i := by omega
    have h3 : (2 * i) % 2 = 0 := by omega
    have h4 : (2 * i + 1) % 2 = 1 := by omega
    rw [card_filter_fin4, card_filter_fin4]
    simp only [ladderOne, h1, h2, h3, h4, ite_true, one_ne_zero, ite_false, quad_0, quad_1, quad_2,
      quad_3, Sum.inl.injEq,
      reduceCtorEq, show 2 * W.m - (i + 1) = 2 * W.m - 1 - i by omega,
      show 2 * W.m - 1 - i + 1 = 2 * W.m - i by omega]
    ring
  rw [sum_congr rfl hterm, sum_add_distrib, ← sum_range_fold (fun k => if W.w k = v then 1 else 0),
    ← sum_range_fold (fun k => if W.w (k + 1) = v then 1 else 0), sum_boole, sum_boole]
  have := card_arrivals hW v
  simp only [Nat.cast_id] at this ⊢
  rw [this]
  unfold Walk.occ
  ring

theorem ladderOne_WF {W : Walk V} (hW : W.IsClosed) : (ladderOne W).WF where
  fb_card k := by
    simp only [ladderOne]
    refine (card_union_le _ _).trans ?_
    have h1 := card_le_two (a := (Sum.inl (W.w k) : V ⊕ ℕ)) (b := Sum.inl (W.w (2 * W.m - k)))
    split_ifs <;> simp <;> omega
  fb_lt k i hi := by
    simp only [ladderOne, mem_union, mem_insert, mem_singleton, reduceCtorEq, false_or] at hi
    split_ifs at hi with hk
    · simp only [mem_singleton, Sum.inr.injEq] at hi; omega
    · simp at hi
  cr_lt j hj c i hci := by
    simp only [ladderOne] at hci hj ⊢
    split_ifs at hci <;> fin_cases c <;> simp at hci <;> omega
  sg_pm j _ := neg_one_pow_eq_or ℤ _
  nondeg r hr j hj := by
    simp only [ladderOne] at hj
    have hv : ∀ k ≤ W.m, ∀ c ∈ (ladderOne W).fb k, r k ≠ Corner.eval r c := fun k hk =>
      hr k (by simp [ladderOne]; omega)
    set i := j / 2 with hi
    have him : i < W.m := by omega
    have hfb0 : r i ≠ W.w i := hv i (by omega) (Sum.inl (W.w i)) (by simp [ladderOne])
    have hfb1 : r i ≠ W.w (2 * W.m - i) :=
      hv i (by omega) (Sum.inl (W.w (2 * W.m - i))) (by simp [ladderOne])
    have hfb2 : r (i + 1) ≠ W.w (i + 1) :=
      hv (i + 1) (by omega) (Sum.inl (W.w (i + 1))) (by simp [ladderOne])
    have hfb3 : r (i + 1) ≠ W.w (2 * W.m - (i + 1)) :=
      hv (i + 1) (by omega) (Sum.inl (W.w (2 * W.m - (i + 1)))) (by simp [ladderOne])
    have hfb4 : r (i + 1) ≠ r i := hv (i + 1) (by omega) (Sum.inr i) (by simp [ladderOne])
    have hw1 : W.w i ≠ W.w (i + 1) := hW.2.1 i (by omega)
    have hw2 : W.w (2 * W.m - (i + 1)) ≠ W.w (2 * W.m - i) := by
      have := hW.2.1 (2 * W.m - (i + 1)) (by omega)
      rwa [show 2 * W.m - (i + 1) + 1 = 2 * W.m - i by omega] at this
    simp only [Ladder.corner, ladderOne, ← hi, Corner.eval]
    split_ifs
    · simp only [quad_0, quad_1, quad_2, quad_3, Sum.elim_inl, Sum.elim_inr, id]
      exact ⟨hw1, Ne.symm hfb2, hfb4, hfb0⟩
    · simp only [quad_0, quad_1, quad_2, quad_3, Sum.elim_inl, Sum.elim_inr, id]
      exact ⟨hfb3, hw2, Ne.symm hfb1, Ne.symm hfb4⟩
  mult_le k := by
    unfold Ladder.mult
    rw [show (ladderOne W).N = 2 * W.m from rfl, sum_range_two_mul]
    have hterm : ∀ i ∈ range W.m,
        (univ.filter (fun c => (ladderOne W).cr (2 * i) c = Sum.inr k)).card +
        (univ.filter (fun c => (ladderOne W).cr (2 * i + 1) c = Sum.inr k)).card =
        2 * ((if i + 1 = k then 1 else 0) + (if i = k then 1 else 0)) := by
      intro i _
      have h1 : (2 * i) / 2 = i := by omega
      have h2 : (2 * i + 1) / 2 = i := by omega
      have h3 : (2 * i) % 2 = 0 := by omega
      have h4 : (2 * i + 1) % 2 = 1 := by omega
      rw [card_filter_fin4, card_filter_fin4]
      simp only [ladderOne, h1, h2, h3, h4, ite_true, one_ne_zero, ite_false,
        quad_0, quad_1, quad_2, quad_3,
        Sum.inr.injEq, reduceCtorEq]
      ring
    rw [sum_congr rfl hterm, ← mul_sum, sum_add_distrib, sum_boole, sum_boole]
    have e1 : ((range W.m).filter (fun i => i + 1 = k)).card ≤ 1 :=
      card_le_one.2 fun a ha b hb => by rw [mem_filter] at ha hb; omega
    have e2 : ((range W.m).filter (fun i => i = k)).card ≤ 1 :=
      card_le_one.2 fun a ha b hb => by rw [mem_filter] at ha hb; omega
    simp only [Nat.cast_id]
    omega
  R_le := by
    simp only [ladderOne]
    have := hW.1
    omega

/-! ### The ladder of a list of closed walks -/

/-- The ladder of a list of closed walks. -/
def Ladder.ofList : List (Walk V) → Ladder V
  | [] => Ladder.empty
  | W :: Ws => (ladderOne W).append (Ladder.ofList Ws)

/-- **Ladders of closed walks.** For a list of closed walks, `Ladder.ofList Ws` is
well-formed, represents `∑_W walkSum W` for every rung assignment, has
`N = ∑_W 2 m_W` four-cycles and the vertex `v` occurs `∑_W 2 occ_W(v)` times as a fixed
corner. -/
theorem ofList_spec (Ws : List (Walk V)) (hWs : ∀ W ∈ Ws, W.IsClosed) :
    (Ladder.ofList Ws).WF ∧ (∀ r, (Ladder.ofList Ws).total r = (Ws.map Walk.sum).sum) ∧
      (Ladder.ofList Ws).N = (Ws.map fun W => 2 * W.m).sum ∧
      ∀ v, (Ladder.ofList Ws).fix v = (Ws.map fun W => 2 * W.occ v).sum := by
  induction Ws with
  | nil =>
    refine ⟨Ladder.empty_WF, fun r => ?_, rfl, fun v => ?_⟩
    · simp [Ladder.ofList, Ladder.total, Ladder.empty]
    · simp [Ladder.ofList, Ladder.fix, Ladder.empty]
  | cons W Ws ih =>
    have hW := hWs W (by simp)
    obtain ⟨h1, h2, h3, h4⟩ := ih fun W' hW' => hWs W' (by simp [hW'])
    refine ⟨Ladder.append_WF (ladderOne_WF hW) h1, fun r => ?_, ?_, fun v => ?_⟩
    · simp only [Ladder.ofList, Ladder.total_append, ladderOne_total hW, h2, List.map_cons,
        List.sum_cons]
    · simp only [Ladder.ofList, Ladder.append, List.map_cons, List.sum_cons, h3]
      rfl
    · simp only [Ladder.ofList, Ladder.fix_append, ladderOne_fix hW, h4, List.map_cons,
        List.sum_cons]

end Hole

end Keevash
