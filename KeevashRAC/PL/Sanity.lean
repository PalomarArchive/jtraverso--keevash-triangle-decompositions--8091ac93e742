/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.PL.Nibble
public import KeevashRAC.PL.Domination

/-! # Sanity checks for the Keevash statements

* The hypotheses of `keevash_nibble` are satisfiable: the complete graph on `n ≥ 2` vertices
  has density `1` and is `b`-typical as soon as `2 ≤ b n` (`density_top`, `isTypical_top`).
* The empty graph has no triangles, and its leave is itself (`leave_bot`).
* `IsDominated` is satisfiable: constant summands `Y i = C` are `(C, m C)`-dominated
  (`isDominated_const`).
-/

@[expose] public section

namespace Pseudorandom

namespace Keevash

open Finset

theorem nbrCount_top {n : ℕ} (v : Fin n) : nbrCount (⊤ : SimpleGraph (Fin n)) v = n - 1 := by
  unfold nbrCount
  have : univ.filter (fun w => (⊤ : SimpleGraph (Fin n)).Adj v w) = univ.erase v := by
    ext w; simp [eq_comm]
  rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

theorem commonNbrCount_top {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    commonNbrCount (⊤ : SimpleGraph (Fin n)) u v = n - 2 := by
  unfold commonNbrCount
  have : univ.filter (fun w => (⊤ : SimpleGraph (Fin n)).Adj u w ∧
      (⊤ : SimpleGraph (Fin n)).Adj v w) = (univ.erase u).erase v := by
    ext w; simp [eq_comm, and_comm]
  rw [this, card_erase_of_mem (mem_erase.2 ⟨Ne.symm huv, mem_univ _⟩),
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  omega

theorem density_top {n : ℕ} (hn : 2 ≤ n) : density (⊤ : SimpleGraph (Fin n)) = 1 := by
  unfold density
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  field_simp

/-- The complete graph on `n ≥ 2` vertices is `b`-typical whenever `2 ≤ b n`. -/
theorem isTypical_top {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb : 2 ≤ b * n) :
    IsTypical (⊤ : SimpleGraph (Fin n)) b := by
  rw [IsTypical, density_top hn]
  refine ⟨fun v => ?_, fun u v huv => ?_⟩
  · rw [nbrCount_top, Nat.cast_sub (by omega)]
    rw [abs_le]; constructor <;> push_cast <;> nlinarith
  · rw [commonNbrCount_top huv, Nat.cast_sub hn]
    rw [abs_le]; constructor <;> push_cast <;> nlinarith

/-- The empty graph: the leave of the empty set of triangles is the empty graph, which is
`c`-bounded for every `c > 0`. -/
theorem isBounded_leave_bot {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) :
    IsBounded (leave (⊥ : SimpleGraph (Fin n)) ∅) c := by
  intro v
  have : nbrCount (leave (⊥ : SimpleGraph (Fin n)) ∅) v = 0 := by
    unfold nbrCount
    rw [card_eq_zero, filter_eq_empty_iff]
    intro w _ h
    exact h.1
  rw [this]
  have : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast
  positivity

/-- Constant summands `Y i = C ≥ 0` are `(C, m C)`-dominated. -/
theorem isDominated_const {α : Type*} [Fintype α] {m : ℕ} {P : Fin m → α → ℝ} (hP : IsPMF P)
    {C : ℝ} (hC : 0 ≤ C) : IsDominated P (fun _ _ => C) C (m * C) := by
  refine ⟨fun _ _ => by rw [abs_of_nonneg hC], fun _ _ _ _ => rfl, fun _ => C, ?_, ?_⟩
  · intro i ω
    unfold condExpPrefix
    rw [pE_const hP, abs_of_nonneg hC]
  · simp

end Keevash

end Pseudorandom
