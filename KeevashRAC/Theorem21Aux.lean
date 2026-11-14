/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.ListingBounds

/-!
# Auxiliary facts for Theorem 2.1

* `tridivisible_gInd`: a graph with even degrees and `3 ∣ e(G)` is tridivisible as an edge vector.
* `isCHTypical_mono`: `(c, h)`-typicality is monotone in `c`.
* `exists_exponent`: for `n ≥ 2` there is `a ≥ 2` with `2^{a-2} < n ≤ 2^{a-1}`.
-/

@[expose] public section

namespace KeevashRAC

open Finset Keevash TriGlue

namespace Thm21

variable {n : ℕ}

theorem deg_gInd (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    deg v (gInd G) = G.degree v := by
  classical
  show ∑ e ∈ (univ.powersetCard 2).filter (fun e => v ∈ e), gInd G e = _
  rw [← sum_erase_eq_sum_pairs]
  have : ∀ u ∈ univ.erase v, gInd G {u, v} = if G.Adj u v then 1 else 0 :=
    fun u hu => gInd_pair G (mem_erase.1 hu).1
  rw [sum_congr rfl this, ListB.sum_erase_ind]
  unfold Pseudorandom.Keevash.nbrCount
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

theorem tridivisible_gInd (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (heven : ∀ v, Even (G.degree v)) (h3 : 3 ∣ G.edgeFinset.card) : Tridivisible (gInd G) := by
  classical
  have hsum := sum_deg (gInd G)
  simp only [deg_gInd] at hsum
  have hh : (∑ v, (G.degree v : ℤ)) = 2 * G.edgeFinset.card := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have htot : total (gInd G) = G.edgeFinset.card := by linarith
  refine ⟨by rw [htot]; exact_mod_cast h3, fun v => ?_⟩
  rw [deg_gInd]
  obtain ⟨k, hk⟩ := heven v
  exact ⟨k, by rw [hk]; push_cast; ring⟩

theorem isCHTypical_mono {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c c' : ℝ} {h : ℕ}
    (hG : Pseudorandom.Keevash.IsCHTypical G c h) (hcc : c ≤ c') :
    Pseudorandom.Keevash.IsCHTypical G c' h := by
  intro S hS
  refine (hG S hS).trans ?_
  have hd : 0 ≤ Pseudorandom.Keevash.density G := by
    unfold Pseudorandom.Keevash.density; positivity
  have : 0 ≤ Pseudorandom.Keevash.density G ^ S.card * (n : ℝ) := by positivity
  have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcc hS0) this
  linarith

theorem exists_exponent {n : ℕ} (hn : 2 ≤ n) : ∃ a : ℕ, 2 ≤ a ∧ 2 ^ (a - 2) < n ∧ n ≤ 2 ^ (a - 1) := by
  refine ⟨Nat.clog 2 n + 1, ?_, ?_, ?_⟩
  · have : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
    omega
  · have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (by omega : 1 < n)
    have e : Nat.clog 2 n + 1 - 2 = (Nat.clog 2 n).pred := by
      have : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
      rw [Nat.pred_eq_sub_one]; omega
    rw [e]; exact h
  · have e : Nat.clog 2 n + 1 - 1 = Nat.clog 2 n := by omega
    rw [e]; exact Nat.le_pow_clog (by norm_num) n

end Thm21

end KeevashRAC
