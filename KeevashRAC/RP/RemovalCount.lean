/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.RemovalDefs

/-!
# The triangle removal process: exact combinatorial identities

For a graph `G` on `Fin n` and a triangle `t` of `G`:

* `deg_leave` : deleting the edges of `t` lowers the degree of `v` by `2` if `v ∈ t`
  (and leaves it unchanged otherwise);
* `codeg_leave` : it lowers the codegree of `u, v` by the number of common neighbours `x`
  with `{u, x} ⊆ t` or `{v, x} ⊆ t` (at most `|t|`);
* `card_triangles_through_edge` : an edge `ab` lies in exactly `codeg G a b` triangles;
* `two_mul_triangles_at` : `2 · #(triangles at v) = ∑_{w ~ v} codeg G v w`;
* `six_mul_card_triangles` : `6 T = ∑_v ∑_{w ~ v} codeg G v w`;
* `lostSum_le`, `le_lostSum` : bounds on the total number of (triangle, common neighbour)
  incidences that drive the expected change of a codegree.
-/

@[expose] public section

open Finset Pseudorandom Pseudorandom.Keevash

namespace Keevash

namespace Removal

variable {n : ℕ}

theorem deg_def (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    deg G v = (univ.filter (fun w => G.Adj v w)).card := by
  unfold deg; congr 1; ext; simp

theorem codeg_def (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    codeg G u v = (univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card := by
  unfold codeg; congr 1; ext; simp

theorem leave_adj {G : SimpleGraph (Fin n)} {t : Finset (Fin n)} {x y : Fin n} :
    (leave G {t}).Adj x y ↔ G.Adj x y ∧ ¬ (x ∈ t ∧ y ∈ t) := by
  simp [leave]

theorem deg_le_n (G : SimpleGraph (Fin n)) (v : Fin n) : deg G v ≤ n := by
  classical
  rw [deg_def]; exact (card_filter_le _ _).trans (by simp)

theorem codeg_le_n (G : SimpleGraph (Fin n)) (u v : Fin n) : codeg G u v ≤ n := by
  classical
  rw [codeg_def]; exact (card_filter_le _ _).trans (by simp)

open Classical in
/-- The neighbours of `v` lost when the edges of `t` are deleted. -/
noncomputable def lostNbr (G : SimpleGraph (Fin n)) (t : Finset (Fin n)) (v : Fin n) :
    Finset (Fin n) :=
  (univ.filter (fun w => G.Adj v w)).filter (fun w => v ∈ t ∧ w ∈ t)

open Classical in
/-- The common neighbours of `u, v` lost when the edges of `t` are deleted. -/
noncomputable def lost (G : SimpleGraph (Fin n)) (t : Finset (Fin n)) (u v : Fin n) :
    Finset (Fin n) :=
  (univ.filter (fun x => G.Adj u x ∧ G.Adj v x)).filter
    (fun x => (u ∈ t ∧ x ∈ t) ∨ (v ∈ t ∧ x ∈ t))

theorem deg_leave_eq (G : SimpleGraph (Fin n)) (t : Finset (Fin n)) (v : Fin n) :
    (deg (leave G {t}) v : ℝ) = deg G v - (lostNbr G t v).card := by
  classical
  rw [deg_def, deg_def, eq_sub_iff_add_eq]
  norm_cast
  rw [← card_filter_add_card_filter_not (s := univ.filter (fun w => G.Adj v w))
    (p := fun w => v ∈ t ∧ w ∈ t), add_comm]
  congr 1
  congr 1; ext w; simp [leave_adj]

theorem lostNbr_subset (G : SimpleGraph (Fin n)) (t : Finset (Fin n)) (v : Fin n) :
    lostNbr G t v ⊆ t.erase v := by
  intro w hw
  simp only [lostNbr, mem_filter, mem_univ, true_and] at hw
  exact mem_erase.2 ⟨(G.ne_of_adj hw.1).symm, hw.2.2⟩

theorem card_lostNbr_le (G : SimpleGraph (Fin n)) {t : Finset (Fin n)} (ht : t.card ≤ 3)
    (v : Fin n) : (lostNbr G t v).card ≤ 2 := by
  by_cases hv : v ∈ t
  · have := card_le_card (lostNbr_subset G t v)
    rw [card_erase_of_mem hv] at this
    omega
  · have : (lostNbr G t v) = ∅ := by
      ext w; simp [lostNbr, hv]
    rw [this]; simp

theorem lostNbr_of_mem_triangles {G : SimpleGraph (Fin n)} {t : Finset (Fin n)}
    (ht : t ∈ triangles G) (v : Fin n) :
    (lostNbr G t v).card = if v ∈ t then 2 else 0 := by
  split_ifs with hv
  · have : lostNbr G t v = t.erase v := by
      apply (lostNbr_subset G t v).antisymm
      intro w hw
      obtain ⟨hwv, hwt⟩ := mem_erase.1 hw
      simp only [lostNbr, mem_filter, mem_univ, true_and]
      exact ⟨adj_of_mem_triangles ht hv hwt (Ne.symm hwv), hv, hwt⟩
    rw [this, card_erase_of_mem hv, card_of_mem_triangles ht]
  · rw [card_eq_zero]; ext w; simp [lostNbr, hv]

/-- Deleting the edges of a triangle `t` lowers the degree of `v` by `2` if `v ∈ t`. -/
theorem deg_leave {G : SimpleGraph (Fin n)} {t : Finset (Fin n)} (ht : t ∈ triangles G)
    (v : Fin n) :
    (deg (leave G {t}) v : ℝ) = deg G v - if v ∈ t then 2 else 0 := by
  rw [deg_leave_eq, lostNbr_of_mem_triangles ht]; split_ifs <;> simp

/-- Deleting the edges of `t` lowers the codegree of `u, v` by `|lost G t u v|`. -/
theorem codeg_leave (G : SimpleGraph (Fin n)) (t : Finset (Fin n)) (u v : Fin n) :
    (codeg (leave G {t}) u v : ℝ) = codeg G u v - (lost G t u v).card := by
  classical
  rw [codeg_def, codeg_def, eq_sub_iff_add_eq]
  norm_cast
  rw [← card_filter_add_card_filter_not
    (s := univ.filter (fun x => G.Adj u x ∧ G.Adj v x))
    (p := fun x => (u ∈ t ∧ x ∈ t) ∨ (v ∈ t ∧ x ∈ t)), add_comm]
  congr 1
  congr 1; ext w; simp only [mem_filter, mem_univ, true_and, leave_adj]; tauto

theorem card_lost_le (G : SimpleGraph (Fin n)) (t : Finset (Fin n)) (u v : Fin n) :
    (lost G t u v).card ≤ t.card := by
  apply card_le_card
  intro x hx
  simp only [lost, mem_filter, mem_univ, true_and] at hx
  rcases hx.2 with h | h
  · exact h.2
  · exact h.2

/-! ## Triangles through an edge -/

/-- An edge `ab` lies in exactly `codeg G a b` triangles. -/
theorem card_triangles_through_edge {G : SimpleGraph (Fin n)} {a b : Fin n} (hab : G.Adj a b) :
    ((triangles G).filter (fun t => a ∈ t ∧ b ∈ t)).card = codeg G a b := by
  classical
  rw [codeg_def]
  symm
  apply card_bij (fun c _ => ({a, b, c} : Finset (Fin n)))
  · intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc
    simp only [mem_filter, mem_insert, mem_singleton, true_or, or_true, and_true]
    rw [mem_triangles, SimpleGraph.is3Clique_triple_iff]
    exact ⟨hab, hc.1, hc.2⟩
  · intro c hc c' hc' h
    simp only [mem_filter, mem_univ, true_and] at hc hc'
    have : c ∈ ({a, b, c'} : Finset (Fin n)) := by rw [← h]; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with h1 | h1 | h1
    · exact absurd h1.symm (G.ne_of_adj hc.1)
    · exact absurd h1.symm (G.ne_of_adj hc.2)
    · exact h1
  · intro t ht
    simp only [mem_filter] at ht
    obtain ⟨htri, ha, hb⟩ := ht
    have hcard := card_of_mem_triangles htri
    have hsub : ({a, b} : Finset (Fin n)) ⊆ t := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hab' : ({a, b} : Finset (Fin n)).card = 2 := card_pair (G.ne_of_adj hab)
    have : 0 < (t \ {a, b}).card := by rw [card_sdiff_of_subset hsub]; omega
    obtain ⟨c, hc⟩ := card_pos.1 this
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hc
    obtain ⟨hct, hca, hcb⟩ := hc
    refine ⟨c, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      exact ⟨adj_of_mem_triangles htri ha hct (Ne.symm hca),
        adj_of_mem_triangles htri hb hct (Ne.symm hcb)⟩
    · apply eq_of_subset_of_card_le
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [hcard, card_eq_three.2 ⟨a, b, c, G.ne_of_adj hab, Ne.symm hca, Ne.symm hcb, rfl⟩]

open Classical in
theorem card_triangles_through_pair (G : SimpleGraph (Fin n)) {a b : Fin n} (hab : a ≠ b) :
    ((triangles G).filter (fun t => a ∈ t ∧ b ∈ t)).card =
      if G.Adj a b then codeg G a b else 0 := by
  split_ifs with h
  · exact card_triangles_through_edge h
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro t ht ⟨ha, hb⟩
    exact h (adj_of_mem_triangles ht ha hb hab)

open Classical in
/-- `2 · #(triangles containing v) = ∑_{w ~ v} codeg G v w`. -/
theorem two_mul_triangles_at (G : SimpleGraph (Fin n)) (v : Fin n) :
    ∑ t ∈ triangles G, (if v ∈ t then 2 else 0 : ℕ) =
      ∑ w, (if G.Adj v w then codeg G v w else 0) := by
  have h1 : ∀ t ∈ triangles G, (if v ∈ t then 2 else 0 : ℕ) =
      ∑ w, (if v ∈ t ∧ w ∈ t ∧ w ≠ v then 1 else 0) := by
    intro t ht
    rw [sum_boole]
    split_ifs with hv
    · have : univ.filter (fun w => v ∈ t ∧ w ∈ t ∧ w ≠ v) = t.erase v := by
        ext w; simp [hv, and_comm]
      rw [Nat.cast_id, this, card_erase_of_mem hv, card_of_mem_triangles ht]
    · simp [hv]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_boole, Nat.cast_id]
  by_cases hwv : w = v
  · subst hwv; simp
  · rw [← card_triangles_through_pair G (Ne.symm hwv)]
    congr 1; ext t; simp [hwv]

open Classical in
/-- `6 T = ∑_v ∑_{w ~ v} codeg G v w`. -/
theorem six_mul_card_triangles (G : SimpleGraph (Fin n)) :
    6 * (triangles G).card = ∑ v, ∑ w, (if G.Adj v w then codeg G v w else 0) := by
  simp_rw [← two_mul_triangles_at]
  rw [sum_comm]
  rw [card_eq_sum_ones, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul, card_of_mem_triangles ht]
  norm_num

open Classical in
/-- The number of triangles destroying the common neighbour `x` of `u, v`. -/
noncomputable def hit (G : SimpleGraph (Fin n)) (u v x : Fin n) : ℕ :=
  ((triangles G).filter (fun t => (u ∈ t ∧ x ∈ t) ∨ (v ∈ t ∧ x ∈ t))).card

open Classical in
/-- Total number of (triangle, lost common neighbour) incidences. -/
theorem sum_card_lost (G : SimpleGraph (Fin n)) (u v : Fin n) :
    ∑ t ∈ triangles G, (lost G t u v).card =
      ∑ x ∈ univ.filter (fun x => G.Adj u x ∧ G.Adj v x), hit G u v x := by
  simp only [lost, hit, card_filter]
  rw [sum_comm]

theorem hit_le (G : SimpleGraph (Fin n)) {u v x : Fin n} (hux : G.Adj u x) (hvx : G.Adj v x) :
    hit G u v x ≤ codeg G u x + codeg G v x := by
  classical
  unfold hit
  rw [filter_or, ← card_triangles_through_edge hux, ← card_triangles_through_edge hvx]
  convert card_union_le _ _

theorem le_hit_add_one (G : SimpleGraph (Fin n)) {u v x : Fin n} (huv : u ≠ v)
    (hux : G.Adj u x) (hvx : G.Adj v x) :
    codeg G u x + codeg G v x ≤ hit G u v x + 1 := by
  classical
  unfold hit
  rw [filter_or, ← card_triangles_through_edge hux, ← card_triangles_through_edge hvx]
  have h1 := card_union_add_card_inter ((triangles G).filter (fun t => u ∈ t ∧ x ∈ t))
    ((triangles G).filter (fun t => v ∈ t ∧ x ∈ t))
  have h2 : (((triangles G).filter (fun t => u ∈ t ∧ x ∈ t)) ∩
      ((triangles G).filter (fun t => v ∈ t ∧ x ∈ t))).card ≤ 1 := by
    rw [card_le_one]
    have key : ∀ t ∈ ((triangles G).filter (fun t => u ∈ t ∧ x ∈ t)) ∩
        ((triangles G).filter (fun t => v ∈ t ∧ x ∈ t)), t = {u, v, x} := by
      intro t ht
      simp only [mem_inter, mem_filter] at ht
      symm
      apply eq_of_subset_of_card_le
      · intro y hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact ht.1.2.1
        · exact ht.2.2.1
        · exact ht.1.2.2
      · rw [card_of_mem_triangles ht.1.1,
          card_eq_three.2 ⟨u, v, x, huv, G.ne_of_adj hux, G.ne_of_adj hvx, rfl⟩]
    intro a ha b hb
    rw [key a ha, key b hb]
  have h3 : (triangles G).filter (fun t => (u ∈ t ∧ x ∈ t) ∨ (v ∈ t ∧ x ∈ t)) =
      (triangles G).filter (fun t => u ∈ t ∧ x ∈ t) ∪
        (triangles G).filter (fun t => v ∈ t ∧ x ∈ t) := filter_or _ _ _
  omega

end Removal

end Keevash
