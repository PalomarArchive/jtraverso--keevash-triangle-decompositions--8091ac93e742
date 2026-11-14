/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.OctahedralRun

/-! # Counting configurations

* Fibre bounds for configurations `y : Fin 3 → Fin n`.
* `card_bad1_le`, `card_bad2_le`: the number of configurations with some new edge in a graph `X`
  of maximum degree `≤ dX` is at most `18 dX n²` (Phase I) and `14 dX n` (Phase II).
* `card_mem_cfg1_le`, `card_mem_cfg2_le`: at most `3 n²` (resp. `2 n`) configurations use a given
  vertex as a new vertex.
-/

@[expose] public section

namespace Keevash

namespace Octa

open Finset

variable {n : ℕ}

/-! ### Fibres -/

theorem fin3_cover : ∀ j m : Fin 3, m = j ∨ m = j + 1 ∨ m = j + 2 := by decide

theorem fin3_third : ∀ j j' m : Fin 3, j ≠ j' → m = j ∨ m = j' ∨ m = 3 - j - j' := by decide

theorem card_fiber1 (j : Fin 3) (w : Fin n) :
    (univ.filter fun y : Cfg n => y j = w).card ≤ n ^ 2 := by
  calc (univ.filter fun y : Cfg n => y j = w).card
      ≤ (univ : Finset (Fin n × Fin n)).card := by
        refine card_le_card_of_injOn (fun y => (y (j + 1), y (j + 2))) (fun _ _ => mem_univ _) ?_
        intro y hy y' hy' h
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy hy'
        simp only [Prod.mk.injEq] at h
        funext m
        rcases fin3_cover j m with rfl | rfl | rfl
        · rw [hy, hy']
        · exact h.1
        · exact h.2
    _ = n ^ 2 := by simp [sq]

theorem card_fiber2 {j j' : Fin 3} (hjj : j ≠ j') (w w' : Fin n) :
    (univ.filter fun y : Cfg n => y j = w ∧ y j' = w').card ≤ n := by
  calc (univ.filter fun y : Cfg n => y j = w ∧ y j' = w').card
      ≤ (univ : Finset (Fin n)).card := by
        refine card_le_card_of_injOn (fun y => y (3 - j - j')) (fun _ _ => mem_univ _) ?_
        intro y hy y' hy' h
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy hy'
        funext m
        rcases fin3_third j j' m hjj with rfl | rfl | rfl
        · rw [hy.1, hy'.1]
        · rw [hy.2, hy'.2]
        · exact h
    _ = n := by simp

/-- The Phase II configurations (`y 2 = y 0`) with prescribed `y j`, `j ∈ {0, 1}`. -/
theorem card_fiberC (j : Fin 3) (hj : j ≠ 2) (w : Fin n) :
    (univ.filter fun y : Cfg n => y 2 = y 0 ∧ y j = w).card ≤ n := by
  calc (univ.filter fun y : Cfg n => y 2 = y 0 ∧ y j = w).card
      ≤ (univ : Finset (Fin n)).card := by
        refine card_le_card_of_injOn (fun y => y (1 - j)) (fun _ _ => mem_univ _) ?_
        intro y hy y' hy' h
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy hy'
        have h01 : y 0 = y' 0 ∧ y 1 = y' 1 := by
          fin_cases j
          · exact ⟨hy.2.trans hy'.2.symm, h⟩
          · exact ⟨h, hy.2.trans hy'.2.symm⟩
          · exact absurd rfl hj
        funext m
        fin_cases m
        · exact h01.1
        · exact h01.2
        · simp only [Fin.reduceFinMk]; rw [hy.1, hy'.1]; exact h01.1
    _ = n := by simp

theorem card_fiberC2 (u w : Fin n) :
    (univ.filter fun y : Cfg n => y 2 = y 0 ∧ y 0 = u ∧ y 1 = w).card ≤ 1 := by
  rw [card_le_one]
  intro y hy y' hy'
  simp only [mem_filter, mem_univ, true_and] at hy hy'
  funext m
  fin_cases m
  · exact hy.2.1.trans hy'.2.1.symm
  · exact hy.2.2.trans hy'.2.2.symm
  · simp only [Fin.reduceFinMk]; rw [hy.1, hy'.1]; exact hy.2.1.trans hy'.2.1.symm

/-! ### Configurations with an edge in `X` -/

/-- Degree of `x` in an edge set. -/
abbrev degX (X : Finset (Sym2 (Fin n))) (x : Fin n) : ℕ := CoverStep.degIn X x

theorem card_bad_const (C : Finset (Cfg n)) (X : Finset (Sym2 (Fin n))) (c : Fin n) (j : Fin 3)
    {M : ℕ} (hM : ∀ w, (C.filter fun y => y j = w).card ≤ M) :
    (C.filter fun y => s(c, y j) ∈ X).card ≤ degX X c * M := by
  calc (C.filter fun y => s(c, y j) ∈ X).card
      ≤ ((univ.filter fun w => s(c, w) ∈ X).biUnion fun w => C.filter fun y => y j = w).card := by
        apply card_le_card
        intro y hy
        simp only [mem_filter] at hy
        simp only [mem_biUnion, mem_filter, mem_univ, true_and]
        exact ⟨y j, hy.2, hy.1, rfl⟩
    _ ≤ ∑ w ∈ univ.filter fun w => s(c, w) ∈ X, (C.filter fun y => y j = w).card := card_biUnion_le
    _ ≤ ∑ w ∈ univ.filter fun w => s(c, w) ∈ X, M := sum_le_sum fun w _ => hM w
    _ = degX X c * M := by simp [CoverStep.degIn]

theorem card_bad_proj (C : Finset (Cfg n)) (X : Finset (Sym2 (Fin n))) (j j' : Fin 3)
    {M dX : ℕ} (hM : ∀ u w, (C.filter fun y => y j = u ∧ y j' = w).card ≤ M)
    (hdX : ∀ u, degX X u ≤ dX) :
    (C.filter fun y => s(y j, y j') ∈ X).card ≤ n * dX * M := by
  calc (C.filter fun y => s(y j, y j') ∈ X).card
      ≤ (univ.biUnion fun u => (univ.filter fun w => s(u, w) ∈ X).biUnion fun w =>
          C.filter fun y => y j = u ∧ y j' = w).card := by
        apply card_le_card
        intro y hy
        simp only [mem_filter] at hy
        simp only [mem_biUnion, mem_filter, mem_univ, true_and]
        exact ⟨y j, y j', hy.2, hy.1, rfl, rfl⟩
    _ ≤ ∑ u, ((univ.filter fun w => s(u, w) ∈ X).biUnion fun w =>
          C.filter fun y => y j = u ∧ y j' = w).card := card_biUnion_le
    _ ≤ ∑ _u : Fin n, dX * M := by
        refine sum_le_sum fun u _ => card_biUnion_le.trans ?_
        calc ∑ w ∈ univ.filter fun w => s(u, w) ∈ X,
              (C.filter fun y => y j = u ∧ y j' = w).card
            ≤ ∑ w ∈ univ.filter fun w => s(u, w) ∈ X, M := sum_le_sum fun w _ => hM u w
          _ = degX X u * M := by simp [CoverStep.degIn]
          _ ≤ dX * M := Nat.mul_le_mul_right _ (hdX u)
    _ = n * dX * M := by simp [mul_assoc]

/-- The ordered pairs of positions in different parts, not both fixed. -/
def newPairs (F : Finset Pos) : Finset (Pos × Pos) :=
  univ.filter fun pq => pq.1.1 ≠ pq.2.1 ∧ ¬ (pq.1 ∈ F ∧ pq.2 ∈ F)

theorem card_newPairs1 : (newPairs fixed1).card = 18 := by decide

theorem card_newPairs2 : (newPairs fixed2).card = 14 := by decide

theorem exists_newPair {φ : Pos → Fin n} {F : Finset Pos} {X : Finset (Sym2 (Fin n))}
    (h : ∃ e ∈ newEdges φ F, e ∈ X) : ∃ pq ∈ newPairs F, s(φ pq.1, φ pq.2) ∈ X := by
  obtain ⟨e, he, hX⟩ := h
  obtain ⟨p, q, h1, h2, rfl⟩ := mem_newEdges_iff.1 he
  exact ⟨(p, q), mem_filter.2 ⟨mem_univ _, h1, h2⟩, hX⟩

theorem fin2_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

theorem card_filter_swap {α β : Type*} [DecidableEq β] (C : Finset α) (X : Finset (Sym2 β))
    (f g : α → β) :
    (C.filter fun y => s(f y, g y) ∈ X).card = (C.filter fun y => s(g y, f y) ∈ X).card := by
  congr 1
  exact filter_congr fun y _ => by rw [Sym2.eq_swap]

/-- **Phase I**: at most `18 dX n²` configurations have a new edge in `X`. -/
theorem card_bad1_le (a : Fin 3 → Fin n) (X : Finset (Sym2 (Fin n))) {dX : ℕ}
    (hdX : ∀ u, degX X u ≤ dX) :
    (univ.filter fun y : Cfg n => ∃ e ∈ newEdges (emb a y) fixed1, e ∈ X).card ≤
      18 * (dX * n ^ 2) := by
  calc (univ.filter fun y : Cfg n => ∃ e ∈ newEdges (emb a y) fixed1, e ∈ X).card
      ≤ ((newPairs fixed1).biUnion fun pq =>
          univ.filter fun y : Cfg n => s(emb a y pq.1, emb a y pq.2) ∈ X).card := by
        apply card_le_card
        intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy
        obtain ⟨pq, hpq, hX⟩ := exists_newPair hy
        exact mem_biUnion.2 ⟨pq, hpq, by simp [hX]⟩
    _ ≤ ∑ pq ∈ newPairs fixed1,
          (univ.filter fun y : Cfg n => s(emb a y pq.1, emb a y pq.2) ∈ X).card :=
        card_biUnion_le
    _ ≤ ∑ _pq ∈ newPairs fixed1, dX * n ^ 2 := by
        refine sum_le_sum fun ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ hpq => ?_
        simp only [newPairs, fixed1, mem_filter, mem_univ, true_and] at hpq
        rcases fin2_cases p2 with rfl | rfl <;> rcases fin2_cases q2 with rfl | rfl
        · exact absurd ⟨rfl, rfl⟩ hpq.2
        · simp only [emb_bot, emb_top]
          exact (card_bad_const univ X (a p1) q1 (fun w => card_fiber1 q1 w)).trans
            (Nat.mul_le_mul_right _ (hdX _))
        · simp only [emb_bot, emb_top]
          rw [card_filter_swap univ X (fun y : Cfg n => y p1) (fun _ => a q1)]
          exact (card_bad_const univ X (a q1) p1 (fun w => card_fiber1 p1 w)).trans
            (Nat.mul_le_mul_right _ (hdX _))
        · simp only [emb_top]
          refine (card_bad_proj univ X p1 q1 (M := n) (fun u w => ?_) hdX).trans
            (le_of_eq (by ring))
          simpa using card_fiber2 hpq.1 u w
    _ = 18 * (dX * n ^ 2) := by rw [sum_const, card_newPairs1, smul_eq_mul]

/-- **Phase II**: at most `14 dX n` configurations (with `y 2 = y 0`) have a new edge in `X`. -/
theorem card_bad2_le (b : Fin 3 → Fin n) (xn : Fin n) (X : Finset (Sym2 (Fin n))) {dX : ℕ}
    (hdX : ∀ u, degX X u ≤ dX) :
    (univ.filter fun y : Cfg n => y 2 = y 0 ∧
        ∃ e ∈ newEdges (emb b (top2 y xn)) fixed2, e ∈ X).card ≤ 14 * (dX * n) := by
  set C := univ.filter fun y : Cfg n => y 2 = y 0 with hC
  have hfC : ∀ j : Fin 3, j ≠ 2 → ∀ w, (C.filter fun y => y j = w).card ≤ n := by
    intro j hj w
    rw [hC, filter_filter]
    exact card_fiberC j hj w
  calc (univ.filter fun y : Cfg n => y 2 = y 0 ∧
        ∃ e ∈ newEdges (emb b (top2 y xn)) fixed2, e ∈ X).card
      ≤ ((newPairs fixed2).biUnion fun pq =>
          C.filter fun y => s(emb b (top2 y xn) pq.1, emb b (top2 y xn) pq.2) ∈ X).card := by
        apply card_le_card
        intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy
        obtain ⟨pq, hpq, hX⟩ := exists_newPair hy.2
        exact mem_biUnion.2 ⟨pq, hpq, by simp [hC, hy.1, hX]⟩
    _ ≤ ∑ pq ∈ newPairs fixed2,
          (C.filter fun y => s(emb b (top2 y xn) pq.1, emb b (top2 y xn) pq.2) ∈ X).card :=
        card_biUnion_le
    _ ≤ ∑ _pq ∈ newPairs fixed2, dX * n := by
        refine sum_le_sum fun ⟨p, q⟩ hpq => ?_
        simp only [newPairs, fixed2, mem_filter, mem_univ, true_and] at hpq
        have hfix : ∀ p : Pos, (p.2 = 0 ∨ p.1 = 2) →
            ∃ c, (fun y : Cfg n => emb b (top2 y xn) p) = fun _ => c := by
          rintro ⟨j, i⟩ (h | h)
          · simp only at h
            subst h
            exact ⟨b j, funext fun y => by simp⟩
          · simp only at h
            subst h
            rcases fin2_cases i with rfl | rfl
            · exact ⟨b 2, funext fun y => by simp⟩
            · exact ⟨xn, funext fun y => by simp [top2]⟩
        have hnf : ∀ p : Pos, ¬ (p.2 = 0 ∨ p.1 = 2) → p.1 ≠ 2 ∧
            (fun y : Cfg n => emb b (top2 y xn) p) = fun y => y p.1 := by
          rintro ⟨j, i⟩ h
          simp only [not_or] at h
          rcases fin2_cases i with rfl | rfl
          · exact absurd rfl h.1
          · exact ⟨h.2, funext fun y => by simp [top2, h.2]⟩
        by_cases hpf : p.2 = 0 ∨ p.1 = 2
        · have hqf : ¬ (q.2 = 0 ∨ q.1 = 2) := fun h => hpq.2 ⟨hpf, h⟩
          obtain ⟨hq2, hqv⟩ := hnf q hqf
          obtain ⟨c, hc⟩ := hfix p hpf
          change (C.filter fun y => s((fun y : Cfg n => emb b (top2 y xn) p) y,
            (fun y : Cfg n => emb b (top2 y xn) q) y) ∈ X).card ≤ dX * n
          rw [hc, hqv]
          exact (card_bad_const C X c q.1 (hfC q.1 hq2)).trans (Nat.mul_le_mul_right _ (hdX _))
        · obtain ⟨hp2, hpv⟩ := hnf p hpf
          change (C.filter fun y => s((fun y : Cfg n => emb b (top2 y xn) p) y,
            (fun y : Cfg n => emb b (top2 y xn) q) y) ∈ X).card ≤ dX * n
          by_cases hqf : q.2 = 0 ∨ q.1 = 2
          · obtain ⟨c, hc⟩ := hfix q hqf
            rw [hc, hpv, card_filter_swap C X (fun y : Cfg n => y p.1) (fun _ => c)]
            exact (card_bad_const C X c p.1 (hfC p.1 hp2)).trans
              (Nat.mul_le_mul_right _ (hdX _))
          · obtain ⟨hq2, hqv⟩ := hnf q hqf
            rw [hpv, hqv]
            refine (card_bad_proj C X p.1 q.1 (M := 1) (fun u w => ?_) hdX).trans
              (le_of_eq (by ring))
            rw [hC, filter_filter]
            rcases fin3_pair p.1 q.1 hp2 hq2 hpq.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]; exact card_fiberC2 u w
            · rw [h1, h2]
              calc (univ.filter fun y : Cfg n => y 2 = y 0 ∧ y 1 = u ∧ y 0 = w).card
                  = (univ.filter fun y : Cfg n => y 2 = y 0 ∧ y 0 = w ∧ y 1 = u).card := by
                    congr 1; ext y; simp only [mem_filter]; tauto
                _ ≤ 1 := card_fiberC2 w u
    _ = 14 * (dX * n) := by rw [sum_const, card_newPairs2, smul_eq_mul]

/-! ### Configurations using a given vertex -/

theorem card_mem_cfg1_le (A : Finset (Cfg n)) (v : Fin n) :
    (A.filter fun y => v = y 0 ∨ v = y 1 ∨ v = y 2).card ≤ 3 * n ^ 2 := by
  calc (A.filter fun y => v = y 0 ∨ v = y 1 ∨ v = y 2).card
      ≤ ((univ.filter fun y : Cfg n => y 0 = v) ∪ (univ.filter fun y : Cfg n => y 1 = v) ∪
          (univ.filter fun y : Cfg n => y 2 = v)).card := by
        apply card_le_card
        intro y hy
        simp only [mem_filter] at hy
        simp only [mem_union, mem_filter, mem_univ, true_and]
        rcases hy.2 with h | h | h
        · exact Or.inl (Or.inl h.symm)
        · exact Or.inl (Or.inr h.symm)
        · exact Or.inr h.symm
    _ ≤ n ^ 2 + n ^ 2 + n ^ 2 := by
        refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
          (Nat.add_le_add (card_fiber1 _ _) (card_fiber1 _ _))) (card_fiber1 _ _))
    _ = 3 * n ^ 2 := by ring

theorem card_mem_cfg2_le (A : Finset (Cfg n)) (hA : ∀ y ∈ A, y 2 = y 0) (v : Fin n) :
    (A.filter fun y => v = y 0 ∨ v = y 1).card ≤ 2 * n := by
  calc (A.filter fun y => v = y 0 ∨ v = y 1).card
      ≤ ((univ.filter fun y : Cfg n => y 2 = y 0 ∧ y 0 = v) ∪
          (univ.filter fun y : Cfg n => y 2 = y 0 ∧ y 1 = v)).card := by
        apply card_le_card
        intro y hy
        simp only [mem_filter] at hy
        simp only [mem_union, mem_filter, mem_univ, true_and]
        rcases hy.2 with h | h
        · exact Or.inl ⟨hA y hy.1, h.symm⟩
        · exact Or.inr ⟨hA y hy.1, h.symm⟩
    _ ≤ n + n := (card_union_le _ _).trans
        (Nat.add_le_add (card_fiberC 0 (by decide) v) (card_fiberC 1 (by decide) v))
    _ = 2 * n := by ring

end Octa

end Keevash
