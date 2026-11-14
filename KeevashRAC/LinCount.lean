/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Counting solutions of linear equations `c + ∑_{i ∈ S} yᵢ = v`

For a finite abelian group `F` and `y ∈ F^g`, a nonempty set `S` of coordinates gives exactly
`|F|^(g-1)` solutions of `c + ∑_{i ∈ S} yᵢ = v` (`card_sol_one`), and two different nonempty sets
`S ≠ S'` give at most `|F|^(g-2)` common solutions (`card_sol_two_le`).
-/

@[expose] public section

namespace KeevashRAC

open Finset

variable {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F] {g : ℕ}

/-- The affine form `c + ∑_{i ∈ S} yᵢ`. -/
def aff (c : F) (S : Finset (Fin g)) (y : Fin g → F) : F := c + ∑ i ∈ S, y i

theorem aff_update_of_mem {c : F} {S : Finset (Fin g)} {i : Fin g} (hi : i ∈ S) (y : Fin g → F)
    (d : F) : aff c S (Function.update y i (y i + d)) = aff c S y + d := by
  unfold aff
  rw [← add_sum_erase S _ hi, ← add_sum_erase S _ hi, Function.update_self]
  have : ∑ x ∈ S.erase i, Function.update y i (y i + d) x = ∑ x ∈ S.erase i, y x :=
    sum_congr rfl fun x hx => Function.update_of_ne (ne_of_mem_erase hx) _ _
  rw [this]; abel

theorem aff_update_of_not_mem {c : F} {S : Finset (Fin g)} {i : Fin g} (hi : i ∉ S) (y : Fin g → F)
    (z : F) : aff c S (Function.update y i z) = aff c S y := by
  unfold aff
  congr 1
  exact sum_congr rfl fun x hx => Function.update_of_ne (fun h => hi (by rw [← h]; exact hx)) _ _

/-- All fibres of a nonconstant affine form have the same size. -/
theorem card_fiber_eq {c : F} {S : Finset (Fin g)} (hS : S.Nonempty) (v v' : F) :
    (univ.filter fun y : Fin g → F => aff c S y = v).card =
      (univ.filter fun y : Fin g → F => aff c S y = v').card := by
  obtain ⟨i, hi⟩ := hS
  refine card_bij (fun y _ => Function.update y i (y i + (v' - v))) ?_ ?_ ?_
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    rw [aff_update_of_mem hi, hy]; abel
  · intro y _ y' _ h
    have := congrFun h i
    simp only [Function.update_self, add_left_inj] at this
    funext j
    by_cases hj : j = i
    · subst hj; exact this
    · have := congrFun h j
      rwa [Function.update_of_ne hj, Function.update_of_ne hj] at this
  · intro y hy
    refine ⟨Function.update y i (y i - (v' - v)), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hy ⊢
      rw [sub_eq_add_neg, aff_update_of_mem hi, hy]; abel
    · funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]

/-- **One equation.** -/
theorem card_sol_one {c : F} {S : Finset (Fin g)} (hS : S.Nonempty) (v : F) :
    (univ.filter fun y : Fin g → F => aff c S y = v).card = Fintype.card F ^ (g - 1) := by
  have htot : ∑ v' : F, (univ.filter fun y : Fin g → F => aff c S y = v').card =
      Fintype.card F ^ g := by
    rw [← card_eq_sum_card_fiberwise (f := aff c S) (t := univ) (fun _ _ => mem_univ _)]
    simp [Fintype.card_fun]
  simp_rw [card_fiber_eq hS _ v, sum_const, card_univ, smul_eq_mul] at htot
  have hg : 1 ≤ g := by
    obtain ⟨i, _⟩ := hS
    exact Fin.pos i
  have hF : 0 < Fintype.card F := Fintype.card_pos
  have hp : Fintype.card F ^ g = Fintype.card F * Fintype.card F ^ (g - 1) := by
    rw [← pow_succ']; congr 1; omega
  exact Nat.eq_of_mul_eq_mul_left hF (htot.trans hp)

/-- Solutions of one equation are at most `|F|^(g-1)` also for a constant form when the constant
is wrong, and `|F|^g` in general. -/
theorem card_sol_le_pow (c : F) (S : Finset (Fin g)) (v : F) :
    (univ.filter fun y : Fin g → F => aff c S y = v).card ≤ Fintype.card F ^ g := by
  calc _ ≤ (univ : Finset (Fin g → F)).card := card_le_card (filter_subset _ _)
    _ = _ := by simp [Fintype.card_fun]

/-- Injectivity from forgetting two coordinates. -/
theorem card_le_of_two_det {P : (Fin g → F) → Prop} [DecidablePred P] {i j : Fin g} (hij : i ≠ j)
    (hdet : ∀ y y', P y → P y' → (∀ l, l ≠ i → l ≠ j → y l = y' l) → y = y') :
    (univ.filter P).card ≤ Fintype.card F ^ (g - 2) := by
  classical
  let R := {l : Fin g // l ≠ i ∧ l ≠ j}
  have hR : Fintype.card R = g - 2 := by
    have : Fintype.card R = (univ.filter fun l : Fin g => l ≠ i ∧ l ≠ j).card :=
      Fintype.card_subtype _
    rw [this]
    have h2 : (univ.filter fun l : Fin g => l ≠ i ∧ l ≠ j) = (univ.erase i).erase j := by
      ext l; simp only [mem_filter, mem_univ, true_and, mem_erase]; tauto
    rw [h2, card_erase_of_mem (mem_erase.2 ⟨hij.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
    omega
  calc (univ.filter P).card ≤ (univ : Finset (R → F)).card := by
        refine card_le_card_of_injOn (fun y l => y l.1) (fun _ _ => mem_univ _) ?_
        intro y hy y' hy' h
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy hy'
        exact hdet y y' hy hy' fun l hli hlj => congrFun h ⟨l, hli, hlj⟩
    _ = Fintype.card F ^ (g - 2) := by simp [Fintype.card_fun, hR]

theorem sum_erase_eq {S : Finset (Fin g)} {i : Fin g} (hi : i ∈ S) (y : Fin g → F) :
    ∑ l ∈ S, y l = y i + ∑ l ∈ S.erase i, y l := (add_sum_erase S _ hi).symm

/-- Equality of two solutions given all coordinates but `i ∈ S`. -/
theorem eq_of_aff_eq {c : F} {S : Finset (Fin g)} {i : Fin g} (hi : i ∈ S) {y y' : Fin g → F}
    (h : aff c S y = aff c S y') (hoth : ∀ l ∈ S, l ≠ i → y l = y' l) : y i = y' i := by
  unfold aff at h
  rw [sum_erase_eq hi y, sum_erase_eq hi y'] at h
  have : ∑ l ∈ S.erase i, y l = ∑ l ∈ S.erase i, y' l :=
    sum_congr rfl fun l hl => hoth l (mem_of_mem_erase hl) (ne_of_mem_erase hl)
  rw [this] at h
  have := add_right_cancel (add_left_cancel h)
  exact this

/-- **Two equations** with different nonempty supports. -/
theorem card_sol_two_le {c c' : F} {S S' : Finset (Fin g)} (hS : S.Nonempty) (hS' : S'.Nonempty)
    (hne : S ≠ S') (v v' : F) :
    (univ.filter fun y : Fin g → F => aff c S y = v ∧ aff c' S' y = v').card ≤
      Fintype.card F ^ (g - 2) := by
  -- wlog there is `i ∈ S \ S'`
  have key : ∀ {c c' : F} {S S' : Finset (Fin g)} (i : Fin g), i ∈ S → i ∉ S' → S'.Nonempty →
      ∀ v v' : F, (univ.filter fun y : Fin g → F => aff c S y = v ∧ aff c' S' y = v').card ≤
        Fintype.card F ^ (g - 2) := by
    intro c c' S S' i hi hi' hS' v v'
    obtain ⟨j, hj⟩ := hS'
    have hij : i ≠ j := fun h => hi' (h ▸ hj)
    refine card_le_of_two_det hij fun y y' hy hy' hrest => ?_
    have hyj : y j = y' j := by
      refine eq_of_aff_eq hj (hy.2.trans hy'.2.symm) fun l hl hlj => ?_
      exact hrest l (fun h => hi' (h ▸ hl)) hlj
    have hyi : y i = y' i := by
      refine eq_of_aff_eq hi (hy.1.trans hy'.1.symm) fun l _ hli => ?_
      by_cases hlj : l = j
      · exact hlj ▸ hyj
      · exact hrest l hli hlj
    funext l
    by_cases hli : l = i
    · exact hli ▸ hyi
    by_cases hlj : l = j
    · exact hlj ▸ hyj
    exact hrest l hli hlj
  by_cases h : S ⊆ S'
  · have : ¬ S' ⊆ S := fun h' => hne (Subset.antisymm h h')
    obtain ⟨i, hi', hi⟩ := not_subset.1 this
    have := key (c := c') (c' := c) (S := S') (S' := S) i hi' hi hS v' v
    calc _ = (univ.filter fun y : Fin g → F => aff c' S' y = v' ∧ aff c S y = v).card := by
          congr 1; ext y; simp [and_comm]
      _ ≤ _ := this
  · obtain ⟨i, hi, hi'⟩ := not_subset.1 h
    exact key i hi hi' hS' v v'

end KeevashRAC
