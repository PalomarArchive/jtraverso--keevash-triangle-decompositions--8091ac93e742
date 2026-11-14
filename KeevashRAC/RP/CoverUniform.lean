/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.CoverDefs

/-! # The first available element in a uniformly random order is uniform

For a nonempty `A ⊆ Fin n` and `z ∈ A`, exactly `n! / |A|` permutations `σ` have `z` as the
first element of `A` in the order `σ` (`card_pickFirst_eq`): composing with the transposition
`(z z')` exchanges the permutations picking `z` and those picking `z'`.  Hence `pickFirst A σ`
is a uniformly random element of `A` when `σ` is a uniformly random permutation, which is how
we encode "chosen uniformly at random from all available triangles".
-/

@[expose] public section

namespace Keevash

namespace CoverStep

open Finset Equiv

variable {n : ℕ}

theorem pickFirst_eq_some_iff {A : Finset (Fin n)} {σ : Perm (Fin n)} {z : Fin n} :
    pickFirst A σ = some z ↔ z ∈ A ∧ ∀ y ∈ A, σ z ≤ σ y := by
  unfold pickFirst
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      have hm := min'_mem (A.map σ.toEmbedding) (h.map)
      rw [mem_map] at hm
      obtain ⟨a, ha, hae⟩ := hm
      simp only [Equiv.toEmbedding_apply] at hae
      refine ⟨by rw [← hae]; simpa using ha, fun y hy => ?_⟩
      simp only [Equiv.apply_symm_apply]
      exact min'_le _ _ (mem_map_of_mem _ hy)
    · rintro ⟨hz, hmin⟩
      apply σ.injective
      simp only [Equiv.apply_symm_apply]
      apply le_antisymm
      · exact min'_le _ _ (mem_map_of_mem σ.toEmbedding hz)
      · apply le_min'
        intro b hb
        rw [mem_map] at hb
        obtain ⟨a, ha, rfl⟩ := hb
        exact hmin a ha
  · simp only [false_iff, not_and, not_forall]
    intro hz
    exact absurd ⟨z, hz⟩ h

theorem pickFirst_mem {A : Finset (Fin n)} {σ : Perm (Fin n)} {z : Fin n}
    (h : pickFirst A σ = some z) : z ∈ A :=
  (pickFirst_eq_some_iff.1 h).1

theorem pickFirst_eq_none_iff {A : Finset (Fin n)} {σ : Perm (Fin n)} :
    pickFirst A σ = none ↔ ¬ A.Nonempty := by
  unfold pickFirst
  split_ifs with h <;> simp [h]

theorem pickFirst_isSome {A : Finset (Fin n)} (hA : A.Nonempty) (σ : Perm (Fin n)) :
    ∃ z, pickFirst A σ = some z := by
  unfold pickFirst
  simp [hA]

/-- Transposing two elements of `A` exchanges the permutations picking them. -/
theorem pickFirst_mul_swap {A : Finset (Fin n)} {z z' : Fin n} (hz : z ∈ A) (hz' : z' ∈ A)
    (σ : Perm (Fin n)) : pickFirst A (σ * swap z z') = some z' ↔ pickFirst A σ = some z := by
  rw [pickFirst_eq_some_iff, pickFirst_eq_some_iff]
  simp only [Perm.mul_apply, swap_apply_right]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨hz, fun y hy => ?_⟩
    have := h (swap z z' y) (by
      rcases eq_or_ne y z with rfl | h1
      · simpa using hz'
      rcases eq_or_ne y z' with rfl | h2
      · simpa using hz
      rwa [swap_apply_of_ne_of_ne h1 h2])
    simpa using this
  · rintro ⟨-, h⟩
    refine ⟨hz', fun y hy => h _ ?_⟩
    rcases eq_or_ne y z with rfl | h1
    · simpa using hz'
    rcases eq_or_ne y z' with rfl | h2
    · simpa using hz
    rwa [swap_apply_of_ne_of_ne h1 h2]

theorem card_pickFirst_eq_card {A : Finset (Fin n)} {z z' : Fin n} (hz : z ∈ A) (hz' : z' ∈ A) :
    (univ.filter fun σ : Perm (Fin n) => pickFirst A σ = some z).card =
      (univ.filter fun σ : Perm (Fin n) => pickFirst A σ = some z').card := by
  refine card_bij (fun σ _ => σ * swap z z') (fun σ hσ => ?_) (fun σ _ τ _ h => ?_)
    (fun τ hτ => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    exact (pickFirst_mul_swap hz hz' σ).2 hσ
  · exact mul_right_cancel h
  · refine ⟨τ * swap z z', ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hτ ⊢
      rw [← pickFirst_mul_swap hz hz', mul_assoc, swap_mul_self, mul_one]
      exact hτ
    · rw [mul_assoc, swap_mul_self, mul_one]

/-- **Uniformity**: exactly `n! / |A|` permutations pick a given `z ∈ A`. -/
theorem card_pickFirst_mul {A : Finset (Fin n)} {z : Fin n} (hz : z ∈ A) :
    (univ.filter fun σ : Perm (Fin n) => pickFirst A σ = some z).card * A.card =
      Nat.factorial n := by
  have hA : A.Nonempty := ⟨z, hz⟩
  have hsum : ∑ y ∈ A, (univ.filter fun σ : Perm (Fin n) => pickFirst A σ = some y).card =
      Nat.factorial n := by
    rw [← card_biUnion]
    · have hfac : Nat.factorial n = (univ : Finset (Perm (Fin n))).card := by
        rw [card_univ, Fintype.card_perm, Fintype.card_fin]
      rw [hfac]
      congr 1
      ext σ
      simp only [mem_biUnion, mem_filter, mem_univ, true_and, iff_true]
      obtain ⟨y, hy⟩ := pickFirst_isSome hA σ
      exact ⟨y, pickFirst_mem hy, hy⟩
    · intro y _ y' _ hyy'
      rw [Function.onFun, disjoint_left]
      intro σ h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact hyy' (Option.some.inj (h1.symm.trans h2))
  rw [← hsum, sum_congr rfl fun y hy => card_pickFirst_eq_card hy hz, sum_const, smul_eq_mul,
    mul_comm]

theorem card_pickFirst_eq {A : Finset (Fin n)} {z : Fin n} (hz : z ∈ A) :
    ((univ.filter fun σ : Perm (Fin n) => pickFirst A σ = some z).card : ℝ) =
      (Nat.factorial n : ℝ) / A.card := by
  have hA : (A.card : ℝ) ≠ 0 := by
    have := card_pos.2 ⟨z, hz⟩
    positivity
  rw [eq_div_iff hA]
  exact_mod_cast card_pickFirst_mul hz

theorem card_pickFirst_eq_zero {A : Finset (Fin n)} {z : Fin n} (hz : z ∉ A) :
    (univ.filter fun σ : Perm (Fin n) => pickFirst A σ = some z).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  exact fun σ _ h => hz (pickFirst_mem h)

end CoverStep

end Keevash
