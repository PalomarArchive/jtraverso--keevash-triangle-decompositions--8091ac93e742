/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.CoverUniform

/-! # Uniform choices from a random permutation of an arbitrary finite type

This generalises `CoverUniform.lean` (where the configurations are vertices `Fin n`) to an
arbitrary finite type `β` of configurations (for the Octahedral Elimination Algorithm, `β` is the
type `Fin 3 → Fin n` of triples of vertices).

`pick A σ` is the first element of `A` in the random order `σ` (the order on `β` is transported
from `Fin (card β)` by `Fintype.equivFin`).  For nonempty `A`, exactly `|Perm β| / |A|`
permutations pick a given `z ∈ A` (`card_pick_mul`), so `pick A σ` is uniform on `A` when `σ` is a
uniformly random permutation; consequently the expectation of `g (pick A σ)` is the average of `g`
over `A` (`sum_unif_pick`).
-/

@[expose] public section

namespace Keevash

namespace Octa

open Finset Equiv Pseudorandom

variable {β : Type*} [Fintype β]

/-- The order key of `β`. -/
noncomputable def key (b : β) : Fin (Fintype.card β) := Fintype.equivFin β b

theorem key_injective : Function.Injective (key : β → Fin (Fintype.card β)) :=
  (Fintype.equivFin β).injective

/-- The first element of `A` in the random order `σ`, or `none` if `A` is empty. -/
noncomputable def pick (A : Finset β) (σ : Perm β) : Option β :=
  if h : A.Nonempty then
    some (σ.symm ((Fintype.equivFin β).symm
      ((A.image fun a => key (σ a)).min' (h.image _))))
  else none

theorem pick_eq_some_iff {A : Finset β} {σ : Perm β} {z : β} :
    pick A σ = some z ↔ z ∈ A ∧ ∀ y ∈ A, key (σ z) ≤ key (σ y) := by
  unfold pick
  split_ifs with h
  · simp only [Option.some.injEq]
    have hm := min'_mem (A.image fun a => key (σ a)) (h.image _)
    obtain ⟨a, ha, hae⟩ := mem_image.1 hm
    have hkey : ∀ b : β, (Fintype.equivFin β).symm (key b) = b := fun b => by
      simp [key]
    constructor
    · rintro rfl
      rw [← hae, hkey, Equiv.symm_apply_apply]
      refine ⟨ha, fun y hy => ?_⟩
      rw [hae]
      exact min'_le _ _ (mem_image_of_mem _ hy)
    · rintro ⟨hz, hmin⟩
      apply σ.injective
      rw [Equiv.apply_symm_apply]
      apply key_injective
      rw [key, Equiv.apply_symm_apply]
      apply le_antisymm
      · exact min'_le _ _ (mem_image_of_mem (fun a => key (σ a)) hz)
      · apply le_min'
        intro b hb
        obtain ⟨c, hc, rfl⟩ := mem_image.1 hb
        exact hmin c hc
  · simp only [false_iff, not_and, not_forall]
    intro hz
    exact absurd ⟨z, hz⟩ h

theorem pick_mem {A : Finset β} {σ : Perm β} {z : β} (h : pick A σ = some z) : z ∈ A :=
  (pick_eq_some_iff.1 h).1

theorem pick_eq_none_iff {A : Finset β} {σ : Perm β} : pick A σ = none ↔ ¬ A.Nonempty := by
  unfold pick
  split_ifs with h <;> simp [h]

theorem pick_isSome {A : Finset β} (hA : A.Nonempty) (σ : Perm β) : ∃ z, pick A σ = some z := by
  unfold pick
  simp [hA]

variable [DecidableEq β]

/-- Transposing two elements of `A` exchanges the permutations picking them. -/
theorem pick_mul_swap {A : Finset β} {z z' : β} (hz : z ∈ A) (hz' : z' ∈ A) (σ : Perm β) :
    pick A (σ * swap z z') = some z' ↔ pick A σ = some z := by
  rw [pick_eq_some_iff, pick_eq_some_iff]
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

theorem card_pick_eq_card {A : Finset β} {z z' : β} (hz : z ∈ A) (hz' : z' ∈ A) :
    (univ.filter fun σ : Perm β => pick A σ = some z).card =
      (univ.filter fun σ : Perm β => pick A σ = some z').card := by
  refine card_bij (fun σ _ => σ * swap z z') (fun σ hσ => ?_) (fun σ _ τ _ h => ?_)
    (fun τ hτ => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    exact (pick_mul_swap hz hz' σ).2 hσ
  · exact mul_right_cancel h
  · refine ⟨τ * swap z z', ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hτ ⊢
      rw [← pick_mul_swap hz hz', mul_assoc, swap_mul_self, mul_one]
      exact hτ
    · rw [mul_assoc, swap_mul_self, mul_one]

/-- **Uniformity**: exactly `|Perm β| / |A|` permutations pick a given `z ∈ A`. -/
theorem card_pick_mul {A : Finset β} {z : β} (hz : z ∈ A) :
    (univ.filter fun σ : Perm β => pick A σ = some z).card * A.card =
      Fintype.card (Perm β) := by
  have hA : A.Nonempty := ⟨z, hz⟩
  have hsum : ∑ y ∈ A, (univ.filter fun σ : Perm β => pick A σ = some y).card =
      Fintype.card (Perm β) := by
    rw [← card_biUnion, ← card_univ]
    · congr 1
      ext σ
      simp only [mem_biUnion, mem_filter, mem_univ, true_and, iff_true]
      obtain ⟨y, hy⟩ := pick_isSome hA σ
      exact ⟨y, pick_mem hy, hy⟩
    · intro y _ y' _ hyy'
      rw [Function.onFun, disjoint_left]
      intro σ h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact hyy' (Option.some.inj (h1.symm.trans h2))
  rw [← hsum, sum_congr rfl fun y hy => card_pick_eq_card hy hz, sum_const, smul_eq_mul,
    mul_comm]

theorem card_pick_eq {A : Finset β} {z : β} (hz : z ∈ A) :
    ((univ.filter fun σ : Perm β => pick A σ = some z).card : ℝ) =
      (Fintype.card (Perm β) : ℝ) / A.card := by
  have hA : (A.card : ℝ) ≠ 0 := by
    have := card_pos.2 ⟨z, hz⟩
    positivity
  rw [eq_div_iff hA]
  exact_mod_cast card_pick_mul hz

/-- The uniform distribution on permutations of `β`, at each of `m` steps. -/
noncomputable def unifP (m : ℕ) (β : Type*) [Fintype β] [DecidableEq β] :
    Fin m → Perm β → ℝ :=
  fun _ _ => 1 / (Fintype.card (Perm β) : ℝ)

theorem unifP_isPMF (m : ℕ) : IsPMF (unifP m β) := by
  refine ⟨fun _ _ => by unfold unifP; positivity, fun _ => ?_⟩
  have : (0 : ℝ) < Fintype.card (Perm β) := by exact_mod_cast Fintype.card_pos
  simp only [unifP, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- **Expectation of a function of a uniform choice**: averaging `g (pick A σ)` over uniformly
random permutations `σ` gives the average of `g` over `A`. -/
theorem sum_unif_pick {A : Finset β} (hA : A.Nonempty) (g : β → ℝ) :
    ∑ σ : Perm β, 1 / (Fintype.card (Perm β) : ℝ) * ((pick A σ).map g).getD 0 =
      (∑ z ∈ A, g z) / A.card := by
  have hN : (0 : ℝ) < Fintype.card (Perm β) := by exact_mod_cast Fintype.card_pos
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast card_pos.2 hA
  have hpt : ∀ σ : Perm β, ((pick A σ).map g).getD 0 =
      ∑ z ∈ A, (if pick A σ = some z then g z else 0) := by
    intro σ
    obtain ⟨y, hy⟩ := pick_isSome hA σ
    rw [hy]
    simp [pick_mem hy]
  simp_rw [hpt]
  rw [← mul_sum, sum_comm]
  have hz : ∀ z ∈ A, ∑ σ : Perm β, (if pick A σ = some z then g z else 0) =
      g z * ((Fintype.card (Perm β) : ℝ) / A.card) := by
    intro z hzA
    rw [← sum_filter, sum_const, nsmul_eq_mul, card_pick_eq hzA, mul_comm]
  rw [sum_congr rfl hz, ← sum_mul]
  field_simp

end Octa

end Keevash
