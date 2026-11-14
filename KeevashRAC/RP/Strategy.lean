/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Strategy 2.2: assembling the triangle decomposition

Families of triangles are finite sets `M : Finset (Finset V)`; `cover M e` is the number of
members of `M` containing the edge `e`.  A family `M` is a triangle decomposition of a graph
`G` (a set of `2`-subsets) exactly when `cover M e = 1` for `e ∈ G` and `0` for the other
`2`-subsets `e`.

`strategy_assembly` is the deterministic final step of Strategy 2.2: given the template `T`
(a decomposition of `G*`), the nibble `N` (edge-disjoint triangles of `G \ G*` with leave `L`)
and the families `M₁, …, M₄` produced by Completion (with `(L, ⋃M₂)` a partition of `⋃M₁`,
`⋃M₃ = ⋃M₄`, `M₃ ⊆ T`, `M₂ ⊆ M₄`), the family `N ∪ M₁ ∪ (M₄ \ M₂) ∪ (T \ M₃)` is a triangle
decomposition of `G`.  The edge-set identities are expressed with multiplicities.
-/

@[expose] public section

open Finset

namespace Keevash

variable {V : Type*} [DecidableEq V]

/-- The number of members of the family `M` that contain the edge `e`. -/
def cover (M : Finset (Finset V)) (e : Finset V) : ℕ := (M.filter (fun t => e ⊆ t)).card

lemma cover_union_of_le_one {A B : Finset (Finset V)} {e : Finset V}
    (h : cover A e + cover B e ≤ 1) : cover (A ∪ B) e = cover A e + cover B e := by
  unfold cover at *
  rw [filter_union, card_union_of_disjoint]
  rw [disjoint_left]
  intro t htA htB
  have h1 : 0 < (A.filter (fun t => e ⊆ t)).card := card_pos.2 ⟨t, htA⟩
  have h2 : 0 < (B.filter (fun t => e ⊆ t)).card := card_pos.2 ⟨t, htB⟩
  omega

lemma cover_sdiff {A B : Finset (Finset V)} (hBA : B ⊆ A) (e : Finset V) :
    cover (A \ B) e = cover A e - cover B e := by
  unfold cover
  have : (A \ B).filter (fun t => e ⊆ t) = A.filter (fun t => e ⊆ t) \ B.filter (fun t => e ⊆ t) := by
    ext t; simp only [mem_filter, mem_sdiff]; tauto
  rw [this, card_sdiff_of_subset (monotone_filter_left _ hBA)]

lemma cover_mono {A B : Finset (Finset V)} (hBA : B ⊆ A) (e : Finset V) :
    cover B e ≤ cover A e :=
  card_le_card (monotone_filter_left _ hBA)

/-- **Strategy 2.2 (assembly).** Under the conclusions of Nibble and Completion, the family
`N ∪ M₁ ∪ (M₄ \ M₂) ∪ (T \ M₃)` is a triangle decomposition of `G`. -/
theorem strategy_assembly (G Gs L N T M₁ M₂ M₃ M₄ : Finset (Finset V))
    (hGs : Gs ⊆ G) (hL : L ⊆ G \ Gs)
    (hT : ∀ e : Finset V, e.card = 2 → cover T e = if e ∈ Gs then 1 else 0)
    (hN : ∀ e : Finset V, e.card = 2 → cover N e = if e ∈ G \ Gs ∧ e ∉ L then 1 else 0)
    (hM₁ : ∀ e : Finset V, e.card = 2 → cover M₁ e = (if e ∈ L then 1 else 0) + cover M₂ e)
    (hM₃₄ : ∀ e : Finset V, e.card = 2 → cover M₃ e = cover M₄ e)
    (hM₃T : M₃ ⊆ T) (hM₂₄ : M₂ ⊆ M₄) :
    ∀ e : Finset V, e.card = 2 →
      cover (N ∪ M₁ ∪ (M₄ \ M₂) ∪ (T \ M₃)) e = if e ∈ G then 1 else 0 := by
  intro e he
  have h24 := cover_mono hM₂₄ e
  have h3T := cover_mono hM₃T e
  have hT' := hT e he
  have hN' := hN e he
  have hM₁' := hM₁ e he
  have hM₃₄' := hM₃₄ e he
  -- the total multiplicity
  have htot : cover N e + cover M₁ e + (cover M₄ e - cover M₂ e) + (cover T e - cover M₃ e) =
      if e ∈ G then 1 else 0 := by
    by_cases hG : e ∈ G
    · by_cases hGs' : e ∈ Gs
      · have hL' : e ∉ L := fun h => (mem_sdiff.1 (hL h)).2 hGs'
        simp only [hG, hGs', hL', ite_true, ite_false, mem_sdiff, not_true_eq_false, and_false,
          false_and] at hT' hN' hM₁' ⊢
        omega
      · by_cases hL' : e ∈ L
        · simp only [hG, hGs', hL', ite_true, ite_false, mem_sdiff, not_true_eq_false, and_false,
            not_false_eq_true] at hT' hN' hM₁' ⊢
          omega
        · simp only [hG, hGs', hL', ite_true, ite_false, mem_sdiff, not_false_eq_true, and_self] at hT' hN' hM₁' ⊢
          omega
    · have hGs' : e ∉ Gs := fun h => hG (hGs h)
      have hL' : e ∉ L := fun h => hG (mem_sdiff.1 (hL h)).1
      simp only [hG, hGs', hL', ite_false, mem_sdiff, false_and] at hT' hN' hM₁' ⊢
      omega
  have hle : cover N e + cover M₁ e + (cover M₄ e - cover M₂ e) + (cover T e - cover M₃ e) ≤ 1 := by
    rw [htot]; split_ifs <;> omega
  have e1 : cover (N ∪ M₁) e = cover N e + cover M₁ e := cover_union_of_le_one (by omega)
  have e2 : cover (N ∪ M₁ ∪ (M₄ \ M₂)) e = cover (N ∪ M₁) e + cover (M₄ \ M₂) e :=
    cover_union_of_le_one (by rw [e1, cover_sdiff hM₂₄]; omega)
  have e3 : cover (N ∪ M₁ ∪ (M₄ \ M₂) ∪ (T \ M₃)) e =
      cover (N ∪ M₁ ∪ (M₄ \ M₂)) e + cover (T \ M₃) e :=
    cover_union_of_le_one (by rw [e2, e1, cover_sdiff hM₂₄, cover_sdiff hM₃T]; omega)
  rw [e3, e2, e1, cover_sdiff hM₂₄, cover_sdiff hM₃T]
  exact htot

end Keevash
