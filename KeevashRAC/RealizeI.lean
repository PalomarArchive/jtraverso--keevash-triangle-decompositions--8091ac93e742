/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.PhaseICount
public import KeevashRAC.RP.OctahedralCore

/-!
# Phase I: from labels to vertices

The labels `h₁ k` chosen in Phase I give the top rows `Y₁ k j = vOf π (h₁ k j)` of the octahedra
`O_f` of `Keevash.Octa`; the embedded octahedron `E1 tri Y₁ k` sends position `p` to the vertex
labelled `labI k (h₁ k) (posIdx p)`, and its new edges are labelled by new edges of the shape.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset

namespace Comp

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]
variable [NeZero n] {π : Fin n → F} (hπ : Function.Injective π) {t : ℕ}
  (tri : Fin t → Fin 3 → Fin n) (sg : Fin t → ℤ) (h₁ : ℕ → Fin 3 → F)

/-- The top rows of Phase I. -/
noncomputable def topI (π : Fin n → F) (h₁ : ℕ → Fin 3 → F) : Fin t → Keevash.Octa.Cfg n :=
  fun k j => vOf π (h₁ k j)

theorem shI_oEdges (s : ℤ) : OEdgesI (shI s) := by
  unfold shI; split_ifs
  · exact shapeIP_oEdges
  · exact shapeIN_oEdges

theorem labI_base (k : Fin t) (y : Fin 3 → F) (j : Fin 3) :
    labI π tri sg k y (j.castLE (by norm_num)) = π (tri k j) := by
  unfold labI
  rw [(shI_low _ j).1]
  simp [sval, betaI]

theorem labI_top (k : Fin t) (y : Fin 3 → F) (j : Fin 3) :
    labI π tri sg k y (3 + (j.castLE (by norm_num) : Fin 15)) = y j := by
  unfold labI
  rw [(shI_low _ j).2]
  simp [sval]

include hπ in
/-- The embedded octahedron `O_f` in terms of labels. -/
theorem E1_eq (k : Fin t) (hrange : ∀ v, ∃ x, π x = labI π tri sg k (h₁ k) v) (p : Keevash.Octa.Pos) :
    Keevash.Octa.E1 tri (topI π h₁) k p = vOf π (labI π tri sg k (h₁ k) (posIdx p)) := by
  unfold Keevash.Octa.E1 Keevash.Octa.emb posIdx topI
  by_cases hp : p.2 = 0
  · rw [if_pos hp, if_pos hp, labI_base, vOf_apply hπ]
  · rw [if_neg hp, if_neg hp, labI_top]

include hπ in
theorem pi_E1 (k : Fin t) (hrange : ∀ v, ∃ x, π x = labI π tri sg k (h₁ k) v) (p : Keevash.Octa.Pos) :
    π (Keevash.Octa.E1 tri (topI π h₁) k p) = labI π tri sg k (h₁ k) (posIdx p) := by
  rw [E1_eq hπ tri sg h₁ k hrange p]
  obtain ⟨x, hx⟩ := hrange (posIdx p)
  rw [← hx, vOf_apply hπ]

include hπ in
/-- The new edges of `O_f` are labelled by new edges of the `O_f` part of the shape. -/
theorem map_newEdges_E1 (k : Fin t) (hrange : ∀ v, ∃ x, π x = labI π tri sg k (h₁ k) v)
    {e : Sym2 (Fin n)}
    (he : e ∈ Keevash.Octa.newEdges (Keevash.Octa.E1 tri (topI π h₁) k) Keevash.Octa.fixed1) :
    Sym2.map π e ∈ oLabI π tri sg k (h₁ k) ∧
      ∃ u v, (shI (sg k)).H.Adj u v ∧
        e = s(vOf π (labI π tri sg k (h₁ k) u), vOf π (labI π tri sg k (h₁ k) v)) := by
  unfold Keevash.Octa.newEdges at he
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 he
  simp only [mem_filter, mem_univ, true_and] at hpq
  have hfix : ¬ (p.2 = 0 ∧ q.2 = 0) := by
    rintro ⟨hp, hq⟩
    apply hpq.2
    simp [Keevash.Octa.fixed1, hp, hq]
  obtain ⟨hmem, hp6, hq6⟩ := shI_oEdges (sg k) p q hpq.1 hfix
  refine ⟨?_, posIdx p, posIdx q, ?_, ?_⟩
  · rw [Sym2.map_mk, pi_E1 hπ tri sg h₁ k hrange, pi_E1 hπ tri sg h₁ k hrange]
    unfold oLabI
    rcases hmem with h | h
    · exact mem_image.2 ⟨(posIdx p, posIdx q), mem_filter.2 ⟨h, hp6, hq6⟩, rfl⟩
    · exact mem_image.2 ⟨(posIdx q, posIdx p), mem_filter.2 ⟨h, hq6, hp6⟩, Sym2.eq_swap⟩
  · refine ⟨fun h => ?_, ?_⟩
    · rcases hmem with h' | h'
      · have := (mem_filter.1 h').2.1; rw [h] at this; exact lt_irrefl _ this
      · have := (mem_filter.1 h').2.1; rw [h] at this; exact lt_irrefl _ this
    · unfold CShape.hE
      rcases hmem with h' | h'
      · exact Or.inl (mem_union_left _ h')
      · exact Or.inr (mem_union_left _ h')
  · rw [E1_eq hπ tri sg h₁ k hrange, E1_eq hπ tri sg h₁ k hrange]

end Comp

end KeevashRAC
