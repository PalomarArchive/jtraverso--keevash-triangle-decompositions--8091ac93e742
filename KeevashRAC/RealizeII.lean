/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.PhaseIIRun
public import KeevashRAC.RealizeI

/-!
# Phase II: from labels to vertices

The labels `h₂ i` chosen in Phase II give the top rows `Y₂ i = (vOf π (h₂ i 0), vOf π (h₂ i 1), ·)`
of the octahedra `O_{ff'}` of `Keevash.Octa`; the embedded octahedron `E2 tri pr Y₁ Y₂ i` sends
position `p` to the vertex labelled `labII i (h₂ i) (posIdxII p)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset

namespace Comp

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]
variable [NeZero n] {π : Fin n → F} (hπ : Function.Injective π) {t r : ℕ}
  (tri : Fin t → Fin 3 → Fin n) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3))
  (h₁ : ℕ → Fin 3 → F) (h₂ : ℕ → Fin 2 → F)

/-- The top rows of Phase II (the third entry is overwritten by `top2`). -/
noncomputable def topII (π : Fin n → F) (h₂ : ℕ → Fin 2 → F) : Fin r → Keevash.Octa.Cfg n :=
  fun i j => if hj : (j : ℕ) < 2 then vOf π (h₂ i ⟨j, hj⟩) else vOf π 0

include hπ in
/-- The embedded octahedron `O_{ff'}` in terms of labels. -/
theorem E2_eq (i : Fin r) (p : Keevash.Octa.Pos) :
    Keevash.Octa.E2 tri pr (topI π h₁) (topII π h₂) i p =
      vOf π (labII π tri pr h₁ i (h₂ i) (posIdxII p)) := by
  obtain ⟨l0, l1, l2, l3, l6, l7⟩ := shapeII_low
  obtain ⟨j, l⟩ := p
  fin_cases j <;> fin_cases l <;>
    simp [Keevash.Octa.E2, Keevash.Octa.emb, Keevash.Octa.base2, Keevash.Octa.top2, topII, topI,
      posIdxII, labII, sval, betaII, vOf_apply hπ, l0, l1, l2, l3, l6, l7]

include hπ in
theorem pi_E2 (i : Fin r) (hrange : ∀ v, ∃ x, π x = labII π tri pr h₁ i (h₂ i) v)
    (p : Keevash.Octa.Pos) :
    π (Keevash.Octa.E2 tri pr (topI π h₁) (topII π h₂) i p) =
      labII π tri pr h₁ i (h₂ i) (posIdxII p) := by
  rw [E2_eq hπ tri pr h₁ h₂ i p]
  obtain ⟨x, hx⟩ := hrange (posIdxII p)
  rw [← hx, vOf_apply hπ]

include hπ in
/-- The new edges of `O_{ff'}` are labelled by new edges of the `O_{ff'}` part of the shape. -/
theorem map_newEdges_E2 (i : Fin r) (hrange : ∀ v, ∃ x, π x = labII π tri pr h₁ i (h₂ i) v)
    {e : Sym2 (Fin n)}
    (he : e ∈ Keevash.Octa.newEdges (Keevash.Octa.E2 tri pr (topI π h₁) (topII π h₂) i)
      Keevash.Octa.fixed2) :
    Sym2.map π e ∈ oLabII π tri pr h₁ i (h₂ i) ∧
      ∃ u v, shapeII.H.Adj u v ∧
        e = s(vOf π (labII π tri pr h₁ i (h₂ i) u), vOf π (labII π tri pr h₁ i (h₂ i) v)) := by
  unfold Keevash.Octa.newEdges at he
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 he
  simp only [mem_filter, mem_univ, true_and] at hpq
  have hfix : ¬ ((p.2 = 0 ∨ p.1 = 2) ∧ (q.2 = 0 ∨ q.1 = 2)) := by
    rintro ⟨hp, hq⟩
    apply hpq.2
    simp [Keevash.Octa.fixed2, hp, hq]
  obtain ⟨hmem, hp6, hq6⟩ := shapeII_oEdges p q hpq.1 hfix
  refine ⟨?_, posIdxII p, posIdxII q, ?_, ?_⟩
  · rw [Sym2.map_mk, pi_E2 hπ tri pr h₁ h₂ i hrange, pi_E2 hπ tri pr h₁ h₂ i hrange]
    unfold oLabII LShape.labs oLII
    rcases hmem with h | h
    · exact mem_image.2 ⟨(posIdxII p, posIdxII q), mem_filter.2 ⟨h, hp6, hq6⟩, rfl⟩
    · exact mem_image.2 ⟨(posIdxII q, posIdxII p), mem_filter.2 ⟨h, hq6, hp6⟩, Sym2.eq_swap⟩
  · refine ⟨fun h => ?_, ?_⟩
    · rcases hmem with h' | h'
      · have := (mem_filter.1 h').2.1; rw [h] at this; exact lt_irrefl _ this
      · have := (mem_filter.1 h').2.1; rw [h] at this; exact lt_irrefl _ this
    · unfold CShape.hE
      rcases hmem with h' | h'
      · exact Or.inl (mem_union_left _ h')
      · exact Or.inr (mem_union_left _ h')
  · rw [E2_eq hπ tri pr h₁ h₂ i, E2_eq hπ tri pr h₁ h₂ i]

end Comp

end KeevashRAC
