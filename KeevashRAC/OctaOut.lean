/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.CompOut
public import KeevashRAC.OctIdx

/-!
# The associated octahedra of the triangles of `M₂`

Every alive member with sign `-1` is a member of weight two of `O_f` (positive step), the member
`z₀z₁z₂` of `O_f` (negative step), or a member of weight two of `O_{ff'}`; its associated
octahedron is given by the shape (`octPI`, `octPN`, `octPII`). We prove that it is an octahedron
of `G*` with the octahedral labels and with the member as bottom row (`memOct_spec`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset Keevash Keevash.Octa

namespace Comp

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]

theorem posIdx_mem : ∀ (x : Fin 3 → Fin 2) (j : Fin 3), posIdx (j, x j) = memI' x j := by
  decide +kernel

theorem posIdxII_mem : ∀ (x : Fin 3 → Fin 2) (j : Fin 3), posIdxII (j, x j) = memII x j := by
  decide +kernel

/-- The classification of the negative alive members. -/
theorem neg_member_cases : ∀ x : Fin 3 → Fin 2, x ≠ 0 →
    (octSign x = 1 → W2 x) ∧ (octSign x = -1 → x = (fun _ => 1) ∨ ∃ j, x = unitV j) := by
  decide

variable [NeZero n] {π : Fin n → F} {t r : ℕ} (tri : Fin t → Fin 3 → Fin n) (sg : Fin t → ℤ)
  (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)) (h₁ : ℕ → Fin 3 → F) (h₂ : ℕ → Fin 2 → F)

/-- The octahedron positions of a Phase I member. -/
def octPos1 (s : ℤ) (x : Fin 3 → Fin 2) : Pos → Fin 15 := if s = 1 then octPI x else octPN

/-- The associated octahedron of a negative member of Phase I. -/
noncomputable def octK1 (π : Fin n → F) (k : Fin t) (x : Fin 3 → Fin 2) : Pos → Fin n :=
  fun q => vOf π (labI π tri sg k (h₁ k) (octPos1 (sg k) x q))

/-- The associated octahedron of a negative member of Phase II. -/
noncomputable def octK2 (π : Fin n → F) (i : Fin r) (x : Fin 3 → Fin 2) : Pos → Fin n :=
  fun q => vOf π (labII π tri pr h₁ i (h₂ i) (octPII x q))

/-- The admissible members of Phase I: weight two in a positive step, `(1,1,1)` in a negative one. -/
def AdmI (s : ℤ) (x : Fin 3 → Fin 2) : Prop := (s = 1 ∧ W2 x) ∨ (s ≠ 1 ∧ x = fun _ => 1)

theorem octPos1_bottom {s : ℤ} {x : Fin 3 → Fin 2} (hx : AdmI s x) (j : Fin 3) :
    octPos1 s x (j, 0) = memI' x j := by
  unfold octPos1
  rcases hx with ⟨hs, hw⟩ | ⟨hs, rfl⟩
  · rw [if_pos hs]; exact octPI_bottom x hw j
  · rw [if_neg hs]; exact octPN_bottom j

theorem octPos1_labels {s : ℤ} {x : Fin 3 → Fin 2} (hx : AdmI s x) (j : Fin 3) :
    (shI s).vx (octPos1 s x (j, 1)) =
      sadd ((shI s).vx (octPos1 s x (j + 1, 0))) ((shI s).vx (octPos1 s x (j + 2, 0))) := by
  unfold octPos1 shI
  rcases hx with ⟨hs, hw⟩ | ⟨hs, rfl⟩
  · simp only [if_pos hs]; exact octPI_labels x hw j
  · simp only [if_neg hs]; exact octPN_labels j

theorem octPos1_inj {s : ℤ} {x : Fin 3 → Fin 2} (hx : AdmI s x) :
    Function.Injective (octPos1 s x) := by
  unfold octPos1
  rcases hx with ⟨hs, hw⟩ | ⟨hs, rfl⟩
  · rw [if_pos hs]; exact octPI_inj x hw
  · rw [if_neg hs]; exact octPN_inj

theorem octPos1_newE {s : ℤ} {x : Fin 3 → Fin 2} (hx : AdmI s x) :
    octPairs (octPos1 s x) ⊆ unord (shI s).newE := by
  unfold octPos1 shI
  rcases hx with ⟨hs, hw⟩ | ⟨hs, rfl⟩
  · simp only [if_pos hs]; exact octPI_newE x hw
  · simp only [if_neg hs]; exact octPN_newE

/-- An unordered pair of `unord hE` is an edge of `H`. -/
theorem adj_of_mem_unord {nb g : ℕ} {σ : CShape nb g 15} (hord : σ.Ordered) {u v : Fin 15}
    (h : s(u, v) ∈ unord σ.newE ∪ unord σ.hb) : σ.H.Adj u v := by
  have h' : s(u, v) ∈ unord σ.hE := by unfold unord CShape.hE at *; rw [image_union]; exact h
  obtain ⟨p, hp, he⟩ := mem_image.1 h'
  have hlt := hord p hp
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ne_of_lt hlt, Or.inl hp⟩
  · exact ⟨(ne_of_lt hlt).symm, Or.inr hp⟩

theorem shI_ordered (s : ℤ) : (shI s).Ordered := (shI_more s).2.2.1

theorem idxP_ne : ∀ x : Fin 3 → Fin 2, ((idxP x : Fin 4) : ℕ) ≠ 0 := by decide

theorem mem_octPairs {φ : Pos → Fin 15} {p q : Pos} (h : p.1 ≠ q.1) :
    s(φ p, φ q) ∈ octPairs φ :=
  mem_image.2 ⟨(p, q), mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩

variable {Gs L : SimpleGraph (Fin n)} [DecidableRel Gs.Adj]

include tri in
theorem octTri_image (φ : Pos → Fin n) (x : Fin 3 → Fin 2) :
    (octTri x).image φ = {φ (0, x 0), φ (1, x 1), φ (2, x 2)} := by
  simp [octTri, image_insert, image_singleton]

/-- **The associated octahedron of a negative member of Phase I.** -/
theorem memOct1_spec (hπ : Function.Injective π) (hR : RunsOK Gs tri sg pr h₁ h₂ π) (k : Fin t)
    {x : Fin 3 → Fin 2} (hx : AdmI (sg k) x) (hx0 : x ≠ 0) :
    Function.Injective (octK1 tri sg h₁ π k x) ∧
    (∀ p q : Pos, p.1 ≠ q.1 → Gs.Adj (octK1 tri sg h₁ π k x p) (octK1 tri sg h₁ π k x q)) ∧
    (∀ j : Fin 3, π (octK1 tri sg h₁ π k x (j, 1)) =
      π (octK1 tri sg h₁ π k x (j + 1, 0)) + π (octK1 tri sg h₁ π k x (j + 2, 0))) ∧
    triOf tri pr (topI π h₁) (topII π h₂) (Sum.inl k, x) =
      {octK1 tri sg h₁ π k x (0, 0), octK1 tri sg h₁ π k x (1, 0), octK1 tri sg h₁ π k x (2, 0)} ∧
    π (octK1 tri sg h₁ π k x (0, 0)) + π (octK1 tri sg h₁ π k x (1, 0)) +
      π (octK1 tri sg h₁ π k x (2, 0)) ≠ 0 := by
  have hg := hR.good1 k
  have hrange := hg.1.1
  have hpi : ∀ q, π (octK1 tri sg h₁ π k x q) = labI π tri sg k (h₁ k) (octPos1 (sg k) x q) := by
    intro q
    obtain ⟨y, hy⟩ := hrange (octPos1 (sg k) x q)
    unfold octK1
    rw [show labI π tri sg k (h₁ k) (octPos1 (sg k) x q) = π y from hy.symm, vOf_apply hπ]
  refine ⟨fun p q hpq => ?_, fun p q hpq => ?_, fun j => ?_, ?_, ?_⟩
  · have := congrArg π hpq
    rw [hpi, hpi] at this
    exact octPos1_inj hx (hg.1.2.1 this)
  · exact hg.1.2.2 _ _ (adj_of_mem_unord (shI_ordered _)
      (mem_union_left _ (octPos1_newE hx (mem_octPairs hpq))))
  · rw [hpi, hpi, hpi]
    unfold labI
    rw [octPos1_labels hx j, sval_sadd]
  · rw [triOf_inl, octTri_image tri]
    have : ∀ j : Fin 3, E1 tri (topI π h₁) k (j, x j) = octK1 tri sg h₁ π k x (j, 0) := by
      intro j
      rw [E1_eq hπ tri sg h₁ k hrange, posIdx_mem]
      unfold octK1
      rw [octPos1_bottom hx]
    rw [this 0, this 1, this 2]
  · rw [hpi, hpi, hpi, octPos1_bottom hx, octPos1_bottom hx, octPos1_bottom hx]
    have := hg.2.1 x hx0
    rw [Fin.sum_univ_three] at this
    exact this

/-- **The associated octahedron of a negative member of Phase II.** -/
theorem memOct2_spec (hπ : Function.Injective π) (hR : RunsOK Gs tri sg pr h₁ h₂ π) (i : Fin r)
    {x : Fin 3 → Fin 2} (hx : W2 x) :
    Function.Injective (octK2 tri pr h₁ h₂ π i x) ∧
    (∀ p q : Pos, p.1 ≠ q.1 → Gs.Adj (octK2 tri pr h₁ h₂ π i x p) (octK2 tri pr h₁ h₂ π i x q)) ∧
    (∀ j : Fin 3, π (octK2 tri pr h₁ h₂ π i x (j, 1)) =
      π (octK2 tri pr h₁ h₂ π i x (j + 1, 0)) + π (octK2 tri pr h₁ h₂ π i x (j + 2, 0))) ∧
    triOf tri pr (topI π h₁) (topII π h₂) (Sum.inr i, x) =
      {octK2 tri pr h₁ h₂ π i x (0, 0), octK2 tri pr h₁ h₂ π i x (1, 0),
        octK2 tri pr h₁ h₂ π i x (2, 0)} ∧
    π (octK2 tri pr h₁ h₂ π i x (0, 0)) + π (octK2 tri pr h₁ h₂ π i x (1, 0)) +
      π (octK2 tri pr h₁ h₂ π i x (2, 0)) ≠ 0 := by
  have hg := hR.good2 i
  have hrange := hg.1.1
  have hpi : ∀ q, π (octK2 tri pr h₁ h₂ π i x q) = labII π tri pr h₁ i (h₂ i) (octPII x q) := by
    intro q
    obtain ⟨y, hy⟩ := hrange (octPII x q)
    unfold octK2
    rw [show labII π tri pr h₁ i (h₂ i) (octPII x q) = π y from hy.symm, vOf_apply hπ]
  refine ⟨fun p q hpq => ?_, fun p q hpq => ?_, fun j => ?_, ?_, ?_⟩
  · have := congrArg π hpq
    rw [hpi, hpi] at this
    exact octPII_inj x hx (hg.1.2.1 this)
  · exact hg.1.2.2 _ _ (adj_of_mem_unord shapeII_more.2.2.1 (octPII_hE x hx (mem_octPairs hpq)))
  · rw [hpi, hpi, hpi]
    unfold labII
    rw [show shapeII.vx (octPII x (j, 1)) = sadd (shapeII.vx (octPII x (j + 1, 0)))
      (shapeII.vx (octPII x (j + 2, 0))) from octPII_labels x hx j, sval_sadd]
  · rw [triOf_inr, octTri_image tri]
    have : ∀ j : Fin 3, E2 tri pr (topI π h₁) (topII π h₂) i (j, x j) =
        octK2 tri pr h₁ h₂ π i x (j, 0) := by
      intro j
      rw [E2_eq hπ tri pr h₁ h₂ i, posIdxII_mem]
      unfold octK2
      rw [octPII_bottom x hx]
    rw [this 0, this 1, this 2]
  · rw [hpi, hpi, hpi]
    have := hg.2 (idxP x) (idxP_ne x)
    rw [Fin.sum_univ_three] at this
    exact this

end Comp

end KeevashRAC
