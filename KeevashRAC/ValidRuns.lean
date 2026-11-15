/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RealizeII

/-!
# The two runs satisfy the validity conditions of `Keevash.Octa`

If every step of Phase I chooses an available candidate (`availI`) and every step of Phase II
does (`availII`, with the new edges of Phase I forbidden), then the embedded octahedra satisfy
`Keevash.Octa.Valid` in `G* ⊔ L` (`valid_of_runs`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset

namespace Comp

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]
variable [NeZero n] {π : Fin n → F} (hπ : Function.Injective π) (Gs L : SimpleGraph (Fin n))
  [DecidableRel Gs.Adj] {t r : ℕ} (tri : Fin t → Fin 3 → Fin n) (sg : Fin t → ℤ)
  (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)) (h₁ : ℕ → Fin 3 → F) (h₂ : ℕ → Fin 2 → F)

/-- The labels of the old edges. -/
def oldLab (tri : Fin t → Fin 3 → Fin n) (π : Fin n → F) : Finset (Sym2 F) :=
  (Keevash.Octa.oldEdges tri).image (Sym2.map π)

/-- The labels of all new edges of Phase I. -/
abbrev preI (π : Fin n → F) (tri : Fin t → Fin 3 → Fin n) (sg : Fin t → ℤ)
    (h₁ : ℕ → Fin 3 → F) : Finset (Sym2 F) :=
  prevI π tri sg t h₁

theorem oLabI_sub (k : Fin t) (y : Fin 3 → F) : oLabI π tri sg k y ⊆ newLabI π tri sg k y := by
  unfold oLabI newLabI
  exact image_subset_image (filter_subset _ _)

theorem oLabII_sub (i : Fin r) (y : Fin 2 → F) :
    oLabII π tri pr h₁ i y ⊆ newLabII π tri pr h₁ i y := by
  unfold oLabII newLabII LShape.labs oLII CShape.toL
  exact image_subset_image (filter_subset _ _)

theorem newLabI_sub_prevI {k k' : ℕ} (hk : k < t) (hkk' : k < k') :
    newLabI π tri sg ⟨k, hk⟩ (h₁ k) ⊆ prevI π tri sg k' h₁ := by
  intro e he
  unfold prevI
  refine mem_biUnion.2 ⟨k, mem_range.2 hkk', ?_⟩
  rw [dif_pos hk]
  exact he

theorem newLabII_sub_prevII (pre : Finset (Sym2 F)) {i i' : ℕ} (hi : i < r) (hii' : i < i') :
    newLabII π tri pr h₁ ⟨i, hi⟩ (h₂ i) ⊆ prevII π tri pr h₁ pre i' h₂ := by
  intro e he
  unfold prevII
  refine mem_union_right _ (mem_biUnion.2 ⟨i, mem_range.2 hii', ?_⟩)
  rw [dif_pos hi]
  exact he

/-- The hypotheses: every step chose an available candidate. -/
structure RunsOK (π : Fin n → F) : Prop where
  run1 : ∀ k < t, h₁ k ∈ availI π Gs tri sg pr (fun _ _ _ => True) (oldLab tri π) k h₁
  run2 : ∀ i < r, h₂ i ∈ availII π Gs tri pr (fun _ _ => True) h₁ (oldLab tri π) (preI π tri sg h₁) i h₂

variable {Gs tri sg pr h₁ h₂}

theorem RunsOK.good1 (hR : RunsOK Gs tri sg pr h₁ h₂ π) (k : Fin t) :
    GoodI π Gs tri sg pr k h₁ (h₁ k) := by
  classical
  have := hR.run1 k k.2
  unfold availI at this; rw [dif_pos k.2] at this
  have := (mem_filter.1 this).1
  unfold candI at this; rw [dif_pos k.2] at this
  exact ((@mem_filter _ _ _ _ _).1 this).2.1

theorem RunsOK.fresh1 (hR : RunsOK Gs tri sg pr h₁ h₂ π) (k : Fin t) :
    Disjoint (newLabI π tri sg k (h₁ k)) (prevI π tri sg k h₁) ∧
      Disjoint (oLabI π tri sg k (h₁ k)) (oldLab tri π) := by
  classical
  have := hR.run1 k k.2
  unfold availI at this; rw [dif_pos k.2] at this
  exact (mem_filter.1 this).2

theorem RunsOK.good2 (hR : RunsOK Gs tri sg pr h₁ h₂ π) (i : Fin r) :
    GoodII π Gs tri pr h₁ i (h₂ i) := by
  classical
  have := hR.run2 i i.2
  unfold availII at this; rw [dif_pos i.2] at this
  have := (mem_filter.1 this).1
  unfold candII at this; rw [dif_pos i.2] at this
  exact ((@mem_filter _ _ _ _ _).1 this).2.1

theorem RunsOK.fresh2 (hR : RunsOK Gs tri sg pr h₁ h₂ π) (i : Fin r) :
    Disjoint (newLabII π tri pr h₁ i (h₂ i)) (prevII π tri pr h₁ (preI π tri sg h₁) i h₂) ∧
      Disjoint (oLabII π tri pr h₁ i (h₂ i)) (oldLab tri π) := by
  classical
  have := hR.run2 i i.2
  unfold availII at this; rw [dif_pos i.2] at this
  exact (mem_filter.1 this).2

include hπ in
/-- **Validity.** -/
theorem valid_of_runs (hR : RunsOK Gs tri sg pr h₁ h₂ π) :
    Keevash.Octa.Valid tri pr (topI π h₁) (topII π h₂) (Gs ⊔ L) := by
  classical
  have hg1 := fun k => hR.good1 k
  have hg2 := fun i => hR.good2 i
  have hr1 : ∀ k : Fin t, ∀ v, ∃ x, π x = labI π tri sg k (h₁ k) v := fun k => (hg1 k).1.1
  have hr2 : ∀ i : Fin r, ∀ v, ∃ x, π x = labII π tri pr h₁ i (h₂ i) v := fun i => (hg2 i).1.1
  -- new edges are labelled by new labels
  have hlab1 : ∀ k e, e ∈ Keevash.Octa.newEdges (Keevash.Octa.E1 tri (topI π h₁) k)
      Keevash.Octa.fixed1 → Sym2.map π e ∈ newLabI π tri sg k (h₁ k) := fun k e he =>
    oLabI_sub tri sg k _ (map_newEdges_E1 hπ tri sg h₁ k (hr1 k) he).1
  have hlab2 : ∀ i e, e ∈ Keevash.Octa.newEdges (Keevash.Octa.E2 tri pr (topI π h₁) (topII π h₂) i)
      Keevash.Octa.fixed2 → Sym2.map π e ∈ newLabII π tri pr h₁ i (h₂ i) := fun i e he =>
    oLabII_sub tri pr h₁ i _ (map_newEdges_E2 hπ tri pr h₁ h₂ i (hr2 i) he).1
  have hmapinj : Function.Injective (Sym2.map π) := Sym2.map.injective hπ
  refine ⟨fun k p q hpq => ?_, fun i p q hpq => ?_, fun k e he => ?_, fun i e he => ?_,
    fun k e he hold => ?_, fun i e he hold => ?_, fun k k' hkk' e he he' => ?_,
    fun i i' hii' e he he' => ?_, fun k i e he he' => ?_⟩
  · have := congrArg π hpq
    rw [pi_E1 hπ tri sg h₁ k (hr1 k), pi_E1 hπ tri sg h₁ k (hr1 k)] at this
    exact posIdx_inj ((hg1 k).1.2.1 this)
  · have := congrArg π hpq
    rw [pi_E2 hπ tri pr h₁ h₂ i (hr2 i), pi_E2 hπ tri pr h₁ h₂ i (hr2 i)] at this
    exact posIdxII_inj ((hg2 i).1.2.1 this)
  · obtain ⟨-, u, v, huv, rfl⟩ := map_newEdges_E1 hπ tri sg h₁ k (hr1 k) he
    exact Or.inl ((hg1 k).1.2.2 u v huv)
  · obtain ⟨-, u, v, huv, rfl⟩ := map_newEdges_E2 hπ tri pr h₁ h₂ i (hr2 i) he
    exact Or.inl ((hg2 i).1.2.2 u v huv)
  · exact disjoint_left.1 (hR.fresh1 k).2 (map_newEdges_E1 hπ tri sg h₁ k (hr1 k) he).1
      (mem_image.2 ⟨e, hold, rfl⟩)
  · exact disjoint_left.1 (hR.fresh2 i).2 (map_newEdges_E2 hπ tri pr h₁ h₂ i (hr2 i) he).1
      (mem_image.2 ⟨e, hold, rfl⟩)
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkk') with hlt | hlt
    · exact disjoint_left.1 (hR.fresh1 k').1 (hlab1 k' e he')
        (newLabI_sub_prevI tri sg h₁ k.2 hlt (hlab1 k e he))
    · exact disjoint_left.1 (hR.fresh1 k).1 (hlab1 k e he)
        (newLabI_sub_prevI tri sg h₁ k'.2 hlt (hlab1 k' e he'))
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hii') with hlt | hlt
    · exact disjoint_left.1 (hR.fresh2 i').1 (hlab2 i' e he')
        (newLabII_sub_prevII tri pr h₁ h₂ _ i.2 hlt (hlab2 i e he))
    · exact disjoint_left.1 (hR.fresh2 i).1 (hlab2 i e he)
        (newLabII_sub_prevII tri pr h₁ h₂ _ i'.2 hlt (hlab2 i' e he'))
  · have h1 : Sym2.map π e ∈ preI π tri sg h₁ := newLabI_sub_prevI tri sg h₁ k.2 k.2 (hlab1 k e he)
    exact disjoint_left.1 (hR.fresh2 i).1 (hlab2 i e he') (mem_union_left _ h1)

end Comp

end KeevashRAC
