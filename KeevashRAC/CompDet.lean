/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.CompGlue
public import KeevashRAC.Phase2Hyp

/-!
# Bounds for the octahedra of `M₂`

All the octahedron labels `Dall` lie among the new edges of the two phases
(`Dall_sub`), so their degrees and line counts are bounded by the loads of the two runs and
their number by `36 t + 30 r`; the family `M₂` has at most `8 (t + r)` triangles.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset Keevash Keevash.Octa Keevash.Completion

namespace Comp

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]
variable [NeZero n] {π : Fin n → F} {t r : ℕ} (tri : Fin t → Fin 3 → Fin n) (sg : Fin t → ℤ)
  (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)) (h₁ : ℕ → Fin 3 → F) (h₂ : ℕ → Fin 2 → F)
  {L : SimpleGraph (Fin n)}

theorem newLabII_sub_prevII_r (pre : Finset (Sym2 F)) (i : Fin r) :
    newLabII π tri pr h₁ i (h₂ i) ⊆ prevII π tri pr h₁ pre r h₂ := by
  intro e he
  unfold prevII
  refine mem_union_right _ (mem_biUnion.2 ⟨i, mem_range.2 i.2, ?_⟩)
  rw [dif_pos i.2]
  exact he

/-- **The octahedron labels lie among the new edges of the two phases.** -/
theorem Dall_sub (hP : IsPairing tri sg L pr) :
    Dall tri sg pr h₁ h₂ π ⊆ prevII π tri pr h₁ (preI π tri sg h₁) r h₂ := by
  classical
  intro e he
  unfold Dall at he
  obtain ⟨κ, hκ, he⟩ := mem_biUnion.1 he
  have hκ := (mem_filter.1 hκ).2
  have hpre : ∀ k : Fin t, newLabI π tri sg k (h₁ k) ⊆ prevII π tri pr h₁ (preI π tri sg h₁) r h₂ :=
    fun k e he => mem_union_left _ (newLabI_sub_prevI tri sg h₁ k.2 k.2 he)
  rcases κ with ⟨k, x⟩ | ⟨i, x⟩
  · exact hpre k (memLab_inl_sub tri sg pr h₁ h₂ k hκ he)
  · rcases mem_union.1 (memLab_inr_sub tri sg pr h₁ h₂ i hκ he) with h | h
    · exact newLabII_sub_prevII_r tri pr h₁ h₂ _ i h
    · exact hpre _ (resLab_sub_newLabI tri sg pr h₁ h₂ hP i h)

theorem degCnt_Dall_le (hP : IsPairing tri sg L pr) (u : F) :
    (degCnt (Dall tri sg pr h₁ h₂ π) u : ℝ) ≤
      load (hitI π tri sg) t h₁ (Sum.inl u) + load (hitII π tri pr h₁) r h₂ (Sum.inl u) := by
  have h1 : degCnt (Dall tri sg pr h₁ h₂ π) u ≤
      degCnt (prevII π tri pr h₁ (preI π tri sg h₁) r h₂) u :=
    card_le_card (filter_subset_filter _ (Dall_sub tri sg pr h₁ h₂ hP))
  have h2 := degCnt_prevII_le π tri pr h₁ (preI π tri sg h₁) r h₂ u
  have h3 := degCnt_prevI_le π tri sg t h₁ u
  have h1' : (degCnt (Dall tri sg pr h₁ h₂ π) u : ℝ) ≤
      degCnt (prevII π tri pr h₁ (preI π tri sg h₁) r h₂) u := by exact_mod_cast h1
  linarith

theorem lineCnt_Dall_le (hP : IsPairing tri sg L pr) (l : F) :
    (lineCnt (Dall tri sg pr h₁ h₂ π) l : ℝ) ≤
      load (hitI π tri sg) t h₁ (Sum.inr (Sum.inl l)) +
        load (hitII π tri pr h₁) r h₂ (Sum.inr (Sum.inl l)) := by
  have h1 : lineCnt (Dall tri sg pr h₁ h₂ π) l ≤
      lineCnt (prevII π tri pr h₁ (preI π tri sg h₁) r h₂) l :=
    card_le_card (filter_subset_filter _ (Dall_sub tri sg pr h₁ h₂ hP))
  have h2 := lineCnt_prevII_le π tri pr h₁ (preI π tri sg h₁) r h₂ l
  have h3 := lineCnt_prevI_le π tri sg t h₁ l
  have h1' : (lineCnt (Dall tri sg pr h₁ h₂ π) l : ℝ) ≤
      lineCnt (prevII π tri pr h₁ (preI π tri sg h₁) r h₂) l := by exact_mod_cast h1
  linarith

theorem card_Dall_le (hP : IsPairing tri sg L pr) :
    (Dall tri sg pr h₁ h₂ π).card ≤ 36 * t + 30 * r := by
  refine (card_le_card (Dall_sub tri sg pr h₁ h₂ hP)).trans ?_
  refine (card_prevII_le π tri pr h₁ _ r h₂).trans ?_
  have : (preI π tri sg h₁).card ≤ 36 * t := card_prevI_le π tri sg t h₁
  omega

omit [NeZero n] in
/-- The family `M₂` has at most `8 (t + r)` triangles. -/
theorem card_M2_le {Y₁ : Fin t → Cfg n} {Y₂ : Fin r → Cfg n} (M₂ : Finset (Finset (Fin n)))
    (hneg : ∀ T' ∈ M₂, ∃ a ∈ alive pr, sgnOf sg a = -1 ∧ triOf tri pr Y₁ Y₂ a = T') :
    M₂.card ≤ 8 * (t + r) := by
  classical
  have hsub : M₂ ⊆ (alive pr).image (triOf tri pr Y₁ Y₂) := by
    intro T' hT'
    obtain ⟨a, ha, -, rfl⟩ := hneg T' hT'
    exact mem_image_of_mem _ ha
  refine (card_le_card hsub).trans (card_image_le.trans ((card_le_univ _).trans ?_))
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fun]
  norm_num
  omega

end Comp

end KeevashRAC
