/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.Bridge

/-!
# The final assembly of Strategy 2.2, on pairs of vertices

`final_assembly`: from the covers of the nibble `N` (the edges of `G \ G*` outside the leave
`L`), of the template `T` (the edges of `G*`), and of the Completion families
(`cover M₁ = L + cover M₂`, `cover M₃ = cover M₄`, `M₃ ⊆ T`, `M₂ ⊆ M₄`), the family
`N ∪ M₁ ∪ (M₄ \ M₂) ∪ (T \ M₃)` covers every pair `uv` exactly `[uv ∈ G]` times. The four covers
add up to `[uv ∈ G]`, so by subadditivity the union covers each pair at most once, and at least
once when `uv ∈ G`. We also compute the covers of a nibble (`cover_nibble`) and of the template
(`cover_template`).
-/

@[expose] public section

namespace KeevashRAC

open Finset Keevash

namespace Final

variable {n : ℕ}

theorem cover_union_le (A B : Finset (Finset (Fin n))) (e : Finset (Fin n)) :
    cover (A ∪ B) e ≤ cover A e + cover B e := by
  unfold cover; rw [filter_union]; exact card_union_le _ _

theorem one_le_cover {A : Finset (Finset (Fin n))} {e t : Finset (Fin n)} (ht : t ∈ A)
    (he : e ⊆ t) : 1 ≤ cover A e :=
  card_pos.2 ⟨t, mem_filter.2 ⟨ht, he⟩⟩

theorem pair_sub {u v : Fin n} {t : Finset (Fin n)} (hu : u ∈ t) (hv : v ∈ t) : {u, v} ⊆ t := by
  intro x hx; rcases mem_insert.1 hx with rfl | hx
  · exact hu
  · rw [mem_singleton.1 hx]; exact hv

/-- **The cover of a nibble.** -/
theorem cover_nibble (D : SimpleGraph (Fin n)) [DecidableRel D.Adj] (N : Finset (Finset (Fin n)))
    (hN : ∀ t ∈ N, t ∈ D.cliqueFinset 3) (hdisj : ∀ s ∈ N, ∀ t ∈ N, s ≠ t → (s ∩ t).card ≤ 1)
    {u v : Fin n} (huv : u ≠ v) :
    cover N {u, v} =
      if D.Adj u v ∧ ¬ (Pseudorandom.Keevash.leave D N).Adj u v then 1 else 0 := by
  classical
  have hle := (pairwise_inter_le_one_iff_cover_le_one N).1 hdisj {u, v} (card_pair huv)
  have hl := leave_adj_iff_cover_eq_zero D N u v
  by_cases h0 : cover N {u, v} = 0
  · rw [h0, if_neg]
    rintro ⟨hD, hnl⟩
    exact hnl (hl.2 ⟨hD, h0⟩)
  · have h1 : cover N {u, v} = 1 := by omega
    rw [h1, if_pos]
    obtain ⟨t, ht⟩ := card_pos.1 (show 0 < cover N {u, v} by omega)
    obtain ⟨htN, hsub⟩ := mem_filter.1 ht
    have hcl := hN t htN
    rw [SimpleGraph.mem_cliqueFinset_iff] at hcl
    refine ⟨hcl.1 (hsub (mem_insert_self _ _)) (hsub (by simp)) huv, fun hlv => ?_⟩
    exact h0 (hl.1 hlv).2

/-- **The cover of the template.** -/
theorem cover_template {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [DecidableEq F]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {π : Fin n → F} (hπ : Function.Injective π)
    {u v : Fin n} (huv : u ≠ v) :
    cover (templateTriangles G π) {u, v} = if (templateGraph G π).Adj u v then 1 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨-, t, ht, hu, hv⟩ := (templateGraph_adj_iff G π u v).1 h
    unfold cover
    rw [card_eq_one]
    refine ⟨t, ?_⟩
    ext s
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hs, hsub⟩
      have hst : ∀ x ∈ templateTriangles G π, x ∈ template π := fun x hx => by
        unfold templateTriangles at hx; exact (mem_filter.1 hx).2
      exact template_edge_disjoint hπ (hst s hs) (hst t ht) huv
        (mem_inter.2 ⟨hsub (mem_insert_self _ _), hu⟩) (mem_inter.2 ⟨hsub (by simp), hv⟩)
    · rintro rfl
      exact ⟨ht, pair_sub hu hv⟩
  · unfold cover
    rw [card_eq_zero, filter_eq_empty_iff]
    intro t ht hsub
    exact h ((templateGraph_adj_iff G π u v).2
      ⟨huv, t, ht, hsub (mem_insert_self _ _), hsub (by simp)⟩)

/-- **The final assembly.** -/
theorem final_assembly (G Gs L : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel Gs.Adj]
    [DecidableRel L.Adj] (hGs : Gs ≤ G)
    (hL : ∀ u v, L.Adj u v → G.Adj u v ∧ ¬ Gs.Adj u v)
    (N T M₁ M₂ M₃ M₄ : Finset (Finset (Fin n)))
    (hN : ∀ u v : Fin n, u ≠ v →
      cover N {u, v} = if (G.Adj u v ∧ ¬ Gs.Adj u v) ∧ ¬ L.Adj u v then 1 else 0)
    (hT : ∀ u v : Fin n, u ≠ v → cover T {u, v} = if Gs.Adj u v then 1 else 0)
    (hM₁ : ∀ u v : Fin n, u ≠ v →
      cover M₁ {u, v} = (if L.Adj u v then 1 else 0) + cover M₂ {u, v})
    (hM₃₄ : ∀ u v : Fin n, u ≠ v → cover M₃ {u, v} = cover M₄ {u, v})
    (hM₃T : M₃ ⊆ T) (hM₂₄ : M₂ ⊆ M₄) :
    ∀ u v : Fin n, u ≠ v →
      cover (N ∪ M₁ ∪ (M₄ \ M₂) ∪ (T \ M₃)) {u, v} = if G.Adj u v then 1 else 0 := by
  intro u v huv
  have h4 := cover_sdiff hM₂₄ ({u, v} : Finset (Fin n))
  have hT3 := cover_sdiff hM₃T ({u, v} : Finset (Fin n))
  have m24 := cover_mono hM₂₄ ({u, v} : Finset (Fin n))
  have m3T := cover_mono hM₃T ({u, v} : Finset (Fin n))
  have eN := hN u v huv
  have eT := hT u v huv
  have e1 := hM₁ u v huv
  have e34 := hM₃₄ u v huv
  -- the total cover
  have htot : cover N ({u, v} : Finset (Fin n)) + cover M₁ ({u, v} : Finset (Fin n)) + cover (M₄ \ M₂) ({u, v} : Finset (Fin n)) + cover (T \ M₃) ({u, v} : Finset (Fin n)) =
      if G.Adj u v then 1 else 0 := by
    rw [h4, hT3]
    by_cases hs : Gs.Adj u v
    · have hg : G.Adj u v := hGs hs
      have hl : ¬ L.Adj u v := fun h => (hL u v h).2 hs
      rw [if_pos hs] at eT
      rw [if_neg (by tauto)] at eN
      rw [if_neg hl] at e1
      rw [if_pos hg]
      omega
    · rw [if_neg hs] at eT
      by_cases hl : L.Adj u v
      · have hg := (hL u v hl).1
        rw [if_neg (by tauto)] at eN
        rw [if_pos hl] at e1
        rw [if_pos hg]
        omega
      · rw [if_neg hl] at e1
        by_cases hg : G.Adj u v
        · rw [if_pos ⟨⟨hg, hs⟩, hl⟩] at eN
          rw [if_pos hg]
          omega
        · rw [if_neg (by tauto)] at eN
          rw [if_neg hg]
          omega
  have hle : cover (N ∪ M₁ ∪ (M₄ \ M₂) ∪ (T \ M₃)) ({u, v} : Finset (Fin n)) ≤
      cover N ({u, v} : Finset (Fin n)) + cover M₁ ({u, v} : Finset (Fin n)) + cover (M₄ \ M₂) ({u, v} : Finset (Fin n)) + cover (T \ M₃) ({u, v} : Finset (Fin n)) := by
    have a1 := cover_union_le (N ∪ M₁ ∪ (M₄ \ M₂)) (T \ M₃) ({u, v} : Finset (Fin n))
    have a2 := cover_union_le (N ∪ M₁) (M₄ \ M₂) ({u, v} : Finset (Fin n))
    have a3 := cover_union_le N M₁ ({u, v} : Finset (Fin n))
    omega
  have hsub1 : N ⊆ N ∪ M₁ ∪ (M₄ \ M₂) ∪ (T \ M₃) := fun x hx => by simp [hx]
  have hsub2 : M₁ ⊆ N ∪ M₁ ∪ (M₄ \ M₂) ∪ (T \ M₃) := fun x hx => by simp [hx]
  have hsub3 : M₄ \ M₂ ⊆ N ∪ M₁ ∪ (M₄ \ M₂) ∪ (T \ M₃) := fun x hx => by simp [hx]
  have hsub4 : T \ M₃ ⊆ N ∪ M₁ ∪ (M₄ \ M₂) ∪ (T \ M₃) := fun x hx => by simp [hx]
  have c1 := cover_mono hsub1 ({u, v} : Finset (Fin n))
  have c2 := cover_mono hsub2 ({u, v} : Finset (Fin n))
  have c3 := cover_mono hsub3 ({u, v} : Finset (Fin n))
  have c4 := cover_mono hsub4 ({u, v} : Finset (Fin n))
  split_ifs at htot ⊢ with hg
  · omega
  · omega

end Final

end KeevashRAC
