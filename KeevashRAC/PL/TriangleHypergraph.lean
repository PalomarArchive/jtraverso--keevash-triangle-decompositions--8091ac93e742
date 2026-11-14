/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.PL.Defs
public import PseudorandomLib.Defs

/-! # The triangle hypergraph of a graph

For a simple graph `G` on `Fin n`, the triangle hypergraph `triHyper G` has as vertices the
2-subsets of `Fin n` (vertex type `Finset (Fin n)`) and as edges the edge sets
`triEdges t = t.powersetCard 2` of the triangles `t` of `G`. It is 3-uniform, its vertex degrees
are codegrees of `G`, and its codegrees are at most `1`.

For a vertex `x` of `G`, the weight function `vtxWeight x` counts the 2-subsets of a hyperedge
that contain `x`. Its total weight on a set of hyperedges is the sum of the hypergraph degrees
of the 2-sets containing `x` (`weight_vtxWeight`).
-/

@[expose] public section

namespace Pseudorandom

namespace Keevash

open Finset

variable {n : ℕ}

/-- The three edges (2-subsets) of a triangle `t`. -/
def triEdges (t : Finset (Fin n)) : Finset (Finset (Fin n)) := t.powersetCard 2

/-- The triangle hypergraph: one 3-edge `triEdges t` for every triangle `t` of `G`. -/
def triHyper (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Finset (Finset (Fin n))) :=
  (G.cliqueFinset 3).image triEdges

/-- The weight function of a vertex `x` of `G`: the number of 2-sets of `e` containing `x`. -/
def vtxWeight (x : Fin n) (e : Finset (Finset (Fin n))) : ℝ :=
  ((e.filter (fun v => x ∈ v)).card : ℝ)

theorem mem_triEdges {t v : Finset (Fin n)} : v ∈ triEdges t ↔ v ⊆ t ∧ v.card = 2 :=
  mem_powersetCard

theorem triEdges_inj {s t : Finset (Fin n)} (hs : 2 ≤ s.card) (ht : 2 ≤ t.card)
    (h : triEdges s = triEdges t) : s = t := by
  have key : ∀ s t : Finset (Fin n), 2 ≤ s.card → triEdges s = triEdges t → s ⊆ t := by
    intro s t hs h a ha
    obtain ⟨b, hb, hba⟩ := exists_mem_ne (by omega : 1 < s.card) a
    have hmem : ({a, b} : Finset (Fin n)) ∈ triEdges s :=
      mem_triEdges.2 ⟨insert_subset ha (singleton_subset_iff.2 hb),
        card_pair (Ne.symm hba)⟩
    rw [h] at hmem
    exact (mem_triEdges.1 hmem).1 (by simp)
  exact Subset.antisymm (key s t hs h) (key t s ht h.symm)

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem adj_of_mem_clique {t : Finset (Fin n)} (ht : t ∈ G.cliqueFinset 3) {x y : Fin n}
    (hx : x ∈ t) (hy : y ∈ t) (hxy : x ≠ y) : G.Adj x y :=
  (SimpleGraph.mem_cliqueFinset_iff.1 ht).isClique (mem_coe.2 hx) (mem_coe.2 hy) hxy

theorem card_of_mem_clique {t : Finset (Fin n)} (ht : t ∈ G.cliqueFinset 3) : t.card = 3 :=
  (SimpleGraph.mem_cliqueFinset_iff.1 ht).card_eq

theorem triHyper_uniform : IsUniform (triHyper G) 3 := by
  intro e he
  obtain ⟨t, ht, rfl⟩ := mem_image.1 he
  rw [triEdges, card_powersetCard, card_of_mem_clique G ht]
  rfl

theorem triHyper_codegree_le_one (u v : Finset (Fin n)) (huv : u ≠ v) :
    codegree (triHyper G) u v ≤ 1 := by
  unfold codegree
  rw [card_le_one]
  have key : ∀ e ∈ (triHyper G).filter (fun e => u ∈ e ∧ v ∈ e), ∃ t, e = triEdges t ∧
      t = u ∪ v := by
    intro e he
    simp only [mem_filter] at he
    obtain ⟨he1, hu, hv⟩ := he
    obtain ⟨t, ht, rfl⟩ := mem_image.1 he1
    refine ⟨t, rfl, ?_⟩
    obtain ⟨hut, hu2⟩ := mem_triEdges.1 hu
    obtain ⟨hvt, hv2⟩ := mem_triEdges.1 hv
    have h3 : 3 ≤ (u ∪ v).card := by
      by_contra hlt
      have e1 : u = u ∪ v := eq_of_subset_of_card_le subset_union_left (by omega)
      have e2 : v = u ∪ v := eq_of_subset_of_card_le subset_union_right (by omega)
      exact huv (e1.trans e2.symm)
    exact (eq_of_subset_of_card_le (union_subset hut hvt)
      (by rw [card_of_mem_clique G ht]; exact h3)).symm
  intro a ha b hb
  obtain ⟨s, rfl, rfl⟩ := key a ha
  obtain ⟨t, rfl, ht⟩ := key b hb
  rw [ht]

/-- The triangles through an edge `xy`. -/
theorem triHyper_filter_pair_subset {x y : Fin n} (hxy : x ≠ y) :
    (triHyper G).filter (fun e => ({x, y} : Finset (Fin n)) ∈ e) ⊆
      (univ.filter (fun z => G.Adj x z ∧ G.Adj y z)).image
        (fun z => triEdges (insert z {x, y})) := by
  intro e he
  simp only [mem_filter] at he
  obtain ⟨t, ht, rfl⟩ := mem_image.1 he.1
  obtain ⟨hsub, -⟩ := mem_triEdges.1 he.2
  have hc : (t \ {x, y}).card = 1 := by
    rw [card_sdiff_of_subset hsub, card_of_mem_clique G ht, card_pair hxy]
  obtain ⟨z, hz⟩ := card_eq_one.1 hc
  have hzt : z ∈ t \ {x, y} := by rw [hz]; simp
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hzt
  obtain ⟨hzt, hzx, hzy⟩ := hzt
  have hxt : x ∈ t := hsub (by simp)
  have hyt : y ∈ t := hsub (by simp)
  refine mem_image.2 ⟨z, ?_, ?_⟩
  · simp only [mem_filter, mem_univ, true_and]
    exact ⟨adj_of_mem_clique G ht hxt hzt (Ne.symm hzx),
      adj_of_mem_clique G ht hyt hzt (Ne.symm hzy)⟩
  · congr 1
    rw [insert_eq, ← hz, sdiff_union_of_subset hsub]

theorem triHyper_degree_pair_le {x y : Fin n} (hxy : x ≠ y) :
    degree (triHyper G) {x, y} ≤ commonNbrCount G x y := by
  unfold degree commonNbrCount
  exact (card_le_card (triHyper_filter_pair_subset G hxy)).trans card_image_le

theorem triHyper_degree_le (v : Finset (Fin n)) (D : ℝ)
    (hD : ∀ x y, x ≠ y → (commonNbrCount G x y : ℝ) ≤ D) (hD0 : 0 ≤ D) :
    (degree (triHyper G) v : ℝ) ≤ D := by
  by_cases h2 : v.card = 2
  · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h2
    exact (Nat.cast_le.2 (triHyper_degree_pair_le G hxy)).trans (hD x y hxy)
  · have : degree (triHyper G) v = 0 := by
      unfold degree
      rw [card_eq_zero, filter_eq_empty_iff]
      intro e he hv
      obtain ⟨t, -, rfl⟩ := mem_image.1 he
      exact h2 (mem_triEdges.1 hv).2
    rw [this]; simpa using hD0

theorem commonNbrCount_le_triHyper_degree {x y : Fin n} (hxy : G.Adj x y) :
    commonNbrCount G x y ≤ degree (triHyper G) {x, y} := by
  unfold degree commonNbrCount
  have hne : x ≠ y := G.ne_of_adj hxy
  apply card_le_card_of_injOn (fun z => triEdges (insert z {x, y}))
  · intro z hz
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz
    simp only [coe_filter, Set.mem_ofPred_eq, triHyper]
    refine ⟨mem_image.2 ⟨insert z {x, y}, ?_, rfl⟩, mem_triEdges.2 ⟨by intro w; simp; tauto,
      card_pair hne⟩⟩
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
    exact ⟨hz.1.symm, hz.2.symm, hxy⟩
  · intro z₁ hz₁ z₂ hz₂ h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz₁ hz₂
    have hc : ∀ z, G.Adj x z → G.Adj y z → 2 ≤ (insert z {x, y} : Finset (Fin n)).card := by
      intro z _ _
      exact (card_pair hne).symm.le.trans (card_le_card (subset_insert _ _))
    have := triEdges_inj (hc z₁ hz₁.1 hz₁.2) (hc z₂ hz₂.1 hz₂.2) h
    have hz : z₁ ∈ (insert z₂ {x, y} : Finset (Fin n)) := by rw [← this]; simp
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with h | h | h
    · exact h
    · exact absurd (h ▸ hz₁.1) (G.loopless.irrefl x)
    · exact absurd (h ▸ hz₁.2) (G.loopless.irrefl y)

/-- Double counting: the total `vtxWeight x` weight of a set `F` of hyperedges is the sum of the
degrees in `F` of the 2-sets containing `x`. -/
theorem weight_vtxWeight (x : Fin n) (F : Finset (Finset (Finset (Fin n)))) :
    weight (vtxWeight x) F = ∑ v ∈ univ.filter (fun v : Finset (Fin n) => x ∈ v),
      (degree F v : ℝ) := by
  unfold weight vtxWeight degree
  have h1 : ∀ e : Finset (Finset (Fin n)), ((e.filter (fun v => x ∈ v)).card : ℝ) =
      ∑ v ∈ univ.filter (fun v : Finset (Fin n) => x ∈ v), if v ∈ e then (1 : ℝ) else 0 := by
    intro e
    rw [sum_boole]
    congr 2
    ext v
    simp only [mem_filter, mem_univ, true_and]
    exact and_comm
  have h2 : ∀ v : Finset (Fin n), ((F.filter (fun e => v ∈ e)).card : ℝ) =
      ∑ e ∈ F, if v ∈ e then (1 : ℝ) else 0 := by
    intro v
    rw [sum_boole]
  rw [sum_congr rfl fun e _ => h1 e, sum_congr rfl fun v _ => h2 v]
  exact sum_comm

/-- The total weight of a vertex `x` in the triangle hypergraph is at least
`deg(x) · L` if every edge at `x` lies in at least `L` triangles. -/
theorem nbrCount_mul_le_weight (x : Fin n) (L : ℝ)
    (hL : ∀ y, G.Adj x y → L ≤ (commonNbrCount G x y : ℝ)) :
    (nbrCount G x : ℝ) * L ≤ weight (vtxWeight x) (triHyper G) := by
  rw [weight_vtxWeight]
  have hinj : Set.InjOn (fun y : Fin n => ({x, y} : Finset (Fin n)))
      (univ.filter (fun y => G.Adj x y) : Finset (Fin n)) := by
    intro y₁ hy₁ y₂ hy₂ h
    have h₁ : G.Adj x y₁ := (mem_filter.1 (mem_coe.1 hy₁)).2
    have : y₁ ∈ ({x, y₂} : Finset (Fin n)) := by
      rw [← show ({x, y₁} : Finset (Fin n)) = {x, y₂} from h]; exact mem_insert_of_mem
        (mem_singleton_self _)
    rcases mem_insert.1 this with h' | h'
    · exact absurd (h' ▸ h₁) (G.loopless.irrefl x)
    · exact mem_singleton.1 h'
  have hsub : (univ.filter (fun y => G.Adj x y)).image (fun y => ({x, y} : Finset (Fin n))) ⊆
      univ.filter (fun v : Finset (Fin n) => x ∈ v) := by
    intro v hv
    obtain ⟨y, -, rfl⟩ := mem_image.1 hv
    exact mem_filter.2 ⟨mem_univ _, mem_insert_self _ _⟩
  have hcard : (nbrCount G x : ℝ) * L = ∑ y ∈ univ.filter (fun y => G.Adj x y), L := by
    rw [sum_const, nsmul_eq_mul]; rfl
  rw [hcard]
  calc ∑ y ∈ univ.filter (fun y => G.Adj x y), L
      ≤ ∑ y ∈ univ.filter (fun y => G.Adj x y), (degree (triHyper G) {x, y} : ℝ) := by
        refine sum_le_sum fun y hy => ?_
        exact (hL y (mem_filter.1 hy).2).trans
          (Nat.cast_le.2 (commonNbrCount_le_triHyper_degree G (mem_filter.1 hy).2))
    _ = ∑ v ∈ (univ.filter (fun y => G.Adj x y)).image (fun y => ({x, y} : Finset (Fin n))),
          (degree (triHyper G) v : ℝ) := by
        rw [sum_image hinj]
    _ ≤ ∑ v ∈ univ.filter (fun v : Finset (Fin n) => x ∈ v), (degree (triHyper G) v : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro v _ _
        exact Nat.cast_nonneg _

theorem vtxWeight_le_three (x : Fin n) {e : Finset (Finset (Fin n))} (he : e ∈ triHyper G) :
    vtxWeight x e ≤ 3 := by
  unfold vtxWeight
  have := triHyper_uniform G e he
  have h := card_filter_le e (fun v => x ∈ v)
  rw [this] at h
  exact_mod_cast h

theorem vtxWeight_nonneg (x : Fin n) (e : Finset (Finset (Fin n))) : 0 ≤ vtxWeight x e :=
  Nat.cast_nonneg _

/-- The triangles selected by a set `M` of hyperedges. -/
def selTriangles (M : Finset (Finset (Finset (Fin n)))) : Finset (Finset (Fin n)) :=
  (G.cliqueFinset 3).filter (fun t => triEdges t ∈ M)

theorem selTriangles_subset (M : Finset (Finset (Finset (Fin n)))) :
    ∀ t ∈ selTriangles G M, t ∈ G.cliqueFinset 3 :=
  fun _ ht => (mem_filter.1 ht).1

theorem selTriangles_inter_card (M : Finset (Finset (Finset (Fin n)))) (hM : IsMatching M) :
    ∀ s ∈ selTriangles G M, ∀ t ∈ selTriangles G M, s ≠ t → (s ∩ t).card ≤ 1 := by
  intro s hs t ht hst
  simp only [selTriangles, mem_filter] at hs ht
  by_contra hlt
  obtain ⟨w, hw, hw2⟩ := exists_subset_card_eq (show 2 ≤ (s ∩ t).card by omega)
  have hne : triEdges s ≠ triEdges t := fun h => hst (triEdges_inj
    (by rw [card_of_mem_clique G hs.1]; omega) (by rw [card_of_mem_clique G ht.1]; omega) h)
  have hdis := hM _ hs.2 _ ht.2 hne
  have h1 : w ∈ triEdges s := mem_triEdges.2 ⟨hw.trans inter_subset_left, hw2⟩
  have h2 : w ∈ triEdges t := mem_triEdges.2 ⟨hw.trans inter_subset_right, hw2⟩
  exact disjoint_left.1 hdis h1 h2

/-- The neighbours `y` of `x` such that `xy` is covered by a selected triangle. -/
def coveredNbrs (N : Finset (Finset (Fin n))) (x : Fin n) : Finset (Fin n) :=
  univ.filter (fun y => G.Adj x y ∧ ∃ t ∈ N, x ∈ t ∧ y ∈ t)

theorem nbrCount_leave_add (N : Finset (Finset (Fin n))) (x : Fin n) :
    nbrCount (leave G N) x + (coveredNbrs G N x).card = nbrCount G x := by
  unfold nbrCount coveredNbrs
  have h := card_filter_add_card_filter_not (s := univ.filter (fun w => G.Adj x w))
    (fun y => ∃ t ∈ N, x ∈ t ∧ y ∈ t)
  rw [filter_filter, filter_filter] at h
  have e1 : univ.filter (fun w => (leave G N).Adj x w) =
      univ.filter (fun y => G.Adj x y ∧ ¬ ∃ t ∈ N, x ∈ t ∧ y ∈ t) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, leave, not_exists, not_and]
  rw [e1]; omega

/-- The weight of a vertex `x` on a matching of the triangle hypergraph is at most the number of
edges at `x` covered by the selected triangles. -/
theorem weight_matching_le (M : Finset (Finset (Finset (Fin n)))) (hMH : M ⊆ triHyper G)
    (hM : IsMatching M) (x : Fin n) :
    weight (vtxWeight x) M ≤ ((coveredNbrs G (selTriangles G M) x).card : ℝ) := by
  rw [weight_vtxWeight]
  set B := (coveredNbrs G (selTriangles G M) x).image (fun y => ({x, y} : Finset (Fin n)))
  have hpt : ∀ v : Finset (Fin n), x ∈ v → (degree M v : ℝ) ≤ if v ∈ B then 1 else 0 := by
    intro v hxv
    by_cases h0 : degree M v = 0
    · rw [h0]; split_ifs <;> norm_num
    obtain ⟨e, he⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
    simp only [mem_filter] at he
    have hle : degree M v ≤ 1 := by
      unfold degree
      rw [card_le_one]
      intro a ha b hb
      simp only [mem_filter] at ha hb
      by_contra hab
      exact disjoint_left.1 (hM a ha.1 b hb.1 hab) ha.2 hb.2
    have hB : v ∈ B := by
      obtain ⟨t, ht, hte⟩ := mem_image.1 (hMH he.1)
      have htN : t ∈ selTriangles G M := mem_filter.2 ⟨ht, hte ▸ he.1⟩
      obtain ⟨hvt, hv2⟩ := mem_triEdges.1 (hte ▸ he.2)
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hv2
      have hat : a ∈ t := hvt (by simp)
      have hbt : b ∈ t := hvt (by simp)
      simp only [mem_insert, mem_singleton] at hxv
      rcases hxv with rfl | rfl
      · refine mem_image.2 ⟨b, ?_, rfl⟩
        simp only [coveredNbrs, mem_filter, mem_univ, true_and]
        exact ⟨adj_of_mem_clique G ht hat hbt hab, t, htN, hat, hbt⟩
      · refine mem_image.2 ⟨a, ?_, pair_comm _ _⟩
        simp only [coveredNbrs, mem_filter, mem_univ, true_and]
        exact ⟨adj_of_mem_clique G ht hbt hat (Ne.symm hab), t, htN, hbt, hat⟩
    rw [ite_eq_left_iff.2 (fun h => absurd hB h)]; exact_mod_cast hle
  calc ∑ v ∈ univ.filter (fun v : Finset (Fin n) => x ∈ v), (degree M v : ℝ)
      ≤ ∑ v ∈ univ.filter (fun v : Finset (Fin n) => x ∈ v), if v ∈ B then (1 : ℝ) else 0 :=
        sum_le_sum fun v hv => hpt v (mem_filter.1 hv).2
    _ ≤ ∑ v, if v ∈ B then (1 : ℝ) else 0 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by split_ifs <;> norm_num
    _ = (B.card : ℝ) := by rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := by exact_mod_cast card_image_le

end Keevash

end Pseudorandom
