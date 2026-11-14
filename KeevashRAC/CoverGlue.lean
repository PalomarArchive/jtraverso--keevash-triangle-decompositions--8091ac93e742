/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.Bridge
public import KeevashRAC.FinalAssembly

/-!
# The Cover step

* `exists_edgeOrdering`: the edges of a graph can be listed.
* `cover_stage`: for large `n`, under the hypotheses of Lemma 2.9 there is a family `M^c` of
  triangles of `G` covering every edge of `L` and of the spill `S = G* ∩ ⋃ M^c` exactly once and
  nothing else, with `S ⊆ G*` `c₂`-bounded.
-/

@[expose] public section

namespace KeevashRAC

open Finset Keevash Keevash.CoverStep

namespace CoverGlue

variable {n : ℕ}

/-- **The edges of a graph can be listed.** -/
theorem exists_edgeOrdering (L : SimpleGraph (Fin n)) [DecidableRel L.Adj] :
    ∃ t, ∃ ends : Fin t → Fin n × Fin n, IsEdgeOrdering L ends := by
  classical
  let e := L.edgeFinset.equivFin
  refine ⟨L.edgeFinset.card, fun i => Quot.out (e.symm i).1, ⟨fun i => ?_, fun i j h => ?_,
    fun x y hxy => ?_⟩⟩
  · have hmem := (e.symm i).2
    have hq : s((Quot.out (e.symm i).1).1, (Quot.out (e.symm i).1).2) = (e.symm i).1 :=
      Quot.out_eq _
    rw [← hq, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hmem
    exact hmem
  · have hq : ∀ k, s((Quot.out (e.symm k).1).1, (Quot.out (e.symm k).1).2) = (e.symm k).1 :=
      fun k => Quot.out_eq _
    rw [hq, hq] at h
    exact e.symm.injective (Subtype.ext h)
  · have hmem : s(x, y) ∈ L.edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hxy
    refine ⟨e ⟨s(x, y), hmem⟩, ?_⟩
    have hq : s((Quot.out (e.symm (e ⟨s(x, y), hmem⟩)).1).1,
        (Quot.out (e.symm (e ⟨s(x, y), hmem⟩)).1).2) = (e.symm (e ⟨s(x, y), hmem⟩)).1 :=
      Quot.out_eq _
    rw [hq, Equiv.symm_apply_apply]

/-- **The cover of `M^c`.** -/
theorem cover_Mc {Gs L : SimpleGraph (Fin n)} [DecidableRel Gs.Adj] [DecidableRel L.Adj]
    (Mc : Finset (Finset (Fin n)))
    (hT : ∀ T ∈ Mc, ∃ x y z, L.Adj x y ∧ Gs.Adj x z ∧ Gs.Adj y z ∧ T = {x, y, z})
    (hdisj : ∀ T₁ ∈ Mc, ∀ T₂ ∈ Mc, T₁ ≠ T₂ → (T₁ ∩ T₂).card ≤ 1)
    (hcov : ∀ x y, L.Adj x y → ∃ T ∈ Mc, x ∈ T ∧ y ∈ T) {u v : Fin n} (huv : u ≠ v) :
    cover Mc {u, v} = if L.Adj u v ∨ (coveredPart Gs Mc).Adj u v then 1 else 0 := by
  classical
  have hle := (pairwise_inter_le_one_iff_cover_le_one Mc).1 hdisj {u, v} (card_pair huv)
  split_ifs with h
  · rcases h with h | h
    · obtain ⟨T, hT', hu, hv⟩ := hcov u v h
      have := Final.one_le_cover hT' (Final.pair_sub hu hv)
      omega
    · obtain ⟨-, T, hT', hu, hv⟩ := h
      have := Final.one_le_cover hT' (Final.pair_sub hu hv)
      omega
  · unfold cover
    rw [card_eq_zero, filter_eq_empty_iff]
    intro T hT' hsub
    have hu := hsub (mem_insert_self _ _)
    have hv := hsub (by simp : v ∈ ({u, v} : Finset (Fin n)))
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := hT T hT'
    apply h
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact Or.inl hxy
    · exact Or.inr ⟨hxz, _, hT', by simp, by simp⟩
    · exact Or.inl hxy.symm
    · exact absurd rfl huv
    · exact Or.inr ⟨hyz, _, hT', by simp, by simp⟩
    · exact Or.inr ⟨hxz.symm, _, hT', by simp, by simp⟩
    · exact Or.inr ⟨hyz.symm, _, hT', by simp, by simp⟩
    · exact absurd rfl huv

/-- **The Cover step.** -/
theorem cover_stage {a : ℝ} (ha : a < 1) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (G Gs L : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel Gs.Adj]
      [DecidableRel L.Adj] (c c₁ c₂ γ : ℝ),
      Gs ≤ G → (∀ x y, L.Adj x y → G.Adj x y) →
      Pseudorandom.Keevash.IsPairTypical G Gs (6 * c) 16 →
      |Pseudorandom.Keevash.density Gs - γ * Pseudorandom.Keevash.density G ^ 3| ≤
        3 * c * (γ * Pseudorandom.Keevash.density G ^ 3) → 1 / 4 < γ →
      (∀ x y, L.Adj x y → ¬ Gs.Adj x y) → Pseudorandom.Keevash.IsBounded L c₁ →
      c ≤ 1 / 100 → c₁ ≤ Pseudorandom.Keevash.density G ^ 12 / 10 ^ 4 →
      c₂ = 10 ^ 2 * c₁ / Pseudorandom.Keevash.density G ^ 6 →
      (n : ℝ) ^ (-a) ≤ c₂ →
      ∃ Mc : Finset (Finset (Fin n)), (∀ T ∈ Mc, T ∈ G.cliqueFinset 3) ∧
        (∀ u v : Fin n, u ≠ v →
          cover Mc {u, v} = if L.Adj u v ∨ (coveredPart Gs Mc).Adj u v then 1 else 0) ∧
        coveredPart Gs Mc ≤ Gs ∧ Pseudorandom.Keevash.IsBounded (coveredPart Gs Mc) c₂ := by
  obtain ⟨β, hβ, n₁, h29⟩ := Keevash.lemma_2_9 ha
  refine ⟨max n₁ 1, fun n hn G Gs L _ _ _ c c₁ c₂ γ hGs hLG hty hdens hγ hLGs hLb hc hc₁ hc₂
    hna => ?_⟩
  classical
  obtain ⟨t, ends, hord⟩ := exists_edgeOrdering L
  have hp := h29 n (le_of_max_le_left hn) G Gs L ends c c₁ c₂ γ hty hdens hγ hLGs hLb hord hc
    hc₁ hc₂ hna
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := le_of_max_le_right hn; omega)
  have hlt : Pseudorandom.pProb (unifPerm t n) (fun ω => ¬ CoverSucceeds Gs ends c₂ ω) < 1 := by
    refine hp.trans_lt ?_
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (neg_lt_zero.2 (Real.rpow_pos_of_pos hnr β))
  obtain ⟨ω, -, hω⟩ := Pseudorandom.exists_of_pProb_lt_one (unifPerm_isPMF t n) hlt
  obtain ⟨habort, hbd⟩ := not_not.1 hω
  obtain ⟨Uf, -, hT, hdisj, hcov, -⟩ := coverTriangles_spec (Gs := Gs) (ends := ends) L hord hLGs habort
  refine ⟨coverTriangles Gs ends ω, fun T hT' => ?_, fun u v huv => cover_Mc _ hT hdisj hcov huv,
    fun x y h => h.1, hbd⟩
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := hT T hT'
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
  exact ⟨hLG x y hxy, hGs hxz, hGs hyz⟩

end CoverGlue

end KeevashRAC
