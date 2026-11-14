/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.CoverUniform

/-! # Deterministic properties of the random greedy cover algorithm

* `usedAfter_adapted`: the state after `k` steps only depends on the first `k` random
  permutations.
* `usedAfter_succ_eq_some_iff`: one step of the algorithm, in terms of `apex`.
* `degIn_union_newEdges_le`: one step increases the `S`-degree of `v` by at most
  `stepIncr p z v ≤ 2`.
* `card_candidates_le`: at most `degIn U u + degIn U v` candidates are excluded.
* `coverTriangles_spec`: if the algorithm does not abort, its output `M^c` is a family of
  edge-disjoint triangles, each consisting of an edge of `L` and two edges of `G*`, covering
  every edge of `L` exactly once, and the graph `S = G* ∩ ⋃ M^c` is the graph of used edges.
-/

@[expose] public section

namespace Keevash

namespace CoverStep

open Finset Pseudorandom Pseudorandom.Keevash Equiv

variable {n : ℕ} (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] {t : ℕ}
  (ends : Fin t → Fin n × Fin n)

theorem usedAfter_succ_of_lt (k : Fin t) (ω : Fin t → Perm (Fin n)) :
    usedAfter Gs ends ((k : ℕ) + 1) ω = (usedAfter Gs ends k ω).bind fun U =>
      (pickFirst (available Gs U (ends k)) (ω k)).map fun z => U ∪ newEdges (ends k) z := by
  rw [usedAfter, dite_eq_left k.2]

theorem usedAfter_succ_of_ge {k : ℕ} (hk : t ≤ k) (ω : Fin t → Perm (Fin n)) :
    usedAfter Gs ends (k + 1) ω = usedAfter Gs ends k ω := by
  rw [usedAfter, dite_eq_right (by omega)]

/-- One step of the algorithm, in terms of the chosen apex. -/
theorem usedAfter_succ_eq_some_iff (k : Fin t) (ω : Fin t → Perm (Fin n))
    (U' : Finset (Sym2 (Fin n))) :
    usedAfter Gs ends ((k : ℕ) + 1) ω = some U' ↔
      ∃ U z, usedAfter Gs ends k ω = some U ∧ apex Gs ends k ω = some z ∧
        U' = U ∪ newEdges (ends k) z := by
  rw [usedAfter_succ_of_lt, apex]
  constructor
  · intro h
    obtain ⟨U, hU, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h2
    exact ⟨U, z, hU, by rw [hU]; exact hz, rfl⟩
  · rintro ⟨U, z, hU, hz, rfl⟩
    rw [hU] at hz ⊢
    simp only [Option.bind_some] at hz ⊢
    rw [hz]
    rfl

theorem apex_mem_available {k : Fin t} {ω : Fin t → Perm (Fin n)} {U : Finset (Sym2 (Fin n))}
    {z : Fin n} (hU : usedAfter Gs ends k ω = some U) (hz : apex Gs ends k ω = some z) :
    z ∈ available Gs U (ends k) := by
  rw [apex, hU, Option.bind_some] at hz
  exact pickFirst_mem hz

theorem apex_eq_pickFirst {k : Fin t} {ω : Fin t → Perm (Fin n)} {U : Finset (Sym2 (Fin n))}
    (hU : usedAfter Gs ends k ω = some U) :
    apex Gs ends k ω = pickFirst (available Gs U (ends k)) (ω k) := by
  rw [apex, hU, Option.bind_some]

theorem mem_candidates {p : Fin n × Fin n} {z : Fin n} :
    z ∈ candidates Gs p ↔ Gs.Adj p.1 z ∧ Gs.Adj p.2 z := by
  simp [candidates]

theorem mem_available {U : Finset (Sym2 (Fin n))} {p : Fin n × Fin n} {z : Fin n} :
    z ∈ available Gs U p ↔ (Gs.Adj p.1 z ∧ Gs.Adj p.2 z) ∧ s(p.1, z) ∉ U ∧ s(p.2, z) ∉ U := by
  simp [available, candidates]

/-- The state after `k` steps depends only on the first `k` coordinates. -/
theorem usedAfter_adapted : ∀ k : ℕ, Adapted k (usedAfter Gs ends k)
  | 0 => fun _ _ _ => rfl
  | k + 1 => by
    intro ω ω' h
    by_cases hk : k < t
    · rw [usedAfter, dite_eq_left hk, usedAfter, dite_eq_left hk,
        usedAfter_adapted k ω ω' (fun i hi => h i (by omega)), h ⟨k, hk⟩ (by simp)]
    · rw [usedAfter, dite_eq_right hk, usedAfter, dite_eq_right hk]
      exact usedAfter_adapted k ω ω' (fun i hi => h i (by omega))

theorem apex_adapted (k : Fin t) : Adapted ((k : ℕ) + 1) (apex Gs ends k) := by
  intro ω ω' h
  rw [apex, apex, usedAfter_adapted Gs ends k ω ω' (fun i hi => h i (by omega)),
    h k (by omega)]

/-- Aborting is permanent. -/
theorem usedAfter_none_mono {ω : Fin t → Perm (Fin n)} {k : ℕ}
    (h : usedAfter Gs ends k ω = none) : ∀ j, k ≤ j → usedAfter Gs ends j ω = none := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    by_cases hjt : j < t
    · have e := usedAfter_succ_of_lt Gs ends ⟨j, hjt⟩ ω
      simp only at e
      rw [e, ih]; rfl
    · rw [usedAfter_succ_of_ge Gs ends (by omega), ih]

/-- The used edge sets increase. -/
theorem usedAfter_mono {ω : Fin t → Perm (Fin n)} {j k : ℕ} (hjk : j ≤ k)
    {U' : Finset (Sym2 (Fin n))} (hk : usedAfter Gs ends k ω = some U') :
    ∃ U, usedAfter Gs ends j ω = some U ∧ U ⊆ U' := by
  induction k, hjk using Nat.le_induction generalizing U' with
  | base => exact ⟨U', hk, subset_rfl⟩
  | succ k _ ih =>
    by_cases hkt : k < t
    · obtain ⟨U, z, hU, -, rfl⟩ :=
        (usedAfter_succ_eq_some_iff Gs ends ⟨k, hkt⟩ ω U').1 hk
      obtain ⟨U₀, h₀, hsub⟩ := ih hU
      exact ⟨U₀, h₀, hsub.trans subset_union_left⟩
    · rw [usedAfter_succ_of_ge Gs ends (by omega)] at hk
      exact ih hk

theorem exists_usedAfter_of_not_aborts {ω : Fin t → Perm (Fin n)}
    (h : ¬ Aborts Gs ends ω) (k : ℕ) (hk : k ≤ t) : ∃ U, usedAfter Gs ends k ω = some U := by
  by_contra hc
  push Not at hc
  exact h (usedAfter_none_mono Gs ends (Option.eq_none_iff_forall_ne_some.2 hc) t hk)

theorem exists_apex_of_not_aborts {ω : Fin t → Perm (Fin n)} (h : ¬ Aborts Gs ends ω)
    (k : Fin t) : ∃ U z, usedAfter Gs ends k ω = some U ∧ apex Gs ends k ω = some z ∧
      usedAfter Gs ends ((k : ℕ) + 1) ω = some (U ∪ newEdges (ends k) z) := by
  obtain ⟨U', hU'⟩ := exists_usedAfter_of_not_aborts Gs ends h ((k : ℕ) + 1) (by omega)
  obtain ⟨U, z, hU, hz, rfl⟩ := (usedAfter_succ_eq_some_iff Gs ends k ω U').1 hU'
  exact ⟨U, z, hU, hz, hU'⟩

/-! ### Degrees -/

/-- The increase of the `S`-degree of `v` caused by a triangle on `p` with apex `z`. -/
def stepIncr (p : Fin n × Fin n) (z v : Fin n) : ℕ :=
  if v = p.1 ∨ v = p.2 then 1 else if v = z then 2 else 0

theorem stepIncr_le_two (p : Fin n × Fin n) (z v : Fin n) : stepIncr p z v ≤ 2 := by
  unfold stepIncr; split_ifs <;> omega

theorem degIn_mono {U U' : Finset (Sym2 (Fin n))} (h : U ⊆ U') (x : Fin n) :
    degIn U x ≤ degIn U' x :=
  card_le_card fun w hw => by
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact h hw

theorem degIn_empty (x : Fin n) : degIn ∅ x = 0 := by
  simp [degIn]

theorem degIn_union_newEdges_le (U : Finset (Sym2 (Fin n))) (p : Fin n × Fin n) {z : Fin n}
    (h1 : z ≠ p.1) (h2 : z ≠ p.2) (v : Fin n) :
    degIn (U ∪ newEdges p z) v ≤ degIn U v + stepIncr p z v := by
  unfold degIn
  have hsub : (univ.filter fun w => s(v, w) ∈ U ∪ newEdges p z) ⊆
      (univ.filter fun w => s(v, w) ∈ U) ∪
        (if v = p.1 ∨ v = p.2 then {z} else if v = z then {p.1, p.2} else ∅) := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and, mem_union, newEdges, mem_insert,
      mem_singleton] at hw ⊢
    rcases hw with hw | hw | hw
    · exact Or.inl hw
    · right
      rcases Sym2.eq_iff.1 hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp [h1, h2]
    · right
      rcases Sym2.eq_iff.1 hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp [h1, h2]
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  gcongr
  unfold stepIncr
  split_ifs
  · simp
  · exact card_le_two
  · simp

/-- At most `degIn U p.1 + degIn U p.2` candidates are excluded. -/
theorem card_candidates_le (U : Finset (Sym2 (Fin n))) (p : Fin n × Fin n) :
    (candidates Gs p).card ≤ (available Gs U p).card + (degIn U p.1 + degIn U p.2) := by
  have hsub : candidates Gs p ⊆ available Gs U p ∪
      ((univ.filter fun w => s(p.1, w) ∈ U) ∪ (univ.filter fun w => s(p.2, w) ∈ U)) := by
    intro z hz
    simp only [mem_union, mem_filter, mem_univ, true_and, available]
    by_cases h1 : s(p.1, z) ∈ U
    · exact Or.inr (Or.inl h1)
    by_cases h2 : s(p.2, z) ∈ U
    · exact Or.inr (Or.inr h2)
    exact Or.inl ⟨hz, h1, h2⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  gcongr
  exact card_union_le _ _

/-! ### The output of the algorithm -/

variable {Gs ends}

theorem mem_coverTriangles {ω : Fin t → Perm (Fin n)} {T : Finset (Fin n)} :
    T ∈ coverTriangles Gs ends ω ↔
      ∃ k z, apex Gs ends k ω = some z ∧ T = {(ends k).1, (ends k).2, z} := by
  simp only [coverTriangles, mem_biUnion, mem_univ, true_and, triangleAt, Option.mem_toFinset,
    Option.mem_def, Option.map_eq_some_iff]
  constructor
  · rintro ⟨k, z, hz, rfl⟩; exact ⟨k, z, hz, rfl⟩
  · rintro ⟨k, z, hz, rfl⟩; exact ⟨k, z, hz, rfl⟩

/-- A pair of distinct points of the triangle `{a, b, z}` is one of its three edges. -/
theorem pair_mem_triangle {a b z x y : Fin n} (hx : x ∈ ({a, b, z} : Finset (Fin n)))
    (hy : y ∈ ({a, b, z} : Finset (Fin n))) (hxy : x ≠ y) :
    s(x, y) = s(a, b) ∨ s(x, y) = s(a, z) ∨ s(x, y) = s(b, z) := by
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    simp_all [Sym2.eq_swap]

/-- The used `G*`-edges after step `k` are in the final edge set. -/
theorem newEdges_subset_final {ω : Fin t → Perm (Fin n)} {k : Fin t}
    {U Uf : Finset (Sym2 (Fin n))} {z : Fin n}
    (hU : usedAfter Gs ends k ω = some U) (hz : apex Gs ends k ω = some z)
    (hf : usedAfter Gs ends t ω = some Uf) : newEdges (ends k) z ⊆ Uf := by
  obtain ⟨U₁, h₁, hsub⟩ := usedAfter_mono Gs ends (show (k : ℕ) + 1 ≤ t by omega) hf
  rw [(usedAfter_succ_eq_some_iff Gs ends k ω _).2 ⟨U, z, hU, hz, rfl⟩] at h₁
  cases h₁
  exact subset_union_right.trans hsub

/-- **Output of the algorithm.**  If the algorithm does not abort, then (with `Uf` its final
set of used `G*`-edges) every member of `M^c` is a triangle `{u, v, z}` on an edge `uv` of `L`
with `uz, vz ∈ G*`; distinct members share at most one vertex (edge-disjointness); every edge of
`L` lies in a member of `M^c`; and `S = G* ∩ ⋃ M^c` is exactly the graph of edges in `Uf`. -/
theorem coverTriangles_spec (L : SimpleGraph (Fin n)) (hord : IsEdgeOrdering L ends)
    (hLGs : ∀ x y, L.Adj x y → ¬ Gs.Adj x y) {ω : Fin t → Perm (Fin n)}
    (h : ¬ Aborts Gs ends ω) :
    ∃ Uf, usedAfter Gs ends t ω = some Uf ∧
      (∀ T ∈ coverTriangles Gs ends ω, ∃ x y z, L.Adj x y ∧ Gs.Adj x z ∧ Gs.Adj y z ∧
        T = {x, y, z}) ∧
      (∀ T₁ ∈ coverTriangles Gs ends ω, ∀ T₂ ∈ coverTriangles Gs ends ω, T₁ ≠ T₂ →
        (T₁ ∩ T₂).card ≤ 1) ∧
      (∀ x y, L.Adj x y → ∃ T ∈ coverTriangles Gs ends ω, x ∈ T ∧ y ∈ T) ∧
      (∀ x y, (coveredPart Gs (coverTriangles Gs ends ω)).Adj x y ↔ s(x, y) ∈ Uf) := by
  obtain ⟨Uf, hUf⟩ := exists_usedAfter_of_not_aborts Gs ends h t le_rfl
  refine ⟨Uf, hUf, ?_, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨k, z, hz, rfl⟩ := mem_coverTriangles.1 hT
    obtain ⟨U, -, hU, -, -⟩ := exists_apex_of_not_aborts Gs ends h k
    have hav := (mem_available Gs).1 (apex_mem_available Gs ends hU hz)
    exact ⟨_, _, z, hord.adj k, hav.1.1, hav.1.2, rfl⟩
  · -- edge-disjointness
    intro T₁ hT₁ T₂ hT₂ hne
    by_contra hlt
    push Not at hlt
    obtain ⟨j, z₁, hz₁, rfl⟩ := mem_coverTriangles.1 hT₁
    obtain ⟨k, z₂, hz₂, rfl⟩ := mem_coverTriangles.1 hT₂
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hlt
    rw [mem_inter] at hx hy
    have key : ∀ (j k : Fin t) (z₁ z₂ : Fin n), apex Gs ends j ω = some z₁ →
        apex Gs ends k ω = some z₂ → (j : ℕ) < k →
        x ∈ ({(ends j).1, (ends j).2, z₁} : Finset (Fin n)) →
        y ∈ ({(ends j).1, (ends j).2, z₁} : Finset (Fin n)) →
        x ∈ ({(ends k).1, (ends k).2, z₂} : Finset (Fin n)) →
        y ∈ ({(ends k).1, (ends k).2, z₂} : Finset (Fin n)) → False := by
      intro j k z₁ z₂ h₁ h₂ hjk hx₁ hy₁ hx₂ hy₂
      obtain ⟨U₁, w, hU₁, hw, hU₁'⟩ := exists_apex_of_not_aborts Gs ends h j
      rw [h₁] at hw
      cases hw
      obtain ⟨U₂, -, hU₂, -, -⟩ := exists_apex_of_not_aborts Gs ends h k
      have hav₁ := (mem_available Gs).1 (apex_mem_available Gs ends hU₁ h₁)
      have hav₂ := (mem_available Gs).1 (apex_mem_available Gs ends hU₂ h₂)
      obtain ⟨V, hV, hVsub⟩ := usedAfter_mono Gs ends (show (j : ℕ) + 1 ≤ k by omega) hU₂
      rw [hU₁'] at hV
      cases hV
      have hnew : ∀ e ∈ newEdges (ends j) z₁, e ∈ U₂ := fun e he =>
        hVsub (mem_union_right _ he)
      have hL₂ : ∀ e, e = s((ends k).1, (ends k).2) → e ≠ s((ends j).1, (ends j).2) := by
        rintro e rfl he
        exact absurd (hord.inj k j he) (by intro hkj; subst hkj; omega)
      rcases pair_mem_triangle hx₁ hy₁ hxy with e1 | e1 | e1 <;>
        rcases pair_mem_triangle hx₂ hy₂ hxy with e2 | e2 | e2
      · exact hL₂ _ e2 e1
      · -- `xy` is an `L`-edge and a `G*`-edge
        have hL : L.Adj x y := by
          rw [← SimpleGraph.mem_edgeSet, e1, SimpleGraph.mem_edgeSet]; exact hord.adj j
        have hG : Gs.Adj x y := by
          rw [← SimpleGraph.mem_edgeSet, e2, SimpleGraph.mem_edgeSet]; exact hav₂.1.1
        exact hLGs _ _ hL hG
      · have hL : L.Adj x y := by
          rw [← SimpleGraph.mem_edgeSet, e1, SimpleGraph.mem_edgeSet]; exact hord.adj j
        have hG : Gs.Adj x y := by
          rw [← SimpleGraph.mem_edgeSet, e2, SimpleGraph.mem_edgeSet]; exact hav₂.1.2
        exact hLGs _ _ hL hG
      · have hL : L.Adj x y := by
          rw [← SimpleGraph.mem_edgeSet, e2, SimpleGraph.mem_edgeSet]; exact hord.adj k
        have hG : Gs.Adj x y := by
          rw [← SimpleGraph.mem_edgeSet, e1, SimpleGraph.mem_edgeSet]; exact hav₁.1.1
        exact hLGs _ _ hL hG
      · exact hav₂.2.1 (e2 ▸ e1 ▸ hnew _ (by simp [newEdges]))
      · exact hav₂.2.2 (e2 ▸ e1 ▸ hnew _ (by simp [newEdges]))
      · have hL : L.Adj x y := by
          rw [← SimpleGraph.mem_edgeSet, e2, SimpleGraph.mem_edgeSet]; exact hord.adj k
        have hG : Gs.Adj x y := by
          rw [← SimpleGraph.mem_edgeSet, e1, SimpleGraph.mem_edgeSet]; exact hav₁.1.2
        exact hLGs _ _ hL hG
      · exact hav₂.2.1 (e2 ▸ e1 ▸ hnew _ (by simp [newEdges]))
      · exact hav₂.2.2 (e2 ▸ e1 ▸ hnew _ (by simp [newEdges]))
    rcases lt_trichotomy (j : ℕ) k with hjk | hjk | hjk
    · exact key j k z₁ z₂ hz₁ hz₂ hjk hx.1 hy.1 hx.2 hy.2
    · have : j = k := Fin.ext hjk
      subst this
      rw [hz₁] at hz₂
      cases hz₂
      exact hne rfl
    · exact key k j z₂ z₁ hz₂ hz₁ hjk hx.2 hy.2 hx.1 hy.1
  · -- covering
    intro x y hxy
    obtain ⟨k, hk⟩ := hord.surj x y hxy
    obtain ⟨U, z, -, hz, -⟩ := exists_apex_of_not_aborts Gs ends h k
    refine ⟨_, mem_coverTriangles.2 ⟨k, z, hz, rfl⟩, ?_⟩
    rcases Sym2.eq_iff.1 hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · -- `S` is the graph of used edges
    intro x y
    constructor
    · rintro ⟨hG, T, hT, hxT, hyT⟩
      obtain ⟨k, z, hz, rfl⟩ := mem_coverTriangles.1 hT
      obtain ⟨U, -, hU, -, -⟩ := exists_apex_of_not_aborts Gs ends h k
      have hsub := newEdges_subset_final hU hz hUf
      rcases pair_mem_triangle hxT hyT (Gs.ne_of_adj hG) with e | e | e
      · exact absurd (show Gs.Adj (ends k).1 (ends k).2 by
          rw [← SimpleGraph.mem_edgeSet, ← e, SimpleGraph.mem_edgeSet]; exact hG)
          (hLGs _ _ (hord.adj k))
      · exact e ▸ hsub (by simp [newEdges])
      · exact e ▸ hsub (by simp [newEdges])
    · intro hxy
      -- every used edge was added at some step
      have : ∀ k ≤ t, ∀ U, usedAfter Gs ends k ω = some U → s(x, y) ∈ U →
          Gs.Adj x y ∧ ∃ T ∈ coverTriangles Gs ends ω, x ∈ T ∧ y ∈ T := by
        intro k
        induction k with
        | zero =>
          intro _ U hU hm
          simp only [usedAfter, Option.some.injEq] at hU
          subst hU
          simp at hm
        | succ k ih =>
          intro hk U' hU' hm
          obtain ⟨U, z, hU, hz, rfl⟩ :=
            (usedAfter_succ_eq_some_iff Gs ends ⟨k, by omega⟩ ω U').1 hU'
          rcases mem_union.1 hm with hm | hm
          · exact ih (by omega) U hU hm
          · have hav := (mem_available Gs).1 (apex_mem_available Gs ends hU hz)
            have hT := mem_coverTriangles.2 ⟨⟨k, by omega⟩, z, hz, rfl⟩
            simp only [newEdges, mem_insert, mem_singleton] at hm
            rcases hm with hm | hm <;> rcases Sym2.eq_iff.1 hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hav.1.1, _, hT, by simp, by simp⟩
            · exact ⟨hav.1.1.symm, _, hT, by simp, by simp⟩
            · exact ⟨hav.1.2, _, hT, by simp, by simp⟩
            · exact ⟨hav.1.2.symm, _, hT, by simp, by simp⟩
      exact this t le_rfl Uf hUf hxy

end CoverStep

end Keevash
