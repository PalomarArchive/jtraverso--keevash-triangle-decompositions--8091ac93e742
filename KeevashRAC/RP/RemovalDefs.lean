/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PseudorandomLib.Freedman
public import KeevashRAC.PL.Defs
public import KeevashRAC.RP.LowerBound

/-!
# The triangle removal process: the model

We model the triangle removal process on `K_n`, run for `N` steps, on the finite product
probability space `Fin N → Fin (L n)` of `PseudorandomLib/FiniteProb.lean`, all coordinates being
independent and uniform on `Fin (L n)`, where `L n = (C(n,3))!`.

At step `k` the current graph is `graph N ω k` (with `graph N ω 0 = K_n`), and the triangle
deleted at step `k` is `sel (graph N ω k) (ω k)`, where `sel G a` is the triangle of `G` with
index `a mod T` in a fixed enumeration of the `T` triangles of `G` (and `∅`, i.e. nothing is
deleted, if `G` has no triangle).  Since every possible number of triangles `T ≤ C(n,3)` divides
`L n`, this selection rule is *exactly* uniform: given the first `k` choices, the triangle deleted
at step `k` is a uniformly random triangle of the current graph (`step_uniform`).

The graph after a step is `leave G {t}` (the edges of `G` not contained in `t`), reusing
`Pseudorandom.Keevash.leave`.
-/

@[expose] public section

open Finset Pseudorandom Pseudorandom.Keevash

namespace Keevash

namespace Removal

variable {n : ℕ}

/-- The triangles (3-cliques, as 3-element vertex sets) of `G`. -/
noncomputable def triangles (G : SimpleGraph (Fin n)) : Finset (Finset (Fin n)) := by
  classical exact G.cliqueFinset 3

theorem mem_triangles {G : SimpleGraph (Fin n)} {t : Finset (Fin n)} :
    t ∈ triangles G ↔ G.IsNClique 3 t := by
  classical
  unfold triangles
  convert SimpleGraph.mem_cliqueFinset_iff (G := G) (n := 3) (s := t)

theorem card_of_mem_triangles {G : SimpleGraph (Fin n)} {t : Finset (Fin n)}
    (ht : t ∈ triangles G) : t.card = 3 :=
  (mem_triangles.1 ht).card_eq

theorem adj_of_mem_triangles {G : SimpleGraph (Fin n)} {t : Finset (Fin n)}
    (ht : t ∈ triangles G) {x y : Fin n} (hx : x ∈ t) (hy : y ∈ t) (hxy : x ≠ y) :
    G.Adj x y :=
  (mem_triangles.1 ht).isClique hx hy hxy

theorem card_triangles_le (G : SimpleGraph (Fin n)) : (triangles G).card ≤ n.choose 3 := by
  classical
  unfold triangles
  convert SimpleGraph.card_cliqueFinset_le (G := G) (n := 3) using 2
  · simp

/-- The number of neighbours of `v` (instance-free version of `nbrCount`). -/
noncomputable def deg (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := by
  classical exact (univ.filter (fun w => G.Adj v w)).card

/-- The number of common neighbours of `u` and `v` (instance-free version of
`commonNbrCount`). -/
noncomputable def codeg (G : SimpleGraph (Fin n)) (u v : Fin n) : ℕ := by
  classical exact (univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card

theorem nbrCount_eq_deg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    nbrCount G v = deg G v := by
  unfold nbrCount deg; congr 1; ext; simp

theorem commonNbrCount_eq_codeg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    commonNbrCount G u v = codeg G u v := by
  unfold commonNbrCount codeg; congr 1; ext; simp

/-- The size of the uniform random choice made at each step: `L n = C(n,3)!`, divisible by
every possible number of triangles. -/
def L (n : ℕ) : ℕ := (n.choose 3).factorial

theorem L_pos (n : ℕ) : 0 < L n := Nat.factorial_pos _

theorem card_triangles_dvd_L (G : SimpleGraph (Fin n)) (h : 0 < (triangles G).card) :
    (triangles G).card ∣ L n :=
  Nat.dvd_factorial h (card_triangles_le G)

/-- The selection rule: `a ∈ Fin (L n)` selects the triangle of index `a mod T` in a fixed
enumeration of the `T` triangles of `G` (or `∅` if `T = 0`). -/
noncomputable def sel (G : SimpleGraph (Fin n)) (a : Fin (L n)) : Finset (Fin n) :=
  if h : 0 < (triangles G).card then
    ((triangles G).equivFin.symm ⟨a.val % (triangles G).card, Nat.mod_lt _ h⟩).val
  else ∅

theorem sel_mem {G : SimpleGraph (Fin n)} (h : 0 < (triangles G).card) (a : Fin (L n)) :
    sel G a ∈ triangles G := by
  unfold sel; rw [dite_eq_left h]; exact Subtype.property _

theorem sel_of_not_pos {G : SimpleGraph (Fin n)} (h : ¬ 0 < (triangles G).card)
    (a : Fin (L n)) : sel G a = ∅ := by
  unfold sel; rw [dite_eq_right h]

theorem card_sel_le (G : SimpleGraph (Fin n)) (a : Fin (L n)) : (sel G a).card ≤ 3 := by
  by_cases h : 0 < (triangles G).card
  · exact (card_of_mem_triangles (sel_mem h a)).le
  · rw [sel_of_not_pos h]; simp

/-- In `Fin (m * T)`, exactly `m` elements are congruent to `r` modulo `T`. -/
theorem card_filter_mod_eq (m T r : ℕ) (hr : r < T) :
    (univ.filter (fun a : Fin (m * T) => a.val % T = r)).card = m := by
  classical
  have hT : 0 < T := by omega
  let e : Fin m × Fin T ≃ Fin (m * T) := finProdFinEquiv
  have he : ∀ x : Fin m × Fin T, (e x).val = x.2 + T * x.1 := fun x => rfl
  have : (univ.filter (fun a : Fin (m * T) => a.val % T = r)).map e.symm.toEmbedding =
      (univ : Finset (Fin m)) ×ˢ {(⟨r, hr⟩ : Fin T)} := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding, mem_product,
      mem_singleton]
    constructor
    · rintro ⟨a, ha, rfl⟩
      apply Fin.ext
      have h1 := he (e.symm a)
      rw [Equiv.apply_symm_apply] at h1
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (e.symm a).2.2] at ha
      exact ha
    · intro hx
      refine ⟨e x, ?_, by simp⟩
      rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.2.2, hx]
  rw [← card_map e.symm.toEmbedding, this, card_product]
  simp

/-- Each triangle is selected by exactly `L n / T` of the `L n` values of the uniform choice. -/
theorem card_sel_eq {G : SimpleGraph (Fin n)} (h : 0 < (triangles G).card)
    {t : Finset (Fin n)} (ht : t ∈ triangles G) :
    (univ.filter (fun a : Fin (L n) => sel G a = t)).card = L n / (triangles G).card := by
  classical
  set T := (triangles G).card with hTdef
  obtain ⟨m, hm⟩ := card_triangles_dvd_L G h
  set i := (triangles G).equivFin ⟨t, ht⟩ with hi
  have key : ∀ a : Fin (L n), sel G a = t ↔ a.val % T = i.val := by
    intro a
    unfold sel
    rw [dite_eq_left h]
    constructor
    · intro hs
      have : (triangles G).equivFin.symm ⟨a.val % T, Nat.mod_lt _ h⟩ = ⟨t, ht⟩ := Subtype.ext hs
      rw [hi, ← this, Equiv.apply_symm_apply]
    · intro hs
      have : (⟨a.val % T, Nat.mod_lt _ h⟩ : Fin T) = i := Fin.ext hs
      rw [this, hi, Equiv.symm_apply_apply]
  simp_rw [key]
  have hL : L n = m * T := by rw [hm, Nat.mul_comm]
  rw [Nat.div_eq_of_eq_mul_left h hL]
  have := card_filter_mod_eq m T i.val i.2
  rw [← this]
  apply card_bij (fun a _ => (⟨a.val, by rw [← hL]; exact a.2⟩ : Fin (m * T)))
  · intro a ha; simpa using ha
  · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
  · intro b hb
    exact ⟨⟨b.val, by rw [hL]; exact b.2⟩, by simpa using hb, rfl⟩

/-- **Uniformity of the selection rule.**  Averaging any function of the selected triangle over
the uniform choice `a ∈ Fin (L n)` gives its average over the triangles of `G`. -/
theorem sum_sel_eq {G : SimpleGraph (Fin n)} (h : 0 < (triangles G).card)
    (f : Finset (Fin n) → ℝ) :
    ∑ a : Fin (L n), (1 / (L n : ℝ)) * f (sel G a) =
      (1 / ((triangles G).card : ℝ)) * ∑ t ∈ triangles G, f t := by
  classical
  have hL : (0 : ℝ) < L n := by exact_mod_cast L_pos n
  have hT : (0 : ℝ) < (triangles G).card := by exact_mod_cast h
  rw [← mul_sum]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := triangles G) (g := sel G)
    (fun a _ => sel_mem h a)]
  have : ∀ t ∈ triangles G, ∑ a ∈ univ.filter (fun a => sel G a = t), f (sel G a) =
      (L n / (triangles G).card : ℕ) * f t := by
    intro t ht
    rw [sum_congr rfl (fun a ha => by rw [(mem_filter.1 ha).2]), sum_const, card_sel_eq h ht,
      nsmul_eq_mul]
  have hdiv : ((L n / (triangles G).card : ℕ) : ℝ) = (L n : ℝ) / (triangles G).card := by
    rw [Nat.cast_div (card_triangles_dvd_L G h) hT.ne']
  rw [sum_congr rfl this, ← mul_sum, hdiv, ← mul_assoc]
  congr 1
  field_simp

/-! ## The process -/

/-- The uniform distribution on `Fin (L n)` at each of the `N` steps. -/
noncomputable def unif (n N : ℕ) : Fin N → Fin (L n) → ℝ := fun _ _ => 1 / (L n : ℝ)

theorem isPMF_unif (n N : ℕ) : IsPMF (unif n N) := by
  refine ⟨fun _ _ => by unfold unif; positivity, fun _ => ?_⟩
  unfold unif
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (0 : ℝ) < L n := by exact_mod_cast L_pos n
  field_simp

/-- The graph after `k` steps of the triangle removal process driven by `ω` (`K_n` at time `0`;
constant after time `N`). -/
noncomputable def graph (N : ℕ) (ω : Fin N → Fin (L n)) : ℕ → SimpleGraph (Fin n)
  | 0 => ⊤
  | k + 1 => if h : k < N then leave (graph N ω k) {sel (graph N ω k) (ω ⟨k, h⟩)}
      else graph N ω k

/-- The triangle deleted at step `k`. -/
noncomputable def tri (N : ℕ) (ω : Fin N → Fin (L n)) (k : Fin N) : Finset (Fin n) :=
  sel (graph N ω k) (ω k)

theorem graph_zero (N : ℕ) (ω : Fin N → Fin (L n)) : graph N ω 0 = ⊤ := rfl

theorem graph_succ (N : ℕ) (ω : Fin N → Fin (L n)) (k : Fin N) :
    graph N ω (k + 1) = leave (graph N ω k) {tri N ω k} := by
  simp [graph, k.2, tri]

/-- The graph at time `k` only depends on the first `k` choices. -/
theorem graph_adapted (N : ℕ) : ∀ k : ℕ, Adapted k (fun ω : Fin N → Fin (L n) => graph N ω k)
  | 0 => fun _ _ _ => rfl
  | k + 1 => by
    intro ω ω' h
    have ih := graph_adapted N k ω ω' (fun i hi => h i (by omega))
    simp only at ih ⊢
    unfold graph
    split_ifs with hk
    · rw [ih, h ⟨k, hk⟩ (by simp)]
    · exact ih

theorem graph_update (N : ℕ) (ω : Fin N → Fin (L n)) (k : Fin N) (a : Fin (L n)) :
    graph N (Function.update ω k a) k = graph N ω k :=
  (graph_adapted N k).update k le_rfl ω a

/-- **The model induces the uniform choice at each step.**  Given the first `k` choices (i.e. for
any `ω`, resampling the coordinate `k`), the triangle deleted at step `k` is uniformly distributed
over the triangles of the current graph `graph N ω k`. -/
theorem step_uniform (N : ℕ) (ω : Fin N → Fin (L n)) (k : Fin N)
    {t : Finset (Fin n)} (ht : t ∈ triangles (graph N ω k)) :
    ∑ a, unif n N k a * (if tri N (Function.update ω k a) k = t then 1 else 0) =
      1 / ((triangles (graph N ω k)).card : ℝ) := by
  have hpos : 0 < (triangles (graph N ω k)).card := card_pos.2 ⟨t, ht⟩
  have : ∀ a, tri N (Function.update ω k a) k = sel (graph N ω k) a := by
    intro a; unfold tri; rw [graph_update]; simp
  simp_rw [this]
  unfold unif
  rw [sum_sel_eq hpos (fun s => if s = t then 1 else 0)]
  simp [ht]

/-- If the current graph has no triangle, nothing is deleted. -/
theorem tri_of_no_triangle (N : ℕ) (ω : Fin N → Fin (L n)) (k : Fin N)
    (h : triangles (graph N ω k) = ∅) : tri N ω k = ∅ :=
  sel_of_not_pos (by rw [h]; simp) _

end Removal

end Keevash
