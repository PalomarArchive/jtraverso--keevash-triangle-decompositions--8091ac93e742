/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.RemovalMain

/-!
# Runs of the triangle removal process and their probabilities

A *run* of length `m` is a sequence `s : Fin m → Finset (Fin n)` such that each `s i` is a
triangle of the graph `runGraph s i` obtained from `K_n` by deleting the edges of
`s 0, …, s (i-1)` (`IsRemovalRun`).  Runs consist of edge-disjoint triangles
(`IsRemovalRun.inter_card_le_one`).

* `graph_eq_runGraph` : the graph of the process after `k` steps is `runGraph (tri N ω) k`;
* `prob_tri_eq` : **chain rule** — for every run `s`, the probability that the process deletes
  exactly `s 0, …, s (m-1)` in its first `m` steps is `∏_{i<m} 1 / T(runGraph s i)`, where
  `T(G)` is the number of triangles of `G`.  So the law of the sequence of deleted triangles is
  that of the triangle removal process.
-/

@[expose] public section

open Finset Pseudorandom Pseudorandom.Keevash

namespace Keevash

namespace Removal

variable {n : ℕ}

/-- The graph obtained from `K_n` by deleting the edges of the triangles `s j`, `j < i`. -/
def runGraph {m : ℕ} (s : Fin m → Finset (Fin n)) (i : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ∀ j : Fin m, (j : ℕ) < i → ¬ (x ∈ s j ∧ y ∈ s j)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun j hj h' => h.2 j hj ⟨h'.2, h'.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `s` is a run of the triangle removal process: each `s i` is a triangle of the graph left
after deleting the edges of `s 0, …, s (i-1)` from `K_n`. -/
def IsRemovalRun (n m : ℕ) (s : Fin m → Finset (Fin n)) : Prop :=
  ∀ i : Fin m, (runGraph s i).IsNClique 3 (s i)

theorem runGraph_congr {m : ℕ} {s s' : Fin m → Finset (Fin n)} {k : ℕ}
    (h : ∀ j : Fin m, (j : ℕ) < k → s j = s' j) : runGraph s k = runGraph s' k := by
  ext x y
  simp only [runGraph]
  constructor
  · rintro ⟨hxy, h'⟩; exact ⟨hxy, fun j hj => h j hj ▸ h' j hj⟩
  · rintro ⟨hxy, h'⟩; exact ⟨hxy, fun j hj => (h j hj).symm ▸ h' j hj⟩

/-- The triangles of a run are pairwise edge-disjoint. -/
theorem IsRemovalRun.inter_card_le_one {m : ℕ} {s : Fin m → Finset (Fin n)}
    (hs : IsRemovalRun n m s) {i j : Fin m} (hij : i ≠ j) : (s i ∩ s j).card ≤ 1 := by
  wlog hlt : (i : ℕ) < j generalizing i j
  · rw [inter_comm]
    exact this (Ne.symm hij) (by
      have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      omega)
  by_contra hc
  push Not at hc
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hc
  rw [mem_inter] at hx hy
  have := (hs j).isClique hx.2 hy.2 hxy
  exact this.2 i hlt ⟨hx.1, hy.1⟩

/-- The graph of the process after `k ≤ N` steps, explicitly. -/
theorem graph_adj (N : ℕ) (ω : Fin N → Fin (L n)) :
    ∀ k ≤ N, ∀ x y, (graph N ω k).Adj x y ↔
      x ≠ y ∧ ∀ j : Fin N, (j : ℕ) < k → ¬ (x ∈ tri N ω j ∧ y ∈ tri N ω j)
  | 0, _, x, y => by simp [graph_zero]
  | k + 1, hk, x, y => by
    have ih := graph_adj N ω k (by omega) x y
    rw [show k + 1 = ((⟨k, by omega⟩ : Fin N) : ℕ) + 1 from rfl, graph_succ, leave_adj, ih]
    constructor
    · rintro ⟨⟨hxy, h⟩, h'⟩
      refine ⟨hxy, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · exact h j hj
      · have : j = ⟨k, by omega⟩ := Fin.ext hj
        rw [this]; exact h'
    · rintro ⟨hxy, h⟩
      exact ⟨⟨hxy, fun j hj => h j (Nat.lt_succ_of_lt hj)⟩, h ⟨k, by omega⟩ (by simp)⟩

theorem graph_eq_runGraph (N : ℕ) (ω : Fin N → Fin (L n)) {k : ℕ} (hk : k ≤ N) :
    graph N ω k = runGraph (tri N ω) k := by
  ext x y
  rw [graph_adj N ω k hk]
  rfl

theorem tri_update_of_lt {N : ℕ} (ω : Fin N → Fin (L n)) (i k : Fin N) (hik : (i : ℕ) < k)
    (a : Fin (L n)) : tri N (Function.update ω k a) i = tri N ω i := by
  unfold tri
  rw [(graph_adapted N i).update k hik.le ω a, Function.update_of_ne]
  intro h; rw [h] at hik; exact lt_irrefl _ hik

theorem tri_update_self {N : ℕ} (ω : Fin N → Fin (L n)) (k : Fin N) (a : Fin (L n)) :
    tri N (Function.update ω k a) k = sel (graph N ω k) a := by
  unfold tri; rw [graph_update]; simp

/-- The weight of step `i` of the sequence `s`: the proportion of choices `a` selecting `s i`
in the graph `runGraph s i`. -/
noncomputable def stepWeight {m : ℕ} (s : Fin m → Finset (Fin n)) (i : Fin m) : ℝ :=
  ((univ.filter (fun a : Fin (L n) => sel (runGraph s i) a = s i)).card : ℝ) / (L n : ℝ)

open Classical in
/-- **Chain rule** for the first `k` steps. -/
theorem pE_prefix {m : ℕ} (s : Fin m → Finset (Fin n)) :
    ∀ k ≤ m, pE (unif n m) (fun ω => if (∀ i : Fin m, (i : ℕ) < k → tri m ω i = s i) then 1 else 0)
      = ∏ i ∈ univ.filter (fun i : Fin m => (i : ℕ) < k), stepWeight s i
  | 0, _ => by
    simp only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, ite_true]
    rw [pE_const (isPMF_unif n m)]
    simp
  | k + 1, hk => by
    have ih := pE_prefix s k (by omega)
    set kk : Fin m := ⟨k, by omega⟩ with hkk
    have hP := isPMF_unif n m
    rw [← pE_resample hP kk]
    have hpt : ∀ ω : Fin m → Fin (L n), ∑ a, unif n m kk a *
        (if (∀ i : Fin m, (i : ℕ) < k + 1 → tri m (Function.update ω kk a) i = s i)
          then (1 : ℝ) else 0) =
        stepWeight s kk *
          (if (∀ i : Fin m, (i : ℕ) < k → tri m ω i = s i) then 1 else 0) := by
      intro ω
      by_cases hE : ∀ i : Fin m, (i : ℕ) < k → tri m ω i = s i
      · rw [ite_eq_left hE, mul_one]
        have hgr : graph m ω kk = runGraph s kk := by
          rw [graph_eq_runGraph m ω (by simp [hkk]; omega)]
          exact runGraph_congr hE
        have : ∀ a, (∀ i : Fin m, (i : ℕ) < k + 1 → tri m (Function.update ω kk a) i = s i) ↔
            sel (runGraph s kk) a = s kk := by
          intro a
          constructor
          · intro h
            have := h kk (by simp [hkk])
            rwa [tri_update_self, hgr] at this
          · intro h i hi
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
            · rw [tri_update_of_lt ω i kk (by simpa [hkk] using hi)]; exact hE i hi
            · have : i = kk := Fin.ext hi
              rw [this, tri_update_self, hgr]; exact h
        simp_rw [this]
        unfold unif stepWeight
        rw [← mul_sum, sum_boole]
        ring
      · rw [ite_eq_right hE, mul_zero]
        refine sum_eq_zero fun a _ => ?_
        rw [ite_eq_right, mul_zero]
        intro h
        exact hE fun i hi => by
          rw [← tri_update_of_lt ω i kk (by simpa [hkk] using hi) a]; exact h i (by omega)
    simp_rw [hpt]
    rw [pE_const_mul, ih]
    have : univ.filter (fun i : Fin m => (i : ℕ) < k + 1) =
        insert kk (univ.filter (fun i : Fin m => (i : ℕ) < k)) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, hkk, Fin.ext_iff]; omega
    rw [this, prod_insert (by simp [hkk])]

/-- The probability that the process deletes exactly the sequence `s` in its `m` steps. -/
theorem prob_tri_eq_prod {m : ℕ} (s : Fin m → Finset (Fin n)) :
    pProb (unif n m) (fun ω => tri m ω = s) = ∏ i, stepWeight s i := by
  classical
  have := pE_prefix s m le_rfl
  have hf : univ.filter (fun i : Fin m => (i : ℕ) < m) = univ := by
    ext i; simp
  rw [hf] at this
  rw [← this]
  apply pProb_eq_pE
  · intro ω h; rw [ite_eq_left]; intro i _; rw [h]
  · intro ω h; rw [ite_eq_right]; intro h'; exact h (funext fun i => h' i i.2)

/-- For a run, the weight of step `i` is `1 / T(runGraph s i)`. -/
theorem stepWeight_of_run {m : ℕ} {s : Fin m → Finset (Fin n)} (hs : IsRemovalRun n m s)
    (i : Fin m) : stepWeight s i = 1 / ((triangles (runGraph s i)).card : ℝ) := by
  have ht : s i ∈ triangles (runGraph s i) := mem_triangles.2 (hs i)
  have hpos : 0 < (triangles (runGraph s i)).card := card_pos.2 ⟨_, ht⟩
  unfold stepWeight
  rw [card_sel_eq hpos ht, Nat.cast_div (card_triangles_dvd_L _ hpos) (by exact_mod_cast hpos.ne')]
  have : (0 : ℝ) < L n := by exact_mod_cast L_pos n
  field_simp

/-- **Chain rule.**  For every run `s` of length `m`, the probability that the process deletes
exactly `s 0, …, s (m-1)` is `∏_{i<m} 1 / T(runGraph s i)`. -/
theorem prob_tri_eq {m : ℕ} {s : Fin m → Finset (Fin n)} (hs : IsRemovalRun n m s) :
    pProb (unif n m) (fun ω => tri m ω = s) =
      ∏ i : Fin m, 1 / ((triangles (runGraph s (i : ℕ))).card : ℝ) := by
  rw [prob_tri_eq_prod]
  exact prod_congr rfl fun i _ => stepWeight_of_run hs i

end Removal

end Keevash
