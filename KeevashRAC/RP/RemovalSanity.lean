/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.RemovalCounting

/-!
# Sanity checks for the triangle removal process

Small and degenerate cases of the definitions of `RemovalDefs.lean`, `RemovalRuns.lean` and of
the parameters:

* `K_n` has `C(n,3)` triangles (`six_mul_card_triangles_top`); `K_3` has `1`, `K_4` has `4`;
* `L 3 = 1` and `L 4 = 24` (the size of the uniform choice);
* for `n = 3` the first step deletes the unique triangle and leaves the empty graph
  (`graph_one_eq_bot_three`); for `n = 4` the graph after one step has no triangle
  (`triangles_graph_one_four`), so the process is stuck after one step;
* for `n = 4` the first triangle is uniform: each of the `4` triangles has probability `1/4`
  (`step_uniform_four`);
* a triangle of `leave G {t}` meets `t` in at most one vertex (`card_inter_le_one_of_leave`);
* runs: on `K_4` there is no run of length `2` (`no_run_two_four`), and the empty sequence is the
  only run of length `0`;
* the numerical regime is not vacuous (`regime_two_pow_400`), and the time `k = 0` always satisfies
  the threshold `p(0) = 1 ≥ n^{-1/400}` (`qmin_le_pFrac_zero`); at `k = 0` the graph is `K_n`, whose
  normalized degrees and codegrees are `(n-1)/n` and `(n-2)/n` (`xdeg_zero`, `xcod_zero`).
-/

@[expose] public section

open Finset Pseudorandom Pseudorandom.Keevash

namespace Keevash

namespace Removal

variable {n : ℕ}

/-- `6 · #(triangles of K_n) = n (n-1) (n-2)`. -/
theorem six_mul_card_triangles_top (n : ℕ) :
    6 * (triangles (⊤ : SimpleGraph (Fin n))).card = n * (n - 1) * (n - 2) := by
  classical
  rw [six_mul_card_triangles]
  have : ∀ v : Fin n, ∑ w, (if (⊤ : SimpleGraph (Fin n)).Adj v w then
      codeg (⊤ : SimpleGraph (Fin n)) v w else 0) = (n - 1) * (n - 2) := by
    intro v
    rw [← sum_filter]
    have h1 : ∀ w ∈ univ.filter (fun w => (⊤ : SimpleGraph (Fin n)).Adj v w),
        codeg (⊤ : SimpleGraph (Fin n)) v w = n - 2 := by
      intro w hw
      exact codeg_top n (by simpa using hw)
    rw [sum_congr rfl h1, sum_const, smul_eq_mul]
    congr 1
    have := deg_top n v
    rw [deg_def] at this
    convert this
  trans ∑ _v : Fin n, (n - 1) * (n - 2)
  · exact sum_congr rfl fun v _ => by convert this v
  · rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    ring

theorem card_triangles_top_three : (triangles (⊤ : SimpleGraph (Fin 3))).card = 1 := by
  have := six_mul_card_triangles_top 3; omega

theorem card_triangles_top_four : (triangles (⊤ : SimpleGraph (Fin 4))).card = 4 := by
  have := six_mul_card_triangles_top 4; omega

theorem L_three : L 3 = 1 := by decide

theorem L_four : L 4 = 24 := by decide

/-- A triangle of `leave G {t}` shares at most one vertex with `t`. -/
theorem card_inter_le_one_of_leave {G : SimpleGraph (Fin n)} {t s : Finset (Fin n)}
    (hs : s ∈ triangles (leave G {t})) : (s ∩ t).card ≤ 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hc
  rw [mem_inter] at hx hy
  have := adj_of_mem_triangles hs hx.1 hy.1 hxy
  rw [leave_adj] at this
  exact this.2 ⟨hx.2, hy.2⟩

/-- For `n = 3`, one step deletes the unique triangle and leaves the empty graph. -/
theorem graph_one_eq_bot_three {N : ℕ} (hN : 0 < N) (ω : Fin N → Fin (L 3)) :
    graph N ω 1 = ⊥ := by
  have hk : graph N ω 1 = leave (graph N ω 0) {tri N ω ⟨0, hN⟩} :=
    graph_succ N ω ⟨0, hN⟩
  have hpos : 0 < (triangles (graph N ω (⟨0, hN⟩ : Fin N))).card := by
    simp [graph_zero, card_triangles_top_three]
  have hmem := sel_mem hpos (ω ⟨0, hN⟩)
  have hcard := card_of_mem_triangles hmem
  have huniv : tri N ω ⟨0, hN⟩ = univ := eq_univ_of_card _ (by unfold tri; simpa using hcard)
  rw [hk, huniv]
  ext x y
  simp [leave_adj]

/-- For `n = 4`, the graph after one step has no triangle. -/
theorem triangles_graph_one_four {N : ℕ} (hN : 0 < N) (ω : Fin N → Fin (L 4)) :
    triangles (graph N ω 1) = ∅ := by
  have hk : graph N ω 1 = leave (graph N ω 0) {tri N ω ⟨0, hN⟩} :=
    graph_succ N ω ⟨0, hN⟩
  have hpos : 0 < (triangles (graph N ω (⟨0, hN⟩ : Fin N))).card := by
    simp [graph_zero, card_triangles_top_four]
  have hcard := card_of_mem_triangles (sel_mem hpos (ω ⟨0, hN⟩))
  rw [eq_empty_iff_forall_notMem]
  intro s hs
  rw [hk] at hs
  have h1 := card_inter_le_one_of_leave hs
  have h2 := card_of_mem_triangles hs
  have h3 := card_union_add_card_inter s (tri N ω ⟨0, hN⟩)
  have h4 : (s ∪ tri N ω ⟨0, hN⟩).card ≤ 4 := by
    simpa using card_le_univ (s ∪ tri N ω ⟨0, hN⟩)
  have h5 : (tri N ω ⟨0, hN⟩).card = 3 := by unfold tri; exact hcard
  omega

/-- For `n = 4`, the first triangle is uniform among the `4` triangles of `K_4`. -/
theorem step_uniform_four {N : ℕ} (hN : 0 < N) (ω : Fin N → Fin (L 4))
    {t : Finset (Fin 4)} (ht : t ∈ triangles (⊤ : SimpleGraph (Fin 4))) :
    ∑ a, unif 4 N ⟨0, hN⟩ a *
      (if tri N (Function.update ω ⟨0, hN⟩ a) ⟨0, hN⟩ = t then 1 else 0) = 1 / 4 := by
  have := step_uniform N ω ⟨0, hN⟩ (t := t) (by simpa [graph_zero] using ht)
  rw [this]
  simp [graph_zero, card_triangles_top_four]

/-- On `K_4` there is no run of length `2`. -/
theorem no_run_two_four (s : Fin 2 → Finset (Fin 4)) : ¬ IsRemovalRun 4 2 s := by
  intro hs
  have h1 : (runGraph s 1).IsNClique 3 (s 1) := hs 1
  have h0 : (runGraph s 0).IsNClique 3 (s 0) := hs 0
  have hc1 := h1.card_eq
  have hc0 := h0.card_eq
  have hinter : (s 1 ∩ s 0).card ≤ 1 := by
    by_contra hc
    push Not at hc
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hc
    rw [mem_inter] at hx hy
    have := h1.isClique hx.1 hy.1 hxy
    exact this.2 0 (by simp) ⟨hx.2, hy.2⟩
  have h3 := card_union_add_card_inter (s 1) (s 0)
  have h4 : (s 1 ∪ s 0).card ≤ 4 := by simpa using card_le_univ (s 1 ∪ s 0)
  omega

/-- The empty sequence is a run of length `0`. -/
theorem isRemovalRun_zero (s : Fin 0 → Finset (Fin n)) : IsRemovalRun n 0 s :=
  fun i => i.elim0

/-- The regime of the analysis is not vacuous. -/
theorem regime_two_pow_400 : Regime (2 ^ 400) := regime_of_le le_rfl

/-- The time `k = 0` always satisfies the threshold of the main theorem. -/
theorem qmin_le_pFrac_zero (n : ℕ) : (n : ℝ) ^ (-(1 / 400 : ℝ)) ≤ pFrac n 0 := by
  rw [pFrac_zero]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h) (by norm_num)

end Removal

end Keevash
