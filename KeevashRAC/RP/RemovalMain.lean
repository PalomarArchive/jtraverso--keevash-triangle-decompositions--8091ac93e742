/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.RemovalNear

/-!
# The trajectory of the triangle removal process (main theorem)

**Theorem** (`Keevash.Removal.trajectory`, re-exported as `Keevash.removal_trajectory`).
Let `δ = 1/10`, `κ = 1/400`, `β = 1/4`.  There is `n₀` such that for all `n ≥ n₀` and every
number of steps `N`, with probability at least `1 - exp(-n^β)` the following holds for every
step `k ≤ N` with `p(k) = 1 - 6k/n² ≥ n^{-κ}`, writing `G_k` for the graph after `k` steps:

* the number of triangles of `G_k` is `(1 ± n^{-δ}) (p(k) n)³ / 6`;
* every vertex has `(1 ± n^{-δ}) p(k) n` neighbours in `G_k`;
* every pair of distinct vertices has `(1 ± n^{-δ}) p(k)² n` common neighbours in `G_k`;
* `G_k` is `n^{-δ}`-typical (`Pseudorandom.Keevash.IsTypical`, i.e. with respect to its own
  density `d(G_k)`).

(Here `x = (1 ± c) y` means `|x - y| ≤ c y`.)  The process is the one of `RemovalDefs.lean`:
the probability space is `Fin N → Fin (L n)` with independent uniform coordinates, and the triangle
deleted at each step is uniformly distributed among the triangles of the current graph given the
past (`Keevash.Removal.step_uniform`).

## Deviations from the paper (§2.1)

* Keevash quotes from Bohman–Frieze–Lubetzky the much stronger errors `n^{-2/3}` (triangle counts)
  and `n^{-1/3}` (typicality of the final graph).  As allowed for the counting argument we prove the
  weaker error `n^{-1/10}`, but *at every step* (not only for the final graph), and for every step
  with `p(k) ≥ n^{-1/400}`; since `1/400 > 10^{-7}` this range contains the paper's stopping point
  `p ≈ n^{-10^{-7}}`.
* "whp" is made explicit: the failure probability is at most `exp(-n^{1/4})` for all `n ≥ n₀`
  (the proof gives `n₀ = 2^400`, see `Keevash.Removal.regime_of_le`).
* We use `p(k) = 1 - 6k/n²` (`Keevash.pFrac`) as the trajectory, as in the paper; the true edge
  density `1 - 6k/(n(n-1))` differs from it by a relative `O(n^{-1+1/400})`, absorbed in the
  errors.  Typicality is the existing `IsTypical`, i.e. relative to the density `d(G_k)` of the
  current graph and for pairs of distinct vertices; we also state the bounds relative to `p(k)`.
* The proof uses a self-contained differential equations method with a growing error
  `n^{-1/4} p(k)^{-30}` (non-self-correcting) and Freedman's inequality for the Doob martingales
  stopped at the first violation, instead of BFL's self-correcting analysis.
-/

@[expose] public section

open Finset Pseudorandom Pseudorandom.Keevash

namespace Keevash

namespace Removal

/-! ## Real inequalities for the conversion to typicality -/

theorem typ_deg {d D b e c m : ℝ} (hb : 0 < b) (he0 : 0 ≤ e) (he1 : e ≤ 1 / 10)
    (hc : 5 * e ≤ c) (hm1 : 1 ≤ m) (hm2 : m ≤ 1 + e / 10) (hd : |d - b| ≤ e * b)
    (hD1 : b * m * (1 - e) ≤ D) (hD2 : D ≤ b * m * (1 + e)) : |d - D| ≤ c * D := by
  have hd' := abs_le.1 hd
  have hDpos : 0.9 * b ≤ D := by nlinarith
  have hcD : 5 * e * D ≤ c * D := by nlinarith
  have h1 : b * m * (1 + e) ≤ b * (1 + e / 10) * (1 + e) := by gcongr
  have h2 : 5 * e * (0.9 * b) ≤ 5 * e * D := by gcongr
  rw [abs_le]; constructor <;> nlinarith

theorem typ_cod {Y D2 a e c m : ℝ} (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e ≤ 1 / 10)
    (hc : 5 * e ≤ c) (hm1 : 1 ≤ m) (hm2 : m ≤ 1 + e / 10) (hY : |Y - a| ≤ e * a)
    (hD1 : a * m ^ 2 * (1 - e) ^ 2 ≤ D2) (hD2 : D2 ≤ a * m ^ 2 * (1 + e) ^ 2) :
    |Y - D2| ≤ c * D2 := by
  have hY' := abs_le.1 hY
  have hm2' : m ^ 2 ≤ 1 + e / 4 := by nlinarith
  have hm1' : 1 ≤ m ^ 2 := by nlinarith
  have hDlow : 0.81 * a ≤ D2 := by
    have : a * 1 * (0.81) ≤ a * m ^ 2 * (1 - e) ^ 2 := by
      have : (0.81 : ℝ) ≤ (1 - e) ^ 2 := by nlinarith
      gcongr
    linarith
  have hDup : D2 ≤ a * (1 + e / 4) * (1 + e) ^ 2 := le_trans hD2 (by gcongr)
  have hcD : 5 * e * D2 ≤ c * D2 := by nlinarith
  have h2 : 5 * e * (0.81 * a) ≤ 5 * e * D2 := by gcongr
  have hae : 0 ≤ a * e := by positivity
  rw [abs_le]; constructor <;>
    nlinarith [mul_nonneg hae he0, mul_nonneg (mul_nonneg hae he0) he0]

variable {n : ℕ}

/-- `d(G) n = (∑_v deg v) / (n - 1)`. -/
theorem density_mul_n (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 2 ≤ n) :
    density G * n = (∑ v, (deg G v : ℝ)) / ((n : ℝ) - 1) := by
  have hdeg : ∀ v, (G.degree v : ℝ) = deg G v := by
    intro v
    rw [deg_def, ← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter]
  have hs := G.sum_degrees_eq_twice_card_edges
  have hs' : (∑ v, (deg G v : ℝ)) = 2 * G.edgeFinset.card := by
    simp_rw [← hdeg]; exact_mod_cast hs
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold density
  rw [Nat.cast_choose_two, hs']
  have : (n : ℝ) - 1 ≠ 0 := by linarith
  have : (n : ℝ) ≠ 0 := by linarith
  field_simp

theorem card_cliqueFinset_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (G.cliqueFinset 3).card = (triangles G).card := by
  unfold triangles; congr

/-- **Deterministic conversion.**  A graph near the trajectory (with an error `e` controlled by
the regime) satisfies the four conclusions of the main theorem with `c = n^{-1/10}`. -/
theorem bounds_of_near (hR : Regime n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {q e : ℝ} (hq : qmin n ≤ q) (he0 : e0 n ≤ e) (he : e ≤ e0 n / qmin n ^ 30)
    (h : Near G q e) :
    |((G.cliqueFinset 3).card : ℝ) - (q * n) ^ 3 / 6| ≤
        (n : ℝ) ^ (-(1 / 10 : ℝ)) * ((q * n) ^ 3 / 6) ∧
      (∀ v, |(nbrCount G v : ℝ) - q * n| ≤ (n : ℝ) ^ (-(1 / 10 : ℝ)) * (q * n)) ∧
      (∀ u v, u ≠ v → |(commonNbrCount G u v : ℝ) - q ^ 2 * n| ≤
        (n : ℝ) ^ (-(1 / 10 : ℝ)) * (q ^ 2 * n)) ∧
      IsTypical G ((n : ℝ) ^ (-(1 / 10 : ℝ))) := by
  set c := (n : ℝ) ^ (-(1 / 10 : ℝ)) with hcdef
  have hn2 : 2 ≤ n := by have := hR.three_le; omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hq0 : 0 < q := lt_of_lt_of_le hR.qmin_pos hq
  have he0' : 0 ≤ e := le_trans hR.e0_pos.le he0
  have he1 : e ≤ 1 / 10 := he.trans hR.emax_le
  have hc : 5 * e ≤ c := by
    have := hR.five_emax; rw [← hcdef] at this; linarith
  have hec : e ≤ c := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_cliqueFinset_eq]
    have hT := six_mul_card_triangles_bounds h he0' (by linarith)
    have hpos : 0 < (q * n) ^ 3 := by positivity
    have e1 : (q * n) ^ 3 = q ^ 3 * n ^ 3 := by ring
    rw [abs_le]; constructor <;> nlinarith
  · intro v
    rw [nbrCount_eq_deg]
    have := h.1 v
    have : 0 ≤ q * n := by positivity
    nlinarith
  · intro u v huv
    rw [commonNbrCount_eq_codeg]
    have := h.2 u v huv
    have : 0 ≤ q ^ 2 * n := by positivity
    nlinarith
  · -- the density
    set D := density G * n with hD
    have hDeq := density_mul_n G hn2
    set m := (n : ℝ) / ((n : ℝ) - 1) with hm
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hm1 : 1 ≤ m := by rw [hm, le_div_iff₀ hn1]; linarith
    have hm2 : m ≤ 1 + e / 10 := by
      have : m = 1 + 1 / ((n : ℝ) - 1) := by rw [hm]; field_simp; ring
      rw [this]
      have := hR.inv_le
      linarith
    have hS1 : (n : ℝ) * ((1 - e) * (q * n)) ≤ ∑ v, (deg G v : ℝ) := by
      calc (n : ℝ) * ((1 - e) * (q * n)) = ∑ _v : Fin n, (1 - e) * (q * n) := by simp
        _ ≤ _ := sum_le_sum fun v _ => h.deg_ge v
    have hS2 : ∑ v, (deg G v : ℝ) ≤ (n : ℝ) * ((1 + e) * (q * n)) := by
      calc ∑ v, (deg G v : ℝ) ≤ ∑ _v : Fin n, (1 + e) * (q * n) :=
            sum_le_sum fun v _ => h.deg_le v
        _ = _ := by simp
    have hDm : D = (∑ v, (deg G v : ℝ)) / n * m := by
      rw [hD, hDeq, hm]; field_simp
    have hb : 0 < q * n := by positivity
    have hD1 : q * n * m * (1 - e) ≤ D := by
      rw [hDm]
      have : (1 - e) * (q * n) ≤ (∑ v, (deg G v : ℝ)) / n := by
        rw [le_div_iff₀ (by positivity)]; linarith
      nlinarith
    have hD2 : D ≤ q * n * m * (1 + e) := by
      rw [hDm]
      have : (∑ v, (deg G v : ℝ)) / n ≤ (1 + e) * (q * n) := by
        rw [div_le_iff₀ (by positivity)]; linarith
      nlinarith
    refine ⟨fun v => ?_, fun u v huv => ?_⟩
    · rw [nbrCount_eq_deg]
      exact typ_deg hb he0' he1 hc hm1 hm2 (h.1 v) hD1 hD2
    · rw [commonNbrCount_eq_codeg]
      have hnpos : (0 : ℝ) < n := by linarith
      have hdens : density G = D / n := by rw [hD]; field_simp
      have hd1 : q * m * (1 - e) ≤ density G := by
        rw [hdens, le_div_iff₀ hnpos]; nlinarith
      have hd2 : density G ≤ q * m * (1 + e) := by
        rw [hdens, div_le_iff₀ hnpos]; nlinarith
      have hd0 : 0 ≤ q * m * (1 - e) := by
        have : 0 ≤ 1 - e := by linarith
        positivity
      have hsq1 : (q * m * (1 - e)) ^ 2 ≤ density G ^ 2 := pow_le_pow_left₀ hd0 hd1 2
      have hsq2 : density G ^ 2 ≤ (q * m * (1 + e)) ^ 2 :=
        pow_le_pow_left₀ (hd0.trans hd1) hd2 2
      have ha : 0 < q ^ 2 * n := by positivity
      apply typ_cod ha he0' he1 hc hm1 hm2 (h.2 u v huv)
      · have := mul_le_mul_of_nonneg_right hsq1 hnpos.le
        nlinarith
      · have := mul_le_mul_of_nonneg_right hsq2 hnpos.le
        nlinarith

open Classical in
/-- **Trajectory of the triangle removal process** (`δ = 1/10`, `κ = 1/400`, `β = 1/4`).
There is `n₀` such that for all `n ≥ n₀` and every number of steps `N`, with probability at least
`1 - exp(-n^{1/4})`, for every step `k ≤ N` with `p(k) = 1 - 6k/n² ≥ n^{-1/400}` the graph
`G_k = graph N ω k` after `k` steps has `(1 ± n^{-1/10}) (p(k) n)³ / 6` triangles, all its degrees
are `(1 ± n^{-1/10}) p(k) n`, all its codegrees (of distinct vertices) are
`(1 ± n^{-1/10}) p(k)² n`, and it is `n^{-1/10}`-typical. -/
theorem trajectory : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ N : ℕ,
    pProb (unif n N) (fun ω => ∃ k ≤ N, (n : ℝ) ^ (-(1 / 400 : ℝ)) ≤ pFrac n k ∧
      ¬ (|(((graph N ω k).cliqueFinset 3).card : ℝ) - (pFrac n k * n) ^ 3 / 6| ≤
            (n : ℝ) ^ (-(1 / 10 : ℝ)) * ((pFrac n k * n) ^ 3 / 6) ∧
          (∀ v, |(nbrCount (graph N ω k) v : ℝ) - pFrac n k * n| ≤
            (n : ℝ) ^ (-(1 / 10 : ℝ)) * (pFrac n k * n)) ∧
          (∀ u v, u ≠ v → |(commonNbrCount (graph N ω k) u v : ℝ) - pFrac n k ^ 2 * n| ≤
            (n : ℝ) ^ (-(1 / 10 : ℝ)) * (pFrac n k ^ 2 * n)) ∧
          IsTypical (graph N ω k) ((n : ℝ) ^ (-(1 / 10 : ℝ))))) ≤
      Real.exp (-(n : ℝ) ^ (1 / 4 : ℝ)) := by
  obtain ⟨n₀, hn₀⟩ := eventually_regime
  refine ⟨n₀, fun n hn N => ?_⟩
  have hR := hn₀ n hn
  refine le_trans (pProb_mono (isPMF_unif n N) fun ω hω => ?_) (near_trajectory hR N)
  obtain ⟨k, hk, hq, hbad⟩ := hω
  refine ⟨k, hk, hq, fun hnear => hbad ?_⟩
  have hq0 : 0 < pFrac n k := lt_of_lt_of_le hR.qmin_pos hq
  exact bounds_of_near hR hq (e0_le_err hR.e0_pos.le hq0)
    (err_le_emax hR.e0_pos.le hR.qmin_pos hq) hnear

end Removal

end Keevash
