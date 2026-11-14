/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.RemovalDrift

/-!
# The triangle removal process: parameters of the trajectory analysis

* `qmin n = n^{-1/400}`: we follow the process while `p(i) ≥ qmin n` (so `κ = 1/400`);
* `e0 n = n^{-1/4}`: the initial error;
* `err n k = e0 n / p(k)^30`: the (growing) error allowed at step `k`.

The growth exponent `30` is chosen so that the accumulated drift is at most half of the error
(`sum_drift_le`: `∑_{j<k} 15 r_j err j ≤ (err k - err 0) / 2`, where `r_j = 6 / (n² p(j))`).

`Regime n` collects the finitely many numerical inequalities between these parameters that the
analysis needs; they hold for all large `n` (`RemovalAsymptotics.lean`).
-/

@[expose] public section

open Finset Pseudorandom Pseudorandom.Keevash

namespace Keevash

namespace Removal

/-- The density threshold `n^{-1/400}` down to which the process is followed. -/
noncomputable def qmin (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 / 400 : ℝ))

/-- The initial relative error `n^{-1/4}`. -/
noncomputable def e0 (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 / 4 : ℝ))

/-- The relative error allowed at step `k`: `n^{-1/4} / p(k)^30`. -/
noncomputable def err (n k : ℕ) : ℝ := e0 n / pFrac n k ^ 30

/-- The increment bound used in Freedman's inequality. -/
noncomputable def incBound (n : ℕ) : ℝ :=
  3 / (qmin n ^ 2 * n) + 12 / ((n : ℝ) ^ 2 * qmin n ^ 3)

/-- The exponent obtained from Freedman's inequality. -/
noncomputable def freedmanExp (n : ℕ) : ℝ :=
  (e0 n / 2) ^ 2 / (2 * (2 * incBound n) * (e0 n / 2 + 16 / qmin n))

/-- The numerical inequalities used in the analysis (all true for large `n`). -/
structure Regime (n : ℕ) : Prop where
  three_le : 3 ≤ n
  qmin_pos : 0 < qmin n
  qmin_le_one : qmin n ≤ 1
  e0_pos : 0 < e0 n
  emax_le : e0 n / qmin n ^ 30 ≤ 1 / 10
  five_emax : 5 * (e0 n / qmin n ^ 30) ≤ (n : ℝ) ^ (-(1 / 10 : ℝ))
  r_le : 6 / ((n : ℝ) ^ 2 * qmin n) ≤ e0 n
  one_le : 1 ≤ e0 n * (qmin n ^ 2 * n)
  init_le : 2 / (n : ℝ) ≤ e0 n / 2
  inv_le : 1 / ((n : ℝ) - 1) ≤ e0 n / 10
  fail_le : (n : ℝ) ^ 2 * ((n : ℝ) + (n : ℝ) ^ 2) * (2 * Real.exp (-freedmanExp n)) ≤
    Real.exp (-(n : ℝ) ^ (1 / 4 : ℝ))

/-! ## The density `p(k)` -/

theorem pFrac_zero (n : ℕ) : pFrac n 0 = 1 := by simp [pFrac]

theorem pFrac_succ (n k : ℕ) : pFrac n (k + 1) = pFrac n k - 6 / (n : ℝ) ^ 2 := by
  unfold pFrac; push_cast; ring

theorem pFrac_le_one (n k : ℕ) : pFrac n k ≤ 1 := by
  unfold pFrac
  have : 0 ≤ 6 * (k : ℝ) / (n : ℝ) ^ 2 := by positivity
  linarith

theorem pFrac_anti (n : ℕ) {j k : ℕ} (h : j ≤ k) : pFrac n k ≤ pFrac n j := by
  unfold pFrac
  have : 6 * (j : ℝ) / (n : ℝ) ^ 2 ≤ 6 * (k : ℝ) / (n : ℝ) ^ 2 := by
    gcongr
  linarith

/-- If `p(k) > 0` then `k ≤ n² / 6`. -/
theorem le_of_pFrac_pos {n k : ℕ} (hn : 0 < n) (h : 0 < pFrac n k) :
    (k : ℝ) ≤ (n : ℝ) ^ 2 / 6 := by
  unfold pFrac at h
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [sub_pos, div_lt_one hn2] at h
  linarith

theorem le_div_six_of_pFrac_pos {n k : ℕ} (hn : 0 < n) (h : 0 < pFrac n k) :
    k ≤ n ^ 2 / 6 := by
  have := le_of_pFrac_pos hn h
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have : (k : ℝ) * 6 ≤ (n : ℝ) ^ 2 := by linarith
  exact_mod_cast this

/-! ## The error function -/

theorem err_zero (n : ℕ) : err n 0 = e0 n := by simp [err, pFrac_zero]

theorem e0_le_err {n k : ℕ} (he : 0 ≤ e0 n) (hq : 0 < pFrac n k) : e0 n ≤ err n k := by
  unfold err
  rw [le_div_iff₀ (by positivity)]
  have : pFrac n k ^ 30 ≤ 1 := pow_le_one₀ hq.le (pFrac_le_one n k)
  nlinarith

theorem err_le_emax {n k : ℕ} (he : 0 ≤ e0 n) (hq : 0 < qmin n) (hk : qmin n ≤ pFrac n k) :
    err n k ≤ e0 n / qmin n ^ 30 := by
  unfold err
  apply div_le_div_of_nonneg_left he (by positivity)
  exact pow_le_pow_left₀ hq.le hk 30

/-- One step of the error function: `err (k+1) - err k ≥ 30 r_k err k`. -/
theorem err_step {n k : ℕ} (hn : 0 < n) (he : 0 ≤ e0 n) (hq : 0 < pFrac n (k + 1)) :
    30 * (6 / ((n : ℝ) ^ 2 * pFrac n k)) * err n k ≤ err n (k + 1) - err n k := by
  have hq0 : 0 < pFrac n k := lt_of_lt_of_le hq (pFrac_anti n (Nat.le_succ k))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set q := pFrac n k with hqdef
  set r := 6 / ((n : ℝ) ^ 2 * q) with hr
  have hr0 : 0 ≤ r := by positivity
  have hq1 : pFrac n (k + 1) = q * (1 - r) := by
    rw [pFrac_succ, ← hqdef, hr]; field_simp
  have h1r : 0 < 1 - r := by
    rw [hq1] at hq; exact (pos_iff_pos_of_mul_pos hq).1 hq0
  have hB : 1 + 30 * r ≤ 1 / (1 - r) ^ 30 := by
    have := one_add_mul_le_pow (a := r / (1 - r)) (by
      have : 0 ≤ r / (1 - r) := div_nonneg hr0 h1r.le
      linarith) 30
    have h2 : 1 + r / (1 - r) = 1 / (1 - r) := by field_simp; ring
    rw [h2, div_pow, one_pow] at this
    have h3 : r ≤ r / (1 - r) := by
      rw [le_div_iff₀ h1r]; nlinarith
    push_cast at this
    linarith
  unfold err
  rw [hq1, mul_pow]
  have hq30 : 0 < q ^ 30 := by positivity
  have h1r30 : 0 < (1 - r) ^ 30 := by positivity
  have : e0 n / (q ^ 30 * (1 - r) ^ 30) = e0 n / q ^ 30 * (1 / (1 - r) ^ 30) := by
    field_simp
  rw [this]
  have he' : 0 ≤ e0 n / q ^ 30 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hB he']

/-- **Accumulated drift.**  `∑_{j<k} 15 r_j err j ≤ (err k - err 0) / 2`. -/
theorem sum_drift_le {n k : ℕ} (hn : 0 < n) (he : 0 ≤ e0 n) (hq : 0 < pFrac n k) :
    ∑ j ∈ range k, 15 * (6 / ((n : ℝ) ^ 2 * pFrac n j)) * err n j ≤
      (err n k - err n 0) / 2 := by
  rw [← sum_range_sub (fun j => err n j), sum_div]
  refine sum_le_sum fun j hj => ?_
  have hj' : j + 1 ≤ k := by simp at hj; omega
  have := err_step (k := j) hn he (lt_of_lt_of_le hq (pFrac_anti n hj'))
  linarith

/-! ## Initial values -/

theorem deg_top (n : ℕ) (v : Fin n) : deg (⊤ : SimpleGraph (Fin n)) v = n - 1 := by
  classical
  rw [deg_def]
  have : univ.filter (fun w => (⊤ : SimpleGraph (Fin n)).Adj v w) = univ.erase v := by
    ext w; simp [eq_comm]
  rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

theorem codeg_top (n : ℕ) {u v : Fin n} (huv : u ≠ v) :
    codeg (⊤ : SimpleGraph (Fin n)) u v = n - 2 := by
  classical
  rw [codeg_def]
  have : univ.filter (fun w => (⊤ : SimpleGraph (Fin n)).Adj u w ∧
      (⊤ : SimpleGraph (Fin n)).Adj v w) = (univ.erase u).erase v := by
    ext w; simp only [SimpleGraph.top_adj, mem_filter, mem_univ, true_and, mem_erase]; tauto
  rw [this, card_erase_of_mem (mem_erase.2 ⟨Ne.symm huv, mem_univ _⟩),
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  omega

end Removal

end Keevash
