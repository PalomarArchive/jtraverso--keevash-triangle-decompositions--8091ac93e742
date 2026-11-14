/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# The asymptotic regime of Theorem 2.1

Real-analysis facts for `x = n` large and `d > x^{-10^{-7}}`: powers `d^k ≥ x^{-k/10^7}`
(`dpow_ge`), eventual lower bounds for `x^p` (`ev_rpow`), and the bound
`(d^2000 / 10^420)^{1/4} = d^500 / 10^105` (`quarter_root`).
-/

@[expose] public section

namespace KeevashRAC

namespace ParamsReg

open Filter

theorem ev_rpow {p : ℝ} (hp : 0 < p) (C : ℝ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C ≤ (n : ℝ) ^ p := by
  have h := (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (eventually_ge_atTop C))
  exact ⟨N, hN⟩

/-- Powers of a density above `x^{-10^{-7}}`. -/
theorem dpow_ge {x d : ℝ} (hx : 1 ≤ x) (hd : x ^ (-(1 / 10 ^ 7 : ℝ)) < d) (k : ℕ) :
    x ^ (-((k : ℝ) / 10 ^ 7)) ≤ d ^ k := by
  have hx0 : 0 < x := by linarith
  have h0 : 0 ≤ x ^ (-(1 / 10 ^ 7 : ℝ)) := (Real.rpow_pos_of_pos hx0 _).le
  have h1 : (x ^ (-(1 / 10 ^ 7 : ℝ))) ^ k ≤ d ^ k := pow_le_pow_left₀ h0 hd.le k
  have h2 : (x ^ (-(1 / 10 ^ 7 : ℝ))) ^ k = x ^ (-((k : ℝ) / 10 ^ 7)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    congr 1; ring
  rw [← h2]; exact h1

theorem quarter_root {d b K : ℝ} (hd : 0 ≤ d) (hK : 0 < K) (hb : 0 ≤ b)
    (h : b ≤ d ^ 2000 / K ^ 4) : b ^ (1 / 4 : ℝ) ≤ d ^ 500 / K := by
  have e : d ^ 2000 / K ^ 4 = (d ^ 500 / K) ^ 4 := by
    simp only [div_pow, ← pow_mul]
  have h0 : 0 ≤ d ^ 500 / K := div_nonneg (pow_nonneg hd 500) hK.le
  calc b ^ (1 / 4 : ℝ) ≤ ((d ^ 500 / K) ^ 4) ^ (1 / 4 : ℝ) := by
        rw [← e]; exact Real.rpow_le_rpow hb h (by norm_num)
    _ = d ^ 500 / K := by
        rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast h0 (by norm_num)

/-- `x^{-a} ≤ C x^{-b}` once `x^{a - b} ≥ 1 / C`. -/
theorem rpow_neg_le {x a b C : ℝ} (hx : 0 < x) (hC : 0 < C) (h : 1 / C ≤ x ^ (a - b)) :
    x ^ (-a) ≤ C * x ^ (-b) := by
  have hxa : x ^ (-a) = x ^ (-b) / x ^ (a - b) := by
    rw [← Real.rpow_sub hx]; congr 1; ring
  rw [hxa, div_le_iff₀ (Real.rpow_pos_of_pos hx _)]
  have hb : 0 < x ^ (-b) := Real.rpow_pos_of_pos hx _
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ C * x ^ (-b) by positivity)
  rw [show C * x ^ (-b) * (1 / C) = x ^ (-b) by field_simp] at this
  exact this

/-- `log y ≤ 2 √y`. -/
theorem log_le_two_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * y ^ (1 / 2 : ℝ) := by
  have := Real.log_le_rpow_div hy.le (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [div_eq_mul_inv, show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num] at this
  linarith

end ParamsReg

end KeevashRAC
