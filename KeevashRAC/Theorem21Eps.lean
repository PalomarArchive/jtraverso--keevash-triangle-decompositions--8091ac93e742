/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.ParamsReg

/-!
# The bound on `ε = c₁ + c₂ + c₃`

With `c₁ = b^{1/4} ≤ d^500 / K` (`K = 10^105`), `c₂ = 100 c₁ / d^6` and `c₃ = 10^20 c₂ / d^50`, we
get `c₂ ≤ d^54 / 10^18`, `c₁ ≤ d^12 / 10^4` and `c₁ + c₂ + c₃ ≤ d^444 / 10^82` (`eps_bound`).
-/

@[expose] public section

namespace KeevashRAC

namespace Thm21

theorem eps_bound {d c₁ K : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hK : K = 10 ^ 105) (hc₁0 : 0 ≤ c₁)
    (hc₁ : c₁ ≤ d ^ 500 / K) :
    c₁ ≤ d ^ 12 / 10 ^ 4 ∧ 10 ^ 2 * c₁ / d ^ 6 ≤ d ^ 54 / 10 ^ 18 ∧
    c₁ + 10 ^ 2 * c₁ / d ^ 6 + 10 ^ 20 * (10 ^ 2 * c₁ / d ^ 6) / d ^ 50 ≤ d ^ 444 / 10 ^ 82 := by
  subst hK
  have hd6 : 0 < d ^ 6 := pow_pos hd 6
  have hd50 : 0 < d ^ 50 := pow_pos hd 50
  have hp : ∀ m k : ℕ, m ≤ k → d ^ k ≤ d ^ m := fun m k h => pow_le_pow_of_le_one hd.le hd1 h
  have e500 : d ^ 500 = d ^ 444 * d ^ 56 := by rw [← pow_add]
  have e56 : d ^ 56 = d ^ 6 * d ^ 50 := by rw [← pow_add]
  have h444 : 0 ≤ d ^ 444 := pow_nonneg hd.le 444
  -- `c₂ ≤ 100 d^494 / K`, `c₃ ≤ 10^22 d^444 / K`
  have hc₂ : 10 ^ 2 * c₁ / d ^ 6 ≤ 10 ^ 2 * (d ^ 444 * d ^ 50) / 10 ^ 105 := by
    rw [div_le_iff₀ hd6]
    have : c₁ ≤ d ^ 444 * d ^ 6 * d ^ 50 / 10 ^ 105 := by
      rw [show d ^ 444 * d ^ 6 * d ^ 50 = d ^ 500 by rw [e500, e56]; ring]; exact hc₁
    have h2 := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 10 ^ 2 by norm_num)
    calc 10 ^ 2 * c₁ ≤ 10 ^ 2 * (d ^ 444 * d ^ 6 * d ^ 50 / 10 ^ 105) := h2
      _ = 10 ^ 2 * (d ^ 444 * d ^ 50) / 10 ^ 105 * d ^ 6 := by ring
  have hc₃ : 10 ^ 20 * (10 ^ 2 * c₁ / d ^ 6) / d ^ 50 ≤ 10 ^ 22 * d ^ 444 / 10 ^ 105 := by
    rw [div_le_iff₀ hd50]
    have h2 := mul_le_mul_of_nonneg_left hc₂ (show (0 : ℝ) ≤ 10 ^ 20 by norm_num)
    calc 10 ^ 20 * (10 ^ 2 * c₁ / d ^ 6) ≤ 10 ^ 20 * (10 ^ 2 * (d ^ 444 * d ^ 50) / 10 ^ 105) := h2
      _ = 10 ^ 22 * d ^ 444 / 10 ^ 105 * d ^ 50 := by ring
  have hc₁' : c₁ ≤ d ^ 444 / 10 ^ 105 := by
    refine hc₁.trans ?_
    have := hp 444 500 (by norm_num)
    exact div_le_div_of_nonneg_right this (by norm_num)
  have hc₂' : 10 ^ 2 * (d ^ 444 * d ^ 50) / 10 ^ 105 ≤ 10 ^ 2 * d ^ 444 / 10 ^ 105 := by
    have h50 : d ^ 50 ≤ 1 := pow_le_one₀ hd.le hd1
    have : d ^ 444 * d ^ 50 ≤ d ^ 444 := by nlinarith
    have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 10 ^ 2 by norm_num)
    exact div_le_div_of_nonneg_right this (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · refine hc₁.trans ?_
    have h1 := hp 12 500 (by norm_num)
    have h2 : d ^ 500 / 10 ^ 105 ≤ d ^ 12 / 10 ^ 105 := div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : d ^ 12 / 10 ^ 105 ≤ d ^ 12 / 10 ^ 4 :=
      div_le_div_of_nonneg_left (pow_nonneg hd.le 12) (by norm_num) (by norm_num)
    linarith
  · refine hc₂.trans ?_
    have h1 : d ^ 444 * d ^ 50 ≤ d ^ 54 := by
      have := hp 54 494 (by norm_num)
      rw [← pow_add]; exact this
    have h2 : 10 ^ 2 * (d ^ 444 * d ^ 50) / 10 ^ 105 ≤ 10 ^ 2 * d ^ 54 / 10 ^ 105 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by norm_num)
    have h3 : 10 ^ 2 * d ^ 54 / 10 ^ 105 ≤ d ^ 54 / 10 ^ 18 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      have : 0 ≤ d ^ 54 := pow_nonneg hd.le 54
      nlinarith
    linarith
  · have : d ^ 444 / 10 ^ 105 + 10 ^ 2 * d ^ 444 / 10 ^ 105 + 10 ^ 22 * d ^ 444 / 10 ^ 105 ≤
        d ^ 444 / 10 ^ 82 := by
      rw [show d ^ 444 / 10 ^ 105 + 10 ^ 2 * d ^ 444 / 10 ^ 105 + 10 ^ 22 * d ^ 444 / 10 ^ 105 =
        d ^ 444 * ((1 + 10 ^ 2 + 10 ^ 22) / 10 ^ 105) by ring,
        show d ^ 444 / 10 ^ 82 = d ^ 444 * (1 / 10 ^ 82) by ring]
      exact mul_le_mul_of_nonneg_left (by norm_num) h444
    linarith

end Thm21

end KeevashRAC
