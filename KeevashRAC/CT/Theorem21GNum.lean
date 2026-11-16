/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Numerics of the bad-extension count for the `(c, 2)`-typical Theorem 2.1

With `x = n`, `d = d(G)`, the goodness parameter `c'` and
`η = 16 c' ^ 2 x + 4 / (c'^2 d^16)` (the bound of `card_bad_insert_le` for `c_e = c'^4`):

* `eta_small`: `η ≤ c' d^36 x / 10^60` once `x^{-1/40} ≤ c' ≤ d^36 / (32·10^60)` and
  `x^{1 - 3/40 - 52/10^7}` is large;
* `cond_template`, `cond_hole`, `cond_16`, `cond_F`: the conditions on `η` of the good-template
  choice, of the Hole step and of the Completion step.
-/

@[expose] public section

namespace KeevashRAC.CT.Num

theorem pow_dpow_le {x d : ℝ} (hx0 : 0 < x) {k : ℕ}
    (hdp : x ^ (-((k : ℝ) / 10 ^ 7)) ≤ d ^ k) {cg : ℝ} (hcg : x ^ (-(1 / 40 : ℝ)) ≤ cg) :
    x ^ (1 - 3 / 40 - (k : ℝ) / 10 ^ 7) ≤ cg ^ 3 * d ^ k * x := by
  have h1 : x ^ (-(3 / 40 : ℝ)) ≤ cg ^ 3 := by
    have e : x ^ (-(3 / 40 : ℝ)) = (x ^ (-(1 / 40 : ℝ))) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    rw [e]
    exact pow_le_pow_left₀ (Real.rpow_pos_of_pos hx0 _).le hcg 3
  have e2 : x ^ (1 - 3 / 40 - (k : ℝ) / 10 ^ 7) =
      x ^ (-(3 / 40 : ℝ)) * x ^ (-((k : ℝ) / 10 ^ 7)) * x := by
    rw [← Real.rpow_add hx0, show x ^ (-(3 / 40 : ℝ) + -((k : ℝ) / 10 ^ 7)) * x =
      x ^ (-(3 / 40 : ℝ) + -((k : ℝ) / 10 ^ 7)) * x ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hx0]
    congr 1; ring
  rw [e2]
  have h0 : 0 ≤ x ^ (-(3 / 40 : ℝ)) := (Real.rpow_pos_of_pos hx0 _).le
  have h0' : 0 ≤ x ^ (-((k : ℝ) / 10 ^ 7)) := (Real.rpow_pos_of_pos hx0 _).le
  have := mul_le_mul h1 hdp h0' (h0.trans h1)
  exact mul_le_mul_of_nonneg_right this hx0.le

theorem pow_lo {x d : ℝ} (hx0 : 0 < x) {k : ℕ}
    (hdp : x ^ (-((k : ℝ) / 10 ^ 7)) ≤ d ^ k) {cg : ℝ} (hcg : x ^ (-(1 / 40 : ℝ)) ≤ cg) :
    x ^ (1 - 1 / 40 - (k : ℝ) / 10 ^ 7) ≤ cg * d ^ k * x := by
  have e2 : x ^ (1 - 1 / 40 - (k : ℝ) / 10 ^ 7) =
      x ^ (-(1 / 40 : ℝ)) * x ^ (-((k : ℝ) / 10 ^ 7)) * x := by
    rw [← Real.rpow_add hx0, show x ^ (-(1 / 40 : ℝ) + -((k : ℝ) / 10 ^ 7)) * x =
      x ^ (-(1 / 40 : ℝ) + -((k : ℝ) / 10 ^ 7)) * x ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hx0]
    congr 1; ring
  rw [e2]
  have h0' : 0 ≤ x ^ (-((k : ℝ) / 10 ^ 7)) := (Real.rpow_pos_of_pos hx0 _).le
  have h0 : 0 ≤ x ^ (-(1 / 40 : ℝ)) := (Real.rpow_pos_of_pos hx0 _).le
  have := mul_le_mul hcg hdp h0' (h0.trans hcg)
  exact mul_le_mul_of_nonneg_right this hx0.le

theorem pow_lo0 {x d : ℝ} (hx0 : 0 < x) {k : ℕ}
    (hdp : x ^ (-((k : ℝ) / 10 ^ 7)) ≤ d ^ k) :
    x ^ (1 - (k : ℝ) / 10 ^ 7) ≤ d ^ k * x := by
  have e2 : x ^ (1 - (k : ℝ) / 10 ^ 7) = x ^ (-((k : ℝ) / 10 ^ 7)) * x := by
    rw [show x ^ (-((k : ℝ) / 10 ^ 7)) * x = x ^ (-((k : ℝ) / 10 ^ 7)) * x ^ (1 : ℝ) by
      rw [Real.rpow_one], ← Real.rpow_add hx0]
    congr 1; ring
  rw [e2]
  exact mul_le_mul_of_nonneg_right hdp hx0.le

/-- **The bad-extension bound is small.** -/
theorem eta_small {x d cg : ℝ} (hx1 : 1 ≤ x) (hd0 : 0 < d)
    (hd52 : x ^ (-((52 : ℕ) / 10 ^ 7 : ℝ)) ≤ d ^ 52)
    (hcg : x ^ (-(1 / 40 : ℝ)) ≤ cg) (hcg2 : cg ≤ d ^ 36 / (32 * 10 ^ 60))
    (hN : 8 * 10 ^ 60 ≤ x ^ (1 - 3 / 40 - ((52 : ℕ) : ℝ) / 10 ^ 7)) :
    16 * cg ^ 2 * x + 4 / (cg ^ 2 * d ^ 16) ≤ cg * d ^ 36 * x / 10 ^ 60 := by
  have hx0 : 0 < x := by linarith
  have hcg0 : 0 < cg := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hcg
  have h1 : 16 * cg ^ 2 * x ≤ cg * d ^ 36 * x / (2 * 10 ^ 60) := by
    have : 16 * cg ^ 2 * x = 16 * cg * x * cg := by ring
    rw [this]
    have h16 : 0 ≤ 16 * cg * x := by positivity
    calc 16 * cg * x * cg ≤ 16 * cg * x * (d ^ 36 / (32 * 10 ^ 60)) :=
          mul_le_mul_of_nonneg_left hcg2 h16
      _ = cg * d ^ 36 * x / (2 * 10 ^ 60) := by ring
  have h2 : 4 / (cg ^ 2 * d ^ 16) ≤ cg * d ^ 36 * x / (2 * 10 ^ 60) := by
    have hp := pow_dpow_le hx0 hd52 hcg
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : cg * d ^ 36 * x * (cg ^ 2 * d ^ 16) = cg ^ 3 * d ^ 52 * x := by ring
    rw [this]
    push_cast at hp hN
    linarith
  have : cg * d ^ 36 * x / (2 * 10 ^ 60) + cg * d ^ 36 * x / (2 * 10 ^ 60) =
      cg * d ^ 36 * x / 10 ^ 60 := by ring
  linarith

/-- The condition on `η` of the good-template choice. -/
theorem cond_template {x d cg η : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) (hcg0 : 0 ≤ cg) (hx0 : 0 ≤ x)
    (hη : η ≤ cg * d ^ 36 * x / 10 ^ 60) (hM : 2 * 10 ^ 8 ≤ cg * d ^ 16 * x) :
    100 * 1001 * (1000 + 16 * 1001 ^ 15 * η) ≤ cg * d ^ 16 * x := by
  have hd36 : d ^ 36 ≤ d ^ 16 := pow_le_pow_of_le_one hd0.le hd1 (by norm_num)
  have hM' : cg * d ^ 36 * x ≤ cg * d ^ 16 * x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd36 hcg0) hx0
  have hk : (100 * 1001 * 16 * 1001 ^ 15 : ℝ) / 10 ^ 60 ≤ 1 / 2 := by norm_num
  have h1 : 100 * 1001 * 16 * 1001 ^ 15 * η ≤ 100 * 1001 * 16 * 1001 ^ 15 *
      (cg * d ^ 36 * x / 10 ^ 60) := mul_le_mul_of_nonneg_left hη (by norm_num)
  have h2 : (100 * 1001 * 16 * 1001 ^ 15 : ℝ) * (cg * d ^ 36 * x / 10 ^ 60) =
      (100 * 1001 * 16 * 1001 ^ 15 : ℝ) / 10 ^ 60 * (cg * d ^ 36 * x) := by ring
  have h3 : (100 * 1001 * 16 * 1001 ^ 15 : ℝ) / 10 ^ 60 * (cg * d ^ 36 * x) ≤
      1 / 2 * (cg * d ^ 16 * x) :=
    mul_le_mul hk hM' (by positivity) (by norm_num)
  nlinarith

/-- A lower bound on the template density. -/
theorem ds_ge {ds γ d cg : ℝ} (hd0 : 0 ≤ d) (hcg : cg ≤ 1 / 6) (hγ : 1 / 4 < γ)
    (hdens : |ds - γ * d ^ 3| ≤ 3 * cg * (γ * d ^ 3)) : d ^ 3 / 8 ≤ ds := by
  rw [abs_le] at hdens
  have h0 : 0 ≤ γ * d ^ 3 := by have : 0 < γ := by linarith
                                positivity
  have h1 : 3 * cg * (γ * d ^ 3) ≤ 1 / 2 * (γ * d ^ 3) :=
    mul_le_mul_of_nonneg_right (by linarith) h0
  have h2 : d ^ 3 / 4 ≤ γ * d ^ 3 := by
    have : 0 ≤ d ^ 3 := by positivity
    nlinarith
  linarith [hdens.1]

/-- The conditions on `η` of the Hole step. -/
theorem cond_hole {x d ds cg η : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) (hcg0 : 0 ≤ cg) (hcg1 : cg ≤ 1)
    (hx0 : 0 ≤ x) (hds : d ^ 3 / 8 ≤ ds) (hη : η ≤ cg * d ^ 36 * x / 10 ^ 60)
    (hN : 16 * 4096 ≤ d ^ 12 * x) :
    16 * 6 ^ 15 * η + 32 * 4 ^ 15 * η ≤ ds ^ 4 * x / 16 ∧ 16 ≤ ds ^ 4 * x := by
  have hds4 : d ^ 12 / 4096 ≤ ds ^ 4 := by
    have : (d ^ 3 / 8) ^ 4 ≤ ds ^ 4 := pow_le_pow_left₀ (by positivity) hds 4
    have e : (d ^ 3 / 8) ^ 4 = d ^ 12 / 4096 := by ring
    linarith
  have hx4 : d ^ 12 * x / 4096 ≤ ds ^ 4 * x := by
    have := mul_le_mul_of_nonneg_right hds4 hx0
    linarith [show d ^ 12 / 4096 * x = d ^ 12 * x / 4096 by ring]
  have hd36 : cg * d ^ 36 * x ≤ d ^ 12 * x := by
    have : d ^ 36 ≤ d ^ 12 := pow_le_pow_of_le_one hd0.le hd1 (by norm_num)
    have h' : cg * d ^ 36 ≤ 1 * d ^ 12 := mul_le_mul hcg1 this (by positivity) (by norm_num)
    nlinarith
  refine ⟨?_, by nlinarith⟩
  have hk : ((16 * 6 ^ 15 + 32 * 4 ^ 15 : ℝ)) / 10 ^ 60 ≤ 1 / (16 * 4096) := by norm_num
  have h1 : 16 * 6 ^ 15 * η + 32 * 4 ^ 15 * η = (16 * 6 ^ 15 + 32 * 4 ^ 15) * η := by ring
  have h2 : (16 * 6 ^ 15 + 32 * 4 ^ 15 : ℝ) * η ≤
      (16 * 6 ^ 15 + 32 * 4 ^ 15) * (cg * d ^ 36 * x / 10 ^ 60) :=
    mul_le_mul_of_nonneg_left hη (by norm_num)
  have h3 : (16 * 6 ^ 15 + 32 * 4 ^ 15 : ℝ) * (cg * d ^ 36 * x / 10 ^ 60) =
      (16 * 6 ^ 15 + 32 * 4 ^ 15) / 10 ^ 60 * (cg * d ^ 36 * x) := by ring
  have h4 : (16 * 6 ^ 15 + 32 * 4 ^ 15 : ℝ) / 10 ^ 60 * (cg * d ^ 36 * x) ≤
      1 / (16 * 4096) * (d ^ 12 * x) := mul_le_mul hk hd36 (by positivity) (by norm_num)
  have h5 : 1 / (16 * 4096) * (d ^ 12 * x) ≤ ds ^ 4 * x / 16 := by
    have : 1 / (16 * 4096) * (d ^ 12 * x) = d ^ 12 * x / 4096 / 16 := by ring
    rw [this]
    exact div_le_div_of_nonneg_right hx4 (by norm_num)
  linarith

/-- The condition on `η` of the Completion step. -/
theorem cond_F {x d cg η γ q : ℝ} (hd0 : 0 ≤ d) (hcg0 : 0 ≤ cg) (hx0 : 0 ≤ x)
    (hγ : 1 / 4 ≤ γ) (hq : 2 * x ≤ q) (hη : η ≤ cg * d ^ 36 * x / 10 ^ 60) :
    96 * 4 ^ 15 * η * q ^ 2 ≤ 40 * cg * (d ^ 36 * γ ^ 12 * q ^ 3) := by
  have hq0 : 0 ≤ q := by linarith
  have hγ12 : (1 / 4 : ℝ) ^ 12 ≤ γ ^ 12 := pow_le_pow_left₀ (by norm_num) hγ 12
  set A := cg * d ^ 36 with hA
  have hA0 : 0 ≤ A := by positivity
  have h1 : 96 * 4 ^ 15 * η * q ^ 2 ≤ 96 * 4 ^ 15 * (A * x / 10 ^ 60) * q ^ 2 := by
    have := mul_le_mul_of_nonneg_left hη (show (0 : ℝ) ≤ 96 * 4 ^ 15 by norm_num)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h2 : 96 * 4 ^ 15 * (A * x / 10 ^ 60) * q ^ 2 ≤ 40 * (1 / 4) ^ 12 * A * (2 * x) * q ^ 2 := by
    have : 96 * 4 ^ 15 * (A * x / 10 ^ 60) * q ^ 2 =
        (96 * 4 ^ 15 / 10 ^ 60 / (80 * (1 / 4) ^ 12)) * (40 * (1 / 4) ^ 12 * A * (2 * x) * q ^ 2) := by
      ring
    rw [this]
    have hk : (96 * 4 ^ 15 / 10 ^ 60 / (80 * (1 / 4) ^ 12) : ℝ) ≤ 1 := by norm_num
    have h0 : 0 ≤ 40 * (1 / 4 : ℝ) ^ 12 * A * (2 * x) * q ^ 2 := by positivity
    nlinarith
  have h3 : 40 * (1 / 4 : ℝ) ^ 12 * A * (2 * x) * q ^ 2 ≤ 40 * γ ^ 12 * A * q * q ^ 2 := by
    have h' : (1 / 4 : ℝ) ^ 12 * (2 * x) ≤ γ ^ 12 * q :=
      mul_le_mul hγ12 hq (by positivity) (by positivity)
    have : 40 * (1 / 4 : ℝ) ^ 12 * A * (2 * x) * q ^ 2 = 40 * A * q ^ 2 * ((1 / 4) ^ 12 * (2 * x)) := by
      ring
    rw [this]
    have h0 : 0 ≤ 40 * A * q ^ 2 := by positivity
    calc 40 * A * q ^ 2 * ((1 / 4) ^ 12 * (2 * x)) ≤ 40 * A * q ^ 2 * (γ ^ 12 * q) :=
          mul_le_mul_of_nonneg_left h' h0
      _ = 40 * γ ^ 12 * A * q * q ^ 2 := by ring
  have h4 : 40 * γ ^ 12 * A * q * q ^ 2 = 40 * cg * (d ^ 36 * γ ^ 12 * q ^ 3) := by
    rw [hA]; ring
  linarith

end KeevashRAC.CT.Num
