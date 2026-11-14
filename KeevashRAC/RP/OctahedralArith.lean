/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-! # Keevash, Lemma 3.2: the real-number bookkeeping

Pure inequalities between the parameters of the Octahedral Elimination Algorithm.  Throughout,
`δ = d(G*)`, `e = δ⁹`, `ℓ = 100 c₂` (the listing degree bound) and the algorithm's parameters are
`B₁ = 80 ℓ / e`, `B₂ = 2 ℓ + 138 ℓ / e`, `M₁ = 40 ℓ n / e`, `M₂ = 29 ℓ n / e`,
`D₁ = 27/64 e n³`, `D₂ = 9/16 δ⁷ n²`.
-/

@[expose] public section

namespace Keevash

namespace Octa

/-- From `c₂ ≤ d⁵⁴ / 10¹⁸` and `6/25 d³ ≤ δ`: `10⁷ c₂ ≤ 2 (δ⁹)²`. -/
theorem arith_c₂_le {d δ c₂ : ℝ} (hd0 : 0 ≤ d) (hδd : 6 / 25 * d ^ 3 ≤ δ)
    (hc₂ : c₂ ≤ d ^ 54 / 10 ^ 18) : c₂ * 10 ^ 7 ≤ 2 * (δ ^ 9) ^ 2 := by
  have h1 : d ^ 54 ≤ (25 / 6) ^ 18 * (δ ^ 9) ^ 2 := by
    have : d ^ 3 ≤ 25 / 6 * δ := by linarith
    calc d ^ 54 = (d ^ 3) ^ 18 := by ring
      _ ≤ (25 / 6 * δ) ^ 18 := pow_le_pow_left₀ (by positivity) this 18
      _ = (25 / 6) ^ 18 * (δ ^ 9) ^ 2 := by ring
  have h2 : (25 / 6 : ℝ) ^ 18 ≤ 2 * 10 ^ 11 := by norm_num
  have h3 : c₂ * 10 ^ 18 ≤ d ^ 54 := by rw [le_div_iff₀ (by norm_num)] at hc₂; linarith
  have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (δ ^ 9))
  linarith

/-- The availability margins. -/
theorem arith_avail {δ c₂ n : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hn0 : 0 < n)
    (hc₂e : c₂ * 10 ^ 7 ≤ 2 * (δ ^ 9) ^ 2) (hc₂n : 1 ≤ c₂ * n) :
    18 * (222 * (100 * c₂) / δ ^ 9) < 27 / 128 * δ ^ 9 ∧
      14 * (222 * (100 * c₂) / δ ^ 9) < 9 / 32 * δ ^ 7 ∧ 8 ≤ δ ^ 4 * n := by
  have he0 : 0 < δ ^ 9 := by positivity
  have h0 := sq_pos_of_pos he0
  refine ⟨?_, ?_, ?_⟩
  · rw [show 18 * (222 * (100 * c₂) / δ ^ 9) = 399600 * c₂ / δ ^ 9 by ring, div_lt_iff₀ he0]
    have h1 : 27 / 128 * δ ^ 9 * δ ^ 9 = 27 / 128 * (δ ^ 9) ^ 2 := by ring
    rw [h1]; linarith
  · rw [show 14 * (222 * (100 * c₂) / δ ^ 9) = 310800 * c₂ / δ ^ 9 by ring, div_lt_iff₀ he0]
    have hδ16 : (δ ^ 9) ^ 2 ≤ δ ^ 7 * δ ^ 9 := by
      rw [← pow_mul, ← pow_add]; exact pow_le_pow_of_le_one hδ0.le hδ1 (by norm_num)
    have h1 : 9 / 32 * δ ^ 7 * δ ^ 9 = 9 / 32 * (δ ^ 7 * δ ^ 9) := by ring
    rw [h1]; linarith
  · have hδ4 : (δ ^ 9) ^ 2 ≤ δ ^ 4 := by
      rw [← pow_mul]; exact pow_le_pow_of_le_one hδ0.le hδ1 (by norm_num)
    have h1 := mul_le_mul_of_nonneg_right hδ4 hn0.le
    have h2 := mul_le_mul_of_nonneg_right hc₂e hn0.le
    have h3 : c₂ * 10 ^ 7 * n = 10 ^ 7 * (c₂ * n) := by ring
    have h4 : 2 * (δ ^ 9) ^ 2 * n = 2 * ((δ ^ 9) ^ 2 * n) := by ring
    linarith

/-- The degree bound of the forbidden graph: `2ℓ + B₁ + B₂ ≤ 222 ℓ / e`. -/
theorem arith_sum {δ c₂ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hc₂ : 0 < c₂) :
    2 * (100 * c₂) + 80 * (100 * c₂) / δ ^ 9 + (2 * (100 * c₂) + 138 * (100 * c₂) / δ ^ 9) ≤
      222 * (100 * c₂) / δ ^ 9 := by
  have he0 : 0 < δ ^ 9 := by positivity
  have he1 : δ ^ 9 ≤ 1 := pow_le_one₀ hδ0.le hδ1
  have hℓe : 100 * c₂ ≤ 100 * c₂ / δ ^ 9 := by
    rw [le_div_iff₀ he0]; nlinarith
  have : 222 * (100 * c₂) / δ ^ 9 =
      4 * (100 * c₂ / δ ^ 9) + 80 * (100 * c₂) / δ ^ 9 + 138 * (100 * c₂) / δ ^ 9 := by ring
  rw [this]; linarith

/-- The Phase I domination parameter. -/
theorem arith_mu₁ {δ c₂ n t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hc₂ : 0 < c₂) (hn0 : 0 < n)
    (ht : t ≤ 100 * c₂ * n ^ 2 / 3) :
    2 * (100 * c₂) * n + t * (48 * n ^ 2 / (27 / 64 * δ ^ 9 * n ^ 3)) ≤
      40 * (100 * c₂) * n / δ ^ 9 := by
  have he0 : 0 < δ ^ 9 := by positivity
  have he1 : δ ^ 9 ≤ 1 := pow_le_one₀ hδ0.le hδ1
  have hx : 0 < 100 * c₂ * n := by positivity
  have h48 : t * (48 * n ^ 2 / (27 / 64 * δ ^ 9 * n ^ 3)) ≤
      1024 / 27 * (100 * c₂) * n / δ ^ 9 := by
    rw [show t * (48 * n ^ 2 / (27 / 64 * δ ^ 9 * n ^ 3)) = 1024 / 9 * t / (δ ^ 9 * n) by
      field_simp; ring, div_le_div_iff₀ (by positivity) he0]
    have := mul_le_mul_of_nonneg_right ht he0.le
    have h2 : 1024 / 9 * t * δ ^ 9 = 1024 / 9 * (t * δ ^ 9) := by ring
    have h3 : 1024 / 27 * (100 * c₂) * n * (δ ^ 9 * n) =
        1024 / 9 * (100 * c₂ * n ^ 2 / 3 * δ ^ 9) := by ring
    rw [h2, h3]; linarith
  have h2 : 2 * (100 * c₂) * n ≤ 2 * (100 * c₂) * n / δ ^ 9 := by
    rw [le_div_iff₀ he0]; nlinarith
  have h3 : 2 * (100 * c₂) * n / δ ^ 9 + 1024 / 27 * (100 * c₂) * n / δ ^ 9 ≤
      40 * (100 * c₂) * n / δ ^ 9 := by
    rw [← add_div, div_le_div_iff_of_pos_right he0]; nlinarith
  linarith

/-- The Phase II domination parameter. -/
theorem arith_mu₂ {δ c₂ n r : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hc₂ : 0 < c₂) (hn0 : 0 < n)
    (hr : r ≤ 100 * c₂ * n ^ 2) :
    r * (16 * n / (9 / 16 * δ ^ 7 * n ^ 2)) ≤ 29 * (100 * c₂) * n / δ ^ 9 := by
  have he0 : 0 < δ ^ 9 := by positivity
  have hδ7 : δ ^ 9 ≤ δ ^ 7 := pow_le_pow_of_le_one hδ0.le hδ1 (by norm_num)
  rw [show r * (16 * n / (9 / 16 * δ ^ 7 * n ^ 2)) = 256 / 9 * r / (δ ^ 7 * n) by
    field_simp; ring, div_le_div_iff₀ (by positivity) he0]
  have h1 := mul_le_mul hr hδ7 he0.le (by positivity)
  have h2 : 256 / 9 * r * δ ^ 9 = 256 / 9 * (r * δ ^ 9) := by ring
  have h3 : 29 * (100 * c₂) * n * (δ ^ 7 * n) = 29 * (100 * c₂ * n ^ 2 * δ ^ 7) := by ring
  have h4 : 0 ≤ 100 * c₂ * n ^ 2 * δ ^ 7 := by positivity
  rw [h2, h3]; linarith

/-- The boundedness constant: `c₂ + B₁ + B₂ ≤ 22001 c₂ / δ⁹ ≤ 10²⁰ c₂ d⁻⁵⁰`. -/
theorem arith_c₃ {d δ c₂ : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδd : 6 / 25 * d ^ 3 ≤ δ) (hc₂ : 0 < c₂) :
    c₂ + 80 * (100 * c₂) / δ ^ 9 + (2 * (100 * c₂) + 138 * (100 * c₂) / δ ^ 9) ≤
      10 ^ 20 * c₂ / d ^ 50 := by
  have he0 : 0 < δ ^ 9 := by positivity
  have he1 : δ ^ 9 ≤ 1 := pow_le_one₀ hδ0.le hδ1
  have hed : (6 / 25) ^ 9 * d ^ 27 ≤ δ ^ 9 := by
    calc (6 / 25) ^ 9 * d ^ 27 = (6 / 25 * d ^ 3) ^ 9 := by ring
      _ ≤ δ ^ 9 := pow_le_pow_left₀ (by positivity) hδd 9
  have h1 : c₂ + 80 * (100 * c₂) / δ ^ 9 + (2 * (100 * c₂) + 138 * (100 * c₂) / δ ^ 9) ≤
      22001 * c₂ / δ ^ 9 := by
    have hc : c₂ ≤ c₂ / δ ^ 9 := by rw [le_div_iff₀ he0]; nlinarith
    have h100 : 100 * c₂ ≤ 100 * c₂ / δ ^ 9 := by rw [le_div_iff₀ he0]; nlinarith
    have : 22001 * c₂ / δ ^ 9 = c₂ / δ ^ 9 + 2 * (100 * c₂ / δ ^ 9) +
        (80 * (100 * c₂) / δ ^ 9 + 138 * (100 * c₂) / δ ^ 9) := by ring
    rw [this]; linarith
  refine h1.trans ?_
  rw [div_le_div_iff₀ he0 (by positivity)]
  have h2 : d ^ 50 ≤ d ^ 27 := pow_le_pow_of_le_one hd0.le hd1 (by norm_num)
  have h3 : (22001 : ℝ) ≤ 10 ^ 20 * (6 / 25) ^ 9 := by norm_num
  have h4 : 22001 * d ^ 50 ≤ 10 ^ 20 * δ ^ 9 := by
    have h5 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 10 ^ 20 * (6 / 25) ^ 9)
    have h6 := mul_le_mul_of_nonneg_right h3 (pow_pos hd0 50).le
    have h7 := mul_le_mul_of_nonneg_left hed (by norm_num : (0 : ℝ) ≤ 10 ^ 20)
    have h8 : 10 ^ 20 * (6 / 25) ^ 9 * d ^ 27 = 10 ^ 20 * ((6 / 25) ^ 9 * d ^ 27) := by ring
    linarith
  have h9 := mul_le_mul_of_nonneg_left h4 hc₂.le
  have h10 : 22001 * c₂ * d ^ 50 = c₂ * (22001 * d ^ 50) := by ring
  have h11 : 10 ^ 20 * c₂ * δ ^ 9 = c₂ * (10 ^ 20 * δ ^ 9) := by ring
  linarith

/-- The final probability estimate. -/
theorem arith_exp {δ c₂ n : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hc₂ : 0 < c₂) (hn0 : 0 < n)
    (hc₂n : 1 ≤ c₂ * n) :
    n * Real.exp (-(40 * (100 * c₂) * n / δ ^ 9 / 120)) +
        n * Real.exp (-(29 * (100 * c₂) * n / δ ^ 9 / 32)) ≤
      n * Real.exp (-(c₂ * n / 16)) := by
  have he0 : 0 < δ ^ 9 := by positivity
  have he1 : δ ^ 9 ≤ 1 := pow_le_one₀ hδ0.le hδ1
  have hx : 0 < c₂ * n := by positivity
  have hE1 : Real.exp (-(40 * (100 * c₂) * n / δ ^ 9 / 120)) ≤
      Real.exp (-(33 * (c₂ * n))) := by
    apply Real.exp_le_exp.2
    have : 33 * (c₂ * n) ≤ 40 * (100 * c₂) * n / δ ^ 9 / 120 := by
      rw [le_div_iff₀ (by norm_num), le_div_iff₀ he0]
      have h := mul_le_mul_of_nonneg_left he1 hx.le
      nlinarith
    linarith
  have hE2 : Real.exp (-(29 * (100 * c₂) * n / δ ^ 9 / 32)) ≤
      Real.exp (-(33 * (c₂ * n))) := by
    apply Real.exp_le_exp.2
    have : 33 * (c₂ * n) ≤ 29 * (100 * c₂) * n / δ ^ 9 / 32 := by
      rw [le_div_iff₀ (by norm_num), le_div_iff₀ he0]
      have h := mul_le_mul_of_nonneg_left he1 hx.le
      nlinarith
    linarith
  have hE3 : 2 * Real.exp (-(33 * (c₂ * n))) ≤ Real.exp (-(c₂ * n / 16)) := by
    have h := Real.add_one_le_exp (33 * (c₂ * n) - c₂ * n / 16)
    have : Real.exp (-(c₂ * n / 16)) =
        Real.exp (-(33 * (c₂ * n))) * Real.exp (33 * (c₂ * n) - c₂ * n / 16) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    have hpos := Real.exp_pos (-(33 * (c₂ * n)))
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left hE1 hn0.le
  have h2 := mul_le_mul_of_nonneg_left hE2 hn0.le
  have h3 := mul_le_mul_of_nonneg_left hE3 hn0.le
  linarith

end Octa

end Keevash
