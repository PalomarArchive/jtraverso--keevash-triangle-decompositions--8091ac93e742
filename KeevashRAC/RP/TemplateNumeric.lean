/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import PseudorandomLib.Asymptotics

/-!
# Keevash, Lemma 2.4: numerical inequalities

Elementary real inequalities used in the proof of Lemma 2.4, for `0 ≤ c ≤ 10⁻⁵`,
`s, r ≤ 16` and an error parameter `ε` with `10¹⁵ ε ≤ c`.

* `upper_factor_le`: `(1 + s c)(1 + 2c)^r (1 + 34 ε)^{r+1} ≤ 1 + (s + 2r) c + c/20`;
* `lower_factor_ge`: `(1 - s c)(1 - 2c)^r ≥ 1 - (s + 2r) c`;
* `pair_bound_of_bounds`: the final step of the paper's proof — from
  `|Y| = (1 ± ((s + 2r) c + c/5)) X` and `d(G*) = (1 ± 5c/2) γ d³` deduce
  `|Y| = (1 ± 6 s c) d(G*)^r d^{s-r} n` (for `1 ≤ s ≤ 16`, `r ≤ s`);
* `eventually_tail_le`: `2 (1 + C n¹⁶) exp(-n^{3/4} / K) ≤ exp(-n^{1/2})` for large `n`.
-/

@[expose] public section

namespace Keevash

open Real

lemma exp_le_one_add_add_sq {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : exp y ≤ 1 + y + y ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le (x := y) (by rw [abs_of_nonneg h0]; exact h1)
  have := (abs_le.1 this).2
  linarith

lemma one_add_pow_le_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : (1 + x) ^ k ≤ exp (k * x) := by
  rw [Real.exp_nat_mul]
  gcongr
  linarith [Real.add_one_le_exp x]

/-- `(1 + s c)(1 + 2c)^r (1 + 34 ε)^{r+1} ≤ 1 + (s + 2r) c + c/20`. -/
theorem upper_factor_le {c ε : ℝ} {s r : ℕ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 100000) (hε0 : 0 ≤ ε)
    (hε : 10 ^ 15 * ε ≤ c) (hs : s ≤ 16) (hr : r ≤ 16) :
    (1 + s * c) * (1 + 2 * c) ^ r * (1 + 34 * ε) ^ (r + 1) ≤ 1 + (s + 2 * r) * c + c / 20 := by
  have hs' : (s : ℝ) ≤ 16 := by exact_mod_cast hs
  have hr' : (r : ℝ) ≤ 16 := by exact_mod_cast hr
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set y := s * c + r * (2 * c) + ((r + 1 : ℕ) : ℝ) * (34 * ε) with hy
  have h1 : (1 + s * c) * (1 + 2 * c) ^ r * (1 + 34 * ε) ^ (r + 1) ≤ exp y := by
    rw [hy, Real.exp_add, Real.exp_add]
    gcongr
    · exact (by linarith [Real.add_one_le_exp (s * c)] : 1 + s * c ≤ exp (s * c))
    · exact one_add_pow_le_exp (by linarith) r
    · exact one_add_pow_le_exp (by linarith) (r + 1)
  have hy0 : 0 ≤ y := by positivity
  have hεc : ε ≤ c / 10 ^ 15 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have hy1 : y ≤ 49 * c := by
    rw [hy]; push_cast
    nlinarith
  have hy2 : y ≤ 1 := by linarith
  have h2 := exp_le_one_add_add_sq hy0 hy2
  have hsq : y ^ 2 ≤ 49 * c * (49 * c) := by nlinarith
  have hyle : y ≤ (s + 2 * r) * c + 578 * ε := by
    rw [hy]; push_cast; nlinarith
  nlinarith

/-- `(1 - s c)(1 - 2c)^r ≥ 1 - (s + 2r) c`. -/
theorem lower_factor_ge {c : ℝ} {s r : ℕ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hsc : s * c ≤ 1) :
    1 - (s + 2 * r) * c ≤ (1 - s * c) * (1 - 2 * c) ^ r := by
  have hb : 1 + r * (-(2 * c)) ≤ (1 + -(2 * c)) ^ r :=
    one_add_mul_le_pow (by linarith) r
  have h1 : 1 - 2 * r * c ≤ (1 - 2 * c) ^ r := by
    have : (1 + -(2 * c)) = 1 - 2 * c := by ring
    rw [this] at hb; linarith
  have h2 : 0 ≤ 1 - s * c := by linarith
  calc 1 - (s + 2 * r) * c ≤ (1 - s * c) * (1 - 2 * r * c) := by
        nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg s) hc0)
          (mul_nonneg (Nat.cast_nonneg r) hc0)]
    _ ≤ (1 - s * c) * (1 - 2 * c) ^ r := mul_le_mul_of_nonneg_left h1 h2

/-- **Final step of the proof of Lemma 2.4.** If `|Y - X| ≤ ((s + 2r) c + c/5) X` and
`|ρ - 1| ≤ 5c/2` (with `ρ = d(G*) / (γ d³)`), then `|Y - ρ^r X| ≤ s (6c) ρ^r X`. -/
theorem pair_bound_of_bounds {c ρ Y X : ℝ} {s r : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ 16) (hrs : r ≤ s)
    (hc0 : 0 ≤ c) (hc : c ≤ 1 / 100000) (hX : 0 < X) (hρ : |ρ - 1| ≤ 5 / 2 * c)
    (hY : |Y - X| ≤ ((s + 2 * r) * c + c / 5) * X) :
    |Y - ρ ^ r * X| ≤ s * (6 * c) * (ρ ^ r * X) := by
  have hs' : (s : ℝ) ≤ 16 := by exact_mod_cast hs
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hrs' : (r : ℝ) ≤ s := by exact_mod_cast hrs
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨hρ1, hρ2⟩ := abs_le.1 hρ
  have hρ0 : 0 ≤ ρ := by linarith
  -- lower bound on `ρ^r`
  have hL : 1 - 5 / 2 * r * c ≤ ρ ^ r := by
    have hb : 1 + r * (-(5 / 2 * c)) ≤ (1 + -(5 / 2 * c)) ^ r :=
      one_add_mul_le_pow (by linarith) r
    have : (1 - 5 / 2 * c) ^ r ≤ ρ ^ r := pow_le_pow_left₀ (by linarith) (by linarith) r
    have h' : (1 + -(5 / 2 * c)) = 1 - 5 / 2 * c := by ring
    rw [h'] at hb; nlinarith
  -- upper bound on `ρ^r`
  have hU : ρ ^ r ≤ 1 + 5 / 2 * r * c + 1600 * c ^ 2 := by
    have h1 : ρ ^ r ≤ (1 + 5 / 2 * c) ^ r := pow_le_pow_left₀ hρ0 (by linarith) r
    have h2 := one_add_pow_le_exp (show 0 ≤ 5 / 2 * c by linarith) r
    have hy1 : (r : ℝ) * (5 / 2 * c) ≤ 1 := by nlinarith
    have h3 := exp_le_one_add_add_sq (show 0 ≤ (r : ℝ) * (5 / 2 * c) by positivity) hy1
    have h4 : ((r : ℝ) * (5 / 2 * c)) ^ 2 ≤ 1600 * c ^ 2 := by
      have : (r : ℝ) * (5 / 2 * c) ≤ 40 * c := by nlinarith
      have h0 : 0 ≤ (r : ℝ) * (5 / 2 * c) := by positivity
      calc _ ≤ (40 * c) ^ 2 := pow_le_pow_left₀ h0 this 2
        _ = _ := by ring
    nlinarith
  obtain ⟨hY1, hY2⟩ := abs_le.1 hY
  rw [abs_le]
  have hsc : s * c ≤ 16 * c := by nlinarith
  have hrc : r * c ≤ s * c := by nlinarith
  have hsrc : s * r * c * c ≤ 256 * c * c := by
    have : s * r ≤ (256 : ℝ) := by nlinarith
    nlinarith [mul_nonneg hc0 hc0]
  constructor
  · -- `Y ≥ (1 - 6 s c) ρ^r X`
    have key : (1 - 6 * s * c) * ρ ^ r ≤ 1 - (s + 2 * r) * c - c / 5 := by
      have h6 : 0 ≤ 1 - 6 * s * c := by nlinarith
      calc (1 - 6 * s * c) * ρ ^ r ≤ (1 - 6 * s * c) * (1 + 5 / 2 * r * c + 1600 * c ^ 2) :=
            mul_le_mul_of_nonneg_left hU h6
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hr0 hc0) hc0, mul_nonneg hc0 hc0]
    nlinarith
  · -- `Y ≤ (1 + 6 s c) ρ^r X`
    have key : 1 + (s + 2 * r) * c + c / 5 ≤ (1 + 6 * s * c) * ρ ^ r := by
      have h6 : 0 ≤ 1 + 6 * s * c := by nlinarith
      calc 1 + (s + 2 * r) * c + c / 5 ≤ (1 + 6 * s * c) * (1 - 5 / 2 * r * c) := by
            nlinarith [mul_nonneg hc0 hc0]
        _ ≤ (1 + 6 * s * c) * ρ ^ r := mul_le_mul_of_nonneg_left hL h6
    nlinarith

open Filter in
/-- `2 (1 + C n¹⁶) exp(-n^{3/4} / K) ≤ exp(-n^{1/2})` for all large `n`. -/
theorem eventually_tail_le {C K : ℝ} (hC : 0 ≤ C) (hK : 0 < K) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      2 * (1 + C * (n : ℝ) ^ 16) * exp (-((n : ℝ) ^ (3 / 4 : ℝ) / K)) ≤
        exp (-((n : ℝ) ^ (1 / 2 : ℝ))) := by
  have h1 := Pseudorandom.eventually_mul_log_le_rpow (c := (3 / 4 : ℝ)) (by norm_num) (16 * (3 * K))
  have h2 := Pseudorandom.eventually_const_le_rpow (c := (3 / 4 : ℝ)) (by norm_num)
    (3 * K * Real.log (2 * (1 + C)))
  have h3 := Pseudorandom.eventually_rpow_le_mul_rpow (σ := (1 / 2 : ℝ)) (γ := 3 / 4)
    (c := 1 / (3 * K)) (by norm_num) (by positivity)
  have hall := tendsto_natCast_atTop_atTop.eventually
    (h1.and (h2.and (h3.and (eventually_ge_atTop (1 : ℝ)))))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hall
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨hA, hB, hD, hE⟩ := hn₀ n hn
  set x : ℝ := (n : ℝ) with hxdef
  have hx0 : 0 < x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hE
  -- `2 (1 + C x¹⁶) ≤ 2 (1 + C) x¹⁶`
  have hx16 : 1 ≤ x ^ 16 := one_le_pow₀ hE
  have hpos : 0 < 2 * (1 + C) := by positivity
  have hprod : 2 * (1 + C * x ^ 16) ≤ 2 * (1 + C) * x ^ 16 := by nlinarith
  have hlog : Real.log (2 * (1 + C * x ^ 16)) ≤ Real.log (2 * (1 + C)) + 16 * Real.log x := by
    calc Real.log (2 * (1 + C * x ^ 16)) ≤ Real.log (2 * (1 + C) * x ^ 16) :=
          Real.log_le_log (by positivity) hprod
      _ = _ := by
          rw [Real.log_mul hpos.ne' (by positivity), Real.log_pow]; push_cast; ring
  rw [← Real.exp_log (show 0 < 2 * (1 + C * x ^ 16) by positivity), ← Real.exp_add,
    Real.exp_le_exp]
  have hA' : 16 * Real.log x ≤ x ^ (3 / 4 : ℝ) / (3 * K) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hB' : Real.log (2 * (1 + C)) ≤ x ^ (3 / 4 : ℝ) / (3 * K) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hD' : x ^ (1 / 2 : ℝ) ≤ x ^ (3 / 4 : ℝ) / (3 * K) := by
    calc x ^ (1 / 2 : ℝ) ≤ 1 / (3 * K) * x ^ (3 / 4 : ℝ) := hD
      _ = _ := by ring
  have : x ^ (3 / 4 : ℝ) / K = 3 * (x ^ (3 / 4 : ℝ) / (3 * K)) := by field_simp
  rw [this]
  linarith

end Keevash
