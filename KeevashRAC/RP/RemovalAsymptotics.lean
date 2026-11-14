/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.RemovalParams

/-!
# The triangle removal process: the numerical regime holds for large `n`

`regime_of_le`: every `n ≥ 2^400` satisfies `Regime n`.  Writing `x = n^{1/400} ≥ 2`, all the
inequalities of `Regime` become polynomial (or exponential) inequalities in `x`.
-/

@[expose] public section

namespace Keevash

namespace Removal

/-- `n^{k/400} = (n^{1/400})^k`. -/
theorem rpow_div_400 {n : ℝ} (hn : 0 ≤ n) (k : ℕ) :
    n ^ ((k : ℝ) / 400) = (n ^ ((1 : ℝ) / 400)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn]; congr 1; ring

theorem pow_ge_two_pow {x : ℝ} (hx : 2 ≤ x) (k : ℕ) : (2 : ℝ) ^ k ≤ x ^ k :=
  pow_le_pow_left₀ (by norm_num) hx k

theorem regime_of_le {n : ℕ} (hn : 2 ^ 400 ≤ n) : Regime n := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set x := (n : ℝ) ^ ((1 : ℝ) / 400) with hxdef
  have hpow : ∀ k : ℕ, (n : ℝ) ^ ((k : ℝ) / 400) = x ^ k := fun k => rpow_div_400 hn0 k
  have hxn : x ^ 400 = (n : ℝ) := by
    rw [← hpow 400]; norm_num
  have hx2 : 2 ≤ x := by
    by_contra h
    push Not at h
    have hx0 : 0 ≤ x := by positivity
    have : x ^ 400 < 2 ^ 400 := pow_lt_pow_left₀ h hx0 (by norm_num)
    have hnR : ((2 ^ 400 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_pow, Nat.cast_ofNat] at hnR
    rw [hxn] at this
    exact lt_irrefl _ (this.trans_le hnR)
  have hq : qmin n = x⁻¹ := by
    rw [qmin, Real.rpow_neg hn0]
  have he : e0 n = (x ^ 100)⁻¹ := by
    rw [e0, Real.rpow_neg hn0, ← hpow 100]; norm_num
  have h10 : (n : ℝ) ^ (-(1 / 10 : ℝ)) = (x ^ 40)⁻¹ := by
    rw [Real.rpow_neg hn0, ← hpow 40]; norm_num
  have h4 : (n : ℝ) ^ (1 / 4 : ℝ) = x ^ 100 := by
    rw [← hpow 100]; norm_num
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have P : ∀ k : ℕ, (2 : ℝ) ^ k ≤ x ^ k := fun k => pow_ge_two_pow hx2 k
  have mono : ∀ a b : ℕ, a ≤ b → x ^ a ≤ x ^ b := fun a b h => pow_le_pow_right₀ hx1 h
  have pos : ∀ k : ℕ, 0 < x ^ k := fun k => pow_pos hx0 k
  have big : ∀ k : ℕ, 4 ≤ k → (16 : ℝ) ≤ x ^ k := fun k hk =>
    le_trans (by norm_num) ((P 4).trans (mono 4 k hk))
  have h3 : 3 ≤ n := by
    have : (3 : ℝ) ≤ n := by rw [← hxn]; have := big 400 (by norm_num); linarith
    exact_mod_cast this
  refine ⟨h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hq]; positivity
  · rw [hq]; exact inv_le_one_of_one_le₀ hx1
  · rw [he]; positivity
  · rw [he, hq]
    have : (x ^ 100)⁻¹ / (x⁻¹) ^ 30 = (x ^ 70)⁻¹ := by field_simp
    rw [this, one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (big 70 (by norm_num)))
  · rw [he, hq, h10]
    have : 5 * ((x ^ 100)⁻¹ / (x⁻¹) ^ 30) = 5 / x ^ 70 := by field_simp
    rw [this, div_le_iff₀ (pos 70), inv_mul_eq_div, le_div_iff₀ (pos 40)]
    have : x ^ 70 = x ^ 30 * x ^ 40 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right (big 30 (by norm_num)) (pos 40).le
    have := pos 40
    linarith
  · rw [he, hq, ← hxn]
    have : 6 / ((x ^ 400) ^ 2 * x⁻¹) = 6 / x ^ 799 := by field_simp
    rw [this, div_le_iff₀ (pos 799), inv_mul_eq_div, le_div_iff₀ (pos 100)]
    have : x ^ 799 = x ^ 699 * x ^ 100 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right (big 699 (by norm_num)) (pos 100).le
    have := pos 100
    linarith
  · rw [he, hq, ← hxn]
    have : (x ^ 100)⁻¹ * ((x⁻¹) ^ 2 * x ^ 400) = x ^ 298 := by field_simp
    rw [this]; exact one_le_pow₀ hx1
  · rw [he, ← hxn, div_le_iff₀ (pos 400)]
    have : (x ^ 100)⁻¹ / 2 * x ^ 400 = x ^ 300 / 2 := by field_simp
    rw [this]
    have := big 300 (by norm_num)
    linarith
  · rw [he, ← hxn]
    have h1 : 10 * x ^ 100 + 1 ≤ x ^ 400 := by
      have : x ^ 400 = x ^ 300 * x ^ 100 := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_right (big 300 (by norm_num)) (pos 100).le
      have : 1 ≤ x ^ 100 := one_le_pow₀ hx1
      linarith
    have hp : 0 < x ^ 400 - 1 := by linarith [pos 100]
    rw [div_le_iff₀ hp]
    have : (x ^ 100)⁻¹ / 10 * (x ^ 400 - 1) = (x ^ 400 - 1) / (10 * x ^ 100) := by
      field_simp
    rw [this, le_div_iff₀ (by linarith [pos 100])]
    linarith
  · rw [h4, freedmanExp, incBound, he, hq, ← hxn]
    set c := 3 / ((x⁻¹) ^ 2 * x ^ 400) + 12 / ((x ^ 400) ^ 2 * (x⁻¹) ^ 3) with hc
    set F := ((x ^ 100)⁻¹ / 2) ^ 2 / (2 * (2 * c) * ((x ^ 100)⁻¹ / 2 + 16 / x⁻¹)) with hF
    have hc' : c ≤ 15 * x ^ 3 / x ^ 400 := by
      have e1 : 3 / ((x⁻¹) ^ 2 * x ^ 400) = 3 * x ^ 2 / x ^ 400 := by field_simp
      have e2 : 12 / ((x ^ 400) ^ 2 * (x⁻¹) ^ 3) = 12 * x ^ 3 / x ^ 800 := by field_simp
      rw [hc, e1, e2]
      have h1 : 3 * x ^ 2 / x ^ 400 ≤ 3 * x ^ 3 / x ^ 400 := by
        have := mono 2 3 (by norm_num); gcongr
      have h2 : 12 * x ^ 3 / x ^ 800 ≤ 12 * x ^ 3 / x ^ 400 := by
        have := mono 400 800 (by norm_num)
        apply div_le_div_of_nonneg_left (by positivity) (pos 400) this
      have : 15 * x ^ 3 / x ^ 400 = 3 * x ^ 3 / x ^ 400 + 12 * x ^ 3 / x ^ 400 := by ring
      linarith
    have hc0 : 0 < c := by positivity
    have hden : (x ^ 100)⁻¹ / 2 + 16 / x⁻¹ ≤ 17 * x := by
      have : 16 / x⁻¹ = 16 * x := by field_simp
      rw [this]
      have : (x ^ 100)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hx1)
      linarith
    have hF' : x ^ 196 / 4080 ≤ F := by
      have hB : 2 * (2 * c) * ((x ^ 100)⁻¹ / 2 + 16 / x⁻¹) ≤
          2 * (2 * (15 * x ^ 3 / x ^ 400)) * (17 * x) := by
        gcongr
      have hB0 : 0 < 2 * (2 * c) * ((x ^ 100)⁻¹ / 2 + 16 / x⁻¹) := by positivity
      calc x ^ 196 / 4080 =
          ((x ^ 100)⁻¹ / 2) ^ 2 / (2 * (2 * (15 * x ^ 3 / x ^ 400)) * (17 * x)) := by
            field_simp; ring
        _ ≤ F := by rw [hF]; gcongr
    have h1 : (x ^ 400) ^ 2 * (x ^ 400 + (x ^ 400) ^ 2) * 2 ≤ 4 * x ^ 1600 := by
      have : x ^ 400 ≤ (x ^ 400) ^ 2 := by nlinarith [one_le_pow₀ (n := 400) hx1]
      have : (x ^ 400) ^ 2 * (x ^ 400 + (x ^ 400) ^ 2) ≤
          (x ^ 400) ^ 2 * (2 * (x ^ 400) ^ 2) := by
        gcongr; linarith
      have e : (x ^ 400) ^ 2 * (2 * (x ^ 400) ^ 2) = 2 * x ^ 1600 := by ring
      linarith
    have h2 : 4 * x ^ 1600 ≤ Real.exp (1600 * x + 2) := by
      have hlog : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
      have : x ^ 1600 = Real.exp (1600 * Real.log x) := by
        rw [← Real.exp_log hx0, ← Real.exp_nat_mul, Real.log_exp]; norm_num
      rw [this, Real.exp_add, mul_comm]
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have := Real.add_one_le_exp 1
        have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      have h5 : Real.exp (1600 * Real.log x) ≤ Real.exp (1600 * x) :=
        Real.exp_le_exp.2 (by linarith)
      have := Real.exp_pos (1600 * Real.log x)
      nlinarith
    have h3 : x ^ 100 + 1600 * x + 2 ≤ x ^ 196 / 4080 := by
      have hx100 : 1 ≤ x ^ 100 := one_le_pow₀ hx1
      have hxx : x ≤ x ^ 100 := by
        calc x = x ^ 1 := (pow_one x).symm
          _ ≤ x ^ 100 := mono 1 100 (by norm_num)
      have : x ^ 196 = x ^ 96 * x ^ 100 := by ring
      rw [this, le_div_iff₀ (by norm_num)]
      have h96 : (2 : ℝ) ^ 24 ≤ x ^ 96 := (P 24).trans (mono 24 96 (by norm_num))
      have := mul_le_mul_of_nonneg_right h96 (pos 100).le
      norm_num at this
      nlinarith
    calc (x ^ 400) ^ 2 * (x ^ 400 + (x ^ 400) ^ 2) * (2 * Real.exp (-F))
        = ((x ^ 400) ^ 2 * (x ^ 400 + (x ^ 400) ^ 2) * 2) * Real.exp (-F) := by ring
      _ ≤ Real.exp (1600 * x + 2) * Real.exp (-(x ^ 196 / 4080)) := by
          apply mul_le_mul (h1.trans h2) (Real.exp_le_exp.2 (by linarith)) (by positivity)
            (by positivity)
      _ = Real.exp (1600 * x + 2 - x ^ 196 / 4080) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(x ^ 100)) := Real.exp_le_exp.2 (by linarith)

/-- The numerical regime holds for all large `n`. -/
theorem eventually_regime : ∃ n₀ : ℕ, ∀ n ≥ n₀, Regime n :=
  ⟨2 ^ 400, fun _ hn => regime_of_le hn⟩

end Removal

end Keevash
