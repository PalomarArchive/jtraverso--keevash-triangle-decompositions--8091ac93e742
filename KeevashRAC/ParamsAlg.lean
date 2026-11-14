/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# The numerical conditions of the Completion, in abstract form

Real-number lemmas behind the conditions `hexcl₁₂₃` of `Master.master`. With `u = d^36`,
`w = d^{408} ≤ u` (so `d^{444} = u w`), `g = γ^{12} ≥ 4^{-12}`, `Dt ≤ u w q / 10^27`,
`T ≤ q Dt`, `Λ = log (3q) ≤ u q / 10^30` and `u q ≥ 10^10`, the Phase I count is positive and
its exclusion condition holds (`hexcl1_ok`).
-/

@[expose] public section

namespace KeevashRAC

namespace ParamsAlg

/-- **Phase I numbers.** -/
theorem hexcl1_ok {q g u w c Λ Dt T O D E : ℝ} (hq : 0 < q) (hg : 1 / 16777216 ≤ g)
    (hu : 0 < u) (hw : 0 ≤ w) (hwu : w ≤ u) (hw1 : w ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ 1 / 1000)
    (hDt : 0 ≤ Dt) (hDtq : Dt ≤ u * w * q / 10 ^ 27) (hT0 : 0 ≤ T) (hT : T ≤ q * Dt)
    (hO : O ≤ 3 * T) (hD : D ≤ 2 * Dt) (hΛ : 0 ≤ Λ) (hΛq : Λ ≤ u * q / 10 ^ 30)
    (huq : 10 ^ 10 ≤ u * q) (hE : 0 ≤ E) (hE2 : E ≤ 2) :
    0 < (1 - 40 * c) * (u * g * q ^ 3) - 19 * q ^ 2 ∧
    36 * (2 * (36 * T) * q + (2 * (36 * Λ + E * (144 / ((1 - 40 * c) * (u * g * q ^ 3) -
        19 * q ^ 2) * (T * q ^ 2 + q ^ 3 * Dt))) + 2 * (36 * Λ + E * (144 / ((1 - 40 * c) *
        (u * g * q ^ 3) - 19 * q ^ 2) * (T * q ^ 2 + q ^ 3 * Dt)))) * q ^ 2) +
      9 * (2 * O * q + (2 * 0 + 2 * D) * q ^ 2) ≤
    ((1 - 40 * c) * (u * g * q ^ 3) - 19 * q ^ 2) / 2 ∧
    36 * Λ + E * (144 / ((1 - 40 * c) * (u * g * q ^ 3) - 19 * q ^ 2) * (T * q ^ 2 + q ^ 3 * Dt)) ≤
      36 * Λ + 2 * (w * q / 10 ^ 16) := by
  have hq2 : 0 < q ^ 2 := by positivity
  have hq3 : 0 < q ^ 3 := by positivity
  have hg0 : 0 < g := lt_of_lt_of_le (by norm_num) hg
  have hA : 0 < u * g * q ^ 3 / 4 := by positivity
  -- `N1 ≥ A = u g q³ / 4`
  have hugq : 59 ≤ u * g * q := by
    have h := mul_le_mul_of_nonneg_left hg (show 0 ≤ u * q by positivity)
    have e : u * g * q = u * q * g := by ring
    rw [e]; linarith
  have hN1A : u * g * q ^ 3 / 4 ≤ (1 - 40 * c) * (u * g * q ^ 3) - 19 * q ^ 2 := by
    have e : u * g * q ^ 3 = (u * g * q) * q ^ 2 := by ring
    have h1 := mul_le_mul_of_nonneg_right hugq hq2.le
    have h2 : c * (u * g * q ^ 3) ≤ 1 / 1000 * (u * g * q ^ 3) :=
      mul_le_mul_of_nonneg_right hc1 (by positivity)
    rw [e] at h2 ⊢
    nlinarith
  set N1 := (1 - 40 * c) * (u * g * q ^ 3) - 19 * q ^ 2 with hN1def
  have hN1 : 0 < N1 := lt_of_lt_of_le hA hN1A
  -- the bound on `B1`
  have hX : T * q ^ 2 + q ^ 3 * Dt ≤ 2 * q ^ 3 * Dt := by
    have h := mul_le_mul_of_nonneg_right hT hq2.le
    have e : q * Dt * q ^ 2 = q ^ 3 * Dt := by ring
    linarith
  have hX0 : 0 ≤ T * q ^ 2 + q ^ 3 * Dt := by positivity
  have hfrac : 144 / N1 * (T * q ^ 2 + q ^ 3 * Dt) ≤
      144 / (u * g * q ^ 3 / 4) * (2 * q ^ 3 * Dt) :=
    mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hA hN1A) hX hX0 (by positivity)
  have hkey : 144 / (u * g * q ^ 3 / 4) * (2 * q ^ 3 * Dt) ≤ w * q / 10 ^ 16 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hA]
    have h1 := mul_le_mul_of_nonneg_left hDtq (show 0 ≤ 288 * q ^ 3 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hg (show 0 ≤ u * w * q ^ 4 by positivity)
    have e1 : 144 * (2 * q ^ 3 * Dt) = 288 * q ^ 3 * Dt := by ring
    have e2 : w * q / 10 ^ 16 * (u * g * q ^ 3 / 4) = u * w * q ^ 4 * g / (4 * 10 ^ 16) := by ring
    have e3 : 288 * q ^ 3 * (u * w * q / 10 ^ 27) = u * w * q ^ 4 * (288 / 10 ^ 27) := by ring
    rw [e1, e2]
    have h4 : u * w * q ^ 4 * (1 / 16777216) / (4 * 10 ^ 16) ≤ u * w * q ^ 4 * g / (4 * 10 ^ 16) :=
      div_le_div_of_nonneg_right h2 (by norm_num)
    have h5 : u * w * q ^ 4 * (288 / 10 ^ 27) ≤ u * w * q ^ 4 * (1 / 16777216) / (4 * 10 ^ 16) := by
      have : 0 ≤ u * w * q ^ 4 := by positivity
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (by norm_num) this
    linarith
  have hB1 : 36 * Λ + E * (144 / N1 * (T * q ^ 2 + q ^ 3 * Dt)) ≤ 36 * Λ + 2 * (w * q / 10 ^ 16) := by
    have hf0 : 0 ≤ 144 / N1 * (T * q ^ 2 + q ^ 3 * Dt) := by positivity
    have h1 := hfrac.trans hkey
    have h2 : E * (144 / N1 * (T * q ^ 2 + q ^ 3 * Dt)) ≤ 2 * (144 / N1 * (T * q ^ 2 + q ^ 3 * Dt)) :=
      mul_le_mul_of_nonneg_right hE2 hf0
    linarith
  set B1 := 36 * Λ + E * (144 / N1 * (T * q ^ 2 + q ^ 3 * Dt)) with hB1def
  -- the final comparison
  have hTq : T * q ≤ q ^ 2 * Dt := by
    have h := mul_le_mul_of_nonneg_right hT hq.le
    have e : q * Dt * q = q ^ 2 * Dt := by ring
    linarith
  have hOq : O * q ≤ 3 * (q ^ 2 * Dt) := by
    have h := mul_le_mul_of_nonneg_right hO hq.le
    linarith
  have hDq : D * q ^ 2 ≤ 2 * (q ^ 2 * Dt) := by
    have h := mul_le_mul_of_nonneg_right hD hq2.le
    linarith
  have hDt' : q ^ 2 * Dt ≤ u * q ^ 3 / 10 ^ 27 := by
    have h := mul_le_mul_of_nonneg_left hDtq hq2.le
    have h2 : u * w * q ^ 3 ≤ u * q ^ 3 := by
      have := mul_le_mul_of_nonneg_left hw1 (show 0 ≤ u * q ^ 3 by positivity)
      nlinarith
    have e : q ^ 2 * (u * w * q / 10 ^ 27) = u * w * q ^ 3 / 10 ^ 27 := by ring
    rw [e] at h
    linarith [div_le_div_of_nonneg_right h2 (show (0 : ℝ) ≤ 10 ^ 27 by norm_num)]
  have hB1q : B1 * q ^ 2 ≤ 36 * (u * q ^ 3 / 10 ^ 30) + 2 * (u * q ^ 3 / 10 ^ 16) := by
    have h1 := mul_le_mul_of_nonneg_right hB1 hq2.le
    have h2 := mul_le_mul_of_nonneg_right hΛq hq2.le
    have h3 : w * q * q ^ 2 ≤ u * q ^ 3 := by
      have := mul_le_mul_of_nonneg_right hwu (show 0 ≤ q ^ 3 by positivity)
      nlinarith
    have e1 : (36 * Λ + 2 * (w * q / 10 ^ 16)) * q ^ 2 = 36 * (Λ * q ^ 2) + 2 * (w * q * q ^ 2) / 10 ^ 16 := by
      ring
    have e2 : u * q / 10 ^ 30 * q ^ 2 = u * q ^ 3 / 10 ^ 30 := by ring
    rw [e1] at h1
    rw [e2] at h2
    have h4 : 2 * (w * q * q ^ 2) / 10 ^ 16 ≤ 2 * (u * q ^ 3 / 10 ^ 16) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 (by norm_num)) (by norm_num)
    linarith
  have hR : u * q ^ 3 / 134217728 ≤ N1 / 2 := by
    have h := mul_le_mul_of_nonneg_left hg (show 0 ≤ u * q ^ 3 by positivity)
    have e : u * g * q ^ 3 / 4 = u * q ^ 3 * g / 4 := by ring
    rw [e] at hN1A
    linarith
  have e : 36 * (2 * (36 * T) * q + (2 * B1 + 2 * B1) * q ^ 2) +
      9 * (2 * O * q + (2 * 0 + 2 * D) * q ^ 2) =
      2592 * (T * q) + 144 * (B1 * q ^ 2) + 18 * (O * q) + 18 * (D * q ^ 2) := by ring
  refine ⟨hN1, ?_, hB1⟩
  rw [e]
  have hu3 : 0 ≤ u * q ^ 3 := by positivity
  linarith

end ParamsAlg

end KeevashRAC
