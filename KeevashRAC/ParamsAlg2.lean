/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.ParamsAlg

/-!
# The numerical conditions of Phase II and of the shuffle stage, in abstract form

`hexcl2_ok` (with `v = d^30`, `g = γ^9 ≥ 4^{-9}` and a slack `η ≤ v / 10^20`) and `hexcl3_ok`
(with `z = d^180`, `g = γ^18 ≥ 4^{-18}` and a slack `θ ≤ z / 10^31`).
-/

@[expose] public section

namespace KeevashRAC

namespace ParamsAlg

/-- **Phase II numbers.** -/
theorem hexcl2_ok {q g v η c Λ Dt T B1 F1 E : ℝ} (hq : 0 < q) (hg : 1 / 262144 ≤ g)
    (hv : 0 < v) (hv1 : v ≤ 1) (hη : 0 ≤ η) (hηv : η ≤ v / 10 ^ 20) (hc : 0 ≤ c) (hc1 : c ≤ 1 / 1000)
    (hDt : 0 ≤ Dt) (hDtq : Dt ≤ v * η * q) (hT0 : 0 ≤ T) (hT : T ≤ q * Dt) (hB10 : 0 ≤ B1)
    (hB1 : B1 ≤ v * η * q) (hF1 : F1 ≤ B1) (hΛ : 0 ≤ Λ) (hΛq : Λ ≤ v * η * q)
    (hvq : 10 ^ 10 ≤ v * q) (hE : 0 ≤ E) (hE2 : E ≤ 2) :
    0 < (1 - 40 * c) * (v * g * q ^ 2) - 3 * q ∧
    36 * Λ + E * (120 / ((1 - 40 * c) * (v * g * q ^ 2) - 3 * q) * (3 * T * q + q ^ 2 * (6 * B1))) ≤
      3 * 10 ^ 10 * η * q ∧
    30 * (2 * (36 * T + 30 * (3 * T)) + (2 * (F1 + (36 * Λ + E * (120 / ((1 - 40 * c) *
        (v * g * q ^ 2) - 3 * q) * (3 * T * q + q ^ 2 * (6 * B1))))) + 2 * (F1 + (36 * Λ + E *
        (120 / ((1 - 40 * c) * (v * g * q ^ 2) - 3 * q) * (3 * T * q + q ^ 2 * (6 * B1)))))) * q) +
      7 * (2 * (3 * T) + (2 * 0 + 2 * (2 * Dt)) * q) ≤
    ((1 - 40 * c) * (v * g * q ^ 2) - 3 * q) / 2 := by
  have hq2 : 0 < q ^ 2 := by positivity
  have hg0 : 0 < g := lt_of_lt_of_le (by norm_num) hg
  have hA : 0 < v * g * q ^ 2 / 4 := by positivity
  have hvgq : 38 ≤ v * g * q := by
    have h := mul_le_mul_of_nonneg_left hg (show 0 ≤ v * q by positivity)
    have e : v * g * q = v * q * g := by ring
    rw [e]; linarith
  have hN2A : v * g * q ^ 2 / 4 ≤ (1 - 40 * c) * (v * g * q ^ 2) - 3 * q := by
    have e : v * g * q ^ 2 = (v * g * q) * q := by ring
    have h1 := mul_le_mul_of_nonneg_right hvgq hq.le
    have h2 : c * (v * g * q ^ 2) ≤ 1 / 1000 * (v * g * q ^ 2) :=
      mul_le_mul_of_nonneg_right hc1 (by positivity)
    rw [e] at h2 ⊢
    nlinarith
  set N2 := (1 - 40 * c) * (v * g * q ^ 2) - 3 * q with hN2def
  have hN2 : 0 < N2 := lt_of_lt_of_le hA hN2A
  have hX : 3 * T * q + q ^ 2 * (6 * B1) ≤ q ^ 2 * (3 * Dt + 6 * B1) := by
    have h := mul_le_mul_of_nonneg_right hT hq.le
    have e : q * Dt * q = q ^ 2 * Dt := by ring
    nlinarith
  have hX0 : 0 ≤ 3 * T * q + q ^ 2 * (6 * B1) := by positivity
  have hfrac : 120 / N2 * (3 * T * q + q ^ 2 * (6 * B1)) ≤
      120 / (v * g * q ^ 2 / 4) * (q ^ 2 * (3 * Dt + 6 * B1)) :=
    mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hA hN2A) hX hX0 (by positivity)
  have hkey : 120 / (v * g * q ^ 2 / 4) * (q ^ 2 * (3 * Dt + 6 * B1)) ≤ 10 ^ 10 * η * q := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hA]
    have h1 : 3 * Dt + 6 * B1 ≤ 9 * (v * η * q) := by linarith
    have h2 := mul_le_mul_of_nonneg_left hg (show 0 ≤ v * η * q ^ 3 by positivity)
    have e1 : 120 * (q ^ 2 * (3 * Dt + 6 * B1)) ≤ 120 * (q ^ 2 * (9 * (v * η * q))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hq2.le) (by norm_num)
    have e2 : 10 ^ 10 * η * q * (v * g * q ^ 2 / 4) = v * η * q ^ 3 * g * (10 ^ 10 / 4) := by ring
    have e3 : 120 * (q ^ 2 * (9 * (v * η * q))) = v * η * q ^ 3 * 1080 := by ring
    rw [e2]
    have h4 : v * η * q ^ 3 * (1 / 262144) * (10 ^ 10 / 4) ≤ v * η * q ^ 3 * g * (10 ^ 10 / 4) :=
      mul_le_mul_of_nonneg_right h2 (by norm_num)
    have h5 : v * η * q ^ 3 * 1080 ≤ v * η * q ^ 3 * (1 / 262144) * (10 ^ 10 / 4) := by
      have : 0 ≤ v * η * q ^ 3 := by positivity
      nlinarith
    linarith
  have hB2 : 36 * Λ + E * (120 / N2 * (3 * T * q + q ^ 2 * (6 * B1))) ≤ 3 * 10 ^ 10 * η * q := by
    have hf0 : 0 ≤ 120 / N2 * (3 * T * q + q ^ 2 * (6 * B1)) := by positivity
    have h1 := hfrac.trans hkey
    have h2 : E * (120 / N2 * (3 * T * q + q ^ 2 * (6 * B1))) ≤
        2 * (120 / N2 * (3 * T * q + q ^ 2 * (6 * B1))) := mul_le_mul_of_nonneg_right hE2 hf0
    have h3 : Λ ≤ η * q := by
      have := mul_le_mul_of_nonneg_right hv1 (show 0 ≤ η * q by positivity)
      linarith
    have h4 : 0 ≤ η * q := by positivity
    linarith
  set B2 := 36 * Λ + E * (120 / N2 * (3 * T * q + q ^ 2 * (6 * B1))) with hB2def
  refine ⟨hN2, hB2, ?_⟩
  have e : 30 * (2 * (36 * T + 30 * (3 * T)) + (2 * (F1 + B2) + 2 * (F1 + B2)) * q) +
      7 * (2 * (3 * T) + (2 * 0 + 2 * (2 * Dt)) * q) =
      7602 * T + 120 * (F1 * q) + 120 * (B2 * q) + 28 * (Dt * q) := by ring
  rw [e]
  have h1 : T ≤ v * η * q ^ 2 :=
    (hT.trans (mul_le_mul_of_nonneg_left hDtq hq.le)).trans_eq (by ring)
  have h2 : F1 * q ≤ v * η * q ^ 2 :=
    (mul_le_mul_of_nonneg_right (hF1.trans hB1) hq.le).trans_eq (by ring)
  have h3 : B2 * q ≤ 3 * 10 ^ 10 * (η * q ^ 2) :=
    (mul_le_mul_of_nonneg_right hB2 hq.le).trans_eq (by ring)
  have h4 : Dt * q ≤ v * η * q ^ 2 := (mul_le_mul_of_nonneg_right hDtq hq.le).trans_eq (by ring)
  have hR : v * q ^ 2 / 2097152 ≤ N2 / 2 := by
    have h := mul_le_mul_of_nonneg_left hg (show 0 ≤ v * q ^ 2 by positivity)
    have e : v * g * q ^ 2 / 4 = v * q ^ 2 * g / 4 := by ring
    rw [e] at hN2A
    linarith
  have hηq : η * q ^ 2 ≤ v * q ^ 2 / 10 ^ 20 :=
    (mul_le_mul_of_nonneg_right hηv hq2.le).trans_eq (by ring)
  have hvη : v * η * q ^ 2 ≤ η * q ^ 2 :=
    calc v * η * q ^ 2 = v * (η * q ^ 2) := by ring
      _ ≤ 1 * (η * q ^ 2) := mul_le_mul_of_nonneg_right hv1 (by positivity)
      _ = η * q ^ 2 := by ring
  have hvq2 : 0 ≤ v * q ^ 2 := by positivity
  linarith

/-- **Shuffle stage numbers.** -/
theorem hexcl3_ok {q g z θ c Λ₂ Dt T b F N3 E bl bv : ℝ} (hq : 0 < q)
    (hg : 1 / 68719476736 ≤ g) (hz : 0 < z) (hz1 : z ≤ 1) (hθ : 0 ≤ θ) (hθz : θ ≤ z / 10 ^ 31)
    (hc : 0 ≤ c) (hc1 : c ≤ 1 / 1000) (hDt : 0 ≤ Dt) (hDtq : Dt ≤ z * θ * q) (hT0 : 0 ≤ T)
    (hT : T ≤ q * Dt) (hF0 : 0 ≤ F) (hFb : F ≤ b) (hb : b ≤ z * θ * q) (hΛ : 0 ≤ Λ₂)
    (hΛq : Λ₂ ≤ z * θ * q) (hN3 : N3 = (1 - 200 * c) * (z * g * q ^ 2)) (hE : 0 ≤ E) (hE2 : E ≤ 2)
    (hbl : bl = 180 * Λ₂ + E * (2 / N3 * (180 * q * (8 * (T + 3 * T)) + 180 * q ^ 2 * F)))
    (hbv : bv = 180 * Λ₂ + E * (2 / N3 * (360 * q * (8 * (T + 3 * T)) + 360 * q ^ 2 * F))) :
    0 < N3 ∧ 180 * (2 * ((36 * T + 30 * (3 * T)) + 180 * (8 * (T + 3 * T))) +
      (2 * (F + bl) + 2 * (F + bv)) * q) ≤ N3 / 2 := by
  have hq2 : 0 < q ^ 2 := by positivity
  have hg0 : 0 < g := lt_of_lt_of_le (by norm_num) hg
  have hA : 0 < z * g * q ^ 2 / 2 := by positivity
  have hN3A : z * g * q ^ 2 / 2 ≤ N3 := by
    rw [hN3]
    have : c * (z * g * q ^ 2) ≤ 1 / 1000 * (z * g * q ^ 2) :=
      mul_le_mul_of_nonneg_right hc1 (by positivity)
    nlinarith
  have hN3p : 0 < N3 := lt_of_lt_of_le hA hN3A
  refine ⟨hN3p, ?_⟩
  have hY : 180 * q * (8 * (T + 3 * T)) + 180 * q ^ 2 * F +
      (360 * q * (8 * (T + 3 * T)) + 360 * q ^ 2 * F) ≤ q ^ 2 * (17280 * Dt + 540 * F) := by
    have h := mul_le_mul_of_nonneg_right hT hq.le
    have e : q * Dt * q = q ^ 2 * Dt := by ring
    nlinarith
  have hkey : 2 / N3 * (q ^ 2 * (17280 * Dt + 540 * F)) ≤ 10 ^ 16 * θ * q := by
    have hd : 2 / N3 ≤ 2 / (z * g * q ^ 2 / 2) := div_le_div_of_nonneg_left (by norm_num) hA hN3A
    have hpos : 0 ≤ q ^ 2 * (17280 * Dt + 540 * F) := by positivity
    refine (mul_le_mul_of_nonneg_right hd hpos).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hA]
    have h1 : 17280 * Dt + 540 * F ≤ 17820 * (z * θ * q) := by linarith
    have h2 := mul_le_mul_of_nonneg_left hg (show 0 ≤ z * θ * q ^ 3 by positivity)
    have e1 : 2 * (q ^ 2 * (17280 * Dt + 540 * F)) ≤ 2 * (q ^ 2 * (17820 * (z * θ * q))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hq2.le) (by norm_num)
    have e2 : 10 ^ 16 * θ * q * (z * g * q ^ 2 / 2) = z * θ * q ^ 3 * g * (10 ^ 16 / 2) := by ring
    have e3 : 2 * (q ^ 2 * (17820 * (z * θ * q))) = z * θ * q ^ 3 * 35640 := by ring
    rw [e2]
    have h4 : z * θ * q ^ 3 * (1 / 68719476736) * (10 ^ 16 / 2) ≤
        z * θ * q ^ 3 * g * (10 ^ 16 / 2) := mul_le_mul_of_nonneg_right h2 (by norm_num)
    have h5 : z * θ * q ^ 3 * 35640 ≤ z * θ * q ^ 3 * (1 / 68719476736) * (10 ^ 16 / 2) := by
      have : 0 ≤ z * θ * q ^ 3 := by positivity
      nlinarith
    linarith
  have hblv : bl + bv ≤ 360 * Λ₂ + 2 * (10 ^ 16 * θ * q) := by
    rw [hbl, hbv]
    set X := 2 / N3 * (180 * q * (8 * (T + 3 * T)) + 180 * q ^ 2 * F)
    set Y := 2 / N3 * (360 * q * (8 * (T + 3 * T)) + 360 * q ^ 2 * F)
    have hs : X + Y ≤ 10 ^ 16 * θ * q := by
      show 2 / N3 * (180 * q * (8 * (T + 3 * T)) + 180 * q ^ 2 * F) +
        2 / N3 * (360 * q * (8 * (T + 3 * T)) + 360 * q ^ 2 * F) ≤ _
      rw [← mul_add]
      exact le_trans (mul_le_mul_of_nonneg_left hY (by positivity)) hkey
    have h0 : 0 ≤ X := by positivity
    have h0' : 0 ≤ Y := by positivity
    have hx : E * X ≤ 2 * X := mul_le_mul_of_nonneg_right hE2 h0
    have hy : E * Y ≤ 2 * Y := mul_le_mul_of_nonneg_right hE2 h0'
    linarith
  have e : 180 * (2 * ((36 * T + 30 * (3 * T)) + 180 * (8 * (T + 3 * T))) +
      (2 * (F + bl) + 2 * (F + bv)) * q) = 2118960 * T + 720 * (F * q) + 360 * ((bl + bv) * q) := by
    ring
  rw [e]
  have h1 : T ≤ z * θ * q ^ 2 :=
    (hT.trans (mul_le_mul_of_nonneg_left hDtq hq.le)).trans_eq (by ring)
  have h2 : F * q ≤ z * θ * q ^ 2 := (mul_le_mul_of_nonneg_right (hFb.trans hb) hq.le).trans_eq (by ring)
  have h3 : (bl + bv) * q ≤ 360 * (z * θ * q ^ 2) + 2 * 10 ^ 16 * (θ * q ^ 2) :=
    (mul_le_mul_of_nonneg_right (hblv.trans (show 360 * Λ₂ + 2 * (10 ^ 16 * θ * q) ≤
      360 * (z * θ * q) + 2 * (10 ^ 16 * θ * q) by linarith)) hq.le).trans_eq (by ring)
  have hR : z * q ^ 2 / 274877906944 ≤ N3 / 2 := by
    have h := mul_le_mul_of_nonneg_left hg (show 0 ≤ z * q ^ 2 by positivity)
    have e : z * g * q ^ 2 / 2 = z * q ^ 2 * g / 2 := by ring
    rw [e] at hN3A
    linarith
  have hθq : θ * q ^ 2 ≤ z * q ^ 2 / 10 ^ 31 :=
    (mul_le_mul_of_nonneg_right hθz hq2.le).trans_eq (by ring)
  have hzθ : z * θ * q ^ 2 ≤ θ * q ^ 2 :=
    calc z * θ * q ^ 2 = z * (θ * q ^ 2) := by ring
      _ ≤ 1 * (θ * q ^ 2) := mul_le_mul_of_nonneg_right hz1 (by positivity)
      _ = θ * q ^ 2 := by ring
  have hzq2 : 0 ≤ z * q ^ 2 := by positivity
  linarith

end ParamsAlg

end KeevashRAC
