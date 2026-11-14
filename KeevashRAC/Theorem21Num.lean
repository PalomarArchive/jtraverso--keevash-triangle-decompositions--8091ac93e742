/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.Master
public import KeevashRAC.ParamsAlg2

/-!
# The numerical hypotheses of `Master.master`

`master_numeric`: from `ε = b^{1/4} + c₂ + c₃ ≤ d^444 / 10^82`, `log (3q) ≤ d^444 q / 10^80` and
`d^180 q ≥ 10^20` (with `q = 2^a`, `γ = n / 2^a ∈ [1/4, 1/2]`, `c ≤ 1/1000`), the five numerical
conditions of `Master.master` hold, by `hexcl1_ok`, `hexcl2_ok`, `hexcl3_ok` with the slacks
`w = d^408 / 10^53`, `η = d^378 / 10^68`, `θ = d^198 / 10^57`.
-/

@[expose] public section

namespace KeevashRAC

open Finset Keevash Keevash.Completion ParamsAlg

namespace Thm21

set_option maxHeartbeats 1000000 in
theorem master_numeric {F : Type*} [Fintype F] {n a : ℕ} (hF : Fintype.card F = 2 ^ a)
    {d c b c₂ Nc₃ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ 1 / 1000)
    (hγ1 : 1 / 4 ≤ (n : ℝ) / 2 ^ a) (hγ2 : (n : ℝ) / 2 ^ a ≤ 1 / 2)
    (heps0 : 0 ≤ b ^ (1 / 4 : ℝ) + c₂ + 10 ^ 20 * c₂ / d ^ 50)
    (heps : b ^ (1 / 4 : ℝ) + c₂ + 10 ^ 20 * c₂ / d ^ 50 ≤ d ^ 444 / 10 ^ 82)
    (hΛ : Real.log (Fintype.card (Comp.TestW F)) ≤ d ^ 444 * (Fintype.card F : ℝ) / 10 ^ 80)
    (hq180 : 10 ^ 20 ≤ d ^ 180 * (Fintype.card F : ℝ))
    (hNc₃ : Nc₃ = (1 - 200 * c) * (d ^ 180 * ((n : ℝ) / 2 ^ a) ^ 18 * ((2 : ℝ) ^ a) ^ 2)) :
    (let c₃ := 10 ^ 20 * c₂ / d ^ 50
     let Dt := ⌊(b ^ (1 / 4 : ℝ) + c₂ + c₃) * n⌋₊
     let T := n * Dt
     0 < Comp.nc1 F n a c d ∧
     0 < Comp.nc2 F n a c d ∧
     36 * (2 * (36 * T) * Fintype.card F +
        (2 * Comp.bet1 F T Dt (Comp.nc1 F n a c d) +
          2 * Comp.bet1 F T Dt (Comp.nc1 F n a c d)) * (Fintype.card F : ℝ) ^ 2) +
      9 * (2 * (3 * T : ℕ) * Fintype.card F + (2 * 0 + 2 * (2 * Dt : ℕ)) *
        (Fintype.card F : ℝ) ^ 2) ≤ Comp.nc1 F n a c d / 2 ∧
     30 * (2 * ((36 * T : ℝ) + 30 * (3 * T : ℕ)) +
        (2 * (⌊Comp.bet1 F T Dt (Comp.nc1 F n a c d)⌋₊ +
            Comp.bet2 F (3 * T) (Comp.nc2 F n a c d) (Comp.bet1 F T Dt (Comp.nc1 F n a c d))) +
          2 * (⌊Comp.bet1 F T Dt (Comp.nc1 F n a c d)⌋₊ +
            Comp.bet2 F (3 * T) (Comp.nc2 F n a c d) (Comp.bet1 F T Dt (Comp.nc1 F n a c d)))) *
          Fintype.card F) +
      7 * (2 * (3 * T : ℕ) + (2 * 0 + 2 * (2 * Dt : ℕ)) * Fintype.card F) ≤
      Comp.nc2 F n a c d / 2 ∧
     180 * (2 * ((36 * T + 30 * (3 * T) : ℕ) + 180 * (8 * (T + 3 * T) : ℕ)) +
        (2 * (⌊Comp.b12 F T (3 * T) Dt n a c d⌋₊ +
            Comp.blS F (8 * (T + 3 * T)) Nc₃ ⌊Comp.b12 F T (3 * T) Dt n a c d⌋₊) +
          2 * (⌊Comp.b12 F T (3 * T) Dt n a c d⌋₊ +
            Comp.bvS F (8 * (T + 3 * T)) Nc₃ ⌊Comp.b12 F T (3 * T) Dt n a c d⌋₊)) *
          Fintype.card F) ≤ Nc₃ / 2) := by
  dsimp only
  obtain ⟨Dt, hDt⟩ : ∃ k : ℕ, k = ⌊(b ^ (1 / 4 : ℝ) + c₂ + 10 ^ 20 * c₂ / d ^ 50) * n⌋₊ := ⟨_, rfl⟩
  rw [← hDt]
  set q : ℝ := (Fintype.card F : ℝ) with hqdef
  have hq2a : q = (2 : ℝ) ^ a := by rw [hqdef, hF]; push_cast; ring
  have hq : 0 < q := by rw [hq2a]; positivity
  have hnq : (n : ℝ) ≤ q := by
    have h2 : (0 : ℝ) < 2 ^ a := by positivity
    rw [div_le_iff₀ h2] at hγ2
    rw [hq2a]; linarith
  have hp : ∀ m k : ℕ, m ≤ k → d ^ k ≤ d ^ m := fun m k h => pow_le_pow_of_le_one hd.le hd1 h
  have hpos : ∀ k : ℕ, 0 < d ^ k := fun k => pow_pos hd k
  have hpq : ∀ k : ℕ, 0 ≤ d ^ k * q := fun k => mul_nonneg (hpos k).le hq.le
  have hpd : ∀ k m : ℕ, 0 ≤ d ^ k / (10 : ℝ) ^ m := fun k m => div_nonneg (hpos k).le (by positivity)
  -- `Dt`, `T`
  have hDtR : (Dt : ℝ) ≤ d ^ 444 * q / 10 ^ 82 := by
    rw [hDt]
    refine (Nat.floor_le (mul_nonneg heps0 (Nat.cast_nonneg _))).trans ?_
    have h1 := mul_le_mul heps hnq (Nat.cast_nonneg _) (hpd 444 _)
    calc _ ≤ d ^ 444 / 10 ^ 82 * q := h1
      _ = d ^ 444 * q / 10 ^ 82 := by ring
  have hDt0 : (0 : ℝ) ≤ Dt := Nat.cast_nonneg _
  have hT : ((n * Dt : ℕ) : ℝ) ≤ q * Dt := by
    push_cast; exact mul_le_mul_of_nonneg_right hnq hDt0
  have hT0 : (0 : ℝ) ≤ ((n * Dt : ℕ) : ℝ) := Nat.cast_nonneg _
  -- the logarithms and `e - 1`
  set Λ := Real.log (Fintype.card (Comp.TestW F)) with hΛdef
  have hΛ0 : 0 ≤ Λ := Real.log_nonneg (by
    have : 1 ≤ Fintype.card (Comp.TestW F) := by
      simp only [Comp.TestW, Fintype.card_sum]; rw [hF]; have := Nat.one_le_two_pow (n := a); omega
    exact_mod_cast this)
  have hE : 0 ≤ Real.exp 1 - 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hE2 : Real.exp 1 - 1 ≤ 2 := by have := Real.exp_one_lt_d9; linarith
  have h444 := hpos 444
  -- the γ powers
  have hγ0 : (0 : ℝ) ≤ (n : ℝ) / 2 ^ a := le_trans (by norm_num) hγ1
  have hg12 : 1 / 16777216 ≤ ((n : ℝ) / 2 ^ a) ^ 12 := by
    have := pow_le_pow_left₀ (by norm_num) hγ1 12; norm_num at this ⊢; linarith
  have hg9 : 1 / 262144 ≤ ((n : ℝ) / 2 ^ a) ^ 9 := by
    have := pow_le_pow_left₀ (by norm_num) hγ1 9; norm_num at this ⊢; linarith
  have hg18 : 1 / 68719476736 ≤ ((n : ℝ) / 2 ^ a) ^ 18 := by
    have := pow_le_pow_left₀ (by norm_num) hγ1 18; norm_num at this ⊢; linarith
  -- Phase I
  have h36q : 10 ^ 10 ≤ d ^ 36 * q := by
    have := mul_le_mul_of_nonneg_right (hp 36 180 (by norm_num)) hq.le; linarith
  have hw : d ^ 408 / 10 ^ 53 ≤ d ^ 36 := by
    have := hp 36 408 (by norm_num)
    exact (div_le_self (hpos 408).le (by norm_num)).trans this
  have hw1 : d ^ 408 / 10 ^ 53 ≤ 1 := hw.trans (pow_le_one₀ hd.le hd1)
  have hDtq1 : (Dt : ℝ) ≤ d ^ 36 * (d ^ 408 / 10 ^ 53) * q / 10 ^ 27 := by
    have e : d ^ 36 * (d ^ 408 / 10 ^ 53) * q / 10 ^ 27 = d ^ 444 * q / 10 ^ 80 := by
      rw [show d ^ 444 = d ^ 36 * d ^ 408 by rw [← pow_add]]; ring
    rw [e]
    exact hDtR.trans (div_le_div_of_nonneg_left (hpq 444) (by norm_num) (by norm_num))
  have hΛ1 : Λ ≤ d ^ 36 * q / 10 ^ 30 := by
    refine hΛ.trans ?_
    have := mul_le_mul_of_nonneg_right (hp 36 444 (by norm_num)) hq.le
    calc d ^ 444 * q / 10 ^ 80 ≤ d ^ 36 * q / 10 ^ 80 := div_le_div_of_nonneg_right this (by norm_num)
      _ ≤ d ^ 36 * q / 10 ^ 30 :=
        div_le_div_of_nonneg_left (hpq 36) (by norm_num) (by norm_num)
  have hO : ((3 * (n * Dt) : ℕ) : ℝ) ≤ 3 * ((n * Dt : ℕ) : ℝ) := by push_cast; exact le_rfl
  have hD : ((2 * Dt : ℕ) : ℝ) ≤ 2 * (Dt : ℝ) := by push_cast; exact le_rfl
  have H1 := hexcl1_ok (q := q) (g := ((n : ℝ) / 2 ^ a) ^ 12) (u := d ^ 36) (w := d ^ 408 / 10 ^ 53)
    (c := c) (Λ := Λ) (Dt := Dt) (T := ((n * Dt : ℕ) : ℝ)) (O := ((3 * (n * Dt) : ℕ) : ℝ))
    (D := ((2 * Dt : ℕ) : ℝ)) (E := Real.exp 1 - 1) hq hg12 (hpos 36)
    (hpd 408 _) hw hw1 hc hc1 hDt0 hDtq1 hT0 hT hO hD hΛ0 hΛ1 h36q hE hE2
  -- Phase II
  set N1 := Comp.nc1 F n a c d with hN1def
  have hN1e : N1 = (1 - 40 * c) * (d ^ 36 * ((n : ℝ) / 2 ^ a) ^ 12 * q ^ 3) - 19 * q ^ 2 := rfl
  set B1 := Comp.bet1 F (n * Dt) Dt N1 with hB1def
  have hB1e : B1 = 36 * Λ + (Real.exp 1 - 1) * (144 / N1 * (((n * Dt : ℕ) : ℝ) * q ^ 2 + q ^ 3 * Dt)) := rfl
  have hB10 : 0 ≤ B1 := by
    rw [hB1e]
    have : 0 < N1 := by rw [hN1e]; exact H1.1
    positivity
  have hB1b : B1 ≤ d ^ 30 * (d ^ 378 / 10 ^ 68) * q := by
    have h := H1.2.2
    rw [← hN1e, ← hB1e] at h
    refine h.trans ?_
    have e1 : d ^ 30 * (d ^ 378 / 10 ^ 68) * q = d ^ 408 * q / 10 ^ 68 := by
      rw [show d ^ 408 = d ^ 30 * d ^ 378 by rw [← pow_add]]; ring
    rw [e1]
    have h2 : 36 * Λ ≤ 36 * (d ^ 408 * q / 10 ^ 80) := by
      refine mul_le_mul_of_nonneg_left (hΛ.trans ?_) (by norm_num)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hp 408 444 (by norm_num)) hq.le)
        (by norm_num)
    have h3 : 0 ≤ d ^ 408 * q := (hpq 408)
    have e2 : 2 * (d ^ 408 / 10 ^ 53 * q / 10 ^ 16) = d ^ 408 * q * (2 / 10 ^ 69) := by ring
    rw [e2]
    have e3 : 36 * (d ^ 408 * q / 10 ^ 80) = d ^ 408 * q * (36 / 10 ^ 80) := by ring
    rw [e3] at h2
    have e4 : d ^ 408 * q / 10 ^ 68 = d ^ 408 * q * (1 / 10 ^ 68) := by ring
    rw [e4]
    nlinarith
  have hηv : d ^ 378 / 10 ^ 68 ≤ d ^ 30 / 10 ^ 20 := by
    calc d ^ 378 / 10 ^ 68 ≤ d ^ 30 / 10 ^ 68 :=
          div_le_div_of_nonneg_right (hp 30 378 (by norm_num)) (by norm_num)
      _ ≤ d ^ 30 / 10 ^ 20 :=
          div_le_div_of_nonneg_left ((hpos 30).le) (by norm_num) (by norm_num)
  have hDtq2 : (Dt : ℝ) ≤ d ^ 30 * (d ^ 378 / 10 ^ 68) * q := by
    refine hDtR.trans ?_
    have e1 : d ^ 30 * (d ^ 378 / 10 ^ 68) * q = d ^ 408 * q / 10 ^ 68 := by
      rw [show d ^ 408 = d ^ 30 * d ^ 378 by rw [← pow_add]]; ring
    rw [e1]
    calc d ^ 444 * q / 10 ^ 82 ≤ d ^ 408 * q / 10 ^ 82 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hp 408 444 (by norm_num)) hq.le)
            (by norm_num)
      _ ≤ d ^ 408 * q / 10 ^ 68 :=
          div_le_div_of_nonneg_left (hpq 408) (by norm_num) (by norm_num)
  have hΛ2 : Λ ≤ d ^ 30 * (d ^ 378 / 10 ^ 68) * q := by
    refine hΛ.trans ?_
    have e1 : d ^ 30 * (d ^ 378 / 10 ^ 68) * q = d ^ 408 * q / 10 ^ 68 := by
      rw [show d ^ 408 = d ^ 30 * d ^ 378 by rw [← pow_add]]; ring
    rw [e1]
    calc d ^ 444 * q / 10 ^ 80 ≤ d ^ 408 * q / 10 ^ 80 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hp 408 444 (by norm_num)) hq.le)
            (by norm_num)
      _ ≤ d ^ 408 * q / 10 ^ 68 :=
          div_le_div_of_nonneg_left (hpq 408) (by norm_num) (by norm_num)
  have h30q : 10 ^ 10 ≤ d ^ 30 * q := by
    have := mul_le_mul_of_nonneg_right (hp 30 180 (by norm_num)) hq.le; linarith
  have hF1 : ((⌊B1⌋₊ : ℕ) : ℝ) ≤ B1 := Nat.floor_le hB10
  have H2 := hexcl2_ok (q := q) (g := ((n : ℝ) / 2 ^ a) ^ 9) (v := d ^ 30) (η := d ^ 378 / 10 ^ 68)
    (c := c) (Λ := Λ) (Dt := Dt) (T := ((n * Dt : ℕ) : ℝ)) (B1 := B1) (F1 := ((⌊B1⌋₊ : ℕ) : ℝ))
    (E := Real.exp 1 - 1) hq hg9 (hpos 30) (pow_le_one₀ hd.le hd1) (hpd 378 _)
    hηv hc hc1 hDt0 hDtq2 hT0 hT hB10 hB1b hF1 hΛ0 hΛ2 h30q hE hE2
  set N2 := Comp.nc2 F n a c d with hN2def
  have hN2e : N2 = (1 - 40 * c) * (d ^ 30 * ((n : ℝ) / 2 ^ a) ^ 9 * q ^ 2) - 3 * q := rfl
  set B2 := Comp.bet2 F (3 * (n * Dt)) N2 B1 with hB2def
  have hB2e : B2 = 36 * Λ + (Real.exp 1 - 1) *
      (120 / N2 * (3 * ((n * Dt : ℕ) : ℝ) * q + q ^ 2 * (6 * B1))) := by
    rw [hB2def]; unfold Comp.bet2; push_cast; ring
  -- the shuffle stage
  set b12 := Comp.b12 F (n * Dt) (3 * (n * Dt)) Dt n a c d with hb12def
  have hb12e : b12 = B1 + B2 := rfl
  have hB2b : B2 ≤ 3 * 10 ^ 10 * (d ^ 378 / 10 ^ 68) * q := by
    rw [hB2e, hN2e]; exact H2.2.1
  have hb120 : 0 ≤ b12 := by
    rw [hb12e, hB2e]
    have : 0 < N2 := by rw [hN2e]; exact H2.1
    positivity
  have hθz : d ^ 198 / 10 ^ 57 ≤ d ^ 180 / 10 ^ 31 := by
    calc d ^ 198 / 10 ^ 57 ≤ d ^ 180 / 10 ^ 57 :=
          div_le_div_of_nonneg_right (hp 180 198 (by norm_num)) (by norm_num)
      _ ≤ d ^ 180 / 10 ^ 31 :=
          div_le_div_of_nonneg_left ((hpos 180).le) (by norm_num) (by norm_num)
  have ezθ : d ^ 180 * (d ^ 198 / 10 ^ 57) * q = d ^ 378 * q / 10 ^ 57 := by
    rw [show d ^ 378 = d ^ 180 * d ^ 198 by rw [← pow_add]]; ring
  have h378 : 0 ≤ d ^ 378 * q := (hpq 378)
  have hDtq3 : (Dt : ℝ) ≤ d ^ 180 * (d ^ 198 / 10 ^ 57) * q := by
    rw [ezθ]
    refine hDtq2.trans (le_of_eq_of_le (by rfl) ?_)
    have e1 : d ^ 30 * (d ^ 378 / 10 ^ 68) * q = d ^ 408 * q / 10 ^ 68 := by
      rw [show d ^ 408 = d ^ 30 * d ^ 378 by rw [← pow_add]]; ring
    rw [e1]
    calc d ^ 408 * q / 10 ^ 68 ≤ d ^ 378 * q / 10 ^ 68 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hp 378 408 (by norm_num)) hq.le)
            (by norm_num)
      _ ≤ d ^ 378 * q / 10 ^ 57 := div_le_div_of_nonneg_left h378 (by norm_num) (by norm_num)
  have hbb : b12 ≤ d ^ 180 * (d ^ 198 / 10 ^ 57) * q := by
    rw [ezθ, hb12e]
    have e1 : d ^ 30 * (d ^ 378 / 10 ^ 68) * q = d ^ 408 * q / 10 ^ 68 := by
      rw [show d ^ 408 = d ^ 30 * d ^ 378 by rw [← pow_add]]; ring
    have h1 : B1 ≤ d ^ 378 * q / 10 ^ 68 := by
      refine (hB1b.trans_eq e1).trans ?_
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hp 378 408 (by norm_num)) hq.le)
        (by norm_num)
    have h2 : 3 * 10 ^ 10 * (d ^ 378 / 10 ^ 68) * q = d ^ 378 * q * (3 * 10 ^ 10 / 10 ^ 68) := by ring
    rw [h2] at hB2b
    have h3 : d ^ 378 * q / 10 ^ 68 = d ^ 378 * q * (1 / 10 ^ 68) := by ring
    have h4 : d ^ 378 * q / 10 ^ 57 = d ^ 378 * q * (1 / 10 ^ 57) := by ring
    rw [h3] at h1
    rw [h4]
    nlinarith
  set Λ₂ := Real.log (Fintype.card (F ⊕ F)) with hΛ₂def
  have hΛ₂Λ : Λ₂ ≤ Λ := by
    apply Real.log_le_log
    · have : 0 < Fintype.card (F ⊕ F) := by
        simp only [Fintype.card_sum]; rw [hF]; have := Nat.one_le_two_pow (n := a); omega
      exact_mod_cast this
    · have : Fintype.card (F ⊕ F) ≤ Fintype.card (Comp.TestW F) := by
        simp only [Comp.TestW, Fintype.card_sum]; omega
      exact_mod_cast this
  have hΛ₂0 : 0 ≤ Λ₂ := Real.log_nonneg (by
    have : 1 ≤ Fintype.card (F ⊕ F) := by
      simp only [Fintype.card_sum]; rw [hF]; have := Nat.one_le_two_pow (n := a); omega
    exact_mod_cast this)
  have hΛ₂b : Λ₂ ≤ d ^ 180 * (d ^ 198 / 10 ^ 57) * q := by
    refine hΛ₂Λ.trans (hΛ2.trans ?_)
    have e1 : d ^ 30 * (d ^ 378 / 10 ^ 68) * q = d ^ 408 * q / 10 ^ 68 := by
      rw [show d ^ 408 = d ^ 30 * d ^ 378 by rw [← pow_add]]; ring
    rw [e1, ezθ]
    calc d ^ 408 * q / 10 ^ 68 ≤ d ^ 378 * q / 10 ^ 68 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hp 378 408 (by norm_num)) hq.le)
            (by norm_num)
      _ ≤ d ^ 378 * q / 10 ^ 57 := div_le_div_of_nonneg_left h378 (by norm_num) (by norm_num)
  have hN3e : Nc₃ = (1 - 200 * c) * (d ^ 180 * ((n : ℝ) / 2 ^ a) ^ 18 * q ^ 2) := by
    rw [hNc₃, hq2a]
  have hFb : ((⌊b12⌋₊ : ℕ) : ℝ) ≤ b12 := Nat.floor_le hb120
  have H3 := hexcl3_ok (q := q) (g := ((n : ℝ) / 2 ^ a) ^ 18) (z := d ^ 180) (θ := d ^ 198 / 10 ^ 57)
    (c := c) (Λ₂ := Λ₂) (Dt := Dt) (T := ((n * Dt : ℕ) : ℝ)) (b := b12) (F := ((⌊b12⌋₊ : ℕ) : ℝ))
    (N3 := Nc₃) (E := Real.exp 1 - 1)
    (bl := Comp.blS F (8 * (n * Dt + 3 * (n * Dt))) Nc₃ ⌊b12⌋₊)
    (bv := Comp.bvS F (8 * (n * Dt + 3 * (n * Dt))) Nc₃ ⌊b12⌋₊)
    hq hg18 (hpos 180) (pow_le_one₀ hd.le hd1) (hpd 198 _) hθz hc hc1 hDt0
    hDtq3 hT0 hT (Nat.cast_nonneg _) hFb hbb hΛ₂0 hΛ₂b hN3e hE hE2
    (by unfold Comp.blS; push_cast; ring) (by unfold Comp.bvS; push_cast; ring)
  refine ⟨H1.1, H2.1, ?_, ?_, ?_⟩
  · exact H1.2.1
  · have := H2.2.2
    rw [← hN2e, ← hB2e] at this
    push_cast at this ⊢
    linarith
  · have := H3.2
    push_cast at this ⊢
    linarith

end Thm21

end KeevashRAC
