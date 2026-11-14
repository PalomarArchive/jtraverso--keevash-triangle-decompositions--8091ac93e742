/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.Theorem21Num
public import KeevashRAC.TemplateChoice
public import KeevashRAC.Theorem21Aux
public import KeevashRAC.Theorem21Eps

/-!
# Keevash, *Counting designs*, Theorem 2.1 for `(c, 16)`-typical graphs

`theorem_2_1`: there are `c₀ > 0` and `n₀` such that every graph `G` on `n ≥ n₀` vertices with
even degrees and `3 ∣ e(G)` which is `(c, 16)`-typical with `d(G) > n^{-10^{-7}}` and
`c ≤ c₀ d(G)^{10^6}` has a triangle decomposition.

Parameters: `a` with `2^{a-2} < n ≤ 2^{a-1}`, `F = 𝔽₂^a`, `γ = n / 2^a`, `c' = max (c, n^{-1/10})`
(typicality is monotone in `c`), `b = max (120 c', 2 n^{-1/1000})`, `c₂ = 100 b^{1/4} / d^6`,
`N_c = (1 - 200 c') d^180 γ^18 2^{2a}`; the template comes from `Tmpl.exists_good_template` and the
decomposition from `Master.master`, whose numerical hypotheses follow from `master_numeric`.
-/

@[expose] public section

namespace KeevashRAC

open Finset Keevash Keevash.Completion ParamsReg

namespace Thm21

theorem rpow_inv_le {x p C : ℝ} (hx : 0 < x) (hC : 0 < C) (h : C ≤ x ^ p) :
    x ^ (-p) ≤ 1 / C := by
  rw [Real.rpow_neg hx.le, one_div]
  exact inv_anti₀ hC h

set_option maxHeartbeats 1000000 in
/-- **Keevash, *Counting designs*, Theorem 2.1, for `(c, 16)`-typical graphs.** -/
theorem theorem_2_1 : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ),
      (∀ v, Even (G.degree v)) → 3 ∣ G.edgeFinset.card →
      Pseudorandom.Keevash.IsCHTypical G c 16 →
      (n : ℝ) ^ (-(1 / 10 ^ 7 : ℝ)) < Pseudorandom.Keevash.density G →
      c ≤ c₀ * Pseudorandom.Keevash.density G ^ (10 ^ 6) →
      ∃ D : Finset (Finset (Fin n)), (∀ T ∈ D, T ∈ G.cliqueFinset 3) ∧
        ∀ u v : Fin n, u ≠ v → cover D {u, v} = if G.Adj u v then 1 else 0 := by
  obtain ⟨b₀, hb₀, n₁, hmaster⟩ := Master.master.{0}
  obtain ⟨n₂, htmpl⟩ := Tmpl.exists_good_template.{0}
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 10 ^ 105 := ⟨_, rfl⟩
  have hK6 : (10 : ℝ) ^ 8 ≤ K := by rw [hK]; norm_num
  have hKpos : 0 < K := lt_of_lt_of_le (by norm_num) hK6
  have hK4 : K ≤ K ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  obtain ⟨N1, hN1⟩ := ev_rpow (p := 1 / 10 - 2 / 10 ^ 4) (by norm_num) (120 * K ^ 4)
  obtain ⟨N2, hN2⟩ := ev_rpow (p := 1 / 1000 - 2 / 10 ^ 4) (by norm_num) (2 * K ^ 4)
  obtain ⟨N3, hN3⟩ := ev_rpow (p := 1 / 1000) (by norm_num) (8 / b₀)
  obtain ⟨N4, hN4⟩ := ev_rpow (p := 1 / 10) (by norm_num) (480 / b₀)
  obtain ⟨N5, hN5⟩ := ev_rpow (p := 1 / 2 - 444 / 10 ^ 7) (by norm_num) (12 ^ (1 / 2 : ℝ) * 10 ^ 80)
  obtain ⟨N6, hN6⟩ := ev_rpow (p := 1 - 180 / 10 ^ 7) (by norm_num) (10 ^ 20)
  refine ⟨min (1 / (120 * K ^ 4)) (b₀ / 240), lt_min (by positivity) (by positivity),
    max (max (max n₁ n₂) (max N1 N2)) (max (max N3 N4) (max (max N5 N6) 2)), ?_⟩
  intro n hn G _ c heven h3 htyp hdlow hc
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hn
  have hn2 : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hn
  have hnN1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hn
  have hnN2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hn
  have hnN3 : N3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn
  have hnN4 : N4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn
  have hnN5 : N5 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
  have hnN6 : N6 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
  have hn2' : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  -- `x = n`, `d = d(G)`
  set x : ℝ := (n : ℝ) with hxdef
  have hx1 : 1 ≤ x := by rw [hxdef]; exact_mod_cast (show 1 ≤ n by omega)
  have hx0 : 0 < x := by linarith
  set d := Pseudorandom.Keevash.density G with hddef
  have hd0 : 0 < d := lt_trans (Real.rpow_pos_of_pos hx0 _) hdlow
  have hd1 : d ≤ 1 := CoverStep.density_le_one G
  have hdp : ∀ k : ℕ, x ^ (-((k : ℝ) / 10 ^ 7)) ≤ d ^ k := dpow_ge hx1 hdlow
  -- the exponent and the field
  obtain ⟨a, ha2, hlo, hhi⟩ := exists_exponent hn2'
  have hF : Fintype.card (Fin a → ZMod 2) = 2 ^ a := by simp [Fintype.card_fun, ZMod.card]
  have h2a : (2 : ℝ) ^ a = 4 * 2 ^ (a - 2) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have h2a' : (2 : ℝ) ^ a = 2 * 2 ^ (a - 1) := by
    rw [show (2 : ℝ) * 2 ^ (a - 1) = 2 ^ 1 * 2 ^ (a - 1) by ring, ← pow_add]; congr 1; omega
  have hlo' : (2 : ℝ) ^ (a - 2) < x := by rw [hxdef]; exact_mod_cast hlo
  have hhi' : x ≤ (2 : ℝ) ^ (a - 1) := by rw [hxdef]; exact_mod_cast hhi
  have hqpos : (0 : ℝ) < 2 ^ a := by positivity
  have hq4 : (2 : ℝ) ^ a < 4 * x := by rw [h2a]; linarith
  have hq2 : 2 * x ≤ (2 : ℝ) ^ a := by rw [h2a']; linarith
  have hγ1 : 1 / 4 < x / 2 ^ a := by rw [lt_div_iff₀ hqpos]; linarith
  have hγ2 : x / 2 ^ a ≤ 1 / 2 := by rw [div_le_iff₀ hqpos]; linarith
  -- `c'`
  set c' := max c (x ^ (-(1 / 10 : ℝ))) with hc'def
  have hcc' : c ≤ c' := le_max_left _ _
  have hxc' : x ^ (-(1 / 10 : ℝ)) ≤ c' := le_max_right _ _
  have hc'0 : 0 ≤ c' := le_trans (Real.rpow_pos_of_pos hx0 _).le hxc'
  -- `b`
  set b := max (120 * c') (2 * x ^ (-(1 / 1000 : ℝ))) with hbdef
  have hb0 : 0 ≤ b := le_trans (by positivity) (le_max_right _ _)
  have hd2000 : x ^ (-(2 / 10 ^ 4 : ℝ)) ≤ d ^ 2000 := by
    have := hdp 2000; norm_num at this ⊢; exact this
  have hdpow : d ^ (10 ^ 6) ≤ d ^ 2000 := pow_le_pow_of_le_one hd0.le hd1 (by norm_num)
  have hbK : b ≤ d ^ 2000 / K ^ 4 := by
    have hK4p : 0 < K ^ 4 := by positivity
    apply max_le
    · rcases le_total c (x ^ (-(1 / 10 : ℝ))) with h | h
      · have hc'e : c' = x ^ (-(1 / 10 : ℝ)) := max_eq_right h
        rw [hc'e]
        have h1 := rpow_neg_le hx0 (show 0 < 1 / (120 * K ^ 4) by positivity)
          (show 1 / (1 / (120 * K ^ 4)) ≤ x ^ (1 / 10 - 2 / 10 ^ 4) by
            rw [one_div_one_div]; exact hN1 n hnN1)
        calc 120 * x ^ (-(1 / 10 : ℝ)) ≤ 120 * (1 / (120 * K ^ 4) * x ^ (-(2 / 10 ^ 4 : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = x ^ (-(2 / 10 ^ 4 : ℝ)) / K ^ 4 := by ring
          _ ≤ d ^ 2000 / K ^ 4 := div_le_div_of_nonneg_right hd2000 hK4p.le
      · have hc'e : c' = c := max_eq_left h
        rw [hc'e]
        have hc0 : c ≤ 1 / (120 * K ^ 4) * d ^ (10 ^ 6) :=
          hc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hd0.le _))
        calc 120 * c ≤ 120 * (1 / (120 * K ^ 4) * d ^ (10 ^ 6)) :=
              mul_le_mul_of_nonneg_left hc0 (by norm_num)
          _ = d ^ (10 ^ 6) / K ^ 4 := by ring
          _ ≤ d ^ 2000 / K ^ 4 := div_le_div_of_nonneg_right hdpow hK4p.le
    · have h1 := rpow_neg_le hx0 (show 0 < 1 / (2 * K ^ 4) by positivity)
        (show 1 / (1 / (2 * K ^ 4)) ≤ x ^ (1 / 1000 - 2 / 10 ^ 4) by
          rw [one_div_one_div]; exact hN2 n hnN2)
      calc 2 * x ^ (-(1 / 1000 : ℝ)) ≤ 2 * (1 / (2 * K ^ 4) * x ^ (-(2 / 10 ^ 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = x ^ (-(2 / 10 ^ 4 : ℝ)) / K ^ 4 := by ring
        _ ≤ d ^ 2000 / K ^ 4 := div_le_div_of_nonneg_right hd2000 hK4p.le
  have hK4p : 0 < K ^ 4 := by positivity
  -- `b < b₀`, `b > x^{-1/1000}`
  have hbb₀ : b < b₀ := by
    have hx3 : x ^ (-(1 / 1000 : ℝ)) ≤ b₀ / 8 := by
      have := rpow_inv_le hx0 (by positivity) (hN3 n hnN3); rw [one_div_div] at this; exact this
    have hx4 : x ^ (-(1 / 10 : ℝ)) ≤ b₀ / 480 := by
      have := rpow_inv_le hx0 (by positivity) (hN4 n hnN4); rw [one_div_div] at this; exact this
    have hc1 : c ≤ b₀ / 240 := by
      refine hc.trans ?_
      have h1 : d ^ (10 ^ 6) ≤ 1 := pow_le_one₀ hd0.le hd1
      have h2 : min (1 / (120 * K ^ 4)) (b₀ / 240) ≤ b₀ / 240 := min_le_right _ _
      have h3 : 0 ≤ min (1 / (120 * K ^ 4)) (b₀ / 240) := le_min (by positivity) (by positivity)
      calc min (1 / (120 * K ^ 4)) (b₀ / 240) * d ^ (10 ^ 6)
          ≤ min (1 / (120 * K ^ 4)) (b₀ / 240) * 1 := mul_le_mul_of_nonneg_left h1 h3
        _ ≤ b₀ / 240 := by linarith
    apply max_lt
    · rcases le_total c (x ^ (-(1 / 10 : ℝ))) with h | h
      · rw [show c' = x ^ (-(1 / 10 : ℝ)) from max_eq_right h]; linarith
      · rw [show c' = c from max_eq_left h]; linarith
    · linarith
  have hblow : x ^ (-(1 / 1000 : ℝ)) < b :=
    lt_of_lt_of_le (by linarith [Real.rpow_pos_of_pos hx0 (-(1 / 1000 : ℝ))]) (le_max_right _ _)
  have hb120 : 120 * c' ≤ b := le_max_left _ _
  -- `c'` is small
  have hd2000' : d ^ 2000 ≤ 1 := pow_le_one₀ hd0.le hd1
  have hc'b : c' ≤ 1 / (120 * K) := by
    have h1 : c' ≤ b / 120 := by linarith
    have h2 : b ≤ 1 / K := hbK.trans (by
      rw [div_le_div_iff₀ hK4p hKpos]; nlinarith)
    calc c' ≤ b / 120 := h1
      _ ≤ 1 / K / 120 := div_le_div_of_nonneg_right h2 (by norm_num)
      _ = 1 / (120 * K) := by ring
  have hc'8 : c' ≤ 1 / 10 ^ 8 := hc'b.trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  have hc'1000 : c' ≤ 1 / 1000 := hc'8.trans (by norm_num)
  have hc'200 : c' ≤ 1 / 200 := hc'8.trans (by norm_num)
  -- the template
  have hcd : x ^ (-(1 / 8 : ℝ)) ≤ c' * d ^ 500 := by
    have h1 : x ^ (-(1 / 8 : ℝ)) ≤ x ^ (-(1 / 10 : ℝ)) * x ^ (-((500 : ℕ) / 10 ^ 7 : ℝ)) := by
      rw [← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have h2 := hdp 500
    refine h1.trans (mul_le_mul hxc' h2 (Real.rpow_pos_of_pos hx0 _).le hc'0)
  obtain ⟨φ, ⟨hdens, hpair⟩, hOK, h41⟩ := @htmpl n hn2 (Fin a → ZMod 2) _ _ Pi.addCommGroup
    (Pi.Function.module (Fin a) (ZMod 2) (ZMod 2)) a hF hlo hhi G _ c' hc'8
    hcd hd1 (isCHTypical_mono htyp hcc')
  set π : Fin n → (Fin a → ZMod 2) := fun v => (φ v : Fin a → ZMod 2) with hπdef
  have hπ : Function.Injective π := Subtype.val_injective.comp φ.injective
  have hπ0 : ∀ v, π v ≠ 0 := fun v => (φ v).2
  -- `c₂`, `ε`
  have hc₁ : b ^ (1 / 4 : ℝ) ≤ d ^ 500 / K := quarter_root hd0.le hKpos hb0 hbK
  have hc₁0 : 0 ≤ b ^ (1 / 4 : ℝ) := Real.rpow_nonneg hb0 _
  obtain ⟨hc₁12, hc₂54, heps⟩ := eps_bound hd0 hd1 hK hc₁0 hc₁
  have hd6 : 0 < d ^ 6 := pow_pos hd0 6
  have hd50 : 0 < d ^ 50 := pow_pos hd0 50
  have hc₂n : x ^ (-(1 / 2 : ℝ)) ≤ 10 ^ 2 * b ^ (1 / 4 : ℝ) / d ^ 6 := by
    have h1 : x ^ (-(1 / 4000 : ℝ)) ≤ b ^ (1 / 4 : ℝ) := by
      have e : x ^ (-(1 / 4000 : ℝ)) = (x ^ (-(1 / 1000 : ℝ))) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_mul hx0.le]; norm_num
      rw [e]
      exact Real.rpow_le_rpow (Real.rpow_pos_of_pos hx0 _).le hblow.le (by norm_num)
    have h2 : x ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 4000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have h3 : b ^ (1 / 4 : ℝ) ≤ 10 ^ 2 * b ^ (1 / 4 : ℝ) / d ^ 6 := by
      rw [le_div_iff₀ hd6]
      have : d ^ 6 ≤ 1 := pow_le_one₀ hd0.le hd1
      nlinarith
    linarith
  have heps0 : 0 ≤ b ^ (1 / 4 : ℝ) + 10 ^ 2 * b ^ (1 / 4 : ℝ) / d ^ 6 +
      10 ^ 20 * (10 ^ 2 * b ^ (1 / 4 : ℝ) / d ^ 6) / d ^ 50 := by positivity
  -- `log (3q)` and `d^180 q`
  have hcardW : (Fintype.card (Comp.TestW (Fin a → ZMod 2)) : ℝ) = 3 * 2 ^ a := by
    simp only [Comp.TestW, Fintype.card_sum, hF]; push_cast; ring
  have hcardF : (Fintype.card (Fin a → ZMod 2) : ℝ) = 2 ^ a := by rw [hF]; push_cast; ring
  have hΛ : Real.log (Fintype.card (Comp.TestW (Fin a → ZMod 2))) ≤
      d ^ 444 * (Fintype.card (Fin a → ZMod 2) : ℝ) / 10 ^ 80 := by
    rw [hcardW, hcardF]
    have h1 : Real.log (3 * 2 ^ a) ≤ 2 * (3 * 2 ^ a) ^ (1 / 2 : ℝ) := log_le_two_sqrt (by positivity)
    have h2 : (3 * (2 : ℝ) ^ a) ^ (1 / 2 : ℝ) ≤ (12 * x) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h3 : (12 * x) ^ (1 / 2 : ℝ) = 12 ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) :=
      Real.mul_rpow (by norm_num) hx0.le
    have h4 := hN5 n hnN5
    have h5 : x ^ (-((444 : ℕ) / 10 ^ 7 : ℝ)) ≤ d ^ 444 := hdp 444
    have h6 : x ^ (-((444 : ℕ) / 10 ^ 7 : ℝ)) * x = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 - 444 / 10 ^ 7 : ℝ) := by
      rw [← Real.rpow_add hx0, show x ^ (-((444 : ℕ) / 10 ^ 7 : ℝ)) * x =
        x ^ (-((444 : ℕ) / 10 ^ 7 : ℝ)) * x ^ (1 : ℝ) by rw [Real.rpow_one], ← Real.rpow_add hx0]
      norm_num
    have hs : 0 ≤ x ^ (1 / 2 : ℝ) := (Real.rpow_pos_of_pos hx0 _).le
    have h7 : 2 * (12 ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) ≤
        2 * x ^ (-((444 : ℕ) / 10 ^ 7 : ℝ)) * x / 10 ^ 80 := by
      rw [mul_assoc 2, h6]
      have := mul_le_mul_of_nonneg_left h4 hs
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
    have h8 : 2 * x ^ (-((444 : ℕ) / 10 ^ 7 : ℝ)) * x / 10 ^ 80 ≤ d ^ 444 * 2 ^ a / 10 ^ 80 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      have : x ^ (-((444 : ℕ) / 10 ^ 7 : ℝ)) * (2 * x) ≤ d ^ 444 * 2 ^ a :=
        mul_le_mul h5 hq2 (by positivity) (pow_nonneg hd0.le _)
      linarith
    rw [h3] at h2
    linarith
  have hq180 : 10 ^ 20 ≤ d ^ 180 * (Fintype.card (Fin a → ZMod 2) : ℝ) := by
    rw [hcardF]
    have h5 : x ^ (-((180 : ℕ) / 10 ^ 7 : ℝ)) ≤ d ^ 180 := hdp 180
    have h6 : x ^ (-((180 : ℕ) / 10 ^ 7 : ℝ)) * x = x ^ (1 - 180 / 10 ^ 7 : ℝ) := by
      rw [show x ^ (-((180 : ℕ) / 10 ^ 7 : ℝ)) * x =
        x ^ (-((180 : ℕ) / 10 ^ 7 : ℝ)) * x ^ (1 : ℝ) by rw [Real.rpow_one], ← Real.rpow_add hx0]
      norm_num
    have h7 := hN6 n hnN6
    have : x ^ (-((180 : ℕ) / 10 ^ 7 : ℝ)) * (2 * x) ≤ d ^ 180 * 2 ^ a :=
      mul_le_mul h5 hq2 (by positivity) (pow_nonneg hd0.le _)
    nlinarith
  -- `d* ≤ 0.51 d` and `b < d - d*`
  have hdd : Pseudorandom.Keevash.density (templateGraph G π) ≤ 51 / 100 * d := by
    rw [abs_le] at hdens
    have h3d : d ^ 3 ≤ d := by
      have := pow_le_pow_of_le_one hd0.le hd1 (show 1 ≤ 3 by norm_num); simpa using this
    have hγd : x / 2 ^ a * d ^ 3 ≤ 1 / 2 * d := by
      have := mul_le_mul hγ2 h3d (pow_nonneg hd0.le 3) (by norm_num); linarith
    have hγ0 : 0 ≤ x / 2 ^ a * d ^ 3 := by positivity
    have : 3 * c' * (x / 2 ^ a * d ^ 3) ≤ 3 * (1 / 1000) * (1 / 2 * d) :=
      mul_le_mul (by linarith) hγd hγ0 (by norm_num)
    linarith [hdens.2]
  have hbd : b < d - Pseudorandom.Keevash.density (templateGraph G π) := by
    have h1 : b ≤ d / K ^ 4 := hbK.trans (div_le_div_of_nonneg_right
      (by have := pow_le_pow_of_le_one hd0.le hd1 (show 1 ≤ 2000 by norm_num); simpa using this) hK4p.le)
    have h2 : d / K ^ 4 < 49 / 100 * d := by
      rw [div_lt_iff₀ hK4p]; nlinarith
    linarith
  -- the shuffle count
  set Nc₃ := (1 - 200 * c') * (d ^ 180 * (x / 2 ^ a) ^ 18 * ((2 : ℝ) ^ a) ^ 2) with hNc₃
  have hM0 : 0 < d ^ 180 * (x / 2 ^ a) ^ 18 * ((2 : ℝ) ^ a) ^ 2 := by
    have : 0 < x / 2 ^ a := lt_trans (by norm_num) hγ1
    positivity
  have hNc₃pos : 0 < Nc₃ := mul_pos (by linarith) hM0
  -- the master theorem
  exact @hmaster n hn1 (Fin a → ZMod 2) _ _ Pi.addCommGroup
    (Pi.Function.module (Fin a) (ZMod 2) (ZMod 2)) a hF G _ π hπ hπ0 (tridivisible_gInd G heven h3)
    c' b (10 ^ 2 * b ^ (1 / 4 : ℝ) / d ^ 6) (x / 2 ^ a) Nc₃ hpair hdens hγ1 hOK hNc₃pos
    (fun z hz => by
      have h := h41 z hz
      rw [abs_le, ← hxdef] at h
      rw [hNc₃]
      linarith [h.1])
    hc'0 hc'200 hdd hb120 hblow hbb₀ hbd hc₁12 rfl hc₂n hc₂54
    (master_numeric hF hd0 hd1 hc'0 hc'1000 hγ1.le hγ2 heps0 heps hΛ hq180 rfl)

end Thm21

end KeevashRAC
