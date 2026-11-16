/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.Theorem21
public import KeevashRAC.CT.MasterG
public import KeevashRAC.CT.TemplateChoiceG
public import KeevashRAC.CT.Theorem21GNum
public import KeevashRAC.CT.BadExt

/-!
# Keevash, *Counting designs*, Theorem 2.1 for `c`-typical graphs

`theorem_2_1_ctyp`: there are `c₀ > 0` and `n₀` such that every graph `G` on `n ≥ n₀` vertices
with even degrees and `3 ∣ e(G)` which is `(c, 2)`-typical (degrees and codegrees, the paper's
`c`-typicality) with `d(G) > n^{-10^{-7}}` and `c ≤ c₀ d(G)^{10^6}` has a triangle decomposition.

Parameters: `c_e = max (c, n^{-1/10})`, the goodness parameter `c' = c_e^{1/4}`, the bad-extension
bound `η = 16 c'^2 n + 4 / (c'^2 d^16)` (`card_bad_insert_le`), `b = max (120 c', 2 n^{-1/1000})`,
`c₂ = 100 b^{1/4} / d^6`, `N_c = (1 - 400 c') d^180 γ^18 2^{2a}`; the template comes from
`exists_good_templateG` and the decomposition from `Master.masterG`, whose numerical hypotheses
follow from `master_numeric` with `2c'` and the bounds of `Theorem21GNum`.
-/

@[expose] public section

namespace KeevashRAC

open Finset Keevash Keevash.Completion ParamsReg KeevashRAC.CT Thm21

namespace Thm21G

set_option maxHeartbeats 8000000 in
/-- **Keevash, *Counting designs*, Theorem 2.1, for `c`-typical graphs.** -/
theorem theorem_2_1_ctyp : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ),
      (∀ v, Even (G.degree v)) → 3 ∣ G.edgeFinset.card →
      Pseudorandom.Keevash.IsCHTypical G c 2 →
      (n : ℝ) ^ (-(1 / 10 ^ 7 : ℝ)) < Pseudorandom.Keevash.density G →
      c ≤ c₀ * Pseudorandom.Keevash.density G ^ (10 ^ 6) →
      ∃ D : Finset (Finset (Fin n)), (∀ T ∈ D, T ∈ G.cliqueFinset 3) ∧
        ∀ u v : Fin n, u ≠ v → cover D {u, v} = if G.Adj u v then 1 else 0 := by
  obtain ⟨b₀, hb₀, n₁, hmaster⟩ := Master.masterG.{0}
  obtain ⟨n₂, htmpl⟩ := exists_good_templateG.{0}
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 10 ^ 105 := ⟨_, rfl⟩
  have hK6 : (10 : ℝ) ^ 8 ≤ K := by rw [hK]; norm_num
  have hKpos : 0 < K := lt_of_lt_of_le (by norm_num) hK6
  have hK4 : K ≤ K ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  have hK4p : 0 < K ^ 4 := by positivity
  set κ' : ℝ := min (1 / (120 * K ^ 4)) (b₀ / 240) with hκ'def
  have hκ'0 : 0 < κ' := lt_min (by positivity) (by positivity)
  have hκ'1 : κ' ≤ 1 / (120 * K ^ 4) := min_le_left _ _
  have hκ'2 : κ' ≤ b₀ / 240 := min_le_right _ _
  have hκ'le1 : κ' ≤ 1 := hκ'1.trans (by
    rw [div_le_one (by positivity)]; nlinarith)
  obtain ⟨N1, hN1⟩ := ev_rpow (p := 1 / 10 - 8000 / 10 ^ 7) (by norm_num) (1 / κ' ^ 4)
  obtain ⟨N2, hN2⟩ := ev_rpow (p := 1 / 1000 - 2 / 10 ^ 4) (by norm_num) (2 * K ^ 4)
  obtain ⟨N3, hN3⟩ := ev_rpow (p := 1 / 1000) (by norm_num) (8 / b₀)
  obtain ⟨N5, hN5⟩ := ev_rpow (p := 1 / 2 - 444 / 10 ^ 7) (by norm_num) (12 ^ (1 / 2 : ℝ) * 10 ^ 80)
  obtain ⟨N6, hN6⟩ := ev_rpow (p := 1 - 180 / 10 ^ 7) (by norm_num) (10 ^ 20)
  obtain ⟨N7, hN7⟩ := ev_rpow (p := 1 - 3 / 40 - ((52 : ℕ) : ℝ) / 10 ^ 7) (by norm_num)
    (8 * 10 ^ 60)
  obtain ⟨N8, hN8⟩ := ev_rpow (p := 1 - 1 / 40 - ((16 : ℕ) : ℝ) / 10 ^ 7) (by norm_num) (2 * 10 ^ 8)
  obtain ⟨N9, hN9⟩ := ev_rpow (p := 1 - ((12 : ℕ) : ℝ) / 10 ^ 7) (by norm_num) (16 * 4096)
  refine ⟨κ' ^ 4, by positivity,
    max (max (max n₁ n₂) (max N1 N2)) (max (max N3 N9) (max (max N5 N6) (max (max N7 N8) 2))), ?_⟩
  intro n hn G _ c heven h3 htyp hdlow hc
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))) hn
  have hn2 : n₂ ≤ n := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))) hn
  have hnN1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_left _ _))) hn
  have hnN2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_left _ _))) hn
  have hnN3 : N3 ≤ n := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))) hn
  have hnN9 : N9 ≤ n := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))) hn
  have hR : max (max N5 N6) (max (max N7 N8) 2) ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hnN5 : N5 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hnN6 : N6 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hnN7 : N7 ≤ n := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))) hR
  have hnN8 : N8 ≤ n := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))) hR
  have hn2' : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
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
  have hF : Fintype.card (Fin a → ZMod 2) = 2 ^ a := by simp [ZMod.card]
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
  -- `c_e` and `c' = c_e^{1/4}`
  set ce := max c (x ^ (-(1 / 10 : ℝ))) with hcedef
  have hcce : c ≤ ce := le_max_left _ _
  have hxce : x ^ (-(1 / 10 : ℝ)) ≤ ce := le_max_right _ _
  have hce0 : 0 < ce := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hxce
  have hd8000 : x ^ (-(8000 / 10 ^ 7 : ℝ)) ≤ d ^ 8000 := by
    have := hdp 8000; norm_num at this ⊢; exact this
  have hce_hi : ce ≤ κ' ^ 4 * d ^ 8000 := by
    apply max_le
    · refine hc.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hd0.le hd1 (by norm_num)) (by positivity))
    · have h1 := rpow_neg_le hx0 (show 0 < κ' ^ 4 by positivity)
        (show 1 / κ' ^ 4 ≤ x ^ (1 / 10 - 8000 / 10 ^ 7) from hN1 n hnN1)
      exact h1.trans (mul_le_mul_of_nonneg_left hd8000 (by positivity))
  have hce1 : ce ≤ 1 := by
    have h1 : κ' ^ 4 ≤ 1 := pow_le_one₀ hκ'0.le hκ'le1
    have h2 : d ^ 8000 ≤ 1 := pow_le_one₀ hd0.le hd1
    calc ce ≤ κ' ^ 4 * d ^ 8000 := hce_hi
      _ ≤ 1 * 1 := mul_le_mul h1 h2 (pow_nonneg hd0.le _) (by norm_num)
      _ = 1 := one_mul 1
  set cg := ce ^ (1 / 4 : ℝ) with hcgdef
  have hcg0 : 0 ≤ cg := Real.rpow_nonneg hce0.le _
  have hcg4 : cg ^ 4 = ce := by
    rw [hcgdef, ← Real.rpow_natCast, ← Real.rpow_mul hce0.le]; norm_num
  have hcg_hi : cg ≤ κ' * d ^ 2000 := by
    refine (pow_le_pow_iff_left₀ hcg0 (mul_nonneg hκ'0.le (pow_nonneg hd0.le _))
      (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
    rw [hcg4, show (κ' * d ^ 2000) ^ 4 = κ' ^ 4 * d ^ 8000 by ring]
    exact hce_hi
  have hcg_lo : x ^ (-(1 / 40 : ℝ)) ≤ cg := by
    refine (pow_le_pow_iff_left₀ (Real.rpow_pos_of_pos hx0 _).le hcg0
      (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
    rw [hcg4, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    convert hxce using 2
    norm_num
  have hcgpos : 0 < cg := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hcg_lo
  have hd2000 : d ^ 2000 ≤ 1 := pow_le_one₀ hd0.le hd1
  have hcg1 : cg ≤ 1 := by
    calc cg ≤ κ' * d ^ 2000 := hcg_hi
      _ ≤ 1 * 1 := mul_le_mul hκ'le1 hd2000 (pow_nonneg hd0.le _) (by norm_num)
      _ = 1 := one_mul 1
  have hcecg : ce ≤ cg := by
    rw [← hcg4]; exact pow_le_of_le_one hcg0 hcg1 (by norm_num)
  have hccg : c ≤ cg := hcce.trans hcecg
  -- `b`
  set b := max (120 * cg) (2 * x ^ (-(1 / 1000 : ℝ))) with hbdef
  have hb0 : 0 ≤ b := le_trans (by positivity) (le_max_right _ _)
  have hd2000' : x ^ (-(2 / 10 ^ 4 : ℝ)) ≤ d ^ 2000 := by
    have := hdp 2000; norm_num at this ⊢; exact this
  have hbK : b ≤ d ^ 2000 / K ^ 4 := by
    apply max_le
    · calc 120 * cg ≤ 120 * (κ' * d ^ 2000) := mul_le_mul_of_nonneg_left hcg_hi (by norm_num)
        _ ≤ 120 * (1 / (120 * K ^ 4) * d ^ 2000) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ'1 (pow_nonneg hd0.le _))
            (by norm_num)
        _ = d ^ 2000 / K ^ 4 := by have := hK4p.ne'; field_simp
    · have h1 := rpow_neg_le hx0 (show 0 < 1 / (2 * K ^ 4) by positivity)
        (show 1 / (1 / (2 * K ^ 4)) ≤ x ^ (1 / 1000 - 2 / 10 ^ 4) by
          rw [one_div_one_div]; exact hN2 n hnN2)
      calc 2 * x ^ (-(1 / 1000 : ℝ)) ≤ 2 * (1 / (2 * K ^ 4) * x ^ (-(2 / 10 ^ 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = x ^ (-(2 / 10 ^ 4 : ℝ)) / K ^ 4 := by ring
        _ ≤ d ^ 2000 / K ^ 4 := div_le_div_of_nonneg_right hd2000' hK4p.le
  have hbb₀ : b < b₀ := by
    have hx3 : x ^ (-(1 / 1000 : ℝ)) ≤ b₀ / 8 := by
      have := Thm21.rpow_inv_le hx0 (by positivity) (hN3 n hnN3); rw [one_div_div] at this
      exact this
    apply max_lt
    · have : 120 * cg ≤ 120 * (b₀ / 240) := by
        refine mul_le_mul_of_nonneg_left (hcg_hi.trans ?_) (by norm_num)
        calc κ' * d ^ 2000 ≤ κ' * 1 := mul_le_mul_of_nonneg_left hd2000 hκ'0.le
          _ ≤ b₀ / 240 := by linarith
      linarith
    · linarith
  have hblow : x ^ (-(1 / 1000 : ℝ)) < b :=
    lt_of_lt_of_le (by linarith [Real.rpow_pos_of_pos hx0 (-(1 / 1000 : ℝ))]) (le_max_right _ _)
  have hb120 : 120 * cg ≤ b := le_max_left _ _
  -- `c'` is small
  have hcgb : cg ≤ 1 / (120 * K) := by
    have h1 : cg ≤ b / 120 := by linarith
    have h2 : b ≤ 1 / K := hbK.trans (by
      rw [div_le_div_iff₀ hK4p hKpos]; nlinarith)
    calc cg ≤ b / 120 := h1
      _ ≤ 1 / K / 120 := div_le_div_of_nonneg_right h2 (by norm_num)
      _ = 1 / (120 * K) := by ring
  have hcg8 : cg ≤ 1 / 10 ^ 8 := hcgb.trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  have hcg2000 : 2 * cg ≤ 1 / 1000 := by linarith [show (1 : ℝ) / 10 ^ 8 ≤ 1 / 2000 by norm_num]
  have hcg200 : cg ≤ 1 / 200 := hcg8.trans (by norm_num)
  have hcg36 : cg ≤ d ^ 36 / (32 * 10 ^ 60) := by
    have hd36 : d ^ 2000 ≤ d ^ 36 := pow_le_pow_of_le_one hd0.le hd1 (by norm_num)
    calc cg ≤ κ' * d ^ 2000 := hcg_hi
      _ ≤ 1 / (120 * K ^ 4) * d ^ 36 :=
        mul_le_mul hκ'1 hd36 (pow_nonneg hd0.le _) (by positivity)
      _ ≤ d ^ 36 / (32 * 10 ^ 60) := by
        rw [hK]
        have : (0 : ℝ) ≤ d ^ 36 := pow_nonneg hd0.le _
        have hk : (1 : ℝ) / (120 * ((10 : ℝ) ^ 105) ^ 4) ≤ 1 / (32 * 10 ^ 60) := by norm_num
        calc 1 / (120 * ((10 : ℝ) ^ 105) ^ 4) * d ^ 36 ≤ 1 / (32 * 10 ^ 60) * d ^ 36 :=
              mul_le_mul_of_nonneg_right hk this
          _ = d ^ 36 / (32 * 10 ^ 60) := by ring
  -- the bad-extension bound
  set η := 16 * cg ^ 2 * x + 4 / (cg ^ 2 * d ^ 16) with hηdef
  have hη0 : 0 ≤ η := by positivity
  have hηs : η ≤ cg * d ^ 36 * x / 10 ^ 60 :=
    Num.eta_small hx1 hd0 (hdp 52) hcg_lo hcg36 (hN7 n hnN7)
  have htyp_e : Pseudorandom.Keevash.IsCHTypical G ce 2 := isCHTypical_mono htyp hcce
  have htyp_g : Pseudorandom.Keevash.IsCHTypical G cg 2 := isCHTypical_mono htyp hccg
  have hbad : ∀ T : Finset (Fin n), Pseudorandom.Keevash.GoodSet G cg T → T.card ≤ 15 →
      ((univ.filter fun y => ¬ Pseudorandom.Keevash.GoodSet G cg (insert y T)).card : ℝ) ≤ η := by
    intro T hT hT15
    have hk : (T.card : ℝ) * cg ≤ 1 := by
      have : (T.card : ℝ) ≤ 15 := by exact_mod_cast hT15
      nlinarith
    refine (card_bad_insert_le G htyp_e hce0.le hce1 hcgpos hT hk hd0).trans ?_
    have e1 : 16 * ce * (n : ℝ) / cg ^ 2 = 16 * cg ^ 2 * x := by
      rw [← hcg4, hxdef, div_eq_iff (by positivity)]; ring
    rw [e1]
    have hdk : d ^ 16 ≤ d ^ (T.card + 1) := pow_le_pow_of_le_one hd0.le hd1 (by omega)
    have : 4 / (cg ^ 2 * d ^ (T.card + 1)) ≤ 4 / (cg ^ 2 * d ^ 16) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hdk (by positivity))
    linarith
  -- the template
  have hcd : x ^ (-(1 / 8 : ℝ)) ≤ cg * d ^ 500 := by
    have h1 : x ^ (-(1 / 8 : ℝ)) ≤ x ^ (-(1 / 40 : ℝ)) * x ^ (-((500 : ℕ) / 10 ^ 7 : ℝ)) := by
      rw [← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    exact h1.trans (mul_le_mul hcg_lo (hdp 500) (Real.rpow_pos_of_pos hx0 _).le hcg0)
  have hM8 : 2 * 10 ^ 8 ≤ cg * d ^ 16 * x := (hN8 n hnN8).trans (Num.pow_lo hx0 (hdp 16) hcg_lo)
  have hkn : 100 * 1001 * (1000 + 16 * 1001 ^ 15 * η) ≤ cg * d ^ 16 * x :=
    Num.cond_template hd0 hd1 hcg0 hx0.le hηs hM8
  obtain ⟨φ, ⟨hdens, hpairT⟩, hOK, h41⟩ := @htmpl n hn2 (Fin a → ZMod 2) _ _ Pi.addCommGroup
    (Pi.Function.module (Fin a) (ZMod 2) (ZMod 2)) a hF hlo hhi G _ cg η hcg8
    hcd hd1 htyp_g hη0 hbad hkn
  set π : Fin n → (Fin a → ZMod 2) := fun v => (φ v : Fin a → ZMod 2) with hπdef
  have hπ : Function.Injective π := Subtype.val_injective.comp φ.injective
  have hπ0 : ∀ v, π v ≠ 0 := fun v => (φ v).2
  -- `c₂`, `ε`
  have hc₁ : b ^ (1 / 4 : ℝ) ≤ d ^ 500 / K := quarter_root hd0.le hKpos hb0 hbK
  have hc₁0 : 0 ≤ b ^ (1 / 4 : ℝ) := Real.rpow_nonneg hb0 _
  obtain ⟨hc₁12, hc₂54, heps⟩ := eps_bound hd0 hd1 hK hc₁0 hc₁
  have hd6 : 0 < d ^ 6 := pow_pos hd0 6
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
    have h1 : Real.log (3 * 2 ^ a) ≤ 2 * (3 * 2 ^ a) ^ (1 / 2 : ℝ) :=
      log_le_two_sqrt (by positivity)
    have h2 : (3 * (2 : ℝ) ^ a) ^ (1 / 2 : ℝ) ≤ (12 * x) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h3 : (12 * x) ^ (1 / 2 : ℝ) = 12 ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) :=
      Real.mul_rpow (by norm_num) hx0.le
    have h4 := hN5 n hnN5
    have h5 : x ^ (-((444 : ℕ) / 10 ^ 7 : ℝ)) ≤ d ^ 444 := hdp 444
    have h6 : x ^ (-((444 : ℕ) / 10 ^ 7 : ℝ)) * x =
        x ^ (1 / 2 : ℝ) * x ^ (1 / 2 - 444 / 10 ^ 7 : ℝ) := by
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
    have hdens' := hdens
    rw [abs_le] at hdens'
    have h3d : d ^ 3 ≤ d := by
      have := pow_le_pow_of_le_one hd0.le hd1 (show 1 ≤ 3 by norm_num); simpa using this
    have hγd : x / 2 ^ a * d ^ 3 ≤ 1 / 2 * d := by
      have := mul_le_mul hγ2 h3d (pow_nonneg hd0.le 3) (by norm_num); linarith
    have hγ0 : 0 ≤ x / 2 ^ a * d ^ 3 := by positivity
    have : 3 * cg * (x / 2 ^ a * d ^ 3) ≤ 3 * (1 / 1000) * (1 / 2 * d) :=
      mul_le_mul (by linarith) hγd hγ0 (by norm_num)
    linarith [hdens'.2]
  have hbd : b < d - Pseudorandom.Keevash.density (templateGraph G π) := by
    have h1 : b ≤ d / K ^ 4 := hbK.trans (div_le_div_of_nonneg_right
      (by have := pow_le_pow_of_le_one hd0.le hd1 (show 1 ≤ 2000 by norm_num); simpa using this)
        hK4p.le)
    have h2 : d / K ^ 4 < 49 / 100 * d := by
      rw [div_lt_iff₀ hK4p]; nlinarith
    linarith
  -- the conditions on `η` of the Hole and Completion steps
  have hds := Num.ds_ge hd0.le (by linarith) hγ1 hdens
  have hd12 : 16 * 4096 ≤ d ^ 12 * x := (hN9 n hnN9).trans (Num.pow_lo0 hx0 (hdp 12))
  obtain ⟨hηδ, h16⟩ := Num.cond_hole hd0 hd1 hcg0 hcg1 hx0.le hds hηs hd12
  have hηF : 96 * 4 ^ 15 * η * (Fintype.card (Fin a → ZMod 2) : ℝ) ^ 2 ≤
      40 * cg * (d ^ 36 * (x / 2 ^ a) ^ 12 * (Fintype.card (Fin a → ZMod 2) : ℝ) ^ 3) :=
    Num.cond_F hd0.le hcg0 hx0.le hγ1.le (by rw [hcardF]; exact hq2) hηs
  -- the shuffle count
  set Nc₃ := (1 - 200 * (2 * cg)) * (d ^ 180 * (x / 2 ^ a) ^ 18 * ((2 : ℝ) ^ a) ^ 2) with hNc₃
  have hM0 : 0 < d ^ 180 * (x / 2 ^ a) ^ 18 * ((2 : ℝ) ^ a) ^ 2 := by
    have : 0 < x / 2 ^ a := lt_trans (by norm_num) hγ1
    positivity
  have hNc₃pos : 0 < Nc₃ := mul_pos (by linarith) hM0
  -- the master theorem
  exact @hmaster n hn1 (Fin a → ZMod 2) _ _ Pi.addCommGroup
    (Pi.Function.module (Fin a) (ZMod 2) (ZMod 2)) a hF G _ π hπ hπ0 (tridivisible_gInd G heven h3)
    cg b (10 ^ 2 * b ^ (1 / 4 : ℝ) / d ^ 6) (x / 2 ^ a) Nc₃ η hpairT
    (fun S hS => htyp_g.goodSet hS) hη0 hbad hηδ h16 hηF hdens hγ1 hOK hNc₃pos
    (fun z hz => by
      have h := h41 z hz
      rw [abs_le, ← hxdef] at h
      have hle := @extCountG_shuffle_le n (Fin a → ZMod 2) _ Pi.addCommGroup
        (Pi.Function.module (Fin a) (ZMod 2) (ZMod 2)) G _ cg π hπ z
      have hle' := (Nat.cast_le (α := ℝ)).2 hle
      rw [hNc₃]
      nlinarith [h.1, mul_nonneg hcg0 hM0.le])
    hcg0 hcg200 hdd hb120 hblow hbb₀ hbd hc₁12 rfl hc₂n hc₂54
    (master_numeric hF hd0 hd1 (by linarith) hcg2000 hγ1.le hγ2 heps0 heps hΛ hq180 rfl)

end Thm21G

end KeevashRAC
