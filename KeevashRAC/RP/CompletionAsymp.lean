/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.CompletionTail

/-!
# Keevash, §4.1–4.2: asymptotic estimates

* `eventually_tail_le_pow`: `2 (1 + C n^p) exp(-n^{3/4} / K) ≤ exp(-n^{1/2})` for all large `n`
  (the version of `eventually_tail_le` with an arbitrary polynomial number of events);
* `tail_exp_le`: the Azuma exponent of `perm_tail_le` is at least `n^{3/4} / (1600 K² 16^K)` when
  `|V(H)| ≤ K`, `e ≤ D` and `n^{-1/8} ≤ c d(G)^D`;
* `perm_tail_le'`: `perm_tail_le` for the injection `π_σ = piOf e ι σ` itself.
-/

@[expose] public section

namespace Keevash.Completion

open Finset Equiv Pseudorandom.Keevash Real

open Filter in
/-- `2 (1 + C n^p) exp(-n^{3/4} / K) ≤ exp(-n^{1/2})` for all large `n`. -/
theorem eventually_tail_le_pow {C K : ℝ} (p : ℕ) (hC : 0 ≤ C) (hK : 0 < K) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      2 * (1 + C * (n : ℝ) ^ p) * exp (-((n : ℝ) ^ (3 / 4 : ℝ) / K)) ≤
        exp (-((n : ℝ) ^ (1 / 2 : ℝ))) := by
  have h1 := Pseudorandom.eventually_mul_log_le_rpow (c := (3 / 4 : ℝ)) (by norm_num)
    (p * (3 * K))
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
  have hxp : 1 ≤ x ^ p := one_le_pow₀ hE
  have hpos : 0 < 2 * (1 + C) := by positivity
  have hprod : 2 * (1 + C * x ^ p) ≤ 2 * (1 + C) * x ^ p := by nlinarith
  have hlog : Real.log (2 * (1 + C * x ^ p)) ≤ Real.log (2 * (1 + C)) + p * Real.log x := by
    calc Real.log (2 * (1 + C * x ^ p)) ≤ Real.log (2 * (1 + C) * x ^ p) :=
          Real.log_le_log (by positivity) hprod
      _ = _ := by
          rw [Real.log_mul hpos.ne' (by positivity), Real.log_pow]
  rw [← Real.exp_log (show 0 < 2 * (1 + C * x ^ p) by positivity), ← Real.exp_add,
    Real.exp_le_exp]
  have hA' : p * Real.log x ≤ x ^ (3 / 4 : ℝ) / (3 * K) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hB' : Real.log (2 * (1 + C)) ≤ x ^ (3 / 4 : ℝ) / (3 * K) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hD' : x ^ (1 / 2 : ℝ) ≤ x ^ (3 / 4 : ℝ) / (3 * K) := by
    calc x ^ (1 / 2 : ℝ) ≤ 1 / (3 * K) * x ^ (3 / 4 : ℝ) := hD
      _ = _ := by ring
  have : x ^ (3 / 4 : ℝ) / K = 3 * (x ^ (3 / 4 : ℝ) / (3 * K)) := by field_simp
  rw [this]
  linarith

/-- **The Azuma exponent is polynomially large.** -/
theorem tail_exp_le {n m a g k k' E K D : ℕ} {c d : ℝ} (hg : 1 ≤ g) (hk1 : 1 ≤ k) (hk : k ≤ K)
    (hk' : k' ≤ K)
    (hE : E ≤ D) (hd0 : 0 < d) (hd1 : d ≤ 1) (hn : 1 ≤ n)
    (hcd : (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ c * d ^ D) (hm : m + 1 = 2 ^ a) (h2n : 2 * n ≤ 2 ^ a)
    (h4n : 2 ^ a ≤ 4 * n) :
    2 * exp (-((c * (d ^ E * ((n : ℝ) / 2 ^ a) ^ k' * ((2 : ℝ) ^ a) ^ g) / 20) ^ 2 /
        (2 * m * (2 * (k : ℝ) * ((2 : ℝ) ^ a) ^ (g - 1)) ^ 2))) ≤
      2 * exp (-((n : ℝ) ^ (3 / 4 : ℝ) / (1600 * (K : ℝ) ^ 2 * 16 ^ K))) := by
  set P : ℝ := (2 : ℝ) ^ a with hP
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hP2 : 2 * (n : ℝ) ≤ P := by rw [hP]; exact_mod_cast h2n
  have hP4 : P ≤ 4 * n := by rw [hP]; exact_mod_cast h4n
  have hP0 : 0 < P := by positivity
  have hmP : (m : ℝ) ≤ P := by
    have : (m : ℝ) + 1 = P := by rw [hP]; exact_mod_cast hm
    linarith
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast le_trans hk1 hk
  set Q : ℝ := P ^ (g - 1) with hQ
  have hQ0 : 0 < Q := by positivity
  have hPg : P ^ g = P * Q := by rw [hQ, ← pow_succ']; congr 1; omega
  set u : ℝ := (1 / 4 : ℝ) ^ K with hu
  have hu0 : 0 < u := by positivity
  have h16 : (16 : ℝ) ^ K = 1 / u ^ 2 := by
    rw [hu, ← pow_mul, mul_comm, pow_mul, one_div_pow, one_div_pow]; norm_num
  set s : ℝ := (n : ℝ) ^ (1 / 8 : ℝ) with hs
  have hs0 : 0 < s := by positivity
  have hs8 : s ^ 8 = n := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hs6 : (n : ℝ) ^ (3 / 4 : ℝ) = s ^ 6 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hsinv : (n : ℝ) ^ (-(1 / 8 : ℝ)) = 1 / s := by
    rw [Real.rpow_neg (by positivity), hs, one_div]; norm_num
  rw [hsinv] at hcd
  rw [hs6, h16]
  -- lower bound on `c T`
  have hdD : 0 < d ^ D := by positivity
  have hc0 : 0 < c := by
    by_contra h
    push Not at h
    have : c * d ^ D ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hdD.le
    have : 0 < 1 / s := by positivity
    linarith
  have hγ1 : 1 / 4 ≤ (n : ℝ) / P := by rw [le_div_iff₀ hP0]; linarith
  have hγ2 : (n : ℝ) / P ≤ 1 := by rw [div_le_one hP0]; linarith
  have hdE : d ^ D ≤ d ^ E := pow_le_pow_of_le_one hd0.le hd1 hE
  have hγk : u ≤ ((n : ℝ) / P) ^ k' := by
    calc u = (1 / 4 : ℝ) ^ K := rfl
      _ ≤ (1 / 4 : ℝ) ^ k' := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk'
      _ ≤ ((n : ℝ) / P) ^ k' := pow_le_pow_left₀ (by norm_num) hγ1 k'
  have hT : d ^ D * u * (P * Q) ≤ d ^ E * ((n : ℝ) / P) ^ k' * P ^ g := by
    rw [hPg]; gcongr
  have hcT : u * P * Q / s ≤ c * (d ^ E * ((n : ℝ) / P) ^ k' * P ^ g) := by
    calc u * P * Q / s = (1 / s) * (u * (P * Q)) := by ring
      _ ≤ (c * d ^ D) * (u * (P * Q)) := by gcongr
      _ = c * (d ^ D * u * (P * Q)) := by ring
      _ ≤ _ := by gcongr
  -- the denominator
  have hm1 : (1 : ℝ) ≤ m := by
    have : 1 ≤ m := by omega
    exact_mod_cast this
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkK : (k : ℝ) ≤ K := by exact_mod_cast hk
  have hden0 : 0 < 2 * (m : ℝ) * (2 * (k : ℝ) * Q) ^ 2 := by positivity
  have hden : 2 * (m : ℝ) * (2 * (k : ℝ) * Q) ^ 2 ≤ 8 * (K : ℝ) ^ 2 * P * Q ^ 2 := by
    have : (2 * (k : ℝ) * Q) ^ 2 ≤ (2 * (K : ℝ) * Q) ^ 2 := by gcongr
    nlinarith
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.2
  apply neg_le_neg
  rw [le_div_iff₀ hden0]
  have hsq : (u * P * Q / s / 20) ^ 2 ≤
      (c * (d ^ E * ((n : ℝ) / P) ^ k' * P ^ g) / 20) ^ 2 := by
    have : 0 ≤ u * P * Q / s / 20 := by positivity
    gcongr
  refine le_trans ?_ hsq
  calc s ^ 6 / (1600 * (K : ℝ) ^ 2 * (1 / u ^ 2)) * (2 * (m : ℝ) * (2 * (k : ℝ) * Q) ^ 2)
      ≤ s ^ 6 / (1600 * (K : ℝ) ^ 2 * (1 / u ^ 2)) * (8 * (K : ℝ) ^ 2 * P * Q ^ 2) := by
        gcongr
    _ = s ^ 6 * u ^ 2 * P * Q ^ 2 / 200 := by field_simp; ring
    _ ≤ (u * P * Q / s / 20) ^ 2 := by
        rw [div_pow, div_pow, le_div_iff₀ (by positivity)]
        have : 2 * s ^ 8 ≤ P := by rw [hs8]; exact hP2
        field_simp
        nlinarith [mul_pos (mul_pos (pow_pos hu0 2) (pow_pos hQ0 2)) hP0]

variable {n m g a : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F]
  [DecidableEq F]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (e : Fin m ≃ {v : F // v ≠ 0}) (ι : Fin n ↪ Fin m)
  (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : SimpleGraph κ) [DecidableRel H.Adj]
  (cst : κ → F) (S : κ → Finset (Fin g))

/-- `perm_tail_le` for the injection `π_σ = piOf e ι σ` (instead of `piOf e ι σ⁻¹`). -/
theorem perm_tail_le' (hm : m + 1 = Fintype.card F) (hFa : Fintype.card F = 2 ^ a)
    (hn : 0 < n) {c : ℝ} (htyp : IsCHTypical G c 16) (hc0 : 0 < c) (hc1 : c ≤ 1 / 100)
    (hd0 : 0 < density G) (hdist : DistinctForms cst S) (hdeg : IsDegenerateExt H (baseSet S) 16)
    (hg : 1 ≤ g) (hS : HasFullColumnRank S)
    (htri : ∀ a b, H.Adj a b → ∃ c, H.Adj a c ∧ H.Adj b c ∧
      ∀ w, linForm cst S a w + linForm cst S b w + linForm cst S c w = 0)
    (hEc : (newEdges H (baseSet S) : ℝ) ^ 2 * c ≤ 1 / 100)
    (hkn : 100 * ((Fintype.card κ : ℝ) + 1) ^ 2 ≤ c * density G ^ 16 * n)
    (hkP : 1000 * ((Fintype.card κ : ℝ) + 1) ^ 2 ≤ c * 2 ^ a) :
    permProb (fun σ => BaseEmbedded G (piOf e ι σ) H cst (baseSet S) ∧
      (newEdges H (baseSet S) + 1 / 10) * c *
          (density G ^ newEdges H (baseSet S) * ((n : ℝ) / 2 ^ a) ^ (Fintype.card κ -
            (baseSet S).card) * ((2 : ℝ) ^ a) ^ g) <
        |(extCount (templateGraph G (piOf e ι σ)) (piOf e ι σ) H (linForm cst S) : ℝ) -
          density G ^ newEdges H (baseSet S) * ((n : ℝ) / 2 ^ a) ^ (Fintype.card κ -
            (baseSet S).card) * ((2 : ℝ) ^ a) ^ g|) ≤
      2 * Real.exp (-((c * (density G ^ newEdges H (baseSet S) * ((n : ℝ) / 2 ^ a) ^
          (Fintype.card κ - (baseSet S).card) * ((2 : ℝ) ^ a) ^ g) / 20) ^ 2 /
        (2 * m * (2 * Fintype.card κ * Fintype.card F ^ (g - 1) : ℝ) ^ 2))) := by
  have h := perm_tail_le e ι G H cst S hm hFa hn htyp hc0 hc1 hd0 hdist hdeg hg hS htri hEc
    hkn hkP
  rw [← permProb_inv] at h
  simpa only [inv_inv] using h

end Keevash.Completion
