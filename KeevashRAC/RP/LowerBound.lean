/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.DoubleCount

/-!
# The lower bound of Theorem 1.1 (conditional on the external probabilistic input)

The proof of the lower bound in Keevash's paper (§2.1) runs the triangle removal process on
`K_n` for `m ≈ n²/6` steps and completes the remaining graph to an STS with Theorem 2.1.  It uses
two external facts which are *not* proved in the paper:

* (Bohman–Frieze–Lubetzky) when `p n²/2` edges remain, the number of choices for the next
  triangle is `(1 ± n^{-2/3}) (pn)³/6`, and the process can be stopped at `n^{2-10⁻⁷}` edges;
* (Theorem 2.1, proved in the full version of the paper) the stopped process can be completed
  to an STS in a `1 - o(1)` proportion of instances.

Together they say that there are many *runs* (sequences of distinct triples contained in a
common STS).  We package exactly this consequence as the explicit hypothesis
`RemovalHypothesis` and then carry out the paper's computation `log STS(n) ≥ L₁ - L₂`
completely, obtaining `STS(n) ≥ ((1 - ε) n / e²)^{n²/6}`.
-/

@[expose] public section

open Finset

namespace Keevash

/-- `p(i) = 1 - 6i/n²`, the edge density after `i` steps of the triangle removal process. -/
noncomputable def pFrac (n i : ℕ) : ℝ := 1 - 6 * i / (n : ℝ) ^ 2

/-- **External input (explicit hypothesis).**  For every `ε > 0` and all large admissible `n`
there are `m` and a family `R` of runs of length `m` such that `n²/6 - m ≤ ε n² / log n` and
`log |R| ≥ ∑_{i < m} log (p(i)³ n³ / 6) - ε n²`.

This is what the analysis of the triangle removal process by Bohman, Frieze and Lubetzky
(number of choices `(1 ± n^{-2/3})(p(i) n)³/6` at step `i`, the process running until
`n^{2-10⁻⁷}` edges remain) together with Theorem 2.1 (completion of `1 - o(1)` of the instances)
provides in the proof of Theorem 1.1; neither is proved in the paper. -/
def RemovalHypothesis : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, STS.Admissible n →
    ∃ m : ℕ, ∃ R : Finset (Fin m → Finset (Fin n)), (∀ s ∈ R, IsRun n m s) ∧
      (n : ℝ) ^ 2 / 6 - m ≤ ε * (n : ℝ) ^ 2 / Real.log n ∧
      Real.exp (∑ i ∈ range m, Real.log (pFrac n i ^ 3 * (n : ℝ) ^ 3 / 6) - ε * (n : ℝ) ^ 2) ≤
        R.card

/-- `x log x - x`, an antiderivative of `log`. -/
noncomputable def antiLog (x : ℝ) : ℝ := x * Real.log x - x

/-- `log` is increasing, so it dominates its average on `[b, a]`:
`a log a - a - (b log b - b) ≤ (a - b) log a` for `0 ≤ b ≤ a`, `0 < a`. -/
lemma antiLog_sub_le {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ha : 0 < a) :
    antiLog a - antiLog b ≤ (a - b) * Real.log a := by
  unfold antiLog
  rcases hb.eq_or_lt with rfl | hb'
  · simp; linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos ha hb')
    rw [Real.log_div ha.ne' hb'.ne'] at h
    have : b * (Real.log a - Real.log b) ≤ b * (a / b - 1) := mul_le_mul_of_nonneg_left h hb
    have h2 : b * (a / b - 1) = a - b := by field_simp
    rw [h2] at this
    nlinarith [Real.log_le_sub_one_of_pos ha]

lemma antiLog_nonpos {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) : antiLog p ≤ 0 := by
  unfold antiLog
  have : p * Real.log p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp (Real.log_nonpos hp hp1)
  linarith

/-- Riemann-sum lower bound: `h ∑_{i<m} log (1 - i h) ≥ ∫_{1 - m h}^1 log ≥ ∫_0^1 log = -1`. -/
lemma sum_log_ge {h : ℝ} (hh : 0 < h) (m : ℕ) (hm : m * h ≤ 1) :
    -1 ≤ h * ∑ i ∈ range m, Real.log (1 - i * h) := by
  have key : ∀ k : ℕ, k * h ≤ 1 →
      antiLog 1 - antiLog (1 - k * h) ≤ h * ∑ i ∈ range k, Real.log (1 - i * h) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : (k : ℝ) * h ≤ 1 := by push_cast at hk; nlinarith
      have h1 := ih hk'
      have h2 : antiLog (1 - k * h) - antiLog (1 - (k + 1 : ℕ) * h) ≤
          ((1 - k * h) - (1 - (k + 1 : ℕ) * h)) * Real.log (1 - k * h) := by
        apply antiLog_sub_le
        · push_cast at hk ⊢; linarith
        · push_cast; linarith
        · push_cast at hk; linarith
      rw [sum_range_succ, mul_add]
      push_cast at h2 ⊢
      have : (1 - k * h - (1 - (k + 1) * h)) = h := by ring
      rw [this] at h2
      linarith
  have h1 := key m hm
  have h2 := antiLog_nonpos (p := 1 - m * h) (by linarith) (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  have h3 : antiLog 1 = -1 := by simp [antiLog]
  linarith

lemma log_term {p n : ℝ} (hp : 0 < p) (hn : 0 < n) :
    Real.log (p ^ 3 * n ^ 3 / 6) - Real.log (p * n ^ 2 / 6) = 2 * Real.log p + Real.log n := by
  rw [Real.log_div (by positivity) (by norm_num), Real.log_div (by positivity) (by norm_num),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast; ring

/-- **The computation `log STS(n) ≥ L₁ - L₂`.**  Given a family `R` of runs of length `m` with
`log |R| ≥ ∑_{i<m} log (p(i)³ n³/6) - η`, we get
`log STS(n) ≥ m log n - n²/3 - η`. -/
theorem log_D_ge (n m : ℕ) (hn : 1 ≤ n) (R : Finset (Fin m → Finset (Fin n)))
    (hR : ∀ s ∈ R, IsRun n m s) (η : ℝ)
    (hcard : Real.exp (∑ i ∈ range m, Real.log (pFrac n i ^ 3 * (n : ℝ) ^ 3 / 6) - η) ≤ R.card) :
    0 < STS.D n ∧ m * Real.log n - (n : ℝ) ^ 2 / 3 - η ≤ Real.log (STS.D n) := by
  set N := n * (n - 1) / 6 with hN
  have hRle := card_runs_le n m R hR
  have hRle' : (R.card : ℝ) ≤ (STS.D n : ℝ) * (N.descFactorial m : ℝ) := by exact_mod_cast hRle
  have hpos : (0 : ℝ) < R.card := lt_of_lt_of_le (Real.exp_pos _) hcard
  have hprod : (0 : ℝ) < (STS.D n : ℝ) * (N.descFactorial m : ℝ) := lt_of_lt_of_le hpos hRle'
  have hDpos : (0 : ℝ) < STS.D n := by
    rcases (Nat.cast_nonneg (α := ℝ) (STS.D n)).eq_or_lt with h | h
    · rw [← h, zero_mul] at hprod; exact absurd hprod (lt_irrefl _)
    · exact h
  have hdesc : (0 : ℝ) < N.descFactorial m := by
    rcases (Nat.cast_nonneg (α := ℝ) (N.descFactorial m)).eq_or_lt with h | h
    · rw [← h, mul_zero] at hprod; exact absurd hprod (lt_irrefl _)
    · exact h
  have hmN : m ≤ N := by
    by_contra hcon
    push Not at hcon
    have : N.descFactorial m = 0 := Nat.descFactorial_eq_zero_iff_lt.2 hcon
    rw [this, Nat.cast_zero] at hdesc; exact lt_irrefl _ hdesc
  refine ⟨by exact_mod_cast hDpos, ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hNle : (N : ℝ) ≤ (n : ℝ) ^ 2 / 6 := by
    have h1 : (N : ℝ) * 6 ≤ n * (n - 1 : ℕ) := by
      have := Nat.div_mul_le_self (n * (n - 1)) 6
      exact_mod_cast this
    have h2 : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    nlinarith
  -- `p(i) > 0` and `N - i ≤ p(i) n²/6`
  have hp : ∀ i ∈ range m, 0 < pFrac n i ∧ ((N - i : ℕ) : ℝ) ≤ pFrac n i * (n : ℝ) ^ 2 / 6 ∧
      (0 : ℝ) < ((N - i : ℕ) : ℝ) := by
    intro i hi
    rw [mem_range] at hi
    have hiN : i < N := lt_of_lt_of_le hi hmN
    have hiR : (i : ℝ) + 1 ≤ N := by exact_mod_cast hiN
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · unfold pFrac
      rw [sub_pos, div_lt_one hn2]; linarith
    · unfold pFrac
      rw [Nat.cast_sub hiN.le]
      have : (1 - 6 * (i : ℝ) / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 / 6 = (n : ℝ) ^ 2 / 6 - i := by
        field_simp
      rw [this]; linarith
    · rw [Nat.cast_sub hiN.le]; linarith
  -- `log |R| ≤ log STS(n) + ∑ log (N - i)`
  have hdescR : (N.descFactorial m : ℝ) = ∏ i ∈ range m, ((N - i : ℕ) : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range]; push_cast; rfl
  have hlogR : Real.log R.card ≤ Real.log (STS.D n) + ∑ i ∈ range m, Real.log ((N - i : ℕ) : ℝ) := by
    have := Real.log_le_log hpos hRle'
    rw [Real.log_mul hDpos.ne' hdesc.ne', hdescR, Real.log_prod] at this
    · exact this
    · intro i hi; exact (hp i hi).2.2.ne'
  have hlogsum : ∑ i ∈ range m, Real.log ((N - i : ℕ) : ℝ) ≤
      ∑ i ∈ range m, Real.log (pFrac n i * (n : ℝ) ^ 2 / 6) :=
    sum_le_sum fun i hi => Real.log_le_log (hp i hi).2.2 (hp i hi).2.1
  have hlow : ∑ i ∈ range m, Real.log (pFrac n i ^ 3 * (n : ℝ) ^ 3 / 6) - η ≤ Real.log R.card := by
    have := Real.log_le_log (Real.exp_pos _) hcard
    rwa [Real.log_exp] at this
  -- the difference of the two sums
  have hdiff : ∑ i ∈ range m, Real.log (pFrac n i ^ 3 * (n : ℝ) ^ 3 / 6) -
      ∑ i ∈ range m, Real.log (pFrac n i * (n : ℝ) ^ 2 / 6) =
      2 * ∑ i ∈ range m, Real.log (pFrac n i) + m * Real.log n := by
    rw [← sum_sub_distrib, sum_congr rfl fun i hi => log_term (hp i hi).1 hnR, sum_add_distrib,
      mul_sum, sum_const, card_range, nsmul_eq_mul]
  -- the Riemann sum
  have hriem : -((n : ℝ) ^ 2 / 6) ≤ ∑ i ∈ range m, Real.log (pFrac n i) := by
    have hh : (0 : ℝ) < 6 / (n : ℝ) ^ 2 := by positivity
    have hmR : (m : ℝ) ≤ N := by exact_mod_cast hmN
    have hm : (m : ℝ) * (6 / (n : ℝ) ^ 2) ≤ 1 := by
      rw [mul_div_assoc', div_le_one (by positivity)]; linarith
    have := sum_log_ge hh m hm
    have heq : ∀ i ∈ range m, Real.log (1 - (i : ℝ) * (6 / (n : ℝ) ^ 2)) = Real.log (pFrac n i) := by
      intro i _; unfold pFrac; ring_nf
    rw [sum_congr rfl heq] at this
    have h6 : (n : ℝ) ^ 2 / 6 * (6 / (n : ℝ) ^ 2) = 1 := by field_simp
    by_contra hcon
    push Not at hcon
    have := mul_lt_mul_of_pos_right hcon hh
    nlinarith
  nlinarith

/-- **Theorem 1.1, lower bound** (conditional on `RemovalHypothesis`, the external input of the
paper): for every `0 < ε < 1` and all large admissible `n`, `STS(n) ≥ ((1 - ε) n / e²)^{n²/6}`. -/
theorem sts_lower_bound (H : RemovalHypothesis) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in Filter.atTop, STS.Admissible n →
      ((1 - ε) * n / Real.exp 2) ^ ((n : ℝ) ^ 2 / 6) ≤ STS.D n := by
  set δ := -Real.log (1 - ε) / 12 with hδ
  have hlog1 : Real.log (1 - ε) < 0 := Real.log_neg (by linarith) (by linarith)
  have hδpos : 0 < δ := by rw [hδ]; linarith
  filter_upwards [H δ hδpos, Filter.eventually_ge_atTop 3] with n hn hn3 hadm
  obtain ⟨m, R, hR, hm, hcard⟩ := hn hadm
  obtain ⟨hDpos, hlogD⟩ := log_D_ge n m (by omega) R hR (δ * (n : ℝ) ^ 2) hcard
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hm' : (n : ℝ) ^ 2 / 6 * Real.log n - δ * (n : ℝ) ^ 2 ≤ m * Real.log n := by
    have := mul_le_mul_of_nonneg_right hm hlogn.le
    rw [div_mul_cancel₀ _ hlogn.ne', sub_mul] at this
    linarith
  have hDR : (0 : ℝ) < STS.D n := by exact_mod_cast hDpos
  have hnpos : (0 : ℝ) < n := by linarith
  have hnum : 0 < (1 - ε) * n := mul_pos (by linarith) hnpos
  have hbase : 0 < (1 - ε) * n / Real.exp 2 := div_pos hnum (Real.exp_pos 2)
  rw [Real.rpow_def_of_pos hbase, ← Real.exp_log hDR]
  apply Real.exp_le_exp.2
  rw [Real.log_div hnum.ne' (Real.exp_pos 2).ne', Real.log_exp,
    Real.log_mul (by linarith) hnpos.ne']
  have h12 : Real.log (1 - ε) = -12 * δ := by rw [hδ]; ring
  rw [h12]
  nlinarith

end Keevash
