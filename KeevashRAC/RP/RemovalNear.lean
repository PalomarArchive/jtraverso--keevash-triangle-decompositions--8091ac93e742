/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.RemovalTrajectory

/-!
# The triangle removal process stays near the trajectory

`near_trajectory`: for `n` in the numerical regime and any number of steps `N`,
`P(∃ k ≤ N, p(k) ≥ n^{-1/400} and graph N ω k is not near the trajectory with error
err n k) ≤ exp(-n^{1/4})`.
-/

@[expose] public section

open Finset Pseudorandom Pseudorandom.Keevash

namespace Keevash

namespace Removal

variable {n N : ℕ}

/-- Freedman's inequality for one tracked variable, up to time `k`. -/
theorem prob_dev (hR : Regime n) (X : ℕ → (Fin N → Fin (L n)) → ℝ)
    (hXad : ∀ k, Adapted k (X k))
    (hinc : ∀ j : Fin N, qmin n ≤ pFrac n (j + 1) → ∀ ω a,
      |X (j + 1) (Function.update ω j a) - X j ω| ≤ incBound n)
    (hvar : ∀ j : Fin N, qmin n ≤ pFrac n (j + 1) → ∀ ω, Good n N j ω →
      ∑ a, unif n N j a * |X (j + 1) (Function.update ω j a) - X j ω| ≤
        8 * (6 / ((n : ℝ) ^ 2 * qmin n)))
    (k : ℕ) (hk : k ≤ N) (hqk : qmin n ≤ pFrac n k) :
    pProb (unif n N) (fun ω => e0 n / 2 ≤ |doobM (unif n N) X k ω - doobM (unif n N) X 0 ω| ∧
      ∀ j < k, Good n N j ω) ≤ 2 * Real.exp (-freedmanExp n) := by
  have hn : 0 < n := by have := hR.three_le; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hqm := hR.qmin_pos
  have hc : 0 < incBound n := by unfold incBound; positivity
  have hv : 0 < 8 * (6 / ((n : ℝ) ^ 2 * qmin n)) := by positivity
  have hlam : 0 < e0 n / 2 := by linarith [hR.e0_pos]
  have hF := doob_freedman (isPMF_unif n N) hXad (Good n N) good_adapted k hk (incBound n)
    (8 * (6 / ((n : ℝ) ^ 2 * qmin n))) (e0 n / 2) hc hv hlam
    (fun j hj ω _ a => hinc j (hqk.trans (pFrac_anti n (by omega))) ω a)
    (fun j hj ω hg => hvar j (hqk.trans (pFrac_anti n (by omega))) ω (hg j le_rfl))
  refine hF.trans ?_
  gcongr
  -- compare the exponents
  unfold freedmanExp
  have hk6 : (k : ℝ) ≤ (n : ℝ) ^ 2 / 6 := le_of_pFrac_pos hn (lt_of_lt_of_le hqm hqk)
  have hs : 2 * (k : ℝ) * (8 * (6 / ((n : ℝ) ^ 2 * qmin n))) ≤ 16 / qmin n := by
    have : 2 * (k : ℝ) * (8 * (6 / ((n : ℝ) ^ 2 * qmin n))) =
        96 * k / ((n : ℝ) ^ 2 * qmin n) := by ring
    rw [this, div_le_div_iff₀ (by positivity) hqm]
    have : 96 * (k : ℝ) * qmin n ≤ 96 * ((n : ℝ) ^ 2 / 6) * qmin n := by gcongr
    nlinarith
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  gcongr

/-- **Propagation.**  If all variables were good before time `k` and the martingale part of `X`
moved by less than `e0 / 2`, then `X` is still within `err n k` of `1` at time `k`. -/
theorem propagate (hR : Regime n) (X : ℕ → (Fin N → Fin (L n)) → ℝ)
    (hdrift : ∀ j : Fin N, qmin n ≤ pFrac n (j + 1) → ∀ ω, Good n N j ω →
      |doobInc (unif n N) X j ω| ≤ 15 * (6 / ((n : ℝ) ^ 2 * pFrac n j)) * err n j)
    (ω : Fin N → Fin (L n)) (hX0 : |X 0 ω - 1| ≤ 2 / n) (k : ℕ) (hk : k ≤ N)
    (hqk : qmin n ≤ pFrac n k) (hgood : ∀ j < k, Good n N j ω)
    (hM : |doobM (unif n N) X k ω - doobM (unif n N) X 0 ω| < e0 n / 2) :
    |X k ω - 1| < err n k := by
  have hn : 0 < n := by have := hR.three_le; omega
  have hqk0 : 0 < pFrac n k := lt_of_lt_of_le hR.qmin_pos hqk
  have hdecomp : X k ω - 1 = (doobM (unif n N) X k ω - doobM (unif n N) X 0 ω) + (X 0 ω - 1) +
      ∑ j ∈ range k, doobInc (unif n N) X j ω := by
    rw [doobM_zero]; unfold doobM; ring
  have hD : |∑ j ∈ range k, doobInc (unif n N) X j ω| ≤ (err n k - err n 0) / 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj => ?_).trans
      (sum_drift_le hn hR.e0_pos.le hqk0))
    have hjk : j < k := by simpa using hj
    have := hdrift ⟨j, by omega⟩ (hqk.trans (pFrac_anti n (by simp; omega))) ω
      (hgood j hjk)
    simpa using this
  rw [err_zero] at hD
  rw [hdecomp]
  have := abs_add_le (doobM (unif n N) X k ω - doobM (unif n N) X 0 ω + (X 0 ω - 1))
    (∑ j ∈ range k, doobInc (unif n N) X j ω)
  have := abs_add_le (doobM (unif n N) X k ω - doobM (unif n N) X 0 ω) (X 0 ω - 1)
  have := hR.init_le
  have := e0_le_err (k := k) hR.e0_pos.le hqk0
  linarith

/-! ## Initial values -/

theorem xdeg_zero (hn : 2 ≤ n) (v : Fin n) (ω : Fin N → Fin (L n)) :
    |Xdeg n N v 0 ω - 1| ≤ 2 / n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold Xdeg
  rw [graph_zero, deg_top, pFrac_zero, Nat.cast_sub (by omega)]
  have : ((n : ℝ) - (1 : ℕ)) / (1 * n) - 1 = -(1 / n) := by field_simp; ring
  rw [this, abs_neg, abs_of_pos (by positivity)]
  gcongr; norm_num

theorem xcod_zero (hn : 2 ≤ n) {u v : Fin n} (huv : u ≠ v) (ω : Fin N → Fin (L n)) :
    |Xcod n N u v 0 ω - 1| ≤ 2 / n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold Xcod
  rw [graph_zero, codeg_top n huv, pFrac_zero, Nat.cast_sub (by omega)]
  have : ((n : ℝ) - (2 : ℕ)) / (1 ^ 2 * n) - 1 = -(2 / n) := by field_simp; ring
  rw [this, abs_neg, abs_of_pos (by positivity)]

/-! ## The union bound -/

/-- **The process stays near the trajectory.**  In the numerical regime, with probability at
least `1 - exp(-n^{1/4})`, at every time `k ≤ N` with `p(k) ≥ n^{-1/400}` all degrees are
`(1 ± err n k) p(k) n` and all codegrees `(1 ± err n k) p(k)² n`. -/
theorem near_trajectory (hR : Regime n) (N : ℕ) :
    pProb (unif n N) (fun ω => ∃ k ≤ N, qmin n ≤ pFrac n k ∧
      ¬ Near (graph N ω k) (pFrac n k) (err n k)) ≤ Real.exp (-(n : ℝ) ^ (1 / 4 : ℝ)) := by
  classical
  have hn3 := hR.three_le
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set P := unif n N
  set K := (range (N + 1)).filter (fun k => qmin n ≤ pFrac n k) with hK
  set P2 := (univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2) with hP2
  set Ed : Fin n → ℕ → (Fin N → Fin (L n)) → Prop := fun v k ω =>
    e0 n / 2 ≤ |doobM P (Xdeg n N v) k ω - doobM P (Xdeg n N v) 0 ω| ∧
      ∀ j < k, Good n N j ω with hEd
  set Ec : Fin n × Fin n → ℕ → (Fin N → Fin (L n)) → Prop := fun p k ω =>
    e0 n / 2 ≤ |doobM P (Xcod n N p.1 p.2) k ω - doobM P (Xcod n N p.1 p.2) 0 ω| ∧
      ∀ j < k, Good n N j ω with hEc
  -- the bad event is covered by the deviation events
  have hcover : ∀ ω, (∃ k ≤ N, qmin n ≤ pFrac n k ∧ ¬ Near (graph N ω k) (pFrac n k) (err n k))
      → ∃ k ∈ K, (∃ v ∈ (univ : Finset (Fin n)), Ed v k ω) ∨ (∃ p ∈ P2, Ec p k ω) := by
    intro ω hbad
    have hex : ∃ k, k ≤ N ∧ ¬ Good n N k ω := by
      obtain ⟨k, hk, hq, hnear⟩ := hbad
      exact ⟨k, hk, fun h => hnear (h hq)⟩
    obtain ⟨k, ⟨hkN, hkbad⟩, hmin⟩ : ∃ k, (k ≤ N ∧ ¬ Good n N k ω) ∧
        ∀ j < k, ¬ (j ≤ N ∧ ¬ Good n N j ω) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
    have hgood : ∀ j < k, Good n N j ω := by
      intro j hj
      have := hmin j hj
      push Not at this
      exact this (by omega)
    unfold Good at hkbad
    push Not at hkbad
    obtain ⟨hqk, hnear⟩ := hkbad
    have hqk0 : 0 < pFrac n k := lt_of_lt_of_le hR.qmin_pos hqk
    refine ⟨k, mem_filter.2 ⟨mem_range.2 (by omega), hqk⟩, ?_⟩
    unfold Near at hnear
    push Not at hnear
    by_cases hdeg : ∀ v, |(deg (graph N ω k) v : ℝ) - pFrac n k * n| ≤ err n k * (pFrac n k * n)
    · right
      obtain ⟨u, v, huv, hbadc⟩ := hnear hdeg
      refine ⟨(u, v), by simp [hP2, huv], ?_, hgood⟩
      by_contra hlt
      push Not at hlt
      have := propagate hR (Xcod n N u v)
        (fun j hj ω' hg => (xcod_step hR huv j hj ω' hg).1) ω (xcod_zero (by omega) huv ω)
        k hkN hqk hgood hlt
      have hpos : 0 < pFrac n k ^ 2 * n := by positivity
      unfold Xcod at this
      have e : (codeg (graph N ω k) u v : ℝ) - pFrac n k ^ 2 * n =
          ((codeg (graph N ω k) u v : ℝ) / (pFrac n k ^ 2 * n) - 1) * (pFrac n k ^ 2 * n) := by
        field_simp
      rw [e, abs_mul, abs_of_pos hpos] at hbadc
      have := mul_lt_mul_of_pos_right this hpos
      linarith
    · left
      push Not at hdeg
      obtain ⟨v, hbadd⟩ := hdeg
      refine ⟨v, mem_univ _, ?_, hgood⟩
      by_contra hlt
      push Not at hlt
      have := propagate hR (Xdeg n N v)
        (fun j hj ω' hg => (xdeg_step hR v j hj ω' hg).1) ω (xdeg_zero (by omega) v ω)
        k hkN hqk hgood hlt
      have hpos : 0 < pFrac n k * n := by positivity
      unfold Xdeg at this
      have e : (deg (graph N ω k) v : ℝ) - pFrac n k * n =
          ((deg (graph N ω k) v : ℝ) / (pFrac n k * n) - 1) * (pFrac n k * n) := by
        field_simp
      rw [e, abs_mul, abs_of_pos hpos] at hbadd
      have := mul_lt_mul_of_pos_right this hpos
      linarith
  have hP := isPMF_unif n N
  -- each deviation event is unlikely
  have hEdk : ∀ k ∈ K, ∀ v, pProb P (Ed v k) ≤ 2 * Real.exp (-freedmanExp n) := by
    intro k hk v
    simp only [hK, mem_filter, mem_range] at hk
    exact prob_dev hR (Xdeg n N v) (xdeg_adapted v) (fun j hj ω a => xdeg_inc hR v j hj ω a)
      (fun j hj ω hg => (xdeg_step hR v j hj ω hg).2) k (by omega) hk.2
  have hEck : ∀ k ∈ K, ∀ p ∈ P2, pProb P (Ec p k) ≤ 2 * Real.exp (-freedmanExp n) := by
    intro k hk p hp
    simp only [hK, mem_filter, mem_range] at hk
    simp only [hP2, mem_filter, mem_univ, true_and] at hp
    exact prob_dev hR (Xcod n N p.1 p.2) (xcod_adapted p.1 p.2)
      (fun j hj ω a => xcod_inc hR p.1 p.2 j hj ω a)
      (fun j hj ω hg => (xcod_step hR hp j hj ω hg).2) k (by omega) hk.2
  have hKcard : (K.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hsub : K ⊆ range (n ^ 2 / 6 + 1) := by
      intro k hk
      simp only [hK, mem_filter, mem_range] at hk
      have := le_div_six_of_pFrac_pos hn (lt_of_lt_of_le hR.qmin_pos hk.2)
      simp only [mem_range]; omega
    have h1 := card_le_card hsub
    rw [card_range] at h1
    have h2 : n ^ 2 / 6 + 1 ≤ n ^ 2 := by
      have h9 : 9 ≤ n ^ 2 := by nlinarith
      omega
    exact_mod_cast h1.trans h2
  have hP2card : (P2.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : P2.card ≤ n ^ 2 := by
      calc P2.card ≤ (univ : Finset (Fin n × Fin n)).card := card_filter_le _ _
        _ = n ^ 2 := by simp [sq]
    exact_mod_cast this
  have hF0 : 0 ≤ 2 * Real.exp (-freedmanExp n) := by positivity
  calc pProb P (fun ω => ∃ k ≤ N, qmin n ≤ pFrac n k ∧
        ¬ Near (graph N ω k) (pFrac n k) (err n k))
      ≤ pProb P (fun ω => ∃ k ∈ K,
          (∃ v ∈ (univ : Finset (Fin n)), Ed v k ω) ∨ (∃ p ∈ P2, Ec p k ω)) :=
        pProb_mono hP hcover
    _ ≤ ∑ k ∈ K, pProb P (fun ω =>
          (∃ v ∈ (univ : Finset (Fin n)), Ed v k ω) ∨ (∃ p ∈ P2, Ec p k ω)) :=
        pProb_exists_le hP K _
    _ ≤ ∑ k ∈ K, ((n : ℝ) + (n : ℝ) ^ 2) * (2 * Real.exp (-freedmanExp n)) := by
        refine sum_le_sum fun k hk => ?_
        refine (pProb_or_le hP _ _).trans ?_
        have h1 : pProb P (fun ω => ∃ v ∈ (univ : Finset (Fin n)), Ed v k ω) ≤
            n * (2 * Real.exp (-freedmanExp n)) := by
          refine (pProb_exists_le hP _ _).trans ?_
          refine (sum_le_sum fun v _ => hEdk k hk v).trans ?_
          simp
        have h2 : pProb P (fun ω => ∃ p ∈ P2, Ec p k ω) ≤
            (n : ℝ) ^ 2 * (2 * Real.exp (-freedmanExp n)) := by
          refine (pProb_exists_le hP _ _).trans ?_
          refine (sum_le_sum fun p hp => hEck k hk p hp).trans ?_
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hP2card hF0
        linarith
    _ = K.card * (((n : ℝ) + (n : ℝ) ^ 2) * (2 * Real.exp (-freedmanExp n))) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ 2 * (((n : ℝ) + (n : ℝ) ^ 2) * (2 * Real.exp (-freedmanExp n))) :=
        mul_le_mul_of_nonneg_right hKcard (by positivity)
    _ = (n : ℝ) ^ 2 * ((n : ℝ) + (n : ℝ) ^ 2) * (2 * Real.exp (-freedmanExp n)) := by ring
    _ ≤ Real.exp (-(n : ℝ) ^ (1 / 4 : ℝ)) := hR.fail_le

end Removal

end Keevash
