/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.RemovalRuns

/-!
# Counting runs of the triangle removal process

**Theorem** (`Keevash.Removal.card_runs_ge`, re-exported as `Keevash.removal_runs_count`).
For every `ε > 0` there is `n₀` such that for all `n ≥ n₀` and all `m` with
`p(m) = 1 - 6m/n² ≥ n^{-1/400}`, the number of runs of length `m` of the triangle removal process
on `K_n` (sequences of `m` triangles, each a triangle of the graph left by the previous ones) is at
least `exp(∑_{i<m} log(p(i)³ n³ / 6) - ε n²)`.

This is the half of `Keevash.RemovalHypothesis` that does not involve the completion of the runs
to Steiner triple systems.

Proof: with probability `≥ 1/2` the process stays near the trajectory up to time `m`, and then at
each step `i < m` the current graph has at least `(1 - n^{-1/10}) p(i)³ n³ / 6` triangles.  By the
chain rule each such run has probability at most `∏_{i<m} 6 / ((1 - n^{-1/10}) p(i)³ n³)`, so there
are at least `(1/2) ∏_{i<m} (1 - n^{-1/10}) p(i)³ n³ / 6` of them; finally
`(1/2) (1 - n^{-1/10})^m ≥ exp(-ε n²)` for large `n`.
-/

@[expose] public section

open Finset Pseudorandom Pseudorandom.Keevash

namespace Keevash

namespace Removal

/-- `exp(-2c) ≤ 1 - c` for `0 ≤ c ≤ 1/2`. -/
theorem exp_neg_two_mul_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) :
    Real.exp (-(2 * c)) ≤ 1 - c := by
  have h1 := Real.add_one_le_exp (2 * c)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
  refine le_trans ?_ h1
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

/-- The numerical lemma: `exp(-ε n²) ≤ (1/2) (1 - c)^m` when `c ≤ min ε (1/2)`, `m ≤ n²/6` and
`3 ≤ 2 ε n²`. -/
theorem exp_le_half_pow {ε c M : ℝ} {m : ℕ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) (hcε : c ≤ ε)
    (hm : (m : ℝ) ≤ M / 6) (hM : 3 ≤ 2 * ε * M) :
    Real.exp (-(ε * M)) ≤ 1 / 2 * (1 - c) ^ m := by
  have h1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp 1
    norm_num at this ⊢; linarith
  have h2 : Real.exp (-(2 * c)) ^ m ≤ (1 - c) ^ m :=
    pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_mul_le hc0 hc1) m
  rw [← Real.exp_nat_mul] at h2
  have h3 : Real.exp (-(ε * M)) ≤ Real.exp (-1) * Real.exp (m * -(2 * c)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (m : ℝ) * c ≤ M / 6 * ε := by
      have := Nat.cast_nonneg (α := ℝ) m
      nlinarith
    nlinarith
  calc Real.exp (-(ε * M)) ≤ Real.exp (-1) * Real.exp (m * -(2 * c)) := h3
    _ ≤ 1 / 2 * (1 - c) ^ m := mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)

variable {n : ℕ}

open Classical in
/-- **Counting runs.**  For `n` in the regime with `n^{-1/10} ≤ min ε (1/2)` and `3 ≤ 2 ε n²`,
and `p(m) ≥ n^{-1/400}`, there are at least `exp(∑_{i<m} log(p(i)³ n³/6) - ε n²)` runs. -/
theorem card_runs_ge_of_regime (hR : Regime n) {ε : ℝ}
    (hc : (n : ℝ) ^ (-(1 / 10 : ℝ)) ≤ ε) (hc2 : (n : ℝ) ^ (-(1 / 10 : ℝ)) ≤ 1 / 2)
    (hεn : 3 ≤ 2 * ε * (n : ℝ) ^ 2) {m : ℕ} (hm : qmin n ≤ pFrac n m) :
    Real.exp (∑ i ∈ range m, Real.log (pFrac n i ^ 3 * (n : ℝ) ^ 3 / 6) - ε * (n : ℝ) ^ 2) ≤
      ((univ.filter (IsRemovalRun n m)).card : ℝ) := by
  set c := (n : ℝ) ^ (-(1 / 10 : ℝ)) with hcdef
  have hn : 0 < n := by have := hR.three_le; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hc0 : 0 ≤ c := by positivity
  have hP := isPMF_unif n m
  -- the good event and its probability
  set Good : (Fin m → Fin (L n)) → Prop := fun ω =>
    ∀ k ≤ m, qmin n ≤ pFrac n k → Near (graph m ω k) (pFrac n k) (err n k) with hGood
  have hGoodP : 1 / 2 ≤ pProb (unif n m) Good := by
    have h1 := near_trajectory hR m
    have h2 : pProb (unif n m) Good = 1 - pProb (unif n m) (fun ω => ∃ k ≤ m,
        qmin n ≤ pFrac n k ∧ ¬ Near (graph m ω k) (pFrac n k) (err n k)) := by
      rw [← pProb_not hP]
      apply pProb_congr; intro ω; simp only [hGood]; push Not; rfl
    have h3 : Real.exp (-(n : ℝ) ^ (1 / 4 : ℝ)) ≤ 1 / 2 := by
      have : 1 ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
      have h4 : Real.exp (-(n : ℝ) ^ (1 / 4 : ℝ)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      have h5 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        have := Real.add_one_le_exp 1
        norm_num at this ⊢; linarith
      linarith
    linarith
  -- lower bound on the number of triangles along a good trajectory
  set t : ℕ → ℝ := fun i => (1 - c) * (pFrac n i ^ 3 * (n : ℝ) ^ 3 / 6) with ht
  have hqi : ∀ i < m, qmin n ≤ pFrac n i := fun i hi => hm.trans (pFrac_anti n hi.le)
  have htpos : ∀ i < m, 0 < t i := by
    intro i hi
    have := lt_of_lt_of_le hR.qmin_pos (hqi i hi)
    simp only [ht]
    have : 0 < 1 - c := by linarith
    positivity
  have hT : ∀ ω, Good ω → ∀ i < m, t i ≤ (triangles (graph m ω i)).card := by
    intro ω hω i hi
    have hq := hqi i hi
    have hnear := hω i hi.le hq
    have he0 := e0_le_err (k := i) hR.e0_pos.le (lt_of_lt_of_le hR.qmin_pos hq)
    have he := (err_le_emax hR.e0_pos.le hR.qmin_pos hq)
    have h5 := hR.five_emax
    rw [← hcdef] at h5
    have hb := (six_mul_card_triangles_bounds hnear (by linarith [hR.e0_pos])
      (by linarith [hR.emax_le])).1
    have hsq : 1 - c ≤ (1 - err n i) ^ 2 := by nlinarith [hR.e0_pos]
    have hpos : 0 ≤ pFrac n i ^ 3 * (n : ℝ) ^ 3 := by
      have := lt_of_lt_of_le hR.qmin_pos hq; positivity
    simp only [ht]
    nlinarith
  have hTpos : ∀ ω, Good ω → ∀ i < m, 0 < (triangles (graph m ω i)).card := by
    intro ω hω i hi
    have := lt_of_lt_of_le (htpos i hi) (hT ω hω i hi)
    exact_mod_cast this
  -- the image of the good event
  set S := univ.filter (fun s : Fin m → Finset (Fin n) => ∃ ω, Good ω ∧ tri m ω = s) with hS
  have hSrun : S ⊆ univ.filter (IsRemovalRun n m) := by
    intro s hs
    simp only [hS, mem_filter, mem_univ, true_and] at hs ⊢
    obtain ⟨ω, hω, rfl⟩ := hs
    intro i
    rw [← graph_eq_runGraph m ω i.2.le, ← mem_triangles]
    exact sel_mem (hTpos ω hω i i.2) _
  have hSprob : ∀ s ∈ S, pProb (unif n m) (fun ω => tri m ω = s) ≤ ∏ i ∈ range m, 1 / t i := by
    intro s hs
    have hrun : IsRemovalRun n m s := by
      have := hSrun hs; simp only [mem_filter] at this; exact this.2
    simp only [hS, mem_filter, mem_univ, true_and] at hs
    obtain ⟨ω, hω, rfl⟩ := hs
    rw [prob_tri_eq hrun, ← Fin.prod_univ_eq_prod_range (fun i => 1 / t i)]
    refine prod_le_prod₀ (fun i _ => by have := htpos i i.2; positivity) fun i _ => ?_
    rw [← graph_eq_runGraph m ω i.2.le]
    exact one_div_le_one_div_of_le (htpos i i.2) (hT ω hω i i.2)
  have hprodpos : 0 < ∏ i ∈ range m, t i := prod_pos fun i hi => htpos i (by simpa using hi)
  have hcount : 1 / 2 * ∏ i ∈ range m, t i ≤ S.card := by
    have hmem : ∀ ω, Good ω → tri m ω ∈ S := by
      intro ω hω
      simp only [hS, mem_filter, mem_univ, true_and]
      exact ⟨ω, hω, rfl⟩
    have h1 : pProb (unif n m) Good ≤ pProb (unif n m) (fun ω => ∃ s ∈ S, tri m ω = s) :=
      pProb_mono hP fun ω hω => ⟨tri m ω, hmem ω hω, rfl⟩
    have h2 := pProb_exists_le hP S (fun s ω => tri m ω = s)
    have h3 : ∑ s ∈ S, pProb (unif n m) (fun ω => tri m ω = s) ≤
        S.card * ∏ i ∈ range m, 1 / t i := by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hSprob
    have h4 : ∏ i ∈ range m, 1 / t i = 1 / ∏ i ∈ range m, t i := by
      rw [prod_div_distrib, prod_const_one]
    rw [h4] at h3
    have h5 : 1 / 2 ≤ S.card * (1 / ∏ i ∈ range m, t i) := by linarith
    rw [mul_one_div, le_div_iff₀ hprodpos] at h5
    linarith
  -- the final numerical comparison
  have hpos : ∀ i ∈ range m, 0 < pFrac n i ^ 3 * (n : ℝ) ^ 3 / 6 := by
    intro i hi
    have := lt_of_lt_of_le hR.qmin_pos (hqi i (by simpa using hi)); positivity
  have hexp : Real.exp (∑ i ∈ range m, Real.log (pFrac n i ^ 3 * (n : ℝ) ^ 3 / 6) -
      ε * (n : ℝ) ^ 2) = (∏ i ∈ range m, (pFrac n i ^ 3 * (n : ℝ) ^ 3 / 6)) *
        Real.exp (-(ε * (n : ℝ) ^ 2)) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_sum]
    congr 1
    exact prod_congr rfl fun i hi => Real.exp_log (hpos i hi)
  have hprod_t : ∏ i ∈ range m, t i =
      (1 - c) ^ m * ∏ i ∈ range m, (pFrac n i ^ 3 * (n : ℝ) ^ 3 / 6) := by
    simp only [ht]; rw [prod_mul_distrib, prod_const, card_range]
  have hm6 : (m : ℝ) ≤ (n : ℝ) ^ 2 / 6 := le_of_pFrac_pos hn (lt_of_lt_of_le hR.qmin_pos hm)
  have hnum := exp_le_half_pow hc0 hc2 hc hm6 hεn
  have hA : 0 ≤ ∏ i ∈ range m, (pFrac n i ^ 3 * (n : ℝ) ^ 3 / 6) :=
    prod_nonneg fun i hi => (hpos i hi).le
  rw [hexp]
  calc (∏ i ∈ range m, (pFrac n i ^ 3 * (n : ℝ) ^ 3 / 6)) * Real.exp (-(ε * (n : ℝ) ^ 2))
      ≤ (∏ i ∈ range m, (pFrac n i ^ 3 * (n : ℝ) ^ 3 / 6)) * (1 / 2 * (1 - c) ^ m) :=
        mul_le_mul_of_nonneg_left hnum hA
    _ = 1 / 2 * ∏ i ∈ range m, t i := by rw [hprod_t]; ring
    _ ≤ S.card := hcount
    _ ≤ (univ.filter (IsRemovalRun n m)).card := by exact_mod_cast card_le_card hSrun

open Classical in
/-- **Counting runs of the triangle removal process** (`κ = 1/400`).  For every `ε > 0` there is
`n₀` such that for all `n ≥ n₀` and all `m` with `p(m) = 1 - 6m/n² ≥ n^{-1/400}`, the number of
runs of length `m` (sequences of `m` triangles of `K_n`, each a triangle of the graph left by the
previous ones) is at least `exp(∑_{i<m} log(p(i)³ n³ / 6) - ε n²)`. -/
theorem card_runs_ge (ε : ℝ) (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℕ,
    (n : ℝ) ^ (-(1 / 400 : ℝ)) ≤ pFrac n m →
    Real.exp (∑ i ∈ range m, Real.log (pFrac n i ^ 3 * (n : ℝ) ^ 3 / 6) - ε * (n : ℝ) ^ 2) ≤
      ((univ.filter (IsRemovalRun n m)).card : ℝ) := by
  obtain ⟨n₁, hn₁⟩ := eventually_regime
  have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 10 : ℝ))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (-(1 / 10 : ℝ)) < min ε (1 / 2) :=
    hlim.eventually (gt_mem_nhds (lt_min hε (by norm_num)))
  have hev2 : ∀ᶠ n : ℕ in Filter.atTop, 3 ≤ 2 * ε * (n : ℝ) ^ 2 := by
    have : Filter.Tendsto (fun n : ℕ => 2 * ε * (n : ℝ) ^ 2) Filter.atTop Filter.atTop := by
      apply Filter.Tendsto.const_mul_atTop (by positivity)
      exact (Filter.tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact this.eventually (Filter.eventually_ge_atTop 3)
  obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.1 (hev1.and hev2)
  refine ⟨max n₁ n₂, fun n hn m hm => ?_⟩
  obtain ⟨h1, h2⟩ := hn₂ n (le_of_max_le_right hn)
  exact card_runs_ge_of_regime (hn₁ n (le_of_max_le_left hn)) (h1.le.trans (min_le_left _ _))
    (h1.le.trans (min_le_right _ _)) h2 hm

end Removal

end Keevash
