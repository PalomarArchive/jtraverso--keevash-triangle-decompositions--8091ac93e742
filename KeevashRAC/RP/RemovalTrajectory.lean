/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.RemovalAsymptotics
public import KeevashRAC.RP.RemovalMartingale

/-!
# The triangle removal process: the differential equations method

We track the normalized degrees `Xdeg v k = deg_k(v) / (p(k) n)` and codegrees
`Xcod u v k = codeg_k(u, v) / (p(k)² n)`.  `Good k` says that at time `k` (if `p(k) ≥ qmin n`)
all of them are within `err n k` of `1`.

For each tracked variable `X`, the Doob decomposition `X k = M k + ∑_{j<k} D j` splits it into a
martingale `M` and the drift `D`.  While all variables are good, the drift lemmas of
`RemovalDrift.lean` give `|D j| ≤ 15 r_j err j` (so that the accumulated drift is at most
`(err k - err 0) / 2`), increments bounded by `incBound n` and conditional expected absolute
increments at most `48 / (n² qmin)`.

Hence at the first time `k` at which some variable leaves its window, `|M k - M 0| ≥ e0 / 2` for
that variable (`propagate`), an event of probability at most `2 exp(-freedmanExp n)` by
Freedman's inequality (`doob_freedman`).  A union bound over the `≤ n²` times and `≤ n + n²`
variables gives `near_trajectory`:

`P(∃ k ≤ N, p(k) ≥ n^{-1/400} and graph N ω k is not near the trajectory) ≤ exp(-n^{1/4})`.
-/

@[expose] public section

open Finset Pseudorandom Pseudorandom.Keevash

namespace Keevash

namespace Removal

/-- At time `k`, if `p(k) ≥ qmin n`, the graph is near the trajectory with error `err n k`. -/
def Good (n N k : ℕ) (ω : Fin N → Fin (L n)) : Prop :=
  qmin n ≤ pFrac n k → Near (graph N ω k) (pFrac n k) (err n k)

/-- The normalized degree of `v` at time `k`. -/
noncomputable def Xdeg (n N : ℕ) (v : Fin n) (k : ℕ) (ω : Fin N → Fin (L n)) : ℝ :=
  (deg (graph N ω k) v : ℝ) / (pFrac n k * n)

/-- The normalized codegree of `u, v` at time `k`. -/
noncomputable def Xcod (n N : ℕ) (u v : Fin n) (k : ℕ) (ω : Fin N → Fin (L n)) : ℝ :=
  (codeg (graph N ω k) u v : ℝ) / (pFrac n k ^ 2 * n)

variable {n N : ℕ}

theorem good_adapted (k : ℕ) : Adapted k (Good n N k) := by
  intro ω ω' h
  have := graph_adapted (n := n) N k ω ω' h
  simp only at this
  unfold Good; rw [this]

theorem xdeg_adapted (v : Fin n) (k : ℕ) : Adapted k (Xdeg n N v k) := by
  intro ω ω' h
  have := graph_adapted (n := n) N k ω ω' h
  simp only at this
  unfold Xdeg; rw [this]

theorem xcod_adapted (u v : Fin n) (k : ℕ) : Adapted k (Xcod n N u v k) := by
  intro ω ω' h
  have := graph_adapted (n := n) N k ω ω' h
  simp only at this
  unfold Xcod; rw [this]

theorem graph_succ_update (ω : Fin N → Fin (L n)) (j : Fin N) (a : Fin (L n)) :
    graph N (Function.update ω j a) (j + 1) = leave (graph N ω j) {sel (graph N ω j) a} := by
  rw [graph_succ]; unfold tri; rw [graph_update]; simp

theorem driftParams_of (hR : Regime n) {j : ℕ} (hq : qmin n ≤ pFrac n j) :
    DriftParams n (pFrac n j) (err n j) := by
  have hn : 0 < n := by have := hR.three_le; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : 0 < pFrac n j := lt_of_lt_of_le hR.qmin_pos hq
  have he0 := e0_le_err hR.e0_pos.le hq0
  refine ⟨hn, hq0, by linarith [hR.e0_pos], ?_, ?_, ?_⟩
  · exact (err_le_emax hR.e0_pos.le hR.qmin_pos hq).trans hR.emax_le
  · refine le_trans ?_ (hR.r_le.trans he0)
    apply div_le_div_of_nonneg_left (by norm_num) (by have := hR.qmin_pos; positivity)
    exact mul_le_mul_of_nonneg_left hq (by positivity)
  · refine hR.one_le.trans ?_
    have : qmin n ^ 2 ≤ pFrac n j ^ 2 := pow_le_pow_left₀ hR.qmin_pos.le hq 2
    have : qmin n ^ 2 * n ≤ pFrac n j ^ 2 * n := mul_le_mul_of_nonneg_right this hnR.le
    exact mul_le_mul he0 this (by have := hR.qmin_pos; positivity) (by linarith [hR.e0_pos])

/-! ## Deterministic increment bounds -/

theorem inc_codeg_real {Y Y' q q' m qm : ℝ} (hY' : 0 ≤ Y') (hYY : Y' ≤ Y) (hYm : Y ≤ m)
    (h3 : Y - Y' ≤ 3) (hqm : 0 < qm) (hqq : qm ≤ q') (hq'q : q' ≤ q)
    (hm : 0 < m) (hdiff : q - q' = 6 / m ^ 2) :
    |Y' / (q' ^ 2 * m) - Y / (q ^ 2 * m)| ≤ 3 / (qm ^ 2 * m) + 12 / (m ^ 2 * qm ^ 3) := by
  have hq' : 0 < q' := lt_of_lt_of_le hqm hqq
  have hq : 0 < q := lt_of_lt_of_le hq' hq'q
  have hY0 : 0 ≤ Y := le_trans hY' hYY
  have heq : Y' / (q' ^ 2 * m) - Y / (q ^ 2 * m) =
      Y * (1 / (q' ^ 2 * m) - 1 / (q ^ 2 * m)) - (Y - Y') / (q' ^ 2 * m) := by ring
  have hA : 0 ≤ Y * (1 / (q' ^ 2 * m) - 1 / (q ^ 2 * m)) := by
    apply mul_nonneg hY0
    rw [sub_nonneg]
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have hB : 0 ≤ (Y - Y') / (q' ^ 2 * m) := div_nonneg (by linarith) (by positivity)
  have hA' : Y * (1 / (q' ^ 2 * m) - 1 / (q ^ 2 * m)) ≤ 12 / (m ^ 2 * qm ^ 3) := by
    have e : 1 / (q' ^ 2 * m) - 1 / (q ^ 2 * m) =
        (q - q') * (q + q') / (q ^ 2 * q' ^ 2 * m) := by
      field_simp; ring
    rw [e, hdiff]
    have h1 : Y * (6 / m ^ 2 * (q + q') / (q ^ 2 * q' ^ 2 * m)) ≤
        m * (6 / m ^ 2 * (2 * q) / (q ^ 2 * q' ^ 2 * m)) := by
      gcongr; linarith
    have h2 : m * (6 / m ^ 2 * (2 * q) / (q ^ 2 * q' ^ 2 * m)) =
        12 / (m ^ 2 * (q * q' ^ 2)) := by
      field_simp; ring
    have h3 : 12 / (m ^ 2 * (q * q' ^ 2)) ≤ 12 / (m ^ 2 * qm ^ 3) := by
      gcongr
      calc qm ^ 3 = qm * qm ^ 2 := by ring
        _ ≤ q * q' ^ 2 := by gcongr; linarith
    linarith
  have hB' : (Y - Y') / (q' ^ 2 * m) ≤ 3 / (qm ^ 2 * m) := by
    gcongr
  rw [heq, abs_le]; constructor <;> nlinarith

theorem inc_deg_real {Y Y' q q' m qm : ℝ} (hY' : 0 ≤ Y') (hYY : Y' ≤ Y) (hYm : Y ≤ m)
    (h3 : Y - Y' ≤ 2) (hqm : 0 < qm) (hqq : qm ≤ q') (hq'q : q' ≤ q) (hq1 : q ≤ 1)
    (hm : 0 < m) (hdiff : q - q' = 6 / m ^ 2) :
    |Y' / (q' * m) - Y / (q * m)| ≤ 3 / (qm ^ 2 * m) + 12 / (m ^ 2 * qm ^ 3) := by
  have hq' : 0 < q' := lt_of_lt_of_le hqm hqq
  have hq : 0 < q := lt_of_lt_of_le hq' hq'q
  have hqm1 : qm ≤ 1 := by linarith
  have hY0 : 0 ≤ Y := le_trans hY' hYY
  have heq : Y' / (q' * m) - Y / (q * m) =
      Y * (1 / (q' * m) - 1 / (q * m)) - (Y - Y') / (q' * m) := by ring
  have hA : 0 ≤ Y * (1 / (q' * m) - 1 / (q * m)) := by
    apply mul_nonneg hY0
    rw [sub_nonneg]
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have hB : 0 ≤ (Y - Y') / (q' * m) := div_nonneg (by linarith) (by positivity)
  have hA' : Y * (1 / (q' * m) - 1 / (q * m)) ≤ 12 / (m ^ 2 * qm ^ 3) := by
    have e : 1 / (q' * m) - 1 / (q * m) = (q - q') / (q * q' * m) := by
      field_simp
    rw [e, hdiff]
    have h1 : Y * (6 / m ^ 2 / (q * q' * m)) ≤ m * (6 / m ^ 2 / (q * q' * m)) := by
      gcongr
    have h2 : m * (6 / m ^ 2 / (q * q' * m)) = 6 / (m ^ 2 * (q * q')) := by
      field_simp
    have h3 : 6 / (m ^ 2 * (q * q')) ≤ 12 / (m ^ 2 * qm ^ 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : qm ^ 3 ≤ q * q' := by
        calc qm ^ 3 = qm * qm * qm := by ring
          _ ≤ q * q' * 1 := by gcongr; linarith
          _ = q * q' := by ring
      have h1 := mul_le_mul_of_nonneg_left this (sq_nonneg m)
      have h2 : 0 ≤ m ^ 2 * qm ^ 3 := by positivity
      linarith
    linarith
  have hB' : (Y - Y') / (q' * m) ≤ 3 / (qm ^ 2 * m) := by
    calc (Y - Y') / (q' * m) ≤ 2 / (qm * m) := by gcongr
      _ ≤ 3 / (qm ^ 2 * m) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : qm ^ 2 ≤ qm := by nlinarith
          nlinarith
  rw [heq, abs_le]; constructor <;> nlinarith

theorem xcod_inc (hR : Regime n) (u v : Fin n) (j : Fin N)
    (hq : qmin n ≤ pFrac n (j + 1)) (ω : Fin N → Fin (L n)) (a : Fin (L n)) :
    |Xcod n N u v (j + 1) (Function.update ω j a) - Xcod n N u v j ω| ≤ incBound n := by
  have hn : (0 : ℝ) < n := by have := hR.three_le; exact_mod_cast (by omega : 0 < n)
  unfold Xcod
  rw [graph_succ_update]
  set G := graph N ω j
  have h1 := codeg_leave G (sel G a) u v
  have h2 := card_lost_le G (sel G a) u v
  have h3 := card_sel_le G a
  have h4 : (codeg G u v : ℝ) ≤ n := by exact_mod_cast codeg_le_n G u v
  have hlost : ((lost G (sel G a) u v).card : ℝ) ≤ 3 := by exact_mod_cast h2.trans h3
  apply inc_codeg_real (Nat.cast_nonneg _) (by rw [h1]; simp) h4 (by rw [h1]; linarith)
    hR.qmin_pos hq (pFrac_anti n (Nat.le_succ _)) hn
  rw [pFrac_succ]; ring

theorem xdeg_inc (hR : Regime n) (v : Fin n) (j : Fin N)
    (hq : qmin n ≤ pFrac n (j + 1)) (ω : Fin N → Fin (L n)) (a : Fin (L n)) :
    |Xdeg n N v (j + 1) (Function.update ω j a) - Xdeg n N v j ω| ≤ incBound n := by
  have hn : (0 : ℝ) < n := by have := hR.three_le; exact_mod_cast (by omega : 0 < n)
  unfold Xdeg
  rw [graph_succ_update]
  set G := graph N ω j
  have h1 := deg_leave_eq G (sel G a) v
  have h2 := card_lostNbr_le G (card_sel_le G a) v
  have h4 : (deg G v : ℝ) ≤ n := by exact_mod_cast deg_le_n G v
  have hlost : ((lostNbr G (sel G a) v).card : ℝ) ≤ 2 := by exact_mod_cast h2
  apply inc_deg_real (Nat.cast_nonneg _) (by rw [h1]; simp) h4 (by rw [h1]; linarith)
    hR.qmin_pos hq (pFrac_anti n (Nat.le_succ _)) (pFrac_le_one n _) hn
  rw [pFrac_succ]; ring

/-! ## Drift and variance bounds while good -/

theorem xcod_step (hR : Regime n) {u v : Fin n} (huv : u ≠ v) (j : Fin N)
    (hq : qmin n ≤ pFrac n (j + 1)) (ω : Fin N → Fin (L n)) (hg : Good n N j ω) :
    |doobInc (unif n N) (Xcod n N u v) j ω| ≤ 15 * (6 / ((n : ℝ) ^ 2 * pFrac n j)) * err n j ∧
      ∑ a, unif n N j a * |Xcod n N u v (j + 1) (Function.update ω j a) - Xcod n N u v j ω| ≤
        8 * (6 / ((n : ℝ) ^ 2 * qmin n)) := by
  have hqj : qmin n ≤ pFrac n j := hq.trans (pFrac_anti n (Nat.le_succ _))
  have hp := driftParams_of hR hqj
  have hN := hg hqj
  have hD := drift_codeg hN hp huv
  have hX : ∀ a, Xcod n N u v (j + 1) (Function.update ω j a) =
      (codeg (leave (graph N ω j) {sel (graph N ω j) a}) u v : ℝ) /
        ((pFrac n j - 6 / (n : ℝ) ^ 2) ^ 2 * n) := by
    intro a; unfold Xcod; rw [graph_succ_update, pFrac_succ]
  constructor
  · have : doobInc (unif n N) (Xcod n N u v) j ω = ∑ a, (1 / (L n : ℝ)) *
        ((codeg (leave (graph N ω j) {sel (graph N ω j) a}) u v : ℝ) /
          ((pFrac n j - 6 / (n : ℝ) ^ 2) ^ 2 * n) -
          (codeg (graph N ω j) u v : ℝ) / (pFrac n j ^ 2 * n)) := by
      simp only [doobInc, j.2, dite_eq_left, Fin.eta]
      refine sum_congr rfl fun a _ => ?_
      rw [hX a]; rfl
    rw [this]; exact hD.1
  · simp_rw [hX]
    refine hD.2.trans ?_
    have hn : (0 : ℝ) < n := by exact_mod_cast hp.n_pos
    have := hR.qmin_pos
    gcongr

theorem xdeg_step (hR : Regime n) (v : Fin n) (j : Fin N)
    (hq : qmin n ≤ pFrac n (j + 1)) (ω : Fin N → Fin (L n)) (hg : Good n N j ω) :
    |doobInc (unif n N) (Xdeg n N v) j ω| ≤ 15 * (6 / ((n : ℝ) ^ 2 * pFrac n j)) * err n j ∧
      ∑ a, unif n N j a * |Xdeg n N v (j + 1) (Function.update ω j a) - Xdeg n N v j ω| ≤
        8 * (6 / ((n : ℝ) ^ 2 * qmin n)) := by
  have hqj : qmin n ≤ pFrac n j := hq.trans (pFrac_anti n (Nat.le_succ _))
  have hp := driftParams_of hR hqj
  have hN := hg hqj
  have hD := drift_deg hN hp v
  have hX : ∀ a, Xdeg n N v (j + 1) (Function.update ω j a) =
      (deg (leave (graph N ω j) {sel (graph N ω j) a}) v : ℝ) /
        ((pFrac n j - 6 / (n : ℝ) ^ 2) * n) := by
    intro a; unfold Xdeg; rw [graph_succ_update, pFrac_succ]
  constructor
  · have : doobInc (unif n N) (Xdeg n N v) j ω = ∑ a, (1 / (L n : ℝ)) *
        ((deg (leave (graph N ω j) {sel (graph N ω j) a}) v : ℝ) /
          ((pFrac n j - 6 / (n : ℝ) ^ 2) * n) -
          (deg (graph N ω j) v : ℝ) / (pFrac n j * n)) := by
      simp only [doobInc, j.2, dite_eq_left, Fin.eta]
      refine sum_congr rfl fun a _ => ?_
      rw [hX a]; rfl
    rw [this]; exact hD.1
  · simp_rw [hX]
    refine hD.2.trans ?_
    have hn : (0 : ℝ) < n := by exact_mod_cast hp.n_pos
    have := hR.qmin_pos
    gcongr

end Removal

end Keevash
