/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.RemovalCount

/-!
# The triangle removal process: one-step drift of degrees and codegrees

Let `G` be a graph on `Fin n` which is *near* the trajectory at density `q` with relative error
`e` (`Near G q e`: all degrees are `(1 ± e) q n` and all codegrees of distinct vertices are
`(1 ± e) q² n`).  Write `r = 6 / (n² q)` (so that one step lowers the density `q` to
`q' = q - 6/n² = q (1 - r)`).  For one step of the process (a uniformly random triangle of `G` is
deleted) we prove, under `e ≤ 1/10`, `r ≤ e` and `1 ≤ e q² n`:

* `six_mul_card_triangles_bounds` : `6 T ∈ [(1 - e)², (1 + e)²] · q³ n³`;
* `drift_codeg` : the normalized codegree `codeg / (q² n)` changes in expectation by at most
  `15 r e`, and its expected absolute change is at most `8 r`;
* `drift_deg` : the same for the normalized degree `deg / (q n)`.

These are the inputs of the differential equations method in `RemovalTrajectory.lean`.
-/

@[expose] public section

open Finset Pseudorandom Pseudorandom.Keevash

namespace Keevash

namespace Removal

variable {n : ℕ}

/-! ## Real inequalities -/

theorem poly_le_one_sub {e : ℝ} (he0 : 0 ≤ e) : (1 - 4 * e) * (1 + e) ^ 2 ≤ 1 - 3 / 2 * e := by
  nlinarith [mul_nonneg he0 he0, mul_nonneg (mul_nonneg he0 he0) he0]

theorem one_add_le_poly {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 10) :
    1 + e ≤ (1 + 4 * e) * (1 - e) ^ 2 := by
  have h7 : 0 ≤ 1 - 7 * e := by linarith
  nlinarith [mul_nonneg he0 h7, mul_nonneg (mul_nonneg he0 he0) he0]

/-- The expected decrease `A = 6 S / (6 T)` of a codegree is `2 r Y (1 ± 4 e)`. -/
theorem A_codeg_bounds {Y S T6 a c r e : ℝ} (hY0 : 0 ≤ Y) (ha : 0 < a) (hc : 0 < c)
    (he0 : 0 ≤ e) (he1 : e ≤ 1 / 10) (hea : 1 ≤ e * a) (hrc : 2 * r * c = 12 * a)
    (hS1 : Y * (2 * (1 - e) * a - 1) ≤ S) (hS2 : S ≤ 2 * Y * (1 + e) * a)
    (hT1 : c * (1 - e) ^ 2 ≤ T6) (hT2 : T6 ≤ c * (1 + e) ^ 2) :
    2 * r * Y * (1 - 4 * e) ≤ 6 * S / T6 ∧ 6 * S / T6 ≤ 2 * r * Y * (1 + 4 * e) := by
  have h1e : 0 < (1 - e) ^ 2 := by nlinarith
  have hT : 0 < T6 := lt_of_lt_of_le (by positivity) hT1
  have hr : 0 ≤ r := by nlinarith
  constructor
  · rw [le_div_iff₀ hT]
    have h1 : 2 * r * Y * (1 - 4 * e) * T6 ≤ 2 * r * Y * (1 - 4 * e) * (c * (1 + e) ^ 2) := by
      apply mul_le_mul_of_nonneg_left hT2
      have : 0 ≤ 1 - 4 * e := by linarith
      positivity
    have h2 : 2 * r * Y * (1 - 4 * e) * (c * (1 + e) ^ 2) =
        12 * a * Y * ((1 - 4 * e) * (1 + e) ^ 2) := by
      rw [← hrc]; ring
    have h4 : 12 * a * Y * ((1 - 4 * e) * (1 + e) ^ 2) ≤ 12 * a * Y * (1 - 3 / 2 * e) := by
      apply mul_le_mul_of_nonneg_left (poly_le_one_sub he0); positivity
    have h5 : 12 * a * Y * (1 - 3 / 2 * e) ≤ 6 * (Y * (2 * (1 - e) * a - 1)) := by
      nlinarith [mul_le_mul_of_nonneg_left hea hY0]
    linarith
  · rw [div_le_iff₀ hT]
    have h1 : 2 * r * Y * (1 + 4 * e) * (c * (1 - e) ^ 2) ≤ 2 * r * Y * (1 + 4 * e) * T6 := by
      apply mul_le_mul_of_nonneg_left hT1; positivity
    have h2 : 2 * r * Y * (1 + 4 * e) * (c * (1 - e) ^ 2) =
        12 * a * Y * ((1 + 4 * e) * (1 - e) ^ 2) := by
      rw [← hrc]; ring
    have h4 : 12 * a * Y * (1 + e) ≤ 12 * a * Y * ((1 + 4 * e) * (1 - e) ^ 2) := by
      apply mul_le_mul_of_nonneg_left (one_add_le_poly he0 he1); positivity
    nlinarith

/-- The expected decrease `A = 6 W / (6 T)` of a degree is `r d (1 ± 4 e)`. -/
theorem A_deg_bounds {d W T6 a c r e : ℝ} (hd0 : 0 ≤ d) (ha : 0 < a) (hc : 0 < c)
    (he0 : 0 ≤ e) (he1 : e ≤ 1 / 10) (hrc : r * c = 6 * a)
    (hW1 : (1 - e) * a * d ≤ W) (hW2 : W ≤ (1 + e) * a * d)
    (hT1 : c * (1 - e) ^ 2 ≤ T6) (hT2 : T6 ≤ c * (1 + e) ^ 2) :
    r * d * (1 - 4 * e) ≤ 6 * W / T6 ∧ 6 * W / T6 ≤ r * d * (1 + 4 * e) := by
  have h1e : 0 < (1 - e) ^ 2 := by nlinarith
  have hT : 0 < T6 := lt_of_lt_of_le (by positivity) hT1
  have hr : 0 ≤ r := by nlinarith
  constructor
  · rw [le_div_iff₀ hT]
    have h1 : r * d * (1 - 4 * e) * T6 ≤ r * d * (1 - 4 * e) * (c * (1 + e) ^ 2) := by
      apply mul_le_mul_of_nonneg_left hT2
      have : 0 ≤ 1 - 4 * e := by linarith
      positivity
    have h2 : r * d * (1 - 4 * e) * (c * (1 + e) ^ 2) =
        6 * a * d * ((1 - 4 * e) * (1 + e) ^ 2) := by
      rw [← hrc]; ring
    have h3 : (1 - 4 * e) * (1 + e) ^ 2 ≤ 1 - e := by linarith [poly_le_one_sub he0]
    have h4 : 6 * a * d * ((1 - 4 * e) * (1 + e) ^ 2) ≤ 6 * a * d * (1 - e) := by
      apply mul_le_mul_of_nonneg_left h3; positivity
    nlinarith
  · rw [div_le_iff₀ hT]
    have h1 : r * d * (1 + 4 * e) * (c * (1 - e) ^ 2) ≤ r * d * (1 + 4 * e) * T6 := by
      apply mul_le_mul_of_nonneg_left hT1; positivity
    have h2 : r * d * (1 + 4 * e) * (c * (1 - e) ^ 2) =
        6 * a * d * ((1 + 4 * e) * (1 - e) ^ 2) := by
      rw [← hrc]; ring
    have h4 : 6 * a * d * (1 + e) ≤ 6 * a * d * ((1 + 4 * e) * (1 - e) ^ 2) := by
      apply mul_le_mul_of_nonneg_left (one_add_le_poly he0 he1); positivity
    nlinarith

/-- Drift and expected absolute change of a normalized codegree, in terms of `A`. -/
theorem real_codeg {Y A a r e : ℝ} (hY0 : 0 ≤ Y) (hYa : Y ≤ (1 + e) * a) (ha : 0 < a)
    (he0 : 0 ≤ e) (he1 : e ≤ 1 / 10) (hr0 : 0 ≤ r) (hre : r ≤ e)
    (hA1 : 2 * r * Y * (1 - 4 * e) ≤ A) (hA2 : A ≤ 2 * r * Y * (1 + 4 * e)) :
    |(Y - A) / (a * (1 - r) ^ 2) - Y / a| ≤ 15 * r * e ∧
      A / (a * (1 - r) ^ 2) + Y * (1 / (a * (1 - r) ^ 2) - 1 / a) ≤ 8 * r := by
  have hρ : 9 / 10 ≤ 1 - r := by linarith
  have hρ2 : 81 / 100 ≤ (1 - r) ^ 2 := by nlinarith
  have hpos : 0 < a * (1 - r) ^ 2 := by positivity
  constructor
  · have heq : (Y - A) / (a * (1 - r) ^ 2) - Y / a =
        (-(Y * r ^ 2) - (A - 2 * r * Y)) / (a * (1 - r) ^ 2) := by
      field_simp; ring
    rw [heq, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have h1 : |A - 2 * r * Y| ≤ 8 * r * e * Y := by
      rw [abs_le]; constructor <;> nlinarith
    have h2 : |(-(Y * r ^ 2) - (A - 2 * r * Y))| ≤ 9 * r * e * Y := by
      calc _ ≤ |Y * r ^ 2| + |A - 2 * r * Y| := by
              rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg, abs_neg])
        _ ≤ r * e * Y + 8 * r * e * Y := by
              gcongr
              rw [abs_of_nonneg (by positivity)]
              nlinarith [mul_le_mul_of_nonneg_left hre (mul_nonneg hY0 hr0)]
        _ = 9 * r * e * Y := by ring
    refine h2.trans ?_
    have : 9 * r * e * Y ≤ 9 * r * e * ((1 + e) * a) := by gcongr
    have h3 : 9 * r * e * ((1 + e) * a) ≤ 15 * r * e * (a * (81 / 100)) := by
      have : 0 ≤ r * e * a := by positivity
      nlinarith
    have h4 : 15 * r * e * (a * (81 / 100)) ≤ 15 * r * e * (a * (1 - r) ^ 2) := by gcongr
    linarith
  · have heq : A / (a * (1 - r) ^ 2) + Y * (1 / (a * (1 - r) ^ 2) - 1 / a) =
        (A + Y * (2 * r - r ^ 2)) / (a * (1 - r) ^ 2) := by field_simp; ring
    rw [heq, div_le_iff₀ hpos]
    have h1 : A + Y * (2 * r - r ^ 2) ≤ 2 * r * Y * (1 + 4 * e) + 2 * r * Y := by nlinarith
    have h2 : 2 * r * Y * (1 + 4 * e) + 2 * r * Y ≤
        2 * r * ((1 + e) * a) * (14 / 10) + 2 * r * ((1 + e) * a) := by
      have hrY : 0 ≤ r * Y := mul_nonneg hr0 hY0
      have h5 : r * Y * (4 * e) ≤ r * Y * (4 / 10) := by gcongr; linarith
      have h6 : r * Y ≤ r * ((1 + e) * a) := mul_le_mul_of_nonneg_left hYa hr0
      nlinarith
    have h3 : 2 * r * ((1 + e) * a) * (14 / 10) + 2 * r * ((1 + e) * a) ≤
        8 * r * (a * (81 / 100)) := by
      have : 0 ≤ r * a := by positivity
      nlinarith
    have h4 : 8 * r * (a * (81 / 100)) ≤ 8 * r * (a * (1 - r) ^ 2) := by gcongr
    linarith

/-- Drift and expected absolute change of a normalized degree, in terms of `A`. -/
theorem real_deg {d A b r e : ℝ} (hd0 : 0 ≤ d) (hdb : d ≤ (1 + e) * b) (hb : 0 < b)
    (he0 : 0 ≤ e) (he1 : e ≤ 1 / 10) (hr0 : 0 ≤ r) (hre : r ≤ e)
    (hA1 : r * d * (1 - 4 * e) ≤ A) (hA2 : A ≤ r * d * (1 + 4 * e)) :
    |(d - A) / (b * (1 - r)) - d / b| ≤ 15 * r * e ∧
      A / (b * (1 - r)) + d * (1 / (b * (1 - r)) - 1 / b) ≤ 8 * r := by
  have hρ : 9 / 10 ≤ 1 - r := by linarith
  have hpos : 0 < b * (1 - r) := by positivity
  constructor
  · have heq : (d - A) / (b * (1 - r)) - d / b = (r * d - A) / (b * (1 - r)) := by
      field_simp; ring
    rw [heq, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have h1 : |r * d - A| ≤ 4 * r * e * d := by
      rw [abs_le]; constructor <;> nlinarith
    refine h1.trans ?_
    have : 4 * r * e * d ≤ 4 * r * e * ((1 + e) * b) := by gcongr
    have h3 : 4 * r * e * ((1 + e) * b) ≤ 15 * r * e * (b * (9 / 10)) := by
      have : 0 ≤ r * e * b := by positivity
      nlinarith
    have h4 : 15 * r * e * (b * (9 / 10)) ≤ 15 * r * e * (b * (1 - r)) := by gcongr
    linarith
  · have heq : A / (b * (1 - r)) + d * (1 / (b * (1 - r)) - 1 / b) =
        (A + d * r) / (b * (1 - r)) := by field_simp; ring
    rw [heq, div_le_iff₀ hpos]
    have h2 : A + d * r ≤ r * ((1 + e) * b) * (14 / 10) + r * ((1 + e) * b) := by
      have hrY : 0 ≤ r * d := mul_nonneg hr0 hd0
      have h5 : r * d * (4 * e) ≤ r * d * (4 / 10) := by gcongr; linarith
      have h6 : r * d ≤ r * ((1 + e) * b) := mul_le_mul_of_nonneg_left hdb hr0
      nlinarith
    have h3 : r * ((1 + e) * b) * (14 / 10) + r * ((1 + e) * b) ≤ 8 * r * (b * (9 / 10)) := by
      have : 0 ≤ r * b := by positivity
      nlinarith
    have h4 : 8 * r * (b * (9 / 10)) ≤ 8 * r * (b * (1 - r)) := by gcongr
    linarith

/-! ## Graphs near the trajectory -/

/-- `G` is near the trajectory at density `q` with relative error `e`: all degrees are
`(1 ± e) q n` and all codegrees of distinct vertices are `(1 ± e) q² n`. -/
def Near (G : SimpleGraph (Fin n)) (q e : ℝ) : Prop :=
  (∀ v, |(deg G v : ℝ) - q * n| ≤ e * (q * n)) ∧
    ∀ u v, u ≠ v → |(codeg G u v : ℝ) - q ^ 2 * n| ≤ e * (q ^ 2 * n)

theorem Near.deg_ge {G : SimpleGraph (Fin n)} {q e : ℝ} (h : Near G q e) (v : Fin n) :
    (1 - e) * (q * n) ≤ deg G v := by
  have := (abs_le.1 (h.1 v)).1; linarith

theorem Near.deg_le {G : SimpleGraph (Fin n)} {q e : ℝ} (h : Near G q e) (v : Fin n) :
    (deg G v : ℝ) ≤ (1 + e) * (q * n) := by
  have := (abs_le.1 (h.1 v)).2; linarith

theorem Near.codeg_ge {G : SimpleGraph (Fin n)} {q e : ℝ} (h : Near G q e) {u v : Fin n}
    (huv : u ≠ v) : (1 - e) * (q ^ 2 * n) ≤ codeg G u v := by
  have := (abs_le.1 (h.2 u v huv)).1; linarith

theorem Near.codeg_le {G : SimpleGraph (Fin n)} {q e : ℝ} (h : Near G q e) {u v : Fin n}
    (huv : u ≠ v) : (codeg G u v : ℝ) ≤ (1 + e) * (q ^ 2 * n) := by
  have := (abs_le.1 (h.2 u v huv)).2; linarith

open Classical in
/-- `W_v = ∑_{w ~ v} codeg G v w = 2 · #(triangles at v)`. -/
noncomputable def nbrCodegSum (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  ∑ w, if G.Adj v w then codeg G v w else 0

theorem nbrCodegSum_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    (nbrCodegSum G v : ℝ) = ∑ w ∈ univ.filter (fun w => G.Adj v w), (codeg G v w : ℝ) := by
  simp only [nbrCodegSum, sum_filter]; push_cast
  refine sum_congr rfl fun w _ => ?_
  split_ifs <;> simp

theorem nbrCodegSum_bounds {G : SimpleGraph (Fin n)} {q e : ℝ} (h : Near G q e) (v : Fin n) :
    (1 - e) * (q ^ 2 * n) * deg G v ≤ nbrCodegSum G v ∧
      (nbrCodegSum G v : ℝ) ≤ (1 + e) * (q ^ 2 * n) * deg G v := by
  classical
  rw [nbrCodegSum_eq, deg_def]
  constructor
  · have := card_nsmul_le_sum (univ.filter (fun w => G.Adj v w)) (fun w => (codeg G v w : ℝ))
      ((1 - e) * (q ^ 2 * n)) (fun w hw => h.codeg_ge (G.ne_of_adj (mem_filter.1 hw).2))
    rw [nsmul_eq_mul] at this; linarith
  · have := sum_le_card_nsmul (univ.filter (fun w => G.Adj v w)) (fun w => (codeg G v w : ℝ))
      ((1 + e) * (q ^ 2 * n)) (fun w hw => h.codeg_le (G.ne_of_adj (mem_filter.1 hw).2))
    rw [nsmul_eq_mul] at this; linarith

theorem six_mul_card_triangles_real (G : SimpleGraph (Fin n)) :
    6 * ((triangles G).card : ℝ) = ∑ v, (nbrCodegSum G v : ℝ) := by
  have := six_mul_card_triangles G
  unfold nbrCodegSum
  exact_mod_cast this

/-- `6 T = (1 ± e)² q³ n³` for a graph near the trajectory. -/
theorem six_mul_card_triangles_bounds {G : SimpleGraph (Fin n)} {q e : ℝ} (h : Near G q e)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    q ^ 3 * n ^ 3 * (1 - e) ^ 2 ≤ 6 * ((triangles G).card : ℝ) ∧
      6 * ((triangles G).card : ℝ) ≤ q ^ 3 * n ^ 3 * (1 + e) ^ 2 := by
  rw [six_mul_card_triangles_real]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · calc q ^ 3 * n ^ 3 * (1 - e) ^ 2 =
          ∑ _v : Fin n, (1 - e) * (q ^ 2 * n) * ((1 - e) * (q * n)) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ v, (nbrCodegSum G v : ℝ) := by
          refine sum_le_sum fun v _ => ?_
          refine le_trans ?_ (nbrCodegSum_bounds h v).1
          apply mul_le_mul_of_nonneg_left (h.deg_ge v)
          have : 0 ≤ 1 - e := by linarith
          positivity
  · calc ∑ v, (nbrCodegSum G v : ℝ) ≤
          ∑ _v : Fin n, (1 + e) * (q ^ 2 * n) * ((1 + e) * (q * n)) := by
          refine sum_le_sum fun v _ => ?_
          refine le_trans (nbrCodegSum_bounds h v).2 ?_
          apply mul_le_mul_of_nonneg_left (h.deg_le v)
          positivity
      _ = q ^ 3 * n ^ 3 * (1 + e) ^ 2 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- `S = ∑_t |lost G t u v| = Y · 2 q² n (1 ± e) - O(Y)`. -/
theorem lostSum_bounds {G : SimpleGraph (Fin n)} {q e : ℝ} (h : Near G q e) {u v : Fin n}
    (huv : u ≠ v) :
    (codeg G u v : ℝ) * (2 * (1 - e) * (q ^ 2 * n) - 1) ≤
        ∑ t ∈ triangles G, ((lost G t u v).card : ℝ) ∧
      ∑ t ∈ triangles G, ((lost G t u v).card : ℝ) ≤
        2 * (codeg G u v : ℝ) * (1 + e) * (q ^ 2 * n) := by
  classical
  have hS : ∑ t ∈ triangles G, ((lost G t u v).card : ℝ) =
      ∑ x ∈ univ.filter (fun x => G.Adj u x ∧ G.Adj v x), (hit G u v x : ℝ) := by
    have := sum_card_lost G u v
    exact_mod_cast this
  rw [hS, codeg_def]
  constructor
  · have := card_nsmul_le_sum (univ.filter (fun x => G.Adj u x ∧ G.Adj v x))
      (fun x => (hit G u v x : ℝ)) (2 * (1 - e) * (q ^ 2 * n) - 1) (fun x hx => by
        obtain ⟨hux, hvx⟩ := (mem_filter.1 hx).2
        have h1 := le_hit_add_one G huv hux hvx
        have h1' : (codeg G u x : ℝ) + codeg G v x ≤ hit G u v x + 1 := by exact_mod_cast h1
        have := h.codeg_ge (G.ne_of_adj hux)
        have := h.codeg_ge (G.ne_of_adj hvx)
        linarith)
    rw [nsmul_eq_mul] at this; linarith
  · have := sum_le_card_nsmul (univ.filter (fun x => G.Adj u x ∧ G.Adj v x))
      (fun x => (hit G u v x : ℝ)) (2 * (1 + e) * (q ^ 2 * n)) (fun x hx => by
        obtain ⟨hux, hvx⟩ := (mem_filter.1 hx).2
        have h1 := hit_le G hux hvx
        have h1' : (hit G u v x : ℝ) ≤ codeg G u x + codeg G v x := by exact_mod_cast h1
        have := h.codeg_le (G.ne_of_adj hux)
        have := h.codeg_le (G.ne_of_adj hvx)
        linarith)
    rw [nsmul_eq_mul] at this; linarith

/-! ## Expected one-step changes -/

theorem sum_unif_const (c : ℝ) : ∑ _a : Fin (L n), (1 / (L n : ℝ)) * c = c := by
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (0 : ℝ) < L n := by exact_mod_cast L_pos n
  field_simp

theorem expect_codeg {G : SimpleGraph (Fin n)} (hT : 0 < (triangles G).card) (u v : Fin n) :
    ∑ a, (1 / (L n : ℝ)) * (codeg (leave G {sel G a}) u v : ℝ) =
      codeg G u v - (∑ t ∈ triangles G, ((lost G t u v).card : ℝ)) / (triangles G).card := by
  rw [sum_sel_eq hT (fun t => (codeg (leave G {t}) u v : ℝ))]
  simp_rw [codeg_leave]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have : (0 : ℝ) < (triangles G).card := by exact_mod_cast hT
  field_simp

theorem expect_deg {G : SimpleGraph (Fin n)} (hT : 0 < (triangles G).card) (v : Fin n) :
    ∑ a, (1 / (L n : ℝ)) * (deg (leave G {sel G a}) v : ℝ) =
      deg G v - (nbrCodegSum G v : ℝ) / (triangles G).card := by
  rw [sum_sel_eq hT (fun t => (deg (leave G {t}) v : ℝ))]
  rw [sum_congr rfl (fun t ht => deg_leave ht v)]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have h2 : ∑ t ∈ triangles G, ((if v ∈ t then 2 else 0 : ℕ) : ℝ) = nbrCodegSum G v := by
    unfold nbrCodegSum
    exact_mod_cast two_mul_triangles_at G v
  have h3 : ∑ t ∈ triangles G, (if v ∈ t then (2 : ℝ) else 0) =
      ∑ t ∈ triangles G, ((if v ∈ t then 2 else 0 : ℕ) : ℝ) := by
    refine sum_congr rfl fun t _ => ?_; split_ifs <;> simp
  rw [h3, h2]
  have : (0 : ℝ) < (triangles G).card := by exact_mod_cast hT
  field_simp

/-! ## The drift lemmas -/

/-- Hypotheses on the parameters used in the drift lemmas. -/
structure DriftParams (n : ℕ) (q e : ℝ) : Prop where
  n_pos : 0 < n
  q_pos : 0 < q
  e_nonneg : 0 ≤ e
  e_le : e ≤ 1 / 10
  r_le : 6 / ((n : ℝ) ^ 2 * q) ≤ e
  one_le : 1 ≤ e * (q ^ 2 * n)

theorem triangles_pos {G : SimpleGraph (Fin n)} {q e : ℝ} (h : Near G q e)
    (hp : DriftParams n q e) : 0 < (triangles G).card := by
  have hb := (six_mul_card_triangles_bounds h hp.e_nonneg (by linarith [hp.e_le])).1
  have hn : (0 : ℝ) < n := by exact_mod_cast hp.n_pos
  have : 0 < q ^ 3 * n ^ 3 * (1 - e) ^ 2 := by
    have : 0 < 1 - e := by linarith [hp.e_le]
    have := hp.q_pos
    positivity
  have : (0 : ℝ) < (triangles G).card := by linarith
  exact_mod_cast this

theorem q_sub_eq {q : ℝ} (hq : 0 < q) (n : ℝ) (hn : 0 < n) :
    q - 6 / n ^ 2 = q * (1 - 6 / (n ^ 2 * q)) := by
  field_simp

/-- **Drift of a normalized codegree.**  For a graph near the trajectory, after one step of the
process the normalized codegree `codeg / (q² n)` (with `q` replaced by `q' = q - 6/n²`) changes
in expectation by at most `15 r e`, and its expected absolute change is at most `8 r`, where
`r = 6 / (n² q)`. -/
theorem drift_codeg {G : SimpleGraph (Fin n)} {q e : ℝ} (h : Near G q e)
    (hp : DriftParams n q e) {u v : Fin n} (huv : u ≠ v) :
    |∑ a, (1 / (L n : ℝ)) * ((codeg (leave G {sel G a}) u v : ℝ) / ((q - 6 / (n : ℝ) ^ 2) ^ 2 * n)
        - (codeg G u v : ℝ) / (q ^ 2 * n))| ≤ 15 * (6 / ((n : ℝ) ^ 2 * q)) * e ∧
      ∑ a, (1 / (L n : ℝ)) * |(codeg (leave G {sel G a}) u v : ℝ) / ((q - 6 / (n : ℝ) ^ 2) ^ 2 * n)
        - (codeg G u v : ℝ) / (q ^ 2 * n)| ≤ 8 * (6 / ((n : ℝ) ^ 2 * q)) := by
  have hT := triangles_pos h hp
  have hn : (0 : ℝ) < n := by exact_mod_cast hp.n_pos
  have hq := hp.q_pos
  set r := 6 / ((n : ℝ) ^ 2 * q) with hr
  set a := q ^ 2 * (n : ℝ) with ha
  have ha0 : 0 < a := by positivity
  have hr0 : 0 ≤ r := by positivity
  have hq' : (q - 6 / (n : ℝ) ^ 2) ^ 2 * n = a * (1 - r) ^ 2 := by
    rw [q_sub_eq hq _ hn, ha, hr]; ring
  rw [hq']
  set Y := (codeg G u v : ℝ) with hY
  set S := ∑ t ∈ triangles G, ((lost G t u v).card : ℝ) with hS
  set T := ((triangles G).card : ℝ) with hTdef
  have hTpos : 0 < T := by rw [hTdef]; exact_mod_cast hT
  have hTb := six_mul_card_triangles_bounds h hp.e_nonneg (by linarith [hp.e_le])
  have hSb := lostSum_bounds h huv
  have hc : (0 : ℝ) < q ^ 3 * n ^ 3 := by positivity
  have hrc : 2 * r * (q ^ 3 * n ^ 3) = 12 * a := by rw [hr, ha]; field_simp; ring
  have hA := A_codeg_bounds (Y := Y) (S := S) (T6 := 6 * T) (Nat.cast_nonneg _) ha0 hc
    hp.e_nonneg hp.e_le hp.one_le hrc hSb.1 (by linarith [hSb.2]) hTb.1 hTb.2
  have hA' : 6 * S / (6 * T) = S / T := by field_simp
  rw [hA'] at hA
  have hYa : Y ≤ (1 + e) * a := h.codeg_le huv
  have key := real_codeg (Y := Y) (A := S / T) (Nat.cast_nonneg _) hYa ha0 hp.e_nonneg hp.e_le
    hr0 hp.r_le hA.1 hA.2
  have hE := expect_codeg hT u v
  rw [← hY, ← hS, ← hTdef] at hE
  constructor
  · have : ∑ a_1 : Fin (L n), 1 / (L n : ℝ) *
        ((codeg (leave G {sel G a_1}) u v : ℝ) / (a * (1 - r) ^ 2) - Y / a) =
        (Y - S / T) / (a * (1 - r) ^ 2) - Y / a := by
      simp_rw [mul_sub, sum_sub_distrib, sum_unif_const]
      rw [← hE, sum_div]
      congr 1; refine sum_congr rfl fun _ _ => by ring
    rw [this]; exact key.1
  · have hpt : ∀ b : Fin (L n), |(codeg (leave G {sel G b}) u v : ℝ) / (a * (1 - r) ^ 2) - Y / a|
        ≤ (Y - codeg (leave G {sel G b}) u v) / (a * (1 - r) ^ 2) +
          Y * (1 / (a * (1 - r) ^ 2) - 1 / a) := by
      intro b
      have hle : (codeg (leave G {sel G b}) u v : ℝ) ≤ Y := by
        have := codeg_leave G (sel G b) u v
        have : (0 : ℝ) ≤ (lost G (sel G b) u v).card := Nat.cast_nonneg _
        rw [hY]; linarith
      have hpos : 0 < a * (1 - r) ^ 2 := by
        have : 9 / 10 ≤ 1 - r := by linarith [hp.r_le, hp.e_le]
        positivity
      have hinv : 1 / a ≤ 1 / (a * (1 - r) ^ 2) := by
        apply one_div_le_one_div_of_le hpos
        have : (1 - r) ^ 2 ≤ 1 := by
          have : 9 / 10 ≤ 1 - r := by linarith [hp.r_le, hp.e_le]
          nlinarith
        nlinarith
      have hY0 : 0 ≤ Y := Nat.cast_nonneg _
      have hx0 : (0 : ℝ) ≤ codeg (leave G {sel G b}) u v := Nat.cast_nonneg _
      rw [abs_le]; constructor
      · have : (codeg (leave G {sel G b}) u v : ℝ) / (a * (1 - r) ^ 2) - Y / a =
            -((Y - codeg (leave G {sel G b}) u v) / (a * (1 - r) ^ 2)) +
              Y * (1 / (a * (1 - r) ^ 2) - 1 / a) := by ring
        rw [this]
        have : 0 ≤ Y * (1 / (a * (1 - r) ^ 2) - 1 / a) := mul_nonneg hY0 (by linarith)
        have : 0 ≤ (Y - codeg (leave G {sel G b}) u v) / (a * (1 - r) ^ 2) :=
          div_nonneg (by linarith) hpos.le
        linarith
      · have : (codeg (leave G {sel G b}) u v : ℝ) / (a * (1 - r) ^ 2) - Y / a =
            -((Y - codeg (leave G {sel G b}) u v) / (a * (1 - r) ^ 2)) +
              Y * (1 / (a * (1 - r) ^ 2) - 1 / a) := by ring
        rw [this]
        have : 0 ≤ (Y - codeg (leave G {sel G b}) u v) / (a * (1 - r) ^ 2) :=
          div_nonneg (by linarith) hpos.le
        linarith
    calc _ ≤ ∑ b : Fin (L n), 1 / (L n : ℝ) * ((Y - codeg (leave G {sel G b}) u v) /
          (a * (1 - r) ^ 2) + Y * (1 / (a * (1 - r) ^ 2) - 1 / a)) := by
          refine sum_le_sum fun b _ => ?_
          exact mul_le_mul_of_nonneg_left (hpt b) (by positivity)
      _ = S / T / (a * (1 - r) ^ 2) + Y * (1 / (a * (1 - r) ^ 2) - 1 / a) := by
          simp_rw [mul_add, sum_add_distrib, sum_unif_const]
          congr 1
          have : ∑ b : Fin (L n), 1 / (L n : ℝ) * ((Y - codeg (leave G {sel G b}) u v) /
              (a * (1 - r) ^ 2)) = (Y - ∑ b : Fin (L n), 1 / (L n : ℝ) *
                (codeg (leave G {sel G b}) u v : ℝ)) / (a * (1 - r) ^ 2) := by
            simp_rw [mul_div_assoc', ← sum_div, mul_sub, sum_sub_distrib, sum_unif_const]
          rw [this, hE]; ring
      _ ≤ 8 * r := key.2

/-- **Drift of a normalized degree.**  For a graph near the trajectory, after one step of the
process the normalized degree `deg / (q n)` (with `q` replaced by `q' = q - 6/n²`) changes in
expectation by at most `15 r e`, and its expected absolute change is at most `8 r`, where
`r = 6 / (n² q)`. -/
theorem drift_deg {G : SimpleGraph (Fin n)} {q e : ℝ} (h : Near G q e)
    (hp : DriftParams n q e) (v : Fin n) :
    |∑ a, (1 / (L n : ℝ)) * ((deg (leave G {sel G a}) v : ℝ) / ((q - 6 / (n : ℝ) ^ 2) * n)
        - (deg G v : ℝ) / (q * n))| ≤ 15 * (6 / ((n : ℝ) ^ 2 * q)) * e ∧
      ∑ a, (1 / (L n : ℝ)) * |(deg (leave G {sel G a}) v : ℝ) / ((q - 6 / (n : ℝ) ^ 2) * n)
        - (deg G v : ℝ) / (q * n)| ≤ 8 * (6 / ((n : ℝ) ^ 2 * q)) := by
  have hT := triangles_pos h hp
  have hn : (0 : ℝ) < n := by exact_mod_cast hp.n_pos
  have hq := hp.q_pos
  set r := 6 / ((n : ℝ) ^ 2 * q) with hr
  set b := q * (n : ℝ) with hb
  have hb0 : 0 < b := by positivity
  have ha0 : 0 < q ^ 2 * (n : ℝ) := by positivity
  have hr0 : 0 ≤ r := by positivity
  have hq' : (q - 6 / (n : ℝ) ^ 2) * n = b * (1 - r) := by
    rw [q_sub_eq hq _ hn, hb, hr]; ring
  rw [hq']
  set Y := (deg G v : ℝ) with hY
  set W := (nbrCodegSum G v : ℝ) with hW
  set T := ((triangles G).card : ℝ) with hTdef
  have hTpos : 0 < T := by rw [hTdef]; exact_mod_cast hT
  have hTb := six_mul_card_triangles_bounds h hp.e_nonneg (by linarith [hp.e_le])
  have hWb := nbrCodegSum_bounds h v
  have hc : (0 : ℝ) < q ^ 3 * n ^ 3 := by positivity
  have hrc : r * (q ^ 3 * n ^ 3) = 6 * (q ^ 2 * n) := by rw [hr]; field_simp
  have hA := A_deg_bounds (d := Y) (W := W) (T6 := 6 * T) (Nat.cast_nonneg _) ha0 hc
    hp.e_nonneg hp.e_le hrc hWb.1 hWb.2 hTb.1 hTb.2
  have hA' : 6 * W / (6 * T) = W / T := by field_simp
  rw [hA'] at hA
  have hYb : Y ≤ (1 + e) * b := h.deg_le v
  have key := real_deg (d := Y) (A := W / T) (Nat.cast_nonneg _) hYb hb0 hp.e_nonneg hp.e_le
    hr0 hp.r_le hA.1 hA.2
  have hE := expect_deg hT v
  rw [← hY, ← hW, ← hTdef] at hE
  constructor
  · have : ∑ a_1 : Fin (L n), 1 / (L n : ℝ) *
        ((deg (leave G {sel G a_1}) v : ℝ) / (b * (1 - r)) - Y / b) =
        (Y - W / T) / (b * (1 - r)) - Y / b := by
      simp_rw [mul_sub, sum_sub_distrib, sum_unif_const]
      rw [← hE, sum_div]
      congr 1; refine sum_congr rfl fun _ _ => by ring
    rw [this]; exact key.1
  · have hpt : ∀ c : Fin (L n), |(deg (leave G {sel G c}) v : ℝ) / (b * (1 - r)) - Y / b|
        ≤ (Y - deg (leave G {sel G c}) v) / (b * (1 - r)) +
          Y * (1 / (b * (1 - r)) - 1 / b) := by
      intro c
      have hle : (deg (leave G {sel G c}) v : ℝ) ≤ Y := by
        have := deg_leave_eq G (sel G c) v
        have : (0 : ℝ) ≤ (lostNbr G (sel G c) v).card := Nat.cast_nonneg _
        rw [hY]; linarith
      have hρ : 9 / 10 ≤ 1 - r := by linarith [hp.r_le, hp.e_le]
      have hpos : 0 < b * (1 - r) := by positivity
      have hinv : 1 / b ≤ 1 / (b * (1 - r)) := by
        apply one_div_le_one_div_of_le hpos
        nlinarith
      have hY0 : 0 ≤ Y := Nat.cast_nonneg _
      have hx0 : (0 : ℝ) ≤ deg (leave G {sel G c}) v := Nat.cast_nonneg _
      have heq : (deg (leave G {sel G c}) v : ℝ) / (b * (1 - r)) - Y / b =
          -((Y - deg (leave G {sel G c}) v) / (b * (1 - r))) +
            Y * (1 / (b * (1 - r)) - 1 / b) := by ring
      rw [abs_le, heq]
      have : 0 ≤ Y * (1 / (b * (1 - r)) - 1 / b) := mul_nonneg hY0 (by linarith)
      have : 0 ≤ (Y - deg (leave G {sel G c}) v) / (b * (1 - r)) :=
        div_nonneg (by linarith) hpos.le
      constructor <;> linarith
    calc _ ≤ ∑ c : Fin (L n), 1 / (L n : ℝ) * ((Y - deg (leave G {sel G c}) v) /
          (b * (1 - r)) + Y * (1 / (b * (1 - r)) - 1 / b)) := by
          refine sum_le_sum fun c _ => ?_
          exact mul_le_mul_of_nonneg_left (hpt c) (by positivity)
      _ = W / T / (b * (1 - r)) + Y * (1 / (b * (1 - r)) - 1 / b) := by
          simp_rw [mul_add, sum_add_distrib, sum_unif_const]
          congr 1
          have : ∑ c : Fin (L n), 1 / (L n : ℝ) * ((Y - deg (leave G {sel G c}) v) /
              (b * (1 - r))) = (Y - ∑ c : Fin (L n), 1 / (L n : ℝ) *
                (deg (leave G {sel G c}) v : ℝ)) / (b * (1 - r)) := by
            simp_rw [mul_div_assoc', ← sum_div, mul_sub, sum_sub_distrib, sum_unif_const]
          rw [this, hE]; ring
      _ ≤ 8 * r := key.2

end Removal

end Keevash
