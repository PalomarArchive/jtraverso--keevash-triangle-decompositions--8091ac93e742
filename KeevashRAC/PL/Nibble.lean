/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.PL.TriangleHypergraph
public import PseudorandomLib.Theorem12

/-! # Keevash, *Counting Steiner triple systems*, Theorem 2.7 (nibble)

**Theorem 2.7.** There are `b₀ > 0` and `n₀` such that if `n > n₀`, `n^{-1/1000} < b < b₀`
and `G` is a `b`-typical graph on `n` vertices with `d(G) > b`, then there is a set `N` of
edge-disjoint triangles of `G` such that the leave `G \ ⋃ N` is `b^{1/4}`-bounded.

(The paper states the range `n^{-0.1} < b`; the formal statement uses `n^{-1/1000} < b`, which
is the range needed for the application.)

Proof: apply Theorem 1.2 of Ehard–Glock–Joos (`theorem_1_2`, with `δ = 1/2`, `r = 3`, so
`ε = 1/900`) to the triangle hypergraph `triHyper G` (vertices: 2-subsets; edges: triangles of
`G`) with `Δ = (1 + b) d(G)² n`, and one weight function `vtxWeight x` per vertex `x` of `G`.
The matching covers, at every vertex `x`, at least `(1 - Δ^{-ε}) (1 - b)/(1 + b) · deg(x)`
edges at `x`, so the leave has degree at most `(2b + Δ^{-ε}) n < 3 b n < b^{1/4} n` at `x`.
-/

@[expose] public section

namespace Pseudorandom

namespace Keevash

open Finset

/-! ### Numerical lemmas -/

/-- `3 log n ≤ n^κ` for all large `n`. -/
theorem exists_three_log_le_rpow {κ : ℝ} (hκ : 0 < κ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 3 * Real.log n ≤ (n : ℝ) ^ κ := by
  have h := (isLittleO_log_rpow_atTop hκ).bound (show (0 : ℝ) < 1 / 3 by norm_num)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 h
  refine ⟨⌈max X 0⌉₊, fun n hn => ?_⟩
  have hnX : X ≤ (n : ℝ) := (le_max_left X 0).trans ((Nat.ceil_le).1 hn)
  have h1 := hX n hnX
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) κ)]
    at h1
  have := le_abs_self (Real.log n)
  linarith

/-- From `n^{-1/1000} < b`: `1 < b^1000 n`. -/
theorem one_lt_pow_mul_of_rpow_lt {n : ℕ} (hn : 0 < n) {b : ℝ}
    (h : (n : ℝ) ^ (-(1 / 1000 : ℝ)) < b) : 1 < b ^ 1000 * n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ (n : ℝ) ^ (-(1 / 1000 : ℝ)) := Real.rpow_nonneg hn'.le _
  have h1 := pow_lt_pow_left₀ h h0 (show (1000 : ℕ) ≠ 0 by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le] at h1
  norm_num at h1
  rw [Real.rpow_neg_one] at h1
  rw [inv_lt_iff_one_lt_mul₀ hn'] at h1
  linarith

/-- From `n^{-1/1000} < b`: `n^{998/1000} < b² n`. -/
theorem rpow_lt_sq_mul_of_rpow_lt {n : ℕ} (hn : 0 < n) {b : ℝ}
    (h : (n : ℝ) ^ (-(1 / 1000 : ℝ)) < b) : (n : ℝ) ^ (998 / 1000 : ℝ) < b ^ 2 * n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ (n : ℝ) ^ (-(1 / 1000 : ℝ)) := Real.rpow_nonneg hn'.le _
  have h1 := pow_lt_pow_left₀ h h0 (show (2 : ℕ) ≠ 0 by norm_num)
  have e : (n : ℝ) ^ (998 / 1000 : ℝ) = ((n : ℝ) ^ (-(1 / 1000 : ℝ))) ^ 2 * n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
    have e2 : (n : ℝ) ^ ((-(1 / 1000 : ℝ)) * ((2 : ℕ) : ℝ)) * n =
        (n : ℝ) ^ ((-(1 / 1000 : ℝ)) * ((2 : ℕ) : ℝ) + 1) := by
      rw [Real.rpow_add hn', Real.rpow_one]
    rw [e2]; norm_num
  rw [e]
  exact mul_lt_mul_of_pos_right h1 hn'

/-- `3 b < b^{1/4}` for `0 < b < 1/64`. -/
theorem three_mul_lt_rpow_quarter {b : ℝ} (hb0 : 0 < b) (hb : b < 1 / 64) :
    3 * b < b ^ (1 / 4 : ℝ) := by
  set u := b ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hb0 _
  have hu4 : u ^ 4 = b := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]; norm_num
  have hu2 : u < 1 / 2 := by
    by_contra hcon
    push Not at hcon
    have : (1 / 2 : ℝ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hcon 4
    rw [hu4] at this
    norm_num at this
    linarith
  rw [← hu4]
  have : u ^ 3 < 1 / 8 := by
    have := pow_lt_pow_left₀ hu2 hu0.le (show (3 : ℕ) ≠ 0 by norm_num)
    norm_num at this ⊢; linarith
  nlinarith [pow_pos hu0 3]

/-- If `1 < b^900 Δ` then `Δ^{-1/900} < b`. -/
theorem rpow_neg_lt_of_one_lt {Δ b : ℝ} (hΔ : 0 < Δ) (hb0 : 0 < b) (h : 1 < b ^ 900 * Δ) :
    Δ ^ (-(1 / 900 : ℝ)) < b := by
  by_contra hcon
  push Not at hcon
  have h1 := pow_le_pow_left₀ hb0.le hcon 900
  rw [← Real.rpow_natCast (Δ ^ (-(1 / 900 : ℝ))), ← Real.rpow_mul hΔ.le] at h1
  norm_num at h1
  rw [Real.rpow_neg_one] at h1
  have := mul_le_mul_of_nonneg_right h1 hΔ.le
  rw [inv_mul_cancel₀ hΔ.ne'] at this
  linarith

/-- The weight condition of Theorem 1.2: `3 Δ^{3/2} ≤ (1 - b)² d³ n²` for
`Δ = (1 + b) d² n`, `0 < b ≤ 1/64`, `d > 0`, `n ≥ 100`. -/
theorem three_mul_rpow_le {b d n : ℝ} (hb0 : 0 < b) (hb : b ≤ 1 / 64) (hd : 0 < d)
    (hn : 100 ≤ n) :
    3 * ((1 + b) * d ^ 2 * n) ^ (1 + 1 / 2 : ℝ) ≤ (1 - b) ^ 2 * d ^ 3 * n ^ 2 := by
  set Δ := (1 + b) * d ^ 2 * n with hΔ
  have hΔ0 : 0 < Δ := by positivity
  rw [Real.rpow_add hΔ0, Real.rpow_one, ← Real.sqrt_eq_rpow]
  set y := (1 - b) ^ 2 * d * n / (3 * (1 + b)) with hy
  have hy0 : 0 ≤ y := by
    rw [hy]; apply div_nonneg _ (by positivity)
    have : 0 ≤ 1 - b := by linarith
    positivity
  have hsq : Real.sqrt Δ ≤ y := by
    rw [Real.sqrt_le_iff]
    refine ⟨hy0, ?_⟩
    have h1 : (1 + b) ^ 3 ≤ 2 := by
      have : 1 + b ≤ 11 / 10 := by linarith
      have := pow_le_pow_left₀ (by linarith) this 3
      norm_num at this ⊢; linarith
    have h2 : 1 / 2 ≤ (1 - b) ^ 4 := by
      have : 9 / 10 ≤ 1 - b := by linarith
      have := pow_le_pow_left₀ (by norm_num) this 4
      norm_num at this ⊢; linarith
    have key : 9 * (1 + b) ^ 3 ≤ (1 - b) ^ 4 * n := by nlinarith
    rw [hy, hΔ, div_pow, le_div_iff₀ (by positivity)]
    have hdn : 0 < d ^ 2 * n := by positivity
    have := mul_le_mul_of_nonneg_left key hdn.le
    nlinarith
  have hΔ' : 0 ≤ Δ := hΔ0.le
  calc 3 * (Δ * Real.sqrt Δ) ≤ 3 * (Δ * y) := by gcongr
    _ = (1 - b) ^ 2 * d ^ 3 * n ^ 2 := by
      rw [hy, hΔ]; field_simp

/-- The final degree estimate for the leave. -/
theorem leave_deg_estimate {deg S W Δ η b n : ℝ} (hb0 : 0 < b) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hΔ : 0 < Δ) (hdeg0 : 0 ≤ deg) (hdegn : deg ≤ n)
    (hSW : (1 - η) * (W / Δ) ≤ S) (hW : deg * ((1 - b) / (1 + b)) * Δ ≤ W) :
    deg - S ≤ n * (2 * b + η) := by
  have hQ : deg * ((1 - b) / (1 + b)) ≤ W / Δ := by rw [le_div_iff₀ hΔ]; exact hW
  have h1 : (1 - η) * (deg * ((1 - b) / (1 + b))) ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left hQ (by linarith)) hSW
  have h2 : deg - (1 - η) * (deg * ((1 - b) / (1 + b))) ≤ deg * (2 * b + η) := by
    have e : deg - (1 - η) * (deg * ((1 - b) / (1 + b))) =
        deg * ((2 * b + η - η * b) / (1 + b)) := by field_simp; ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hdeg0
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h3 : deg * (2 * b + η) ≤ n * (2 * b + η) :=
    mul_le_mul_of_nonneg_right hdegn (by linarith)
  linarith

/-- The leave degree bound at a vertex, in purely numerical form. -/
theorem leave_final {A S D W Δ η b n q : ℝ} (hsum : A + S = D)
    (hSW : (1 - η) * (W / Δ) ≤ S) (hW : D * ((1 - b) / (1 + b)) * Δ ≤ W)
    (hD0 : 0 ≤ D) (hDn : D ≤ n) (hb0 : 0 < b) (hη0 : 0 ≤ η) (hηb : η < b) (hb1 : b ≤ 1)
    (hΔ : 0 < Δ) (hq : 3 * b < q) (hn : 0 < n) : A < q * n := by
  have h := leave_deg_estimate hb0 hη0 (by linarith) hΔ hD0 hDn hSW hW
  have : n * (2 * b + η) < q * n := by
    have : 2 * b + η < q := by linarith
    nlinarith
  linarith

/-! ### The nibble theorem -/

/-- **Theorem 2.7** (Keevash, *Counting Steiner triple systems*), in the range
`n^{-1/1000} < b < b₀`. -/
theorem keevash_nibble : ∃ b₀ : ℝ, 0 < b₀ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n → ∀ b : ℝ,
    (n : ℝ) ^ (-(1 / 1000 : ℝ)) < b → b < b₀ → ∀ G : SimpleGraph (Fin n), [DecidableRel G.Adj] →
    IsTypical G b → b < density G →
    ∃ N : Finset (Finset (Fin n)), (∀ t ∈ N, t ∈ G.cliqueFinset 3) ∧
      (∀ s ∈ N, ∀ t ∈ N, s ≠ t → (s ∩ t).card ≤ 1) ∧
      IsBounded (leave G N) (b ^ (1 / 4 : ℝ)) := by
  obtain ⟨Δ₀, hΔ₀⟩ := theorem_1_2 (1 / 2) (by norm_num) (by norm_num) 3 (by norm_num)
  have hε : (1 / 2 : ℝ) / (50 * ((3 : ℕ) : ℝ) ^ 2) = 1 / 900 := by norm_num
  simp only [hε] at hΔ₀
  set κ : ℝ := 998 / 1000 * (1 / 900) ^ 2 with hκ
  obtain ⟨N₁, hN₁⟩ := exists_three_log_le_rpow (show 0 < κ by norm_num [hκ])
  refine ⟨1 / (64 + |Δ₀|), by positivity, max N₁ 100, ?_⟩
  intro n hn b hb hbb₀ G _ hTyp hbd
  have hn100 : 100 < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hnN : N₁ ≤ n := (le_max_left _ _).trans hn.le
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnR100 : (100 : ℝ) ≤ n := by exact_mod_cast hn100.le
  have hb0 : 0 < b := lt_of_le_of_lt (Real.rpow_nonneg hnR.le _) hb
  have hb64 : b < 1 / 64 := lt_of_lt_of_le hbb₀
    (one_div_le_one_div_of_le (by norm_num) (by linarith [abs_nonneg Δ₀]))
  have hbΔ₀ : b * (64 + |Δ₀|) < 1 := by
    rwa [lt_div_iff₀ (by positivity)] at hbb₀
  obtain ⟨hTdeg, hTcod⟩ := hTyp
  set d := density G with hd
  have hd0 : 0 < d := hb0.trans hbd
  set Δ : ℝ := (1 + b) * d ^ 2 * n with hΔ
  have hΔ0 : 0 < Δ := by positivity
  -- basic size facts
  have hbn := one_lt_pow_mul_of_rpow_lt hn0 hb
  have hb1 : b ≤ 1 := by linarith
  have hΔb2 : b ^ 2 * n ≤ Δ := by
    rw [hΔ]
    have : b ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hb0.le hbd.le 2
    have : b ^ 2 * n ≤ d ^ 2 * n := mul_le_mul_of_nonneg_right this hnR.le
    nlinarith [pow_pos hd0 2]
  have hpow : ∀ k : ℕ, k ≤ 1000 → b ^ 1000 ≤ b ^ k := fun k hk =>
    pow_le_pow_of_le_one hb0.le hb1 hk
  have hΔb900 : 1 < b ^ 900 * Δ := by
    have : b ^ 1000 * n ≤ b ^ 900 * Δ := by
      calc b ^ 1000 * n ≤ b ^ 902 * n := mul_le_mul_of_nonneg_right (hpow 902 (by norm_num))
              hnR.le
        _ = b ^ 900 * (b ^ 2 * n) := by ring
        _ ≤ b ^ 900 * Δ := mul_le_mul_of_nonneg_left hΔb2 (by positivity)
    linarith
  have hΔb1 : 1 < b * Δ := by
    have : b ^ 1000 * n ≤ b * Δ := by
      calc b ^ 1000 * n ≤ b ^ 3 * n := mul_le_mul_of_nonneg_right (hpow 3 (by norm_num))
              hnR.le
        _ = b * (b ^ 2 * n) := by ring
        _ ≤ b * Δ := mul_le_mul_of_nonneg_left hΔb2 hb0.le
    linarith
  have hΔbig : 64 + |Δ₀| < Δ := by
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_left hcon hb0.le
    linarith
  have hΔΔ₀ : Δ₀ ≤ Δ := by linarith [le_abs_self Δ₀]
  have hΔ1 : 1 ≤ Δ := by linarith [abs_nonneg Δ₀]
  set η : ℝ := Δ ^ (-(1 / 900 : ℝ)) with hη
  have hηb : η < b := rpow_neg_lt_of_one_lt hΔ0 hb0 hΔb900
  have hη0 : 0 ≤ η := Real.rpow_nonneg hΔ0.le _
  -- typicality consequences
  have hcodU : ∀ x y : Fin n, x ≠ y → (commonNbrCount G x y : ℝ) ≤ Δ := by
    intro x y hxy
    have := (abs_le.1 (hTcod x y hxy)).2
    rw [hΔ]; nlinarith
  have hcodL : ∀ x y : Fin n, G.Adj x y → (1 - b) * d ^ 2 * n ≤ (commonNbrCount G x y : ℝ) := by
    intro x y hxy
    have := (abs_le.1 (hTcod x y (G.ne_of_adj hxy))).1
    nlinarith
  have hdegL : ∀ x : Fin n, (1 - b) * d * n ≤ (nbrCount G x : ℝ) := by
    intro x
    have := (abs_le.1 (hTdeg x)).1
    nlinarith
  have hdegU : ∀ x : Fin n, (nbrCount G x : ℝ) ≤ n := by
    intro x
    have : nbrCount G x ≤ n := by
      unfold nbrCount
      exact (card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  have hWH : ∀ x : Fin n, (nbrCount G x : ℝ) * ((1 - b) * d ^ 2 * n) ≤
      weight (vtxWeight x) (triHyper G) := fun x =>
    nbrCount_mul_le_weight G x _ (hcodL x)
  -- size of the hypergraph
  have hcapn : (n : ℝ) ^ 3 ≤ Real.exp (Δ ^ ((1 / 900 : ℝ) ^ 2)) := by
    have h1 := hN₁ n hnN
    have h2 : (n : ℝ) ^ κ ≤ Δ ^ ((1 / 900 : ℝ) ^ 2) := by
      have h3 := rpow_lt_sq_mul_of_rpow_lt hn0 hb
      have h4 : (n : ℝ) ^ (998 / 1000 : ℝ) ≤ Δ := by linarith
      rw [hκ, Real.rpow_mul hnR.le]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hnR.le _) h4 (by norm_num)
    have h5 : (n : ℝ) ^ 3 = Real.exp (3 * Real.log n) := by
      rw [show (3 : ℝ) * Real.log n = ((3 : ℕ) : ℝ) * Real.log n by norm_num,
        Real.exp_nat_mul, Real.exp_log hnR]
    rw [h5]
    exact Real.exp_le_exp.2 (h1.trans h2)
  have hHcard : ((triHyper G).card : ℝ) ≤ Real.exp (Δ ^ ((1 / 900 : ℝ) ^ 2)) := by
    refine le_trans ?_ hcapn
    have : (triHyper G).card ≤ n ^ 3 := by
      unfold triHyper
      refine card_image_le.trans (SimpleGraph.card_cliqueFinset_le.trans ?_)
      rw [Fintype.card_fin]
      exact Nat.choose_le_pow n 3
    exact_mod_cast this
  have hιcard : (Fintype.card (Fin n) : ℝ) ≤ Real.exp (Δ ^ ((1 / 900 : ℝ) ^ 2)) := by
    refine le_trans ?_ hcapn
    rw [Fintype.card_fin]
    exact le_self_pow₀ (by linarith) (by norm_num)
  -- apply Theorem 1.2
  obtain ⟨M, hMH, hM, hW⟩ := hΔ₀ Δ hΔΔ₀ (Finset (Fin n)) (triHyper G) (triHyper_uniform G)
    (fun v => triHyper_degree_le G v Δ hcodU hΔ0.le)
    (fun u v huv => by
      have h1 : (codegree (triHyper G) u v : ℝ) ≤ 1 := by
        exact_mod_cast triHyper_codegree_le_one G u v huv
      exact h1.trans (Real.one_le_rpow hΔ1 (by norm_num)))
    hHcard (Fin n) (fun x => vtxWeight x) (fun x e _ => vtxWeight_nonneg x e) hιcard
  refine ⟨selTriangles G M, selTriangles_subset G M, selTriangles_inter_card G M hM, ?_⟩
  intro x
  -- the weight condition
  have hwc : ∀ e ∈ triHyper G, vtxWeight x e * Δ ^ (1 + 1 / 2 : ℝ) ≤
      weight (vtxWeight x) (triHyper G) := by
    intro e he
    have h1 := three_mul_rpow_le hb0 hb64.le hd0 hnR100
    have h2 : (1 - b) ^ 2 * d ^ 3 * n ^ 2 ≤ (nbrCount G x : ℝ) * ((1 - b) * d ^ 2 * n) := by
      have := mul_le_mul_of_nonneg_right (hdegL x)
        (show 0 ≤ (1 - b) * d ^ 2 * n by have : 0 ≤ 1 - b := by linarith
                                         positivity)
      nlinarith
    have h3 : vtxWeight x e * Δ ^ (1 + 1 / 2 : ℝ) ≤ 3 * Δ ^ (1 + 1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right (vtxWeight_le_three G x he) (Real.rpow_nonneg hΔ0.le _)
    linarith [hWH x]
  have hx := hW x hwc
  have hSW : (1 - η) * (weight (vtxWeight x) (triHyper G) / Δ) ≤
      ((coveredNbrs G (selTriangles G M) x).card : ℝ) := by
    have h1 := (abs_le.1 hx).1
    have h2 := weight_matching_le G M hMH hM x
    rw [← hη] at h1
    nlinarith
  have hWx : (nbrCount G x : ℝ) * ((1 - b) / (1 + b)) * Δ ≤ weight (vtxWeight x) (triHyper G) := by
    have e : (nbrCount G x : ℝ) * ((1 - b) / (1 + b)) * Δ =
        (nbrCount G x : ℝ) * ((1 - b) * d ^ 2 * n) := by
      rw [hΔ]; field_simp
    rw [e]; exact hWH x
  have hsum : (nbrCount (leave G (selTriangles G M)) x : ℝ) +
      ((coveredNbrs G (selTriangles G M) x).card : ℝ) = nbrCount G x := by
    exact_mod_cast nbrCount_leave_add G (selTriangles G M) x
  exact leave_final hsum hSW hWx (Nat.cast_nonneg _) (hdegU x) hb0 hη0 hηb hb1 hΔ0
    (three_mul_lt_rpow_quarter hb0 hb64) hnR

end Keevash

end Pseudorandom
