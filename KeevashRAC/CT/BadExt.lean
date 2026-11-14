/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.TemplateDefs

/-!
# Good sets and their bad extensions (Keevash, *Counting designs*, end of §4)

For the `c`-typical version of Theorem 2.1 the paper calls a set `S` with `|S| ≤ 16` *good* if
`|⋂_{x ∈ S} G(x)| = (1 ± |S| c') d(G)^{|S|} n`. Here we show, by a second-moment count using only
the degrees and codegrees of `G`, that a good set `S` has few bad one-vertex extensions:

* `card_bad_insert_le`: if `G` is `(c, 2)`-typical and `S` is `c'`-good with `|S| c' ≤ 1`, then
  `#{y : S ∪ {y} not c'-good} ≤ 16 c n / c'^2 + 4 / (c'^2 d^{|S|+1})`.

(The paper deduces this from Szemerédi regularity; the direct count avoids it.)
-/

@[expose] public section

namespace KeevashRAC

namespace CT

open Finset Pseudorandom.Keevash

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

noncomputable instance (c : ℝ) (S : Finset (Fin n)) : Decidable (GoodSet G c S) := by
  unfold GoodSet; infer_instance

theorem isCHTypical_iff_goodSet (c : ℝ) (h : ℕ) :
    IsCHTypical G c h ↔ ∀ S : Finset (Fin n), S.card ≤ h → GoodSet G c S := Iff.rfl

theorem commonNbhd_insert (y : Fin n) (S : Finset (Fin n)) :
    commonNbhd G (insert y S) = (commonNbhd G S).filter (fun w => G.Adj y w) := by
  ext w
  simp only [commonNbhd, mem_filter, mem_univ, true_and, forall_mem_insert]
  tauto

theorem card_commonNbhd_singleton_eq (w : Fin n) :
    (commonNbhd G {w}).card = (univ.filter (fun y => G.Adj y w)).card := by
  congr 1
  ext y
  simp [commonNbhd, G.adj_comm]

theorem card_commonNbhd_pair_eq (w w' : Fin n) :
    (commonNbhd G {w, w'}).card = (univ.filter (fun y => G.Adj y w ∧ G.Adj y w')).card := by
  congr 1
  ext y
  simp [commonNbhd, G.adj_comm]

/-- First moment: `∑_y |T ∩ G(y)| = ∑_{w ∈ T} deg w`. -/
theorem sum_card_filter_adj (T : Finset (Fin n)) :
    ∑ y : Fin n, ((T.filter (fun w => G.Adj y w)).card : ℝ) =
      ∑ w ∈ T, ((commonNbhd G {w}).card : ℝ) := by
  simp_rw [card_commonNbhd_singleton_eq, Finset.natCast_card_filter]
  exact Finset.sum_comm

/-- Second moment: `∑_y |T ∩ G(y)|^2 = ∑_{w, w' ∈ T} |G(w) ∩ G(w')|`. -/
theorem sum_card_filter_adj_sq (T : Finset (Fin n)) :
    ∑ y : Fin n, ((T.filter (fun w => G.Adj y w)).card : ℝ) ^ 2 =
      ∑ w ∈ T, ∑ w' ∈ T, ((commonNbhd G {w, w'}).card : ℝ) := by
  simp_rw [card_commonNbhd_pair_eq, Finset.natCast_card_filter, sq, Finset.sum_mul_sum,
    ite_zero_mul_ite_zero, one_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  exact Finset.sum_comm

/-- The second-moment bound `∑_y (|T ∩ G(y)| - d |T|)^2 ≤ 4 c |T|^2 d^2 n + 2 |T| d n`. -/
theorem sum_sq_dev_le {c : ℝ} (hG : IsCHTypical G c 2) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (T : Finset (Fin n)) :
    ∑ y : Fin n, (((T.filter (fun w => G.Adj y w)).card : ℝ) - density G * T.card) ^ 2 ≤
      4 * c * (T.card : ℝ) ^ 2 * density G ^ 2 * n + 2 * T.card * density G * n := by
  set d := density G with hd
  set t : ℝ := (T.card : ℝ) with ht
  have hd0 : 0 ≤ d := by
    rw [hd, density]; positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- bounds on degrees and codegrees
  have hdeg : ∀ w : Fin n, ((commonNbhd G {w}).card : ℝ) ≤ (1 + c) * d * n ∧
      (1 - c) * d * n ≤ ((commonNbhd G {w}).card : ℝ) := by
    intro w
    have h1 := hG {w} (by simp)
    rw [card_singleton] at h1
    simp only [Nat.cast_one, pow_one, one_mul] at h1
    rw [abs_le] at h1
    constructor <;> nlinarith [h1.1, h1.2]
  have hcod : ∀ w w' : Fin n, w ≠ w' →
      ((commonNbhd G {w, w'}).card : ℝ) ≤ (1 + 2 * c) * d ^ 2 * n := by
    intro w w' hne
    have h1 := hG {w, w'} (by rw [card_pair hne])
    rw [card_pair hne] at h1
    push_cast at h1
    rw [abs_le] at h1
    nlinarith [h1.2]
  -- second moment
  have hX2 : ∑ y : Fin n, ((T.filter (fun w => G.Adj y w)).card : ℝ) ^ 2 ≤
      t ^ 2 * ((1 + 2 * c) * d ^ 2 * n) + t * ((1 + c) * d * n) := by
    rw [sum_card_filter_adj_sq]
    have hterm : ∀ w ∈ T, ∀ w' ∈ T, ((commonNbhd G {w, w'}).card : ℝ) ≤
        (1 + 2 * c) * d ^ 2 * n + if w = w' then (1 + c) * d * n else 0 := by
      intro w _ w' _
      by_cases hww : w = w'
      · subst hww
        simp only [↓reduceIte, pair_eq_singleton]
        have : 0 ≤ (1 + 2 * c) * d ^ 2 * n := by positivity
        linarith [(hdeg w).1]
      · simp only [hww, ↓reduceIte]
        simpa using hcod w w' hww
    calc ∑ w ∈ T, ∑ w' ∈ T, ((commonNbhd G {w, w'}).card : ℝ)
        ≤ ∑ w ∈ T, ∑ w' ∈ T, ((1 + 2 * c) * d ^ 2 * n +
            if w = w' then (1 + c) * d * n else 0) :=
          Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun w' hw' => hterm w hw w' hw'
      _ = t ^ 2 * ((1 + 2 * c) * d ^ 2 * n) + t * ((1 + c) * d * n) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            Finset.sum_ite_eq, ht]
          simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
          ring
  -- first moment
  have hX1 : t * ((1 - c) * d * n) ≤ ∑ y : Fin n, ((T.filter (fun w => G.Adj y w)).card : ℝ) := by
    rw [sum_card_filter_adj]
    calc t * ((1 - c) * d * n) = ∑ w ∈ T, (1 - c) * d * n := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun w _ => (hdeg w).2
  -- expand the square
  have hexp : ∑ y : Fin n, (((T.filter (fun w => G.Adj y w)).card : ℝ) - d * t) ^ 2 =
      ∑ y : Fin n, ((T.filter (fun w => G.Adj y w)).card : ℝ) ^ 2 -
        2 * (d * t) * ∑ y : Fin n, ((T.filter (fun w => G.Adj y w)).card : ℝ) +
        n * (d * t) ^ 2 := by
    have e : ∀ y : Fin n, (((T.filter (fun w => G.Adj y w)).card : ℝ) - d * t) ^ 2 =
        ((T.filter (fun w => G.Adj y w)).card : ℝ) ^ 2 -
          2 * (d * t) * ((T.filter (fun w => G.Adj y w)).card : ℝ) + (d * t) ^ 2 := fun y => by
      ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hexp]
  have hdt : 0 ≤ d * t := by positivity
  have h2 := mul_le_mul_of_nonneg_left hX1 (by positivity : (0 : ℝ) ≤ 2 * (d * t))
  have hcdn : t * ((1 + c) * d * n) ≤ 2 * t * d * n := by
    have : 0 ≤ t * d * n := by positivity
    nlinarith
  nlinarith [hX2, h2, hcdn]

/-- **Few bad extensions.** If `G` is `(c, 2)`-typical and `S` is `c'`-good with `|S| c' ≤ 1`,
then at most `16 c n / c'^2 + 4 / (c'^2 d^{|S|+1})` vertices `y` make `S ∪ {y}` not `c'`-good. -/
theorem card_bad_insert_le {c c' : ℝ} (hG : IsCHTypical G c 2) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hc' : 0 < c') {S : Finset (Fin n)} (hS : GoodSet G c' S) (hk : S.card * c' ≤ 1)
    (hd : 0 < density G) :
    ((univ.filter fun y => ¬ GoodSet G c' (insert y S)).card : ℝ) ≤
      16 * c * n / c' ^ 2 + 4 / (c' ^ 2 * density G ^ (S.card + 1)) := by
  set d := density G with hdd
  set k := S.card with hkdef
  set T := commonNbhd G S with hT
  set t : ℝ := (T.card : ℝ) with ht
  set D : ℝ := d ^ (k + 1) * n with hD
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hS' := hS
  unfold GoodSet at hS'
  rw [← hT, abs_le] at hS'
  -- t ≤ 2 d^k n and |d t - D| ≤ k c' D
  have hdk : 0 ≤ d ^ k * n := by positivity
  have ht2 : t ≤ 2 * (d ^ k * n) := by
    have : (k : ℝ) * c' * (d ^ k * n) ≤ d ^ k * n := by
      have := mul_le_mul_of_nonneg_right hk hdk
      linarith
    linarith [hS'.2]
  have hdtD : |d * t - D| ≤ k * c' * D := by
    rw [hD, pow_succ, abs_le]
    constructor <;> nlinarith [hS'.1, hS'.2, hd.le]
  -- bad vertices deviate by more than c' D from d t
  have hbad : ∀ y ∈ univ.filter (fun y => ¬ GoodSet G c' (insert y S)),
      (c' * D) ^ 2 ≤ (((T.filter (fun w => G.Adj y w)).card : ℝ) - d * t) ^ 2 := by
    intro y hy
    rw [mem_filter] at hy
    have hyS : y ∉ S := fun hyS => hy.2 (by rwa [insert_eq_of_mem hyS])
    have hgood := hy.2
    unfold GoodSet at hgood
    rw [card_insert_of_notMem hyS, commonNbhd_insert, ← hT, ← hkdef, not_le] at hgood
    push_cast at hgood
    have hD0 : 0 ≤ c' * D := by positivity
    have hdev : c' * D ≤ |((T.filter (fun w => G.Adj y w)).card : ℝ) - d * t| := by
      have h1 := abs_sub_abs_le_abs_sub
        (((T.filter (fun w => G.Adj y w)).card : ℝ) - D) (d * t - D)
      have h2 : ((T.filter (fun w => G.Adj y w)).card : ℝ) - D - (d * t - D) =
          ((T.filter (fun w => G.Adj y w)).card : ℝ) - d * t := by ring
      rw [h2] at h1
      have h3 : ((k : ℝ) + 1) * c' * D = k * c' * D + c' * D := by ring
      rw [← hdd, ← hD] at hgood
      linarith
    calc (c' * D) ^ 2 ≤ |((T.filter (fun w => G.Adj y w)).card : ℝ) - d * t| ^ 2 :=
          pow_le_pow_left₀ hD0 hdev 2
      _ = _ := sq_abs _
  -- Chebyshev
  set B := univ.filter (fun y => ¬ GoodSet G c' (insert y S)) with hB
  have hsum : (B.card : ℝ) * (c' * D) ^ 2 ≤
      4 * c * t ^ 2 * d ^ 2 * n + 2 * t * d * n := by
    calc (B.card : ℝ) * (c' * D) ^ 2 = ∑ y ∈ B, (c' * D) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ B, (((T.filter (fun w => G.Adj y w)).card : ℝ) - d * t) ^ 2 :=
          Finset.sum_le_sum hbad
      _ ≤ ∑ y : Fin n, (((T.filter (fun w => G.Adj y w)).card : ℝ) - d * t) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      _ ≤ _ := sum_sq_dev_le G hG hc hc1 T
  -- final arithmetic
  by_cases hn : (n : ℝ) = 0
  · have hn' : n = 0 := by exact_mod_cast hn
    subst hn'
    rw [Finset.eq_empty_of_isEmpty B, card_empty, Nat.cast_zero]; positivity
  have hnpos : (0 : ℝ) < n := lt_of_le_of_ne hn0 (Ne.symm hn)
  have hdk1 : 0 < d ^ (k + 1) := pow_pos hd _
  have hDpos : 0 < c' * D := by positivity
  have hrhs : 4 * c * t ^ 2 * d ^ 2 * n + 2 * t * d * n ≤
      (16 * c * n / c' ^ 2 + 4 / (c' ^ 2 * d ^ (k + 1))) * (c' * D) ^ 2 := by
    have ht0 : 0 ≤ t := by positivity
    have e1 : 16 * c * n / c' ^ 2 * (c' * D) ^ 2 = 16 * c * n * D ^ 2 := by
      field_simp
    have e2 : 4 / (c' ^ 2 * d ^ (k + 1)) * (c' * D) ^ 2 = 4 * d ^ (k + 1) * n ^ 2 := by
      rw [hD]; field_simp
    rw [add_mul, e1, e2]
    have hDsq : D ^ 2 = (d ^ k * n) ^ 2 * d ^ 2 := by rw [hD, pow_succ]; ring
    have ht2' : t ^ 2 ≤ 4 * (d ^ k * n) ^ 2 := by nlinarith
    have hA : 4 * c * t ^ 2 * d ^ 2 * n ≤ 16 * c * n * D ^ 2 := by
      rw [hDsq]
      have : 0 ≤ 4 * c * d ^ 2 * n := by positivity
      nlinarith
    have hB' : 2 * t * d * n ≤ 4 * d ^ (k + 1) * n ^ 2 := by
      have : 0 ≤ 2 * d * n := by positivity
      have h := mul_le_mul_of_nonneg_left ht2 this
      rw [pow_succ]
      nlinarith
    linarith
  have := le_trans hsum hrhs
  exact le_of_mul_le_mul_right this (by positivity)

end CT

end KeevashRAC
