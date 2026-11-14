/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.HoleDefs

/-!
# Alternating closed walks (Keevash, §3.1, Step 2, first paragraph)

"We start by fixing an arbitrary expression `J¹ = ∑_{C ∈ C₀} C`, where each `C` is a closed walk
with edge weights alternating between `1` and `-1`, and there are no cancellations … such an
expression may be found by a greedy algorithm."

* A walk `w : ℕ → V` of length `L` has signed edge sum
  `walkSum w L = ∑_{k < L} (-1)^k {w_k w_{k+1}}`.
* `IsTrail J w L`: the walk follows signed elements of `J` without reusing them: consecutive
  vertices differ, the `k`-th edge has the sign `(-1)^k` in `J`, and every edge `e` is used at
  most `|J_e|` times.
* `Walk`: a closed walk `w_0, …, w_{2m} = w_0` (`Walk.IsClosed`).

Main results:
* `exists_closed_trail`: if `∂₁ J = 0` and `J ≠ 0`, a maximal trail starting with a positive edge
  is an alternating closed walk (the greedy algorithm of the paper);
* `exists_walk_decomp`: if `∂₁ J = 0` then `J = ∑_{W} walkSum W` for a list of alternating closed
  walks without cancellations; in particular every vertex `v` occurs at most `|J|(v) / 2` times
  in total (`∑_W 2 occ_W(v) ≤ |J|(v)`).
-/

@[expose] public section

open Finset

namespace Keevash

namespace Hole

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The signed edge sum `∑_{k < L} (-1)^k {w_k w_{k+1}}` of a walk. -/
def walkSum (w : ℕ → V) (L : ℕ) : Finset V → ℤ :=
  ∑ k ∈ range L, ((-1 : ℤ) ^ k) • ind ({w k, w (k + 1)} : Finset V)

/-- The number of times the walk uses the edge `e` among its first `L` steps. -/
def edgeCount (w : ℕ → V) (L : ℕ) (e : Finset V) : ℕ :=
  ((range L).filter (fun k => ({w k, w (k + 1)} : Finset V) = e)).card

/-- The walk follows signed elements of `J`, using each at most once. -/
def IsTrail (J : Finset V → ℤ) (w : ℕ → V) (L : ℕ) : Prop :=
  (∀ k < L, w k ≠ w (k + 1)) ∧ (∀ k < L, 0 < (-1 : ℤ) ^ k * J {w k, w (k + 1)}) ∧
    ∀ e, (edgeCount w L e : ℤ) ≤ |J e|

/-- A closed walk `w_0, w_1, …, w_{2m} = w_0` of even length `2m`. -/
structure Walk (V : Type*) where
  /-- half the length -/
  m : ℕ
  /-- the vertices -/
  w : ℕ → V

namespace Walk

/-- A closed walk of positive even length with consecutive vertices distinct. -/
def IsClosed (W : Walk V) : Prop :=
  1 ≤ W.m ∧ (∀ k < 2 * W.m, W.w k ≠ W.w (k + 1)) ∧ W.w (2 * W.m) = W.w 0

/-- The signed edge sum of a closed walk. -/
def sum (W : Walk V) : Finset V → ℤ := walkSum W.w (2 * W.m)

/-- The number of occurrences of `v` in the closed walk. -/
def occ (W : Walk V) (v : V) : ℕ := ((range (2 * W.m)).filter (fun k => W.w k = v)).card

end Walk

/-! ### Basic counting -/

omit [Fintype V] in
theorem ite_mem_pair {a b u : V} (hab : a ≠ b) :
    (if u ∈ ({a, b} : Finset V) then (1 : ℤ) else 0) =
      (if a = u then 1 else 0) + (if b = u then 1 else 0) := by
  by_cases h1 : a = u <;> by_cases h2 : b = u <;> simp_all [eq_comm]

/-- `∑_{k<L} f (k + 1) = ∑_{k<L} f k + f L - f 0`. -/
theorem sum_range_shift (f : ℕ → ℤ) (L : ℕ) :
    ∑ k ∈ range L, f (k + 1) = ∑ k ∈ range L, f k + f L - f 0 := by
  have h1 := sum_range_succ' f L
  have h2 := sum_range_succ f L
  linarith

omit [Fintype V] in
/-- Telescoping: `∑_{k<L} (-1)^k ([w_k = u] + [w_{k+1} = u]) = [w_0 = u] - (-1)^L [w_L = u]`. -/
theorem sum_alt_telescope (w : ℕ → V) (u : V) (L : ℕ) :
    ∑ k ∈ range L, (-1 : ℤ) ^ k * ((if w k = u then 1 else 0) + (if w (k + 1) = u then 1 else 0)) =
      (if w 0 = u then 1 else 0) - (-1 : ℤ) ^ L * (if w L = u then 1 else 0) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

/-- The degree of a walk sum. -/
theorem deg_walkSum {w : ℕ → V} {L : ℕ} (hw : ∀ k < L, w k ≠ w (k + 1)) (u : V) :
    deg u (walkSum w L) =
      (if w 0 = u then 1 else 0) - (-1 : ℤ) ^ L * (if w L = u then 1 else 0) := by
  rw [← sum_alt_telescope, walkSum, map_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [map_zsmul, deg_ind u (card_pair (hw k (mem_range.1 hk))), smul_eq_mul,
    ite_mem_pair (hw k (mem_range.1 hk))]

/-- A closed walk sum has zero degree everywhere. -/
theorem deg_walk_sum {W : Walk V} (hW : W.IsClosed) (u : V) : deg u W.sum = 0 := by
  rw [Walk.sum, deg_walkSum hW.2.1, hW.2.2, pow_mul]
  simp

omit [Fintype V] in
theorem walkSum_apply (w : ℕ → V) (L : ℕ) (e : Finset V) :
    walkSum w L e = ∑ k ∈ (range L).filter (fun k => ({w k, w (k + 1)} : Finset V) = e),
      (-1 : ℤ) ^ k := by
  simp only [walkSum, Finset.sum_apply, Pi.smul_apply, ind, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [sum_filter]
  exact sum_congr rfl fun k _ => by simp only [eq_comm]

/-- The length of a walk is the sum of its edge counts. -/
theorem sum_edgeCount {w : ℕ → V} {L : ℕ} (hw : ∀ k < L, w k ≠ w (k + 1)) :
    ∑ e ∈ univ.powersetCard 2, (edgeCount w L e : ℤ) = L := by
  have := card_eq_sum_card_fiberwise (s := range L) (t := univ.powersetCard 2)
    (f := fun k => ({w k, w (k + 1)} : Finset V)) (fun k hk => by
      rw [mem_coe, mem_powersetCard]
      exact ⟨subset_univ _, card_pair (hw k (mem_range.1 (mem_coe.1 hk)))⟩)
  rw [card_range] at this
  simp only [edgeCount]
  exact_mod_cast this.symm

/-- The total number of edges at `v` used by a walk is the number of steps at `v`. -/
theorem sum_edgeCount_at {w : ℕ → V} {L : ℕ} (hw : ∀ k < L, w k ≠ w (k + 1)) (v : V) :
    ∑ e ∈ (univ.powersetCard 2).filter (fun e => v ∈ e), (edgeCount w L e : ℤ) =
      ((range L).filter (fun k => w k = v)).card +
        ((range L).filter (fun k => w (k + 1) = v)).card := by
  have h := card_eq_sum_card_fiberwise
    (s := (range L).filter (fun k => v ∈ ({w k, w (k + 1)} : Finset V)))
    (t := (univ.powersetCard 2).filter (fun e => v ∈ e))
    (f := fun k => ({w k, w (k + 1)} : Finset V)) (fun k hk => by
      have hk' := mem_coe.1 hk
      simp only [mem_filter, mem_range] at hk'
      rw [mem_coe, mem_filter, mem_powersetCard]
      exact ⟨⟨subset_univ _, card_pair (hw k hk'.1)⟩, hk'.2⟩)
  have hfib : ∀ e ∈ (univ.powersetCard 2).filter (fun e => v ∈ e),
      (((range L).filter (fun k => v ∈ ({w k, w (k + 1)} : Finset V))).filter
        (fun k => ({w k, w (k + 1)} : Finset V) = e)).card = edgeCount w L e := by
    intro e he
    rw [filter_filter]
    congr 1
    refine filter_congr fun k _ => ?_
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ (mem_filter.1 he).2, h⟩
  rw [sum_congr rfl hfib] at h
  have hsplit : (range L).filter (fun k => v ∈ ({w k, w (k + 1)} : Finset V)) =
      (range L).filter (fun k => w k = v) ∪ (range L).filter (fun k => w (k + 1) = v) := by
    ext k; simp only [mem_filter, mem_union, mem_insert, mem_singleton]; tauto
  have hdisj : Disjoint ((range L).filter (fun k => w k = v))
      ((range L).filter (fun k => w (k + 1) = v)) := by
    rw [disjoint_filter]
    intro k hk h1 h2
    exact hw k (mem_range.1 hk) (h1.trans h2.symm)
  rw [hsplit, card_union_of_disjoint hdisj] at h
  exact_mod_cast h.symm

omit [Fintype V] in
/-- For a closed walk, the number of steps arriving at `v` equals the number of occurrences. -/
theorem card_arrivals {W : Walk V} (hW : W.IsClosed) (v : V) :
    ((range (2 * W.m)).filter (fun k => W.w (k + 1) = v)).card = W.occ v := by
  have h := sum_range_shift (fun k => if W.w k = v then (1 : ℤ) else 0) (2 * W.m)
  simp only [hW.2.2, add_sub_cancel_right] at h
  unfold Walk.occ
  rw [← Nat.cast_inj (R := ℤ), natCast_card_filter, natCast_card_filter]
  exact h

/-! ### Trails -/

section Trail

variable {J : Finset V → ℤ} {w : ℕ → V} {L : ℕ}

theorem trail_len_le (h : IsTrail J w L) : (L : ℤ) ≤ ∑ e ∈ univ.powersetCard 2, |J e| := by
  rw [← sum_edgeCount h.1]
  exact sum_le_sum fun e _ => h.2.2 e

omit [Fintype V] in
/-- On a trail, `walkSum` has the sign of `J` and `|J_e - walkSum_e| = |J_e| - edgeCount_e`. -/
theorem abs_sub_walkSum (h : IsTrail J w L) (e : Finset V) :
    |J e - walkSum w L e| = |J e| - edgeCount w L e := by
  rw [walkSum_apply]
  by_cases hc : edgeCount w L e = 0
  · rw [edgeCount, card_eq_zero] at hc
    rw [hc]; simp [edgeCount, hc]
  · obtain ⟨k, hk⟩ := card_pos.1 (Nat.pos_of_ne_zero hc)
    have hsign : ∀ j ∈ (range L).filter (fun k => ({w k, w (k + 1)} : Finset V) = e),
        (-1 : ℤ) ^ j = Int.sign (J e) := by
      intro j hj
      simp only [mem_filter, mem_range] at hj
      have h1 := h.2.1 j hj.1
      rw [hj.2] at h1
      rcases neg_one_pow_eq_or ℤ j with h2 | h2 <;> rw [h2] at h1 ⊢
      · rw [one_mul] at h1; exact (Int.sign_eq_one_of_pos h1).symm
      · have : J e < 0 := by linarith
        exact (Int.sign_eq_neg_one_of_neg this).symm
    rw [sum_congr rfl hsign, sum_const, nsmul_eq_mul]
    have hJ : J e ≠ 0 := by
      have h1 := hsign k hk
      intro h0; rw [h0, Int.sign_zero] at h1
      rcases neg_one_pow_eq_or ℤ k with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1
    have hle := h.2.2 e
    change ((edgeCount w L e : ℕ) : ℤ) ≤ |J e| at hle
    unfold edgeCount at hle ⊢
    rcases lt_or_gt_of_ne hJ with hneg | hpos
    · rw [Int.sign_eq_neg_one_of_neg hneg, abs_of_neg hneg] at *
      rw [abs_of_nonpos (by linarith)]; ring
    · rw [Int.sign_eq_one_of_pos hpos, abs_of_pos hpos] at *
      rw [abs_of_nonneg (by linarith)]; ring

omit [Fintype V] in
/-- Extending a trail by an unused signed edge at its end. -/
theorem IsTrail.extend (h : IsTrail J w L) {x : V} (hx : w L ≠ x)
    (hs : 0 < (-1 : ℤ) ^ L * J {w L, x}) (hc : (edgeCount w L {w L, x} : ℤ) < |J {w L, x}|) :
    IsTrail J (Function.update w (L + 1) x) (L + 1) := by
  have hlow : ∀ k ≤ L, Function.update w (L + 1) x k = w k := fun k hk =>
    Function.update_of_ne (by omega) _ _
  have hlast : Function.update w (L + 1) x (L + 1) = x := Function.update_self _ _ _
  have hcount : ∀ e, edgeCount (Function.update w (L + 1) x) (L + 1) e =
      edgeCount w L e + if ({w L, x} : Finset V) = e then 1 else 0 := by
    intro e
    unfold edgeCount
    rw [range_add_one, filter_insert, hlow L le_rfl, hlast]
    have hf : (range L).filter (fun k => ({Function.update w (L + 1) x k,
        Function.update w (L + 1) x (k + 1)} : Finset V) = e) =
        (range L).filter (fun k => ({w k, w (k + 1)} : Finset V) = e) :=
      filter_congr fun k hk => by
        rw [hlow k (by simp at hk; omega), hlow (k + 1) (by simp at hk; omega)]
    rw [hf]
    split_ifs with he
    · rw [card_insert_of_notMem (by simp)]
    · rfl
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun e => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [hlow k (by omega), hlow (k + 1) (by omega)]; exact h.1 k hk
    · rw [hlow k le_rfl, hlast]; exact hx
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [hlow k (by omega), hlow (k + 1) (by omega)]; exact h.2.1 k hk
    · rw [hlow k le_rfl, hlast]; exact hs
  · rw [hcount]
    split_ifs with he
    · subst he; push_cast; linarith
    · simpa using h.2.2 e

/-- Signed elements of `J` at `u` with sign `σ`. -/
def avail (J : Finset V → ℤ) (σ : ℤ) (u : V) : ℤ :=
  ∑ e ∈ (univ.powersetCard 2).filter (fun e => u ∈ e ∧ 0 < σ * J e), |J e|

/-- Steps of the walk at `u` with sign `σ`. -/
def used (w : ℕ → V) (L : ℕ) (σ : ℤ) (u : V) : ℕ :=
  ((range L).filter (fun k => u ∈ ({w k, w (k + 1)} : Finset V) ∧ (-1 : ℤ) ^ k = σ)).card

theorem sign_unique {σ τ c : ℤ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (h1 : 0 < σ * c)
    (h2 : 0 < τ * c) : σ = τ := by
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> first | rfl | (exfalso; linarith)

theorem used_eq_sum (h : IsTrail J w L) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (u : V) :
    (used w L σ u : ℤ) =
      ∑ e ∈ (univ.powersetCard 2).filter (fun e => u ∈ e ∧ 0 < σ * J e), (edgeCount w L e : ℤ) := by
  have hc := card_eq_sum_card_fiberwise
    (s := (range L).filter (fun k => u ∈ ({w k, w (k + 1)} : Finset V) ∧ (-1 : ℤ) ^ k = σ))
    (t := (univ.powersetCard 2).filter (fun e => u ∈ e ∧ 0 < σ * J e))
    (f := fun k => ({w k, w (k + 1)} : Finset V)) (fun k hk => by
      have hk' := mem_coe.1 hk
      simp only [mem_filter, mem_range] at hk'
      rw [mem_coe, mem_filter, mem_powersetCard]
      refine ⟨⟨subset_univ _, card_pair (h.1 k hk'.1)⟩, hk'.2.1, ?_⟩
      rw [← hk'.2.2]; exact h.2.1 k hk'.1)
  unfold used
  rw [hc]
  push_cast
  refine sum_congr rfl fun e he => ?_
  unfold edgeCount
  rw [filter_filter]
  congr 2
  refine filter_congr fun k hk => ?_
  simp only [mem_filter, mem_powersetCard] at he
  constructor
  · exact fun h' => h'.2
  · intro hke
    refine ⟨⟨hke ▸ he.2.1, ?_⟩, hke⟩
    have h1 := h.2.1 k (mem_range.1 hk)
    rw [hke] at h1
    exact sign_unique (neg_one_pow_eq_or ℤ k) hσ h1 he.2.2

theorem used_le_avail (h : IsTrail J w L) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (u : V) :
    (used w L σ u : ℤ) ≤ avail J σ u := by
  rw [used_eq_sum h hσ]
  exact sum_le_sum fun e _ => h.2.2 e

theorem exists_unused (h : IsTrail J w L) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {u : V}
    (hlt : (used w L σ u : ℤ) < avail J σ u) :
    ∃ e ∈ (univ.powersetCard 2).filter (fun e => u ∈ e ∧ 0 < σ * J e),
      (edgeCount w L e : ℤ) < |J e| := by
  rw [used_eq_sum h hσ] at hlt
  by_contra hcon
  push Not at hcon
  exact absurd (sum_le_sum hcon) (not_le.2 hlt)

theorem avail_balanced {u : V} (hdeg : deg u J = 0) : avail J 1 u = avail J (-1) u := by
  have h : ∑ e ∈ (univ.powersetCard 2).filter (fun e => u ∈ e), J e = 0 := hdeg
  have hpt : ∀ e, J e = (if 0 < J e then |J e| else 0) - (if J e < 0 then |J e| else 0) := by
    intro e
    rcases lt_trichotomy (J e) 0 with h1 | h1 | h1
    · simp [h1, not_lt.2 h1.le, abs_of_neg h1]
    · simp [h1]
    · simp [h1, not_lt.2 h1.le, abs_of_pos h1]
  rw [sum_congr rfl fun e _ => hpt e, sum_sub_distrib, ← sum_filter, ← sum_filter,
    filter_filter, filter_filter] at h
  unfold avail
  simp only [one_mul, neg_mul, Left.neg_pos_iff]
  linarith

omit [Fintype V] in
theorem used_sub_used (h : IsTrail J w L) (u : V) :
    (used w L 1 u : ℤ) - used w L (-1) u =
      (if w 0 = u then 1 else 0) - (-1 : ℤ) ^ L * (if w L = u then 1 else 0) := by
  rw [← sum_alt_telescope]
  have hterm : ∀ k ∈ range L, (-1 : ℤ) ^ k *
      ((if w k = u then 1 else 0) + (if w (k + 1) = u then 1 else 0)) =
      if u ∈ ({w k, w (k + 1)} : Finset V) then (-1 : ℤ) ^ k else 0 := by
    intro k hk
    rw [← ite_mem_pair (h.1 k (mem_range.1 hk))]
    split_ifs <;> ring
  rw [sum_congr rfl hterm, ← sum_filter,
    ← sum_filter_add_sum_filter_not _ (fun k => (-1 : ℤ) ^ k = 1)]
  have h1 : ∑ k ∈ ((range L).filter (fun k => u ∈ ({w k, w (k + 1)} : Finset V))).filter
      (fun k => (-1 : ℤ) ^ k = 1), (-1 : ℤ) ^ k = used w L 1 u := by
    rw [sum_congr rfl fun k hk => (mem_filter.1 hk).2, sum_const, filter_filter, nsmul_eq_mul,
      mul_one]
    rfl
  have h2 : ∑ k ∈ ((range L).filter (fun k => u ∈ ({w k, w (k + 1)} : Finset V))).filter
      (fun k => ¬ (-1 : ℤ) ^ k = 1), (-1 : ℤ) ^ k = -(used w L (-1) u : ℤ) := by
    have hm : ∀ k ∈ ((range L).filter (fun k => u ∈ ({w k, w (k + 1)} : Finset V))).filter
        (fun k => ¬ (-1 : ℤ) ^ k = 1), (-1 : ℤ) ^ k = -1 := fun k hk =>
      (neg_one_pow_eq_or ℤ k).resolve_left (mem_filter.1 hk).2
    rw [sum_congr rfl hm, sum_const, filter_filter, nsmul_eq_mul, mul_neg, mul_one]
    congr 2
    unfold used
    congr 1
    refine filter_congr fun k _ => ?_
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (neg_one_pow_eq_or ℤ k).resolve_left h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]; norm_num⟩
  rw [h1, h2]; ring

end Trail

/-- **Greedy extraction of an alternating closed walk.**  If `∂₁ J = 0` and `J ≠ 0` (on edges),
some alternating closed walk follows signed elements of `J` without reusing them. -/
theorem exists_closed_trail {J : Finset V → ℤ} (hdeg : ∀ v, deg v J = 0)
    (hne : ∃ e, e.card = 2 ∧ J e ≠ 0) :
    ∃ (w : ℕ → V) (m : ℕ), 1 ≤ m ∧ IsTrail J w (2 * m) ∧ w (2 * m) = w 0 := by
  -- a positive edge
  obtain ⟨e₀, he₀, hpos⟩ : ∃ e, e.card = 2 ∧ 0 < J e := by
    obtain ⟨e, he, hJ⟩ := hne
    rcases lt_or_gt_of_ne hJ with hneg | hp
    · obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 he
      have hbal := avail_balanced (hdeg p)
      have hneg' : 0 < avail J (-1) p := by
        unfold avail
        refine lt_of_lt_of_le (abs_pos.2 hJ) (single_le_sum (f := fun e => |J e|)
          (fun _ _ => abs_nonneg _) ?_)
        simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
        exact ⟨he, by simp, by linarith⟩
      rw [← hbal] at hneg'
      obtain ⟨e', he', -⟩ := exists_ne_zero_of_sum_ne_zero hneg'.ne'
      simp only [mem_filter, mem_powersetCard, one_mul] at he'
      exact ⟨e', he'.1.2, he'.2.2⟩
    · exact ⟨e, he, hp⟩
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 he₀
  -- the maximal trail starting at `a`
  set B := (∑ e ∈ univ.powersetCard 2, |J e|).toNat with hB
  set P : ℕ → Prop := fun L => ∃ w : ℕ → V, w 0 = a ∧ IsTrail J w L with hP
  have hbound : ∀ L, P L → L ≤ B := by
    rintro L ⟨w, -, hw⟩
    have := trail_len_le hw
    omega
  have hP1 : P 1 := by
    refine ⟨fun k => if k = 0 then a else b, rfl, fun k hk => ?_, fun k hk => ?_, fun e => ?_⟩
    · obtain rfl : k = 0 := by omega
      simpa using hab
    · obtain rfl : k = 0 := by omega
      simpa using hpos
    · have h1 : edgeCount (fun k => if k = 0 then a else b) 1 e ≤ 1 := by
        unfold edgeCount; exact (card_filter_le _ _).trans (by simp)
      by_cases h0 : edgeCount (fun k => if k = 0 then a else b) 1 e = 0
      · rw [h0]; simp
      · obtain ⟨k, hk⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
        simp only [mem_filter, mem_range] at hk
        obtain rfl : k = 0 := by omega
        have he : e = {a, b} := by rw [← hk.2]; simp
        subst he
        rw [abs_of_pos hpos]
        have : ((edgeCount (fun k => if k = 0 then a else b) 1 {a, b} : ℕ) : ℤ) ≤ 1 := by
          exact_mod_cast h1
        omega
  classical
  set L := Nat.findGreatest P B with hL
  have hPL : P L := Nat.findGreatest_spec (hbound 1 hP1) hP1
  have hL1 : 1 ≤ L := Nat.le_findGreatest (hbound 1 hP1) hP1
  have hmax : ¬ P (L + 1) := by
    intro h
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self L) (hbound _ h) h
  obtain ⟨w, hw0, hw⟩ := hPL
  set u := w L with hu
  set s : ℤ := (-1) ^ L with hs
  have hs1 : s = 1 ∨ s = -1 := neg_one_pow_eq_or ℤ L
  have hnot : ¬ ((used w L s u : ℤ) < avail J s u) := by
    intro hlt
    obtain ⟨e, he, hce⟩ := exists_unused hw hs1 hlt
    simp only [mem_filter, mem_powersetCard] at he
    obtain ⟨x, hx, rfl⟩ := eq_pair_of_mem he.1.2 he.2.1
    refine hmax ⟨Function.update w (L + 1) x, ?_, hw.extend (Ne.symm hx) he.2.2 hce⟩
    rw [Function.update_of_ne (by omega), hw0]
  have hP' := used_le_avail hw (Or.inl rfl) u
  have hM' := used_le_avail hw (Or.inr rfl) u
  have hbal := avail_balanced (J := J) (hdeg u)
  have hdiff := used_sub_used hw u
  simp only [hw0, ← hu, ← hs, ite_true, mul_one] at hdiff
  have hsu : s = 1 ∧ a = u := by
    rcases hs1 with h1 | h1 <;> rw [h1] at hnot hdiff
    · by_cases hau : a = u
      · exact ⟨h1, hau⟩
      · simp only [hau, ite_false] at hdiff; omega
    · split_ifs at hdiff <;> omega
  obtain ⟨m, hm⟩ : Even L := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have := hsu.1
    rw [hs, hodd.neg_one_pow] at this
    norm_num at this
  refine ⟨w, m, by omega, ?_, ?_⟩
  · rw [show 2 * m = L by omega]; exact hw
  · rw [show 2 * m = L by omega, ← hu, ← hsu.2, hw0]

/-- **Decomposition into alternating closed walks** (Step 2 of Lemma 3.1, first paragraph):
if `∂₁ J = 0`, then `J = ∑_W walkSum W` (on edges) for a list of alternating closed walks
without cancellations; in particular `∑_W 2 occ_W(v) ≤ |J|(v)` for every vertex `v`. -/
theorem exists_walk_decomp (J : Finset V → ℤ) (hdeg : ∀ v, deg v J = 0) :
    ∃ Ws : List (Walk V), (∀ W ∈ Ws, W.IsClosed) ∧
      (∀ e, e.card = 2 → (Ws.map Walk.sum).sum e = J e) ∧
      ∀ v, (((Ws.map fun W => 2 * W.occ v).sum : ℕ) : ℤ) ≤ absDeg J v := by
  induction hN : (∑ e ∈ univ.powersetCard 2, |J e|).toNat using Nat.strong_induction_on
    generalizing J with
  | _ N ih =>
    by_cases hz : ∀ e, e.card = 2 → J e = 0
    · refine ⟨[], by simp, fun e he => by simp [hz e he], fun v => ?_⟩
      simpa using absDeg_nonneg J v
    push Not at hz
    obtain ⟨w, m, hm, htr, hcl⟩ := exists_closed_trail hdeg hz
    set W : Walk V := ⟨m, w⟩ with hWdef
    have hW : W.IsClosed := ⟨hm, htr.1, hcl⟩
    set J' := J - W.sum with hJ'
    have habs : ∀ e, |J' e| = |J e| - edgeCount w (2 * m) e := fun e => abs_sub_walkSum htr e
    have hdeg' : ∀ v, deg v J' = 0 := fun v => by
      rw [hJ', map_sub, hdeg v, deg_walk_sum hW v, sub_zero]
    have hN' : (∑ e ∈ univ.powersetCard 2, |J' e|).toNat < N := by
      have h1 : ∑ e ∈ univ.powersetCard 2, |J' e| =
          ∑ e ∈ univ.powersetCard 2, |J e| - 2 * m := by
        simp only [habs, sum_sub_distrib]
        rw [sum_edgeCount htr.1]; push_cast; ring
      have h0 : 0 ≤ ∑ e ∈ univ.powersetCard 2, |J' e| := sum_nonneg fun _ _ => abs_nonneg _
      omega
    obtain ⟨Ws, hWs, hsum, hocc⟩ := ih _ hN' J' hdeg' rfl
    refine ⟨W :: Ws, ?_, fun e he => ?_, fun v => ?_⟩
    · intro W' hW'
      rcases List.mem_cons.1 hW' with rfl | h
      · exact hW
      · exact hWs W' h
    · simp only [List.map_cons, List.sum_cons, Pi.add_apply]
      rw [hsum e he, hJ', Pi.sub_apply]; ring
    · simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have h1 : absDeg J' v = absDeg J v - 2 * W.occ v := by
        unfold absDeg
        simp only [habs, sum_sub_distrib]
        rw [sum_edgeCount_at htr.1 v, card_arrivals hW v]
        unfold Walk.occ; ring
      linarith [hocc v]

/-- The total length of the walks is at most `∑_v |J|(v) / 2`. -/
theorem sum_occ (W : Walk V) : ∑ v, (W.occ v : ℤ) = 2 * W.m := by
  have := card_eq_sum_card_fiberwise (s := range (2 * W.m)) (t := univ)
    (f := fun k => W.w k) (fun _ _ => mem_coe.2 (mem_univ _))
  rw [card_range] at this
  unfold Walk.occ
  have h2 : ∀ v ∈ (univ : Finset V), ((range (2 * W.m)).filter (fun k => W.w k = v)).card =
      ((range (2 * W.m)).filter (fun k => W.w k = v)).card := fun _ _ => rfl
  exact_mod_cast this.symm

end Hole

end Keevash
