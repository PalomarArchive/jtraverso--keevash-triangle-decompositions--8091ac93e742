/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.Cover
public import KeevashRAC.PL.Sanity

/-! # Sanity checks for the Cover step (§2.5)

* `(c, h)`-typicality versus `IsTypical`: `(c, 2)`-typical implies `2c`-typical
  (`isTypical_of_isTypicalH_two`) and `c`-typical implies `(c, 2)`-typical
  (`isTypicalH_two_of_isTypical`), for `c ≥ 0`.
* `pickFirst`: small cases (`pickFirst_empty`, `pickFirst_singleton`, `pickFirst_fin3`) and the
  uniformity count for `A = Fin 3` (`card_pickFirst_fin3`: each of the three elements is picked
  by exactly `2 = 3!/3` permutations).
* The algorithm: with no edges it succeeds with `M^c = ∅` (`coverTriangles_zero`); if `G*` is
  empty and `L` has an edge it always aborts (`aborts_of_bot`); on the path `0 - 2 - 1` with
  `L = {01}` it always returns the single triangle `{0, 1, 2}` (`cover_example`).
* The hypotheses of `lemma_2_9_explicit` are satisfiable (`lemma_2_9_hyps_satisfiable`):
  `G = G* = Kₙ` (`n ≥ 17`), `L = ∅`, `c = 1/100`, `γ = 1`, `c₁ = 10⁻⁴`, `c₂ = 1/100`.
-/

@[expose] public section

namespace Keevash

namespace CoverStep

open Finset Pseudorandom Pseudorandom.Keevash Equiv

/-! ### `(c, h)`-typicality -/

section Typical

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

theorem filter_singleton_eq_nbr (v : Fin n) :
    (univ.filter fun y => (∀ x ∈ ({v} : Finset (Fin n)), G.Adj x y) ∧
      ∀ x ∈ ({v} : Finset (Fin n)) \ {v}, G.Adj x y) = univ.filter fun y => G.Adj v y := by
  ext y; simp

theorem filter_pair_eq_common {u v : Fin n} :
    (univ.filter fun y => (∀ x ∈ ({u, v} : Finset (Fin n)), G.Adj x y) ∧
      ∀ x ∈ ({u, v} : Finset (Fin n)) \ {u, v}, G.Adj x y) =
        univ.filter fun y => G.Adj u y ∧ G.Adj v y := by
  ext y; simp

/-- `(c, 2)`-typical implies `2c`-typical. -/
theorem isTypical_of_isTypicalH_two {c : ℝ} (hc : 0 ≤ c) (h : IsTypicalH G c 2) :
    IsTypical G (2 * c) := by
  have hd := CoverStep.density_nonneg G
  refine ⟨fun v => ?_, fun u v huv => ?_⟩
  · have h1 := h {v} {v} subset_rfl (by simp)
    rw [filter_singleton_eq_nbr] at h1
    simp only [card_singleton, Nat.sub_self, pow_zero, mul_one, pow_one, Nat.cast_one,
      one_mul] at h1
    unfold nbrCount
    refine h1.trans ?_
    have : 0 ≤ c * (density G * n) := by positivity
    linarith
  · have h1 := h {u, v} {u, v} subset_rfl (by rw [card_pair huv])
    rw [filter_pair_eq_common, card_pair huv] at h1
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_ofNat] at h1
    unfold commonNbrCount
    exact h1

/-- `c`-typical implies `(c, 2)`-typical. -/
theorem isTypicalH_two_of_isTypical {c : ℝ} (hc : 0 ≤ c) (h : IsTypical G c) :
    IsTypicalH G c 2 := by
  have hd := CoverStep.density_nonneg G
  intro S Ss hSs hS
  have hset : (univ.filter fun y => (∀ x ∈ Ss, G.Adj x y) ∧ ∀ x ∈ S \ Ss, G.Adj x y) =
      univ.filter fun y => ∀ x ∈ S, G.Adj x y := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      by_cases hxs : x ∈ Ss
      · exact h1 x hxs
      · exact h2 x ⟨hx, hxs⟩
    · intro h'
      exact ⟨fun x hx => h' x (hSs hx), fun x hx => h' x hx.1⟩
  have hpow : density G ^ Ss.card * density G ^ (S.card - Ss.card) = density G ^ S.card := by
    rw [← pow_add, Nat.add_sub_cancel' (card_le_card hSs)]
  rw [hset, hpow]
  interval_cases hk : S.card
  · rw [card_eq_zero] at hk
    subst hk
    simp
  · obtain ⟨v, rfl⟩ := card_eq_one.1 hk
    have := h.1 v
    simp only [mem_singleton, forall_eq, pow_one, Nat.cast_one, one_mul]
    exact this
  · obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hk
    have := h.2 u v huv
    have e : (univ.filter fun y => ∀ x ∈ ({u, v} : Finset (Fin n)), G.Adj x y) =
        univ.filter fun y => G.Adj u y ∧ G.Adj v y := by
      ext y; simp
    rw [e]
    refine this.trans ?_
    have : 0 ≤ c * (density G ^ 2 * n) := by positivity
    push_cast
    linarith

end Typical

/-! ### `pickFirst` -/

theorem pickFirst_empty {n : ℕ} (σ : Perm (Fin n)) : pickFirst ∅ σ = none :=
  pickFirst_eq_none_iff.2 (by simp)

theorem pickFirst_singleton {n : ℕ} (z : Fin n) (σ : Perm (Fin n)) :
    pickFirst {z} σ = some z :=
  pickFirst_eq_some_iff.2 ⟨mem_singleton_self z, fun y hy => by rw [mem_singleton.1 hy]⟩

/-- With the identity order, the first element of `{0, 1, 2}` is `0`; with the order given by
the transposition `(0 2)`, it is `2`. -/
theorem pickFirst_fin3 : pickFirst (univ : Finset (Fin 3)) 1 = some 0 ∧
    pickFirst (univ : Finset (Fin 3)) (swap 0 2) = some 2 := by
  constructor
  · exact pickFirst_eq_some_iff.2 ⟨mem_univ _, fun y _ => Fin.zero_le _⟩
  · refine pickFirst_eq_some_iff.2 ⟨mem_univ _, fun y _ => ?_⟩
    simp only [swap_apply_right]
    exact Fin.zero_le _

/-- Uniformity on `Fin 3`: each element is the first one for exactly `2 = 3! / 3`
permutations. -/
theorem card_pickFirst_fin3 (z : Fin 3) :
    (univ.filter fun σ : Perm (Fin 3) => pickFirst univ σ = some z).card = 2 := by
  have := card_pickFirst_mul (A := (univ : Finset (Fin 3))) (mem_univ z)
  simp only [card_univ, Fintype.card_fin] at this
  norm_num [Nat.factorial] at this
  omega

/-! ### The algorithm on small examples -/

/-- With no edges to cover, the algorithm succeeds and returns no triangles. -/
theorem coverTriangles_zero {n : ℕ} (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj]
    (ends : Fin 0 → Fin n × Fin n) (ω : Fin 0 → Perm (Fin n)) :
    ¬ Aborts Gs ends ω ∧ coverTriangles Gs ends ω = ∅ := by
  refine ⟨by simp [Aborts, usedAfter], ?_⟩
  simp [coverTriangles]

/-- If `G*` is empty and there is an edge to cover, the algorithm always aborts. -/
theorem aborts_of_bot {n : ℕ} (ends : Fin 1 → Fin n × Fin n) (ω : Fin 1 → Perm (Fin n)) :
    Aborts (⊥ : SimpleGraph (Fin n)) ends ω := by
  have h := usedAfter_succ_of_lt (⊥ : SimpleGraph (Fin n)) ends 0 ω
  simp only [Fin.val_zero, zero_add] at h
  unfold Aborts
  rw [h]
  have : available (⊥ : SimpleGraph (Fin n)) ∅ (ends 0) = ∅ := by
    ext z; simp [available, candidates]
  simp [usedAfter, this, pickFirst_empty]

/-- The path `0 - 2 - 1` as the graph `G*`. -/
def pathGs : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 2), s(1, 2)}

instance : DecidableRel pathGs.Adj := fun x y =>
  decidable_of_iff ((s(x, y) = s(0, 2) ∨ s(x, y) = s(1, 2)) ∧ x ≠ y) (by
    simp [pathGs, SimpleGraph.fromEdgeSet_adj])

/-- With `G*` the path `0 - 2 - 1` and `L = {01}`, the algorithm never aborts and returns the
single triangle `{0, 1, 2}`. -/
theorem cover_example (ω : Fin 1 → Perm (Fin 3)) :
    ¬ Aborts pathGs (fun _ => (0, 1)) ω ∧
      coverTriangles pathGs (fun _ => (0, 1)) ω = {{0, 1, 2}} := by
  have hav : available pathGs ∅ (0, 1) = {2} := by
    ext z
    fin_cases z <;> simp [available, candidates, pathGs, SimpleGraph.fromEdgeSet_adj]
  have hap : apex pathGs (fun _ => (0, 1)) 0 ω = some 2 := by
    rw [apex_eq_pickFirst (U := ∅) _ _ (by simp [usedAfter]), hav, pickFirst_singleton]
  have hU : usedAfter pathGs (fun _ => (0, 1)) 1 ω = some (∅ ∪ newEdges (0, 1) 2) :=
    (usedAfter_succ_eq_some_iff pathGs (fun _ => (0, 1)) 0 ω _).2 ⟨∅, 2, rfl, hap, rfl⟩
  refine ⟨by simp [Aborts, hU], ?_⟩
  ext T
  rw [mem_coverTriangles, mem_singleton]
  constructor
  · rintro ⟨k, z, hz, rfl⟩
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    rw [hap] at hz
    cases hz
    rfl
  · rintro rfl
    exact ⟨0, 2, hap, rfl⟩

/-! ### The hypotheses of Lemma 2.9 are satisfiable -/

theorem isPairTypical_top {n : ℕ} (hn : 17 ≤ n) :
    IsPairTypical (⊤ : SimpleGraph (Fin n)) ⊤ (6 / 100) 16 := by
  have hn2 : 2 ≤ n := by omega
  intro S Ss hSs _
  have hset : (univ.filter fun y => (∀ x ∈ Ss, (⊤ : SimpleGraph (Fin n)).Adj x y) ∧
      ∀ x ∈ S \ Ss, (⊤ : SimpleGraph (Fin n)).Adj x y) = univ \ S := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, SimpleGraph.top_adj]
    constructor
    · rintro ⟨h1, h2⟩ hy
      by_cases hys : y ∈ Ss
      · exact h1 y hys rfl
      · exact h2 y ⟨hy, hys⟩ rfl
    · intro hy
      exact ⟨fun x hx hxy => hy (hxy ▸ hSs hx), fun x hx hxy => hy (hxy ▸ hx.1)⟩
  rw [hset, density_top hn2, card_sdiff_of_subset (subset_univ _), card_univ,
    Fintype.card_fin]
  have hSn : S.card ≤ n := by simpa using card_le_univ S
  rw [Nat.cast_sub hSn]
  simp only [one_pow, one_mul]
  have hS0 : (0 : ℝ) ≤ S.card := by positivity
  have hnr : (17 : ℝ) ≤ n := by exact_mod_cast hn
  rw [show (n : ℝ) - S.card - n = -S.card by ring, abs_neg, abs_of_nonneg hS0]
  nlinarith

/-- The hypotheses of `lemma_2_9_explicit` are jointly satisfiable. -/
theorem lemma_2_9_hyps_satisfiable {n : ℕ} (hn : 17 ≤ n) :
    let G : SimpleGraph (Fin n) := ⊤
    let L : SimpleGraph (Fin n) := ⊥
    let ends : Fin 0 → Fin n × Fin n := Fin.elim0
    let c : ℝ := 1 / 100
    let c₁ : ℝ := 1 / 10 ^ 4
    let c₂ : ℝ := 1 / 100
    let γ : ℝ := 1
    IsPairTypical G G (6 * c) 16 ∧
      |density G - γ * density G ^ 3| ≤ 3 * c * (γ * density G ^ 3) ∧ 1 / 4 < γ ∧
      (∀ x y, L.Adj x y → ¬ G.Adj x y) ∧ IsBounded L c₁ ∧ IsEdgeOrdering L ends ∧
      c ≤ 1 / 100 ∧ c₁ ≤ density G ^ 12 / 10 ^ 4 ∧ c₂ = 10 ^ 2 * c₁ / density G ^ 6 ∧
      0 < c₂ ∧ 0 < n := by
  intro G L ends c c₁ c₂ γ
  have hd : density G = 1 := density_top (by omega)
  refine ⟨?_, ?_, by norm_num, fun x y h => h.elim, fun v => ?_,
    ⟨fun i => i.elim0, fun i => i.elim0, fun x y h => h.elim⟩, by norm_num, ?_, ?_,
    by norm_num, by omega⟩
  · have := isPairTypical_top hn
    have h6 : (6 : ℝ) * c = 6 / 100 := by norm_num [c]
    rw [h6]
    exact this
  · rw [hd]; norm_num [γ, c]
  · have hnr : (17 : ℝ) ≤ n := by exact_mod_cast hn
    have : nbrCount L v = 0 := by simp [nbrCount, L]
    rw [this]
    norm_num [c₁]
    linarith
  · rw [hd]; norm_num [c₁]
  · rw [hd]; norm_num [c₂, c₁]

end CoverStep

end Keevash
