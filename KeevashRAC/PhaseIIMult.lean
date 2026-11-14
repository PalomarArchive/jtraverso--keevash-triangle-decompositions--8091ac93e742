/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.PhaseMu
public import KeevashRAC.OctaDisj

/-!
# The constant values of Phase II and the Phase I loads

The six constant values of the configuration of pair `i = ((k, j), (k', j'))` are labels of
vertices of the Phase I configurations of steps `k` and `k'` lying on new edges: `π(a_{j+1})`,
`π(a_{j+2})` (base vertices of `k`), `h₁ k j`, `h₁ k' j'` (variable vertices), and
`π(a_{j+1}) + h₁ k' j'`, `π(a_{j+2}) + h₁ k' j'` (completion vertices of the negative step `k'`,
since `a_{j+1}, a_{j+2}` are the ends of the shared edge). So a value `u` that is constant for
pair `i` is hit by a new edge of step `k` or of step `k'` (`one_le_hit_pair`), and, as each step
is in at most three pairs on each side, the Phase II multiplicity is at most six times the Phase I
vertex load (`sum_indII_le`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset Keevash Keevash.Octa

namespace Comp

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]

theorem shI_vert_new (s : ℤ) : ∀ j : Fin 3,
    (∃ p ∈ (shI s).newE, p.1 = j.castLE (by norm_num) ∨ p.2 = j.castLE (by norm_num)) ∧
    (∃ p ∈ (shI s).newE, p.1 = 3 + (j.castLE (by norm_num) : Fin 15) ∨
      p.2 = 3 + (j.castLE (by norm_num) : Fin 15)) := by
  unfold shI; split_ifs <;> decide +kernel

theorem compIdx_new : ∀ l j : Fin 3, l ≠ j →
    ∃ p ∈ shapeIN.newE, p.1 = compIdx l j ∨ p.2 = compIdx l j := by
  decide +kernel

theorem ne_add_one (j : Fin 3) : j + 1 ≠ j := by fin_cases j <;> decide

theorem ne_add_two (j : Fin 3) : j + 2 ≠ j := by fin_cases j <;> decide

variable [NeZero n] (π : Fin n → F) {t r : ℕ} (tri : Fin t → Fin 3 → Fin n) (sg : Fin t → ℤ)
  (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)) (h₁ : ℕ → Fin 3 → F)

theorem labI_base1 (k : Fin t) (y : Fin 3 → F) (j : Fin 3) :
    labI π tri sg k y (j.castLE (by norm_num)) = π (tri k j) := by
  unfold labI
  rw [(shI_low (sg k) j).1]
  simp [sval, betaI]

theorem labI_var (k : Fin t) (y : Fin 3 → F) (j : Fin 3) :
    labI π tri sg k y (3 + (j.castLE (by norm_num) : Fin 15)) = y j := by
  unfold labI
  rw [(shI_low (sg k) j).2]
  simp [sval]

/-- A label of a vertex on a new edge of step `k` is hit by that step. -/
theorem one_le_hitI (k : Fin t) (h : ℕ → Fin 3 → F) (y : Fin 3 → F) {v : Fin 15}
    (hv : ∃ p ∈ (shI (sg k)).newE, p.1 = v ∨ p.2 = v) {u : F}
    (hu : labI π tri sg k y v = u) : 1 ≤ hitI π tri sg k h (Sum.inl u) y := by
  classical
  unfold hitI
  rw [dif_pos k.2]
  obtain ⟨p, hp, hpv⟩ := hv
  have : 0 < (shI (sg ⟨(k : ℕ), k.2⟩)).toL.hitV (betaI π tri ⟨(k : ℕ), k.2⟩) y u := by
    refine card_pos.2 ⟨p, mem_filter.2 ⟨hp, ?_⟩⟩
    unfold labI at hu
    rcases hpv with rfl | rfl
    · exact Or.inl hu
    · exact Or.inr hu
  dsimp only
  exact_mod_cast Nat.succ_le_of_lt this

/-- The hit of step `k` by the value `u`, with the Phase I choices `h₁`. -/
noncomputable def hk1 (u : F) (k : Fin t) : ℝ := hitI π tri sg k h₁ (Sum.inl u) (h₁ k)

theorem hk1_nonneg (u : F) (k : Fin t) : 0 ≤ hk1 π tri sg h₁ u k :=
  hitI_nonneg π tri sg _ _ _ _

variable {Φ : Finset (Fin n) → ℤ} {L : SimpleGraph (Fin n)}

/-- **A constant value of a pair is hit by one of its two steps.** -/
theorem one_le_hit_pair (hP : IsPairing tri sg L pr) (i : Fin r) {u : F}
    (hu : u ∈ cvalsII π tri pr h₁ i) :
    1 ≤ hk1 π tri sg h₁ u (pr i).1.1 + hk1 π tri sg h₁ u (pr i).2.1 := by
  have h0 := hk1_nonneg π tri sg h₁ u (pr i).1.1
  have h0' := hk1_nonneg π tri sg h₁ u (pr i).2.1
  set k := (pr i).1.1 with hk
  set j := (pr i).1.2 with hj
  set k' := (pr i).2.1 with hk'
  set j' := (pr i).2.2 with hj'
  have hneg : sg k' ≠ 1 := by rw [hk', hP.neg i]; decide
  -- the shared edge
  have hedge : ∀ m, m = j + 1 ∨ m = j + 2 → ∃ l, l ≠ j' ∧ tri k m = tri k' l := by
    intro m hm
    have hmem : tri k m ∈ oppEdge (tri k') j' := by
      rw [hk, hk', hj', ← hP.edge i, ← hj]
      unfold oppEdge
      rcases hm with rfl | rfl <;> simp
    unfold oppEdge at hmem
    rcases mem_insert.1 hmem with h | h
    · exact ⟨j' + 1, ne_add_one j', h⟩
    · exact ⟨j' + 2, ne_add_two j', mem_singleton.1 h⟩
  have base : ∀ m, m = j + 1 ∨ m = j + 2 → u = π (tri k m) →
      1 ≤ hk1 π tri sg h₁ u k := by
    intro m _ hum
    exact one_le_hitI π tri sg k h₁ (h₁ k) ((shI_vert_new (sg k) m).1)
      (by rw [labI_base1, hum])
  have var : ∀ (k₀ : Fin t) (j₀ : Fin 3), u = h₁ k₀ j₀ → 1 ≤ hk1 π tri sg h₁ u k₀ := by
    intro k₀ j₀ hu₀
    exact one_le_hitI π tri sg k₀ h₁ (h₁ k₀) ((shI_vert_new (sg k₀) j₀).2)
      (by rw [labI_var, hu₀])
  have comp : ∀ m, m = j + 1 ∨ m = j + 2 → u = π (tri k m) + h₁ k' j' →
      1 ≤ hk1 π tri sg h₁ u k' := by
    intro m hm hum
    obtain ⟨l, hl, hkl⟩ := hedge m hm
    refine one_le_hitI π tri sg k' h₁ (h₁ k') ?_ (by rw [labI_comp tri sg k' hneg _ hl, ← hkl, hum])
    rw [shI_neg hneg]
    exact compIdx_new l j' hl
  unfold cvalsII constII at hu
  simp only [mem_image, mem_insert, mem_singleton] at hu
  obtain ⟨B, hB, hBu⟩ := hu
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  · have := base (j + 1) (Or.inl rfl) (by rw [← hBu]; simp [betaII, hk, hj, hk', hj']); linarith
  · have := base (j + 2) (Or.inr rfl) (by rw [← hBu]; simp [betaII, hk, hj, hk', hj']); linarith
  · have := var k j (by rw [← hBu]; simp [betaII, hk, hj, hk', hj']); linarith
  · have := var k' j' (by rw [← hBu]; simp [betaII, hk, hj, hk', hj']); linarith
  · have := comp (j + 1) (Or.inl rfl) (by rw [← hBu]; simp [betaII, hk, hj, hk', hj']); linarith
  · have := comp (j + 2) (Or.inr rfl) (by rw [← hBu]; simp [betaII, hk, hj, hk', hj']); linarith

/-- A sum over the pairs of a function of one side is at most three times the sum over the
steps. -/
theorem sum_side_le (f : Fin t → ℝ) (hf : ∀ k, 0 ≤ f k) (side : Fin r → Fin t × Fin 3)
    (hinj : Function.Injective side) :
    ∑ i, f (side i).1 ≤ 3 * ∑ k, f k := by
  classical
  calc ∑ i, f (side i).1 = ∑ x ∈ univ.image side, f x.1 := by
        rw [sum_image fun a _ b _ h => hinj h]
    _ ≤ ∑ x : Fin t × Fin 3, f x.1 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hf x.1
    _ = 3 * ∑ k, f k := by
        rw [Fintype.sum_prod_type]
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_sum]
        norm_num

/-- **The Phase II multiplicity is at most six times the Phase I vertex load.** -/
theorem sum_indII_le (hP : IsPairing tri sg L pr) (w : TestW F) :
    ∑ i : Fin r, indII π tri pr h₁ i w ≤
      6 * (match w with
        | Sum.inl u => load (hitI π tri sg) t h₁ (Sum.inl u)
        | Sum.inr (Sum.inl s) => load (hitI π tri sg) t h₁ (Sum.inl s)
        | Sum.inr (Sum.inr _) => 0) := by
  classical
  have key : ∀ u : F, ∑ i : Fin r, (if u ∈ cvalsII π tri pr h₁ i then (1 : ℝ) else 0) ≤
      6 * load (hitI π tri sg) t h₁ (Sum.inl u) := by
    intro u
    have hi : ∀ i, (if u ∈ cvalsII π tri pr h₁ i then (1 : ℝ) else 0) ≤
        hk1 π tri sg h₁ u (pr i).1.1 + hk1 π tri sg h₁ u (pr i).2.1 := by
      intro i
      split_ifs with hu
      · exact one_le_hit_pair π tri sg pr h₁ hP i hu
      · exact add_nonneg (hk1_nonneg π tri sg h₁ u _) (hk1_nonneg π tri sg h₁ u _)
    refine (sum_le_sum fun i _ => hi i).trans ?_
    rw [sum_add_distrib]
    have h1 := sum_side_le (hk1 π tri sg h₁ u) (hk1_nonneg π tri sg h₁ u) (fun i => (pr i).1)
      hP.injp
    have h2 := sum_side_le (hk1 π tri sg h₁ u) (hk1_nonneg π tri sg h₁ u) (fun i => (pr i).2)
      hP.injn
    have hl : ∑ k, hk1 π tri sg h₁ u k = load (hitI π tri sg) t h₁ (Sum.inl u) := by
      unfold load hk1
      rw [sum_range]
    rw [hl] at h1 h2
    linarith
  rcases w with u | s | v
  · exact key u
  · exact key s
  · simp only [indII, sum_const_zero]
    norm_num

end Comp

end KeevashRAC
