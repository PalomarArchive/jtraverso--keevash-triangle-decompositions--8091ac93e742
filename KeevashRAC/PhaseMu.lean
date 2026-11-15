/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.PhaseIIRun
public import KeevashRAC.ShuffleMu

/-!
# Total expected hits in Phases I and II

* Phase I: summing `qStepI_le` over the steps, `muTot ≤ 144/Nc (t |F|² + |F|³ K)` where `K` bounds
  the number of steps whose base triangle has a vertex labelled by the test value
  (`muTot_I_le`); with `π` injective, `K` is the maximal number of listed triangles at a vertex
  (`sum_indI_le`).
* Phase II: every constant vertex label (and every constant label sum of a new edge) of the
  configuration of pair `i` is one of the six values `cvalsII i` (`shapeII_mu`); the per-step
  bound `qStepII_le` and the total `muTot_II_le ≤ 120/Nc (r |F| + |F|² K)` where `K` bounds the
  number of pairs whose constant values contain the test value.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset Keevash

namespace Comp

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]
variable [NeZero n] (π : Fin n → F) (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] {t r : ℕ}
  (tri : Fin t → Fin 3 → Fin n) (sg : Fin t → ℤ) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3))
  (QI : Fin t → (ℕ → Fin 3 → F) → (Fin 3 → F) → Prop)

/-! ### Phase I -/

/-- **Total expected hits of Phase I.** -/
theorem muTot_I_le {Nc : ℝ} (hNc : 0 < Nc)
    (hcount : ∀ k < t, ∀ h, Nc ≤ (candI π Gs tri sg pr QI k h).card) (h : ℕ → Fin 3 → F)
    (w : TestW F) {K : ℝ} (hK : ∑ k : Fin t, indI π tri k w ≤ K) :
    muTot (candI π Gs tri sg pr QI) (hitI π tri sg) t h w ≤
      144 / Nc * (t * (Fintype.card F : ℝ) ^ 2 + (Fintype.card F : ℝ) ^ 3 * K) := by
  classical
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Fintype.card F := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; exact Nat.cast_nonneg _
  obtain ⟨x, hx⟩ : ∃ x : Fin t → ℝ, ∀ k, x k = indI π tri k w := ⟨_, fun _ => rfl⟩
  have hK' : ∑ k, x k ≤ K := by simp only [hx]; exact hK
  unfold muTot
  rw [sum_range]
  have hs : ∀ k : Fin t, qStep (candI π Gs tri sg pr QI) (hitI π tri sg) k h w ≤
      144 / Nc * (q ^ 2 + q ^ 3 * x k) := by
    intro k
    have := qStepI_le π Gs tri sg pr QI hNc k k.2 h (hcount k k.2 h) w
    rw [← hq, ← hx k] at this
    exact this
  refine (sum_le_sum fun k _ => hs k).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
    ← hq]
  have hN : 0 ≤ 144 / Nc := by positivity
  have h3 : 0 ≤ q ^ 3 := by positivity
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hK' h3)) hN

/-- The base multiplicity of Phase I: at most the number of listed triangles at a vertex. -/
theorem sum_indI_le (hπ : Function.Injective π) {Dt : ℕ}
    (hdeg : ∀ x : Fin n, (univ.filter fun k : Fin t => ∃ j, tri k j = x).card ≤ Dt) (w : TestW F) :
    ∑ k : Fin t, indI π tri k w ≤ Dt := by
  classical
  have key : ∀ u : F, ∑ k : Fin t, (if ∃ j, π (tri k j) = u then (1 : ℝ) else 0) ≤ Dt := by
    intro u
    rw [sum_boole]
    by_cases hu : ∃ x, π x = u
    · obtain ⟨x, rfl⟩ := hu
      have e : (univ.filter fun k : Fin t => ∃ j, π (tri k j) = π x) =
          univ.filter fun k : Fin t => ∃ j, tri k j = x := by
        ext k; simp only [mem_filter, mem_univ, true_and, hπ.eq_iff]
      rw [e]
      exact_mod_cast hdeg x
    · have e : (univ.filter fun k : Fin t => ∃ j, π (tri k j) = u) = ∅ := by
        ext k
        simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨j, hj⟩
        exact hu ⟨_, hj⟩
      rw [e, card_empty, Nat.cast_zero]
      exact Nat.cast_nonneg _
  rcases w with u | s | v
  · exact key u
  · exact key s
  · simp only [indI, sum_const_zero]
    exact Nat.cast_nonneg _

/-! ### Phase II -/

variable (QII : Fin r → (Fin 2 → F) → Prop) (h₁ : ℕ → Fin 3 → F)

/-- The constant values of the configuration of pair `i`. -/
def cvalsII (i : Fin r) : Finset F := constII.image fun B => ∑ b ∈ B, betaII π tri pr h₁ i b

/-- Whether the test set `w` is a constant value of pair `i`. -/
def indII (i : Fin r) (w : TestW F) : ℝ :=
  match w with
  | Sum.inl u => if u ∈ cvalsII π tri pr h₁ i then 1 else 0
  | Sum.inr (Sum.inl s) => if s ∈ cvalsII π tri pr h₁ i then 1 else 0
  | Sum.inr (Sum.inr _) => 0

theorem indII_nonneg (i : Fin r) (w : TestW F) : 0 ≤ indII π tri pr h₁ i w := by
  unfold indII; rcases w with u | s | v <;> dsimp only <;> (try split_ifs) <;> norm_num

/-- **The expected hits of a Phase II step.** -/
theorem qStepII_le {Nc : ℝ} (hNc : 0 < Nc) (i : ℕ) (hi : i < r) (h : ℕ → Fin 2 → F)
    (hcount : Nc ≤ (candII π Gs tri pr QII h₁ i h).card) (w : TestW F) :
    qStep (candII π Gs tri pr QII h₁) (hitII π tri pr h₁) i h w ≤
      120 / Nc * ((Fintype.card F : ℝ) + (Fintype.card F : ℝ) ^ 2 * indII π tri pr h₁ ⟨i, hi⟩ w) := by
  classical
  have hmu := shapeII_mu
  have hcard : shapeII.newE.card = 30 := shapeII_card_newE
  have hoct : (shapeII.nOct : ℝ) = 4 := by norm_num [shapeII]
  set σ := shapeII with hσ
  set A := candII π Gs tri pr QII h₁ i h
  set β := betaII π tri pr h₁ ⟨i, hi⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Fintype.card F := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; exact Nat.cast_nonneg _
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = indII π tri pr h₁ ⟨i, hi⟩ w := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact indII_nonneg π tri pr h₁ _ w
  have hqx : 0 ≤ q ^ 2 * x := mul_nonneg (pow_nonneg hq0 2) hx0
  rw [← hq, ← hx]
  have hA : (0 : ℝ) < A.card := lt_of_lt_of_le hNc hcount
  have hcv : ∀ (B : Finset (Fin 4)), B ∈ constII → ∀ u : F, ∑ b ∈ B, β b = u →
      u ∈ cvalsII π tri pr h₁ ⟨i, hi⟩ := fun B hB u hu => mem_image.2 ⟨B, hB, hu⟩
  have hsum : ∑ y ∈ A, hitII π tri pr h₁ i h w y ≤ 60 * (q + q ^ 2 * x) := by
    rcases w with u | s | v
    · have hxu : x = if u ∈ cvalsII π tri pr h₁ ⟨i, hi⟩ then 1 else 0 := hx
      simp_rw [show ∀ y, hitII π tri pr h₁ i h (Sum.inl u) y =
          (σ.toL.hitV β y u : ℝ) from fun y => by unfold hitII; rw [dif_pos hi]]
      have hs := σ.toL.sum_hitV_le β A u
      simp only [CShape.toL] at hs
      refine hs.trans ?_
      have hv : ∀ v : Fin 15, (if (σ.vx v).2 = ∅ ∧ scst β (σ.vx v) = u then
          (Fintype.card F : ℝ) ^ 2 else 0) ≤ q ^ 2 * x := by
        intro v
        split_ifs with h1
        · rw [← hq, hxu, if_pos (hcv _ (hmu.1 v h1.1) u h1.2), mul_one]
        · exact hqx
      have hp : ∀ p ∈ σ.newE, 2 * (Fintype.card F : ℝ) ^ (2 - 1) +
          ((if (σ.vx p.1).2 = ∅ ∧ scst β (σ.vx p.1) = u then (Fintype.card F : ℝ) ^ 2 else 0) +
           (if (σ.vx p.2).2 = ∅ ∧ scst β (σ.vx p.2) = u then (Fintype.card F : ℝ) ^ 2 else 0)) ≤
          2 * (q + q ^ 2 * x) := by
        intro p _
        have h1 := hv p.1
        have h2 := hv p.2
        rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
        linarith
      refine (sum_le_sum hp).trans ?_
      rw [sum_const, hcard, nsmul_eq_mul]
      push_cast
      linarith
    · have hxs : x = if s ∈ cvalsII π tri pr h₁ ⟨i, hi⟩ then 1 else 0 := hx
      simp_rw [show ∀ y, hitII π tri pr h₁ i h (Sum.inr (Sum.inl s)) y =
          (σ.toL.hitL β y s : ℝ) from fun y => by unfold hitII; rw [dif_pos hi]]
      have hs := σ.toL.sum_hitL_le β A s
      simp only [CShape.toL] at hs
      refine hs.trans ?_
      have hp : ∀ p ∈ σ.newE, (Fintype.card F : ℝ) ^ (2 - 1) +
          (if (sadd (σ.vx p.1) (σ.vx p.2)).2 = ∅ ∧ scst β (sadd (σ.vx p.1) (σ.vx p.2)) = s then
            (Fintype.card F : ℝ) ^ 2 else 0) ≤ 2 * (q + q ^ 2 * x) := by
        intro p hp
        have h1 : (if (sadd (σ.vx p.1) (σ.vx p.2)).2 = ∅ ∧
              scst β (sadd (σ.vx p.1) (σ.vx p.2)) = s then
            (Fintype.card F : ℝ) ^ 2 else 0) ≤ q ^ 2 * x := by
          split_ifs with h1
          · rw [← hq, hxs, if_pos (hcv _ (hmu.2.1 p hp h1.1) s h1.2), mul_one]
          · exact hqx
        rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
        linarith
      refine (sum_le_sum hp).trans ?_
      rw [sum_const, hcard, nsmul_eq_mul]
      push_cast
      linarith
    · simp_rw [show ∀ y, hitII π tri pr h₁ i h (Sum.inr (Sum.inr v)) y =
          (σ.hitT β y v : ℝ) from fun y => by unfold hitII; rw [dif_pos hi]]
      have hs := σ.sum_hitT_le β hmu.2.2 A v
      rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, ← hq, hoct] at hs
      linarith
  unfold qStep
  rw [div_le_iff₀ hA]
  have hrhs : 0 ≤ 120 / Nc * (q + q ^ 2 * x) := by positivity
  calc 2 * ∑ y ∈ A, hitII π tri pr h₁ i h w y ≤ 2 * (60 * (q + q ^ 2 * x)) := by linarith
    _ = 120 / Nc * (q + q ^ 2 * x) * Nc := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcount hrhs

/-- **Total expected hits of Phase II.** -/
theorem muTot_II_le {Nc : ℝ} (hNc : 0 < Nc)
    (hcount : ∀ i < r, ∀ h, Nc ≤ (candII π Gs tri pr QII h₁ i h).card) (h : ℕ → Fin 2 → F)
    (w : TestW F) {K : ℝ} (hK : ∑ i : Fin r, indII π tri pr h₁ i w ≤ K) :
    muTot (candII π Gs tri pr QII h₁) (hitII π tri pr h₁) r h w ≤
      120 / Nc * (r * (Fintype.card F : ℝ) + (Fintype.card F : ℝ) ^ 2 * K) := by
  classical
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Fintype.card F := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; exact Nat.cast_nonneg _
  obtain ⟨x, hx⟩ : ∃ x : Fin r → ℝ, ∀ i, x i = indII π tri pr h₁ i w := ⟨_, fun _ => rfl⟩
  have hK' : ∑ i, x i ≤ K := by simp only [hx]; exact hK
  unfold muTot
  rw [sum_range]
  have hs : ∀ i : Fin r, qStep (candII π Gs tri pr QII h₁) (hitII π tri pr h₁) i h w ≤
      120 / Nc * (q + q ^ 2 * x i) := by
    intro i
    have := qStepII_le π Gs tri pr QII h₁ hNc i i.2 h (hcount i i.2 h) w
    rw [← hq, ← hx i] at this
    exact this
  refine (sum_le_sum fun i _ => hs i).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
    ← hq]
  have hN : 0 ≤ 120 / Nc := by positivity
  have h2 : 0 ≤ q ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hK' h2)) hN

end Comp

end KeevashRAC
