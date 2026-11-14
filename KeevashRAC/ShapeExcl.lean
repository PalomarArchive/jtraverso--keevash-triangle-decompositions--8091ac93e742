/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.Shape

/-!
# Exclusions in linear shapes

The number of variable values `y` for which some new edge of a shape lands in a given set `X` of
label pairs is at most `|N| (2 |X| |F|^(g-2) + (2 Lm + 2 Dm) |F|^(g-1))`, where `Lm` bounds the
number of pairs of `X` on any line (pairs with a given label sum) and `Dm` bounds the number of
pairs of `X` at any label (`LShape.card_excl_le`).
-/

@[expose] public section

namespace KeevashRAC

open Finset

variable {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]
variable {nb g m : ℕ} (σ : LShape nb g m) (β : Fin nb → F)

theorem filter_lab_eq_subset {s t : SVtx nb g} (u w : F) :
    (univ.filter fun y : Fin g → F => s(sval β y s, sval β y t) = s(u, w)) ⊆
      (univ.filter fun y : Fin g → F => sval β y s = u ∧ sval β y t = w) ∪
        (univ.filter fun y : Fin g → F => sval β y s = w ∧ sval β y t = u) := by
  intro y hy
  simp only [mem_filter, mem_univ, true_and, mem_union, Sym2.eq_iff] at hy ⊢
  rcases hy with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.1, h.2⟩

/-- The number of `y` for which a nonconstant vertex lies in a given pair. -/
theorem card_mem_pair_le {s : SVtx nb g} (hs : s.2.Nonempty) (e : Sym2 F) :
    ((univ.filter fun y : Fin g → F => sval β y s ∈ e).card : ℝ) ≤
      2 * (Fintype.card F : ℝ) ^ (g - 1) := by
  induction e using Sym2.ind with
  | h u w =>
    have hsub : (univ.filter fun y : Fin g → F => sval β y s ∈ s(u, w)) ⊆
        (univ.filter fun y : Fin g → F => sval β y s = u) ∪
          (univ.filter fun y : Fin g → F => sval β y s = w) := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and, Sym2.mem_iff, mem_union] at hy ⊢
      exact hy
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_vx_eq β hs, card_vx_eq β hs] at this
    have : ((univ.filter fun y : Fin g → F => sval β y s ∈ s(u, w)).card : ℝ) ≤
        (Fintype.card F ^ (g - 1) + Fintype.card F ^ (g - 1) : ℕ) := by exact_mod_cast this
    push_cast at this
    linarith

/-- A union bound over a filtered family. -/
theorem card_le_sum_mem {X' : Finset (Sym2 F)} {P : (Fin g → F) → Prop} [DecidablePred P]
    {s : SVtx nb g} (hs : s.2.Nonempty)
    (hsub : (univ.filter P) ⊆ X'.biUnion fun e => univ.filter fun y : Fin g → F => sval β y s ∈ e) :
    ((univ.filter P).card : ℝ) ≤ X'.card * (2 * (Fintype.card F : ℝ) ^ (g - 1)) := by
  calc ((univ.filter P).card : ℝ)
      ≤ ∑ e ∈ X', ((univ.filter fun y : Fin g → F => sval β y s ∈ e).card : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ e ∈ X', 2 * (Fintype.card F : ℝ) ^ (g - 1) :=
        sum_le_sum fun e _ => card_mem_pair_le β hs e
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Pairs `y` whose new edge `p` lands in a set `X` of label pairs. -/
theorem LShape.card_lab_mem_le (X : Finset (Sym2 F)) {Lm Dm : ℕ} {p : Fin m × Fin m}
    (hL : (σ.vx p.1).2 = (σ.vx p.2).2 → ∀ s, lineCnt X s ≤ Lm) (hD : ∀ u, degCnt X u ≤ Dm)
    (hp : (σ.vx p.1).2.Nonempty ∨ (σ.vx p.2).2.Nonempty) :
    ((univ.filter fun y : Fin g → F => σ.lab β y p ∈ X).card : ℝ) ≤
      2 * X.card * (Fintype.card F : ℝ) ^ (g - 2) +
        (2 * Lm + 2 * Dm) * (Fintype.card F : ℝ) ^ (g - 1) := by
  classical
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = σ.vx p.1 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = σ.vx p.2 := ⟨_, rfl⟩
  rw [← hs1, ← hs2] at hp
  have hlab : ∀ y, σ.lab β y p = s(sval β y s1, sval β y s2) := by
    intro y; unfold LShape.lab; rw [hs1, hs2]
  have hF1 : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ (g - 1) := by positivity
  have hF2 : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ (g - 2) := by positivity
  have hX : (0 : ℝ) ≤ 2 * X.card * (Fintype.card F : ℝ) ^ (g - 2) := by positivity
  have hLm : (0 : ℝ) ≤ 2 * Lm * (Fintype.card F : ℝ) ^ (g - 1) := by positivity
  have hDm : (0 : ℝ) ≤ 2 * Dm * (Fintype.card F : ℝ) ^ (g - 1) := by positivity
  by_cases h1 : s1.2.Nonempty
  · by_cases h2 : s2.2.Nonempty
    · by_cases h12 : s1.2 = s2.2
      · -- constant sum: only the line of sum `c` matters
        obtain ⟨c, hc⟩ : ∃ c, c = scst β (sadd s1 s2) := ⟨_, rfl⟩
        have hsc : ∀ y, sval β y s1 + sval β y s2 = c := by
          intro y
          rw [← sval_sadd, hc]
          unfold sval scst sadd
          simp [h12]
        have hsub : (univ.filter fun y : Fin g → F => σ.lab β y p ∈ X) ⊆
            (X.filter fun e => psum e = c).biUnion fun e =>
              univ.filter fun y : Fin g → F => sval β y s1 ∈ e := by
          intro y hy
          simp only [mem_filter, mem_univ, true_and] at hy
          simp only [mem_biUnion, mem_filter, mem_univ, true_and]
          refine ⟨σ.lab β y p, ⟨hy, ?_⟩, ?_⟩
          · rw [hlab]; unfold psum; simp only [Sym2.lift_mk]; exact hsc y
          · rw [hlab]; exact Sym2.mem_mk_left _ _
        have := card_le_sum_mem β h1 hsub
        have hl : ((X.filter fun e => psum e = c).card : ℝ) ≤ Lm := by
          exact_mod_cast hL (by rw [← hs1, ← hs2]; exact h12) c
        have : ((univ.filter fun y : Fin g → F => σ.lab β y p ∈ X).card : ℝ) ≤
            Lm * (2 * (Fintype.card F : ℝ) ^ (g - 1)) :=
          this.trans (mul_le_mul_of_nonneg_right hl (by positivity))
        nlinarith
      · -- two independent equations for each `e`
        have hsub : (univ.filter fun y : Fin g → F => σ.lab β y p ∈ X) ⊆
            X.biUnion fun e => univ.filter fun y : Fin g → F => σ.lab β y p = e := by
          intro y hy
          simp only [mem_filter, mem_univ, true_and] at hy
          exact mem_biUnion.2 ⟨_, hy, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
        have hcard : ∀ e ∈ X, ((univ.filter fun y : Fin g → F => σ.lab β y p = e).card : ℝ) ≤
            2 * (Fintype.card F : ℝ) ^ (g - 2) := by
          intro e _
          induction e using Sym2.ind with
          | h u w =>
            have hs : (univ.filter fun y : Fin g → F => σ.lab β y p = s(u, w)) =
                univ.filter fun y : Fin g → F => s(sval β y s1, sval β y s2) = s(u, w) := by
              ext y; simp [hlab]
            rw [hs]
            have := (card_le_card (filter_lab_eq_subset β (s := s1) (t := s2) u w)).trans
              (card_union_le _ _)
            have h3 := card_pair_le β h1 h2 h12 u w
            have h4 := card_pair_le β h1 h2 h12 w u
            have : ((univ.filter fun y : Fin g → F =>
                s(sval β y s1, sval β y s2) = s(u, w)).card : ℝ) ≤
                (Fintype.card F ^ (g - 2) + Fintype.card F ^ (g - 2) : ℕ) := by
              exact_mod_cast this.trans (add_le_add h3 h4)
            push_cast at this
            linarith
        have : ((univ.filter fun y : Fin g → F => σ.lab β y p ∈ X).card : ℝ) ≤
            2 * X.card * (Fintype.card F : ℝ) ^ (g - 2) := by
          calc ((univ.filter fun y : Fin g → F => σ.lab β y p ∈ X).card : ℝ)
              ≤ ∑ e ∈ X, ((univ.filter fun y : Fin g → F => σ.lab β y p = e).card : ℝ) := by
                exact_mod_cast (card_le_card hsub).trans card_biUnion_le
            _ ≤ ∑ e ∈ X, 2 * (Fintype.card F : ℝ) ^ (g - 2) := sum_le_sum hcard
            _ = 2 * X.card * (Fintype.card F : ℝ) ^ (g - 2) := by
                rw [sum_const, nsmul_eq_mul]; ring
        nlinarith
    · -- `s2` constant: only the pairs of `X` at its label
      rw [not_nonempty_iff_eq_empty] at h2
      obtain ⟨u0, hu0⟩ : ∃ u0, u0 = scst β s2 := ⟨_, rfl⟩
      have hs2c : ∀ y, sval β y s2 = u0 := fun y => by rw [hu0]; unfold sval scst; simp [h2]
      have hsub : (univ.filter fun y : Fin g → F => σ.lab β y p ∈ X) ⊆
          (X.filter fun e => u0 ∈ e).biUnion fun e =>
            univ.filter fun y : Fin g → F => sval β y s1 ∈ e := by
        intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy
        simp only [mem_biUnion, mem_filter, mem_univ, true_and]
        refine ⟨σ.lab β y p, ⟨hy, ?_⟩, ?_⟩
        · rw [hlab, ← hs2c y]; exact Sym2.mem_mk_right _ _
        · rw [hlab]; exact Sym2.mem_mk_left _ _
      have := card_le_sum_mem β h1 hsub
      have hd : ((X.filter fun e => u0 ∈ e).card : ℝ) ≤ Dm := by exact_mod_cast hD u0
      have : ((univ.filter fun y : Fin g → F => σ.lab β y p ∈ X).card : ℝ) ≤
          Dm * (2 * (Fintype.card F : ℝ) ^ (g - 1)) :=
        this.trans (mul_le_mul_of_nonneg_right hd (by positivity))
      nlinarith
  · -- `s1` constant, so `s2` is not
    have h2 : s2.2.Nonempty := hp.resolve_left h1
    rw [not_nonempty_iff_eq_empty] at h1
    obtain ⟨u0, hu0⟩ : ∃ u0, u0 = scst β s1 := ⟨_, rfl⟩
    have hs1c : ∀ y, sval β y s1 = u0 := fun y => by rw [hu0]; unfold sval scst; simp [h1]
    have hsub : (univ.filter fun y : Fin g → F => σ.lab β y p ∈ X) ⊆
        (X.filter fun e => u0 ∈ e).biUnion fun e =>
          univ.filter fun y : Fin g → F => sval β y s2 ∈ e := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      simp only [mem_biUnion, mem_filter, mem_univ, true_and]
      refine ⟨σ.lab β y p, ⟨hy, ?_⟩, ?_⟩
      · rw [hlab, ← hs1c y]; exact Sym2.mem_mk_left _ _
      · rw [hlab]; exact Sym2.mem_mk_right _ _
    have := card_le_sum_mem β h2 hsub
    have hd : ((X.filter fun e => u0 ∈ e).card : ℝ) ≤ Dm := by exact_mod_cast hD u0
    have : ((univ.filter fun y : Fin g → F => σ.lab β y p ∈ X).card : ℝ) ≤
        Dm * (2 * (Fintype.card F : ℝ) ^ (g - 1)) :=
      this.trans (mul_le_mul_of_nonneg_right hd (by positivity))
    nlinarith

/-- **Exclusions.** The number of `y ∈ A` for which some new edge lands in `X`. -/
theorem LShape.card_excl_le (A : Finset (Fin g → F)) (X : Finset (Sym2 F)) {Lm Dm : ℕ}
    (hL : ∀ p ∈ σ.N, (σ.vx p.1).2 = (σ.vx p.2).2 → ∀ s, lineCnt X s ≤ Lm)
    (hD : ∀ u, degCnt X u ≤ Dm)
    (hN : ∀ p ∈ σ.N, (σ.vx p.1).2.Nonempty ∨ (σ.vx p.2).2.Nonempty) :
    ((A.filter fun y => ∃ p ∈ σ.N, σ.lab β y p ∈ X).card : ℝ) ≤
      σ.N.card * (2 * X.card * (Fintype.card F : ℝ) ^ (g - 2) +
        (2 * Lm + 2 * Dm) * (Fintype.card F : ℝ) ^ (g - 1)) := by
  classical
  have hsub : (A.filter fun y => ∃ p ∈ σ.N, σ.lab β y p ∈ X) ⊆
      σ.N.biUnion fun p => univ.filter fun y : Fin g → F => σ.lab β y p ∈ X := by
    intro y hy
    simp only [mem_filter] at hy
    obtain ⟨p, hp, hpX⟩ := hy.2
    exact mem_biUnion.2 ⟨p, hp, mem_filter.2 ⟨mem_univ _, hpX⟩⟩
  calc ((A.filter fun y => ∃ p ∈ σ.N, σ.lab β y p ∈ X).card : ℝ)
      ≤ ∑ p ∈ σ.N, ((univ.filter fun y : Fin g → F => σ.lab β y p ∈ X).card : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ p ∈ σ.N, (2 * X.card * (Fintype.card F : ℝ) ^ (g - 2) +
          (2 * Lm + 2 * Dm) * (Fintype.card F : ℝ) ^ (g - 1)) :=
        sum_le_sum fun p hp => σ.card_lab_mem_le β X (hL p hp) hD (hN p hp)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end KeevashRAC
