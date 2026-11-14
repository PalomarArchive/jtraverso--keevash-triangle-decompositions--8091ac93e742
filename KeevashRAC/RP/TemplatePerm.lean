/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import KeevashRAC.PL.Permutation

/-!
# Uniform random permutations: prescribed values, classes, conditional Azuma

Tools for the proof of Keevash's Lemma 2.4.

* `card_perm_prescribed`: for embeddings `p q : β ↪ α`, exactly `(|α| - |β|)!` permutations
  `τ` of `α` satisfy `τ ∘ p = q`.
* `permClass A σ`: the permutations agreeing with `σ` on the set `A`; it has `(|α| - |A|)!`
  elements (`card_permClass`) and is parametrised by `Perm {x // x ∉ A}` acting on the right
  (`sum_permClass_eq`).  Summing over all permutations is the same as summing their class means
  (`sum_eq_sum_classMean`).
* `card_tail_le_of_classMean`: **conditional Azuma**.  If `f` changes by at most `b` under right
  composition with a transposition of two points outside `A`, and every class mean of `f` is
  within `δ` of `μ`, then `P(|f - μ| > δ + t) ≤ 2 exp(-t² / (2 m b²))` (this is how the paper
  applies Lemma 2.6 "on `[n] \ S`", i.e. conditionally on the values on `S`).
-/

@[expose] public section

namespace Keevash

open Finset Equiv

/-! ### Prescribed values -/

section Prescribed

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]

/-- The fibre of `τ ↦ τ ∘ p` over `q`. -/
lemma card_fibre_eq (p q q' : β ↪ α) :
    (univ.filter (fun τ : Perm α => ∀ i, τ (p i) = q i)).card =
      (univ.filter (fun τ : Perm α => ∀ i, τ (p i) = q' i)).card := by
  set e := (Fintype.equivFin β).symm.toEmbedding
  have := Perm.isMultiplyPretransitive α (Fintype.card β)
  obtain ⟨ρ, hρ⟩ := MulAction.exists_smul_eq (Perm α) (e.trans q) (e.trans q')
  have hρ' : ∀ i, ρ (q i) = q' i := by
    intro i
    have := congrArg (fun g : Fin (Fintype.card β) ↪ α => g (Fintype.equivFin β i)) hρ
    simpa [e, Function.Embedding.smul_apply] using this
  refine card_bij' (fun τ _ => ρ * τ) (fun τ _ => ρ⁻¹ * τ) ?_ ?_ ?_ ?_
  · intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ ⊢
    intro i; simp [hτ i, hρ' i]
  · intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ ⊢
    intro i
    simp only [Perm.mul_apply, hτ i]
    rw [← hρ' i]; simp
  · intro τ _; simp
  · intro τ _; simp

/-- **Prescribed values.** For embeddings `p q : β ↪ α`, exactly `(|α| - |β|)!` permutations `τ`
of `α` satisfy `τ (p i) = q i` for all `i`. -/
theorem card_perm_prescribed (p q : β ↪ α) :
    (univ.filter (fun τ : Perm α => ∀ i, τ (p i) = q i)).card =
      (Fintype.card α - Fintype.card β).factorial := by
  have hle : Fintype.card β ≤ Fintype.card α := Fintype.card_le_of_embedding p
  have htot : (univ : Finset (Perm α)).card =
      ∑ q' : β ↪ α, (univ.filter (fun τ : Perm α => p.trans τ.toEmbedding = q')).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have hfib : ∀ q' : β ↪ α, (univ.filter (fun τ : Perm α => p.trans τ.toEmbedding = q')) =
      univ.filter (fun τ : Perm α => ∀ i, τ (p i) = q' i) := by
    intro q'
    ext τ
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro rfl i; rfl
    · intro h; ext i; exact h i
  simp only [hfib, card_fibre_eq p _ q, sum_const, card_univ, Fintype.card_perm,
    Fintype.card_embedding_eq, smul_eq_mul] at htot
  have h2 := Nat.factorial_mul_descFactorial hle
  have hpos : 0 < (Fintype.card α).descFactorial (Fintype.card β) :=
    Nat.descFactorial_pos.2 hle
  have : (Fintype.card α).descFactorial (Fintype.card β) *
      (univ.filter (fun τ : Perm α => ∀ i, τ (p i) = q i)).card =
      (Fintype.card α).descFactorial (Fintype.card β) *
        (Fintype.card α - Fintype.card β).factorial := by
    rw [← htot, ← h2, mul_comm]
  exact Nat.eq_of_mul_eq_mul_left hpos this

end Prescribed

/-! ### Classes of permutations agreeing on a set -/

section Class

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The permutations agreeing with `σ` on `A`. -/
def permClass (A : Finset α) (σ : Perm α) : Finset (Perm α) :=
  univ.filter (fun σ' => ∀ a ∈ A, σ' a = σ a)

lemma mem_permClass {A : Finset α} {σ σ' : Perm α} :
    σ' ∈ permClass A σ ↔ ∀ a ∈ A, σ' a = σ a := by
  simp [permClass]

lemma mem_permClass_comm {A : Finset α} {σ σ' : Perm α} :
    σ' ∈ permClass A σ ↔ σ ∈ permClass A σ' := by
  simp only [mem_permClass]
  exact ⟨fun h a ha => (h a ha).symm, fun h a ha => (h a ha).symm⟩

theorem card_permClass (A : Finset α) (σ : Perm α) :
    (permClass A σ).card = (Fintype.card α - A.card).factorial := by
  have h := card_perm_prescribed (Function.Embedding.subtype (· ∈ A))
    ((Function.Embedding.subtype (· ∈ A)).trans σ.toEmbedding)
  rw [Fintype.card_coe] at h
  rw [← h, permClass]
  congr 1
  ext τ
  simp

/-- Class mean of `f`. -/
noncomputable def classMean (A : Finset α) (f : Perm α → ℝ) (σ : Perm α) : ℝ :=
  (∑ σ' ∈ permClass A σ, f σ') / ((Fintype.card α - A.card).factorial : ℝ)

/-- Summing over all permutations is summing their class means. -/
theorem sum_eq_sum_classMean (A : Finset α) (f : Perm α → ℝ) :
    ∑ σ, f σ = ∑ σ, classMean A f σ := by
  unfold classMean
  rw [← sum_div]
  have hpos : (0 : ℝ) < ((Fintype.card α - A.card).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  rw [eq_div_iff hpos.ne']
  have : ∑ σ, ∑ σ' ∈ permClass A σ, f σ' = ∑ σ', ∑ σ ∈ permClass A σ', f σ' := by
    rw [show (∑ σ, ∑ σ' ∈ permClass A σ, f σ') =
        ∑ σ, ∑ σ', if σ' ∈ permClass A σ then f σ' else 0 by
      simp [sum_ite_mem]]
    rw [sum_comm]
    refine sum_congr rfl fun σ' _ => ?_
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    exact mem_permClass_comm
  rw [this]
  simp only [sum_const, card_permClass, nsmul_eq_mul]
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- `σ` composed on the right with a permutation of the complement of `A`. -/
def classPerm (A : Finset α) (σ : Perm α) (τ : Perm {x // x ∉ A}) : Perm α :=
  σ * Perm.ofSubtype τ

lemma classPerm_mem (A : Finset α) (σ : Perm α) (τ : Perm {x // x ∉ A}) :
    classPerm A σ τ ∈ permClass A σ := by
  rw [mem_permClass]
  intro a ha
  simp [classPerm, Perm.ofSubtype_apply_of_not_mem τ (not_not.2 ha)]

/-- The class of `σ` is parametrised by `Perm {x // x ∉ A}`. -/
theorem sum_permClass_eq (A : Finset α) (σ : Perm α) (f : Perm α → ℝ) :
    ∑ σ' ∈ permClass A σ, f σ' = ∑ τ : Perm {x // x ∉ A}, f (classPerm A σ τ) := by
  symm
  refine sum_nbij' (fun τ => classPerm A σ τ)
    (fun σ' => if h : (∀ x, ((σ⁻¹ * σ') x ∉ A ↔ x ∉ A)) then
      (σ⁻¹ * σ').subtypePerm h else 1) ?_ ?_ ?_ ?_ ?_
  · intro τ _; exact classPerm_mem A σ τ
  · intro _ _; exact mem_univ _
  · intro τ _
    have hfix : ∀ x, x ∈ A → (σ⁻¹ * classPerm A σ τ) x = x := by
      intro x hx
      simp [classPerm, Perm.ofSubtype_apply_of_not_mem τ (not_not.2 hx)]
    have h : ∀ x, ((σ⁻¹ * classPerm A σ τ) x ∉ A ↔ x ∉ A) := by
      intro x
      by_cases hx : x ∈ A
      · rw [hfix x hx]
      · simp only [classPerm, ← mul_assoc, inv_mul_cancel, one_mul,
          Perm.ofSubtype_apply_of_mem τ hx]
        simp only [hx, not_false_eq_true, iff_true]
        exact (τ ⟨x, hx⟩).2
    simp only [h]
    ext x
    simp [classPerm, ← mul_assoc]
  · intro σ' hσ'
    have hσ' : σ' ∈ permClass A σ := by simpa using hσ'
    rw [mem_permClass] at hσ'
    have hfix : ∀ x, x ∈ A → (σ⁻¹ * σ') x = x := by
      intro x hx; simp [hσ' x hx]
    have h : ∀ x, ((σ⁻¹ * σ') x ∉ A ↔ x ∉ A) := by
      intro x
      constructor
      · intro hx hxA; exact hx (by rw [hfix x hxA]; exact hxA)
      · intro hx hxA
        have := hfix _ hxA
        exact hx (by rw [(σ⁻¹ * σ').injective this] at hxA; exact hxA)
    rw [dite_eq_left_of_eq_true (eq_true h), classPerm, Perm.ofSubtype_subtypePerm]
    · simp
    · intro x hx hxA; exact hx (hfix x hxA)
  · intro τ _; rfl

lemma classMean_eq (A : Finset α) (f : Perm α → ℝ) (σ : Perm α) :
    classMean A f σ = (∑ τ : Perm {x // x ∉ A}, f (classPerm A σ τ)) /
      ((Fintype.card {x // x ∉ A}).factorial : ℝ) := by
  rw [classMean, sum_permClass_eq]
  congr 3
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

end Class

/-! ### Azuma for permutations of an arbitrary finite type -/

section General

variable {β : Type*} [Fintype β] [DecidableEq β]

open Classical in
/-- Lemma 2.6 (right version) for permutations of an arbitrary finite type, as a count. -/
theorem card_tail_le_general (g : Perm β → ℝ) {b : ℝ} (hb : 0 < b)
    (hg : ∀ (τ : Perm β) (i j : β), |g (τ * swap i j) - g τ| ≤ b) {t : ℝ} (ht : 0 < t) :
    ((univ.filter (fun τ => t < |g τ - (∑ τ', g τ') / ((Fintype.card β).factorial : ℝ)|)).card
      : ℝ) ≤ (Fintype.card β).factorial *
        (2 * Real.exp (-(t ^ 2 / (2 * Fintype.card β * b ^ 2)))) := by
  set k := Fintype.card β
  set e : β ≃ Fin k := Fintype.equivFin β
  set Φ : Perm β ≃ Perm (Fin k) := e.permCongr
  set g' : Perm (Fin k) → ℝ := fun ρ => g (Φ.symm ρ)
  have hg' : ∀ (ρ : Perm (Fin k)) (i j : Fin k), |g' (ρ * swap i j) - g' ρ| ≤ b := by
    intro ρ i j
    have : Φ.symm (ρ * swap i j) = Φ.symm ρ * swap (e.symm i) (e.symm j) := by
      simp only [Φ, permCongr_symm, permCongr_mul]
      congr 1
      rw [permCongr_def, symm_symm, trans_swap_trans_symm]
    simp only [g', this]
    exact hg _ _ _
  have h := Pseudorandom.Keevash.keevash_lemma_2_6_right g' hb hg' t ht
  have hsum : ∑ ρ, g' ρ = ∑ τ', g τ' := by
    simp only [g']
    exact Equiv.sum_comp Φ.symm g
  have hmean : Pseudorandom.Keevash.permMean g' = (∑ τ', g τ') / (k.factorial : ℝ) := by
    rw [Pseudorandom.Keevash.permMean, hsum]
  rw [hmean] at h
  unfold Pseudorandom.Keevash.permProb at h
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hfac] at h
  have hc : (univ.filter (fun τ => t < |g τ - (∑ τ', g τ') / (k.factorial : ℝ)|)).card =
      (univ.filter (fun ρ => t < |g' ρ - (∑ τ', g τ') / (k.factorial : ℝ)|)).card := by
    refine card_bij' (fun τ _ => Φ τ) (fun ρ _ => Φ.symm ρ) ?_ ?_ ?_ ?_ <;> simp [g']
  rw [hc]
  linarith

end General

/-! ### Conditional Azuma -/

section Conditional

variable {α : Type*} [Fintype α] [DecidableEq α]

open Classical in
/-- **Conditional Azuma.** If `f` changes by at most `b` under right composition with any
transposition of two points outside `A`, and every class mean of `f` (over permutations agreeing
on `A`) is within `δ` of `μ`, then `#{σ : |f σ - μ| > δ + t} ≤ m! · 2 exp(-t² / (2 m b²))`,
where `m = |α|`. -/
theorem card_tail_le_of_classMean (A : Finset α) (f : Perm α → ℝ) {b : ℝ} (hb : 0 < b)
    (hf : ∀ (σ : Perm α) (i j : α), i ∉ A → j ∉ A → |f (σ * swap i j) - f σ| ≤ b)
    {μ δ : ℝ} (hmean : ∀ σ, |classMean A f σ - μ| ≤ δ) {t : ℝ} (ht : 0 < t) :
    ((univ.filter (fun σ => δ + t < |f σ - μ|)).card : ℝ) ≤
      (Fintype.card α).factorial * (2 * Real.exp (-(t ^ 2 / (2 * Fintype.card α * b ^ 2)))) := by
  set m := Fintype.card α
  set β := {x // x ∉ A}
  set k := Fintype.card β
  have hkm : k ≤ m := Fintype.card_subtype_le _
  set E : Perm α → ℝ := fun σ => if δ + t < |f σ - μ| then 1 else 0
  have hcount : ((univ.filter (fun σ => δ + t < |f σ - μ|)).card : ℝ) = ∑ σ, E σ := by
    simp [E]
  rw [hcount, sum_eq_sum_classMean A E]
  have hbound : ∀ σ, classMean A E σ ≤ 2 * Real.exp (-(t ^ 2 / (2 * m * b ^ 2))) := by
    intro σ
    rw [classMean_eq]
    have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    rw [div_le_iff₀ hkf]
    set g : Perm β → ℝ := fun τ => f (classPerm A σ τ)
    have hgmean : (∑ τ', g τ') / (k.factorial : ℝ) = classMean A f σ := by
      rw [classMean_eq]
    have hle : ∑ τ : Perm β, E (classPerm A σ τ) ≤
        ((univ.filter (fun τ => t < |g τ - (∑ τ', g τ') / (k.factorial : ℝ)|)).card : ℝ) := by
      rw [show ((univ.filter (fun τ => t < |g τ - (∑ τ', g τ') / (k.factorial : ℝ)|)).card : ℝ)
          = ∑ τ : Perm β, if t < |g τ - (∑ τ', g τ') / (k.factorial : ℝ)| then 1 else 0 by
        simp]
      refine sum_le_sum fun τ _ => ?_
      simp only [E]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        rw [hgmean]
        have h3 := hmean σ
        have : |f (classPerm A σ τ) - μ| ≤
            |f (classPerm A σ τ) - classMean A f σ| + |classMean A f σ - μ| := by
          have := abs_add_le (f (classPerm A σ τ) - classMean A f σ) (classMean A f σ - μ)
          simpa using this
        simp only [g]
        linarith
      · exact zero_le_one
      · exact le_rfl
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · -- `β` is empty: the class is a single permutation, and the event is empty
      have hE : ∀ τ : Perm β, E (classPerm A σ τ) = 0 := by
        intro τ
        have hτ : ∀ τ' : Perm β, g τ' = g τ := by
          intro τ'
          have : IsEmpty β := Fintype.card_eq_zero_iff.1 hk0
          rw [Subsingleton.elim τ' τ]
        have hmeanτ : (∑ τ', g τ') / (k.factorial : ℝ) = g τ := by
          simp only [hτ, sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]
          field_simp
          change _ = g τ * (Fintype.card β).factorial
          ring
        simp only [E]
        split_ifs with hlt
        · have h3 := hmean σ
          rw [← hgmean, hmeanτ] at h3
          simp only [g] at h3
          linarith [abs_nonneg (f (classPerm A σ τ) - μ)]
        · rfl
      simp only [hE, sum_const_zero]
      positivity
    · have hgL : ∀ (τ : Perm β) (i j : β), |g (τ * swap i j) - g τ| ≤ b := by
        intro τ i j
        simp only [g, classPerm]
        rw [map_mul, Perm.ofSubtype_swap_eq, ← mul_assoc]
        exact hf _ _ _ i.2 j.2
      have h2 := card_tail_le_general g hb hgL ht
      refine hle.trans (h2.trans ?_)
      have hk' : (0 : ℝ) < k := by exact_mod_cast hkpos
      have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
      have hexp : Real.exp (-(t ^ 2 / (2 * k * b ^ 2))) ≤
          Real.exp (-(t ^ 2 / (2 * m * b ^ 2))) :=
        Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_left (by positivity)
          (by positivity) (by gcongr)))
      change (k.factorial : ℝ) * (2 * Real.exp (-(t ^ 2 / (2 * k * b ^ 2)))) ≤ _
      have := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 2 * k.factorial)
      linarith
  calc ∑ σ, classMean A E σ ≤ ∑ _σ : Perm α, 2 * Real.exp (-(t ^ 2 / (2 * m * b ^ 2))) :=
        sum_le_sum fun σ _ => hbound σ
    _ = _ := by rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]

end Conditional

end Keevash
