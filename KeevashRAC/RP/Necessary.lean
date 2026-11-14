/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import RequestProject.Defs

/-!
# Necessary conditions for Steiner triple systems

If a Steiner triple system exists on `n ≥ 1` points then `n ≡ 1` or `3 (mod 6)`.
This is the "otherwise `0`" half of Theorem 1.1 of Keevash, *Counting Steiner Triple Systems*.
-/

@[expose] public section

open Finset

namespace Keevash

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- In an STS, the blocks through a point `x` partition the other points into pairs. -/
lemma card_erase_eq_two_mul {B : Finset (Finset α)} (hB : STS.IsSTS B) (x : α) :
    Fintype.card α - 1 = 2 * (B.filter (fun A => x ∈ A)).card := by
  have hU : (univ.erase x : Finset α) =
      (B.filter (fun A => x ∈ A)).biUnion (fun A => A.erase x) := by
    ext y
    simp only [mem_erase, mem_univ, and_true, mem_biUnion, mem_filter]
    constructor
    · intro hy
      obtain ⟨A, ⟨hA, hxA, hyA⟩, -⟩ := hB.2 x y (Ne.symm hy)
      exact ⟨A, ⟨hA, hxA⟩, hy, hyA⟩
    · rintro ⟨A, -, hy, -⟩; exact hy
  have hcard := congrArg Finset.card hU
  rw [card_erase_of_mem (mem_univ x), card_univ, card_biUnion] at hcard
  · rw [hcard, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun A hA => ?_
    rw [mem_filter] at hA
    rw [card_erase_of_mem hA.2, hB.1 A hA.1]
  · intro A hA C hC hAC
    rw [mem_coe, mem_filter] at hA hC
    rw [Function.onFun, disjoint_left]
    intro y hyA hyC
    rw [mem_erase] at hyA hyC
    obtain ⟨D, -, hD⟩ := hB.2 x y (Ne.symm hyA.1)
    exact hAC ((hD A ⟨hA.1, hA.2, hyA.2⟩).trans (hD C ⟨hC.1, hC.2, hyC.2⟩).symm)

/-- Double counting of (point, block) incidences: `n (n - 1) = 6 |B|`. -/
lemma card_mul_eq_six_mul {B : Finset (Finset α)} (hB : STS.IsSTS B) :
    Fintype.card α * (Fintype.card α - 1) = 6 * B.card := by
  have h1 : ∑ x : α, (Fintype.card α - 1) = ∑ x : α, 2 * (B.filter (fun A => x ∈ A)).card :=
    sum_congr rfl fun x _ => card_erase_eq_two_mul hB x
  rw [sum_const, card_univ, smul_eq_mul, ← mul_sum] at h1
  have h2 : ∑ x : α, (B.filter (fun A => x ∈ A)).card = ∑ A ∈ B, A.card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun A _ => ?_
    simp
  rw [h1, h2, sum_congr rfl (fun A hA => hB.1 A hA), sum_const, smul_eq_mul]
  ring

/-- **Necessary condition**: if a Steiner triple system exists on `n ≥ 1` points then
`n ≡ 1` or `3 (mod 6)`. -/
theorem admissible_of_isSTS {B : Finset (Finset α)} (hB : STS.IsSTS B)
    (hn : 1 ≤ Fintype.card α) : STS.Admissible (Fintype.card α) := by
  obtain ⟨x⟩ : Nonempty α := Fintype.card_pos_iff.1 hn
  have h1 := card_erase_eq_two_mul hB x
  have h2 := card_mul_eq_six_mul hB
  set n := Fintype.card α
  set k := (B.filter (fun A => x ∈ A)).card
  have hn' : n = 2 * k + 1 := by omega
  rw [h1, hn'] at h2
  unfold STS.Admissible
  rw [hn']
  have h3 : (2 * k + 1) * (2 * k) % 6 = 0 := by rw [h2]; simp
  have hk : k % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have : (2 * k + 1) * (2 * k) % 6 = (2 * (k % 6) + 1) * (2 * (k % 6)) % 6 := by
    simp [Nat.mul_mod, Nat.add_mod]
  rw [this] at h3
  interval_cases hk6 : k % 6 <;> omega

/-- The number of STS's on `Fin n` vanishes unless `n = 0` or `n ≡ 1, 3 (mod 6)`. -/
theorem D_eq_zero_of_not_admissible {n : ℕ} (hn : 1 ≤ n) (h : ¬ STS.Admissible n) :
    STS.D n = 0 := by
  unfold STS.D
  rw [Nat.card_eq_zero]
  left
  refine ⟨fun ⟨B, hB⟩ => h ?_⟩
  have := admissible_of_isSTS hB (by simpa using hn)
  simpa using this

/-- The degenerate case `n = 0`: the empty family is (vacuously) the unique STS on no points,
so `STS(0) = 1` (the statement "otherwise `0`" in Theorem 1.1 is meant for `n ≥ 1`). -/
theorem D_zero : STS.D 0 = 1 := by
  unfold STS.D
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨∅, by simp [STS.IsSTS]⟩, fun ⟨B, hB⟩ => ?_⟩
  ext1
  ext A
  simp only [Finset.notMem_empty, iff_false]
  intro hA
  have h3 := hB.1 A hA
  have : A.card ≤ 0 := by simpa using Finset.card_le_univ A
  omega

end Keevash
