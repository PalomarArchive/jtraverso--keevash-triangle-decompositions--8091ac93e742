/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.PL.Permutation

/-! # Sanity checks for Lemma 2.6 of Keevash

Degenerate cases: for a constant function, and for `n = 0`, the deviation event is empty. -/

@[expose] public section

namespace Pseudorandom

namespace Keevash

open Finset

/-- A constant function is `b`-Lipschitz for every `b ≥ 0`. -/
theorem isLipschitzPerm_const {n : ℕ} (c : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    IsLipschitzPerm (fun _ : Equiv.Perm (Fin n) => c) b := by
  intro σ i j; simpa using hb

/-- The mean of a constant function is that constant. -/
theorem permMean_const {n : ℕ} (c : ℝ) : permMean (fun _ : Equiv.Perm (Fin n) => c) = c := by
  have : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  simp [permMean, Fintype.card_perm]
  field_simp

/-- For a constant function the deviation event has probability `0`. -/
theorem permProb_dev_const {n : ℕ} (c t : ℝ) (ht : 0 < t) :
    permProb (fun σ : Equiv.Perm (Fin n) =>
      t < |(fun _ => c) σ - permMean (fun _ : Equiv.Perm (Fin n) => c)|) = 0 := by
  classical
  simp only [permMean_const, sub_self, abs_zero]
  simp [permProb, not_lt.2 ht.le]

/-- For `n = 0` the deviation event has probability `0`. -/
theorem permProb_dev_zero (f : Equiv.Perm (Fin 0) → ℝ) (t : ℝ) (ht : 0 < t) :
    permProb (fun σ => t < |f σ - permMean f|) = 0 := by
  classical
  have : ∀ σ : Equiv.Perm (Fin 0), f σ - permMean f = 0 := by
    intro σ; simp [permMean, Subsingleton.elim (1 : Equiv.Perm (Fin 0)) σ]
  simp [permProb, this, not_lt.2 ht.le]

end Keevash

end Pseudorandom
