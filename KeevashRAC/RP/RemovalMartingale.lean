/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PseudorandomLib.Freedman

/-!
# Doob decomposition and Freedman's inequality up to a stopping time

In the exposure filtration of `Fin N → α` (as in `PseudorandomLib/Freedman.lean`), any adapted
process `X` has the Doob decomposition `X k = doobM P X k + ∑_{j<k} doobInc P X j`, where
`doobInc P X j` is the conditional expected increment at step `j` and `doobM P X` is an exposure
martingale (`doobM_martingale`).

`doob_freedman`: if, as long as the good events `Good 0, …, Good j` hold, the increments of `X`
at step `j < k` are bounded by `c` and their conditional expected absolute values by `v`, then
`P(|M_k - M_0| ≥ λ and Good j for all j < k) ≤ 2 exp(-λ² / (4c (λ + 2kv)))`.  This is Freedman's
inequality (`freedman_two_sided`) applied to the Doob martingale stopped at time `k`, with the
good events frozen at time `k - 1`.
-/

@[expose] public section

namespace Pseudorandom

open Finset

variable {α : Type*} [Fintype α] {N : ℕ}

/-- The conditional expected increment of `X` at step `j` (zero for `j ≥ N`). -/
noncomputable def doobInc (P : Fin N → α → ℝ) (X : ℕ → (Fin N → α) → ℝ) (j : ℕ)
    (ω : Fin N → α) : ℝ :=
  if h : j < N then ∑ a, P ⟨j, h⟩ a * (X (j + 1) (Function.update ω ⟨j, h⟩ a) - X j ω) else 0

/-- The martingale part of the Doob decomposition of `X`. -/
noncomputable def doobM (P : Fin N → α → ℝ) (X : ℕ → (Fin N → α) → ℝ) (k : ℕ)
    (ω : Fin N → α) : ℝ :=
  X k ω - ∑ j ∈ range k, doobInc P X j ω

variable {P : Fin N → α → ℝ} {X : ℕ → (Fin N → α) → ℝ}

theorem doobM_zero (ω : Fin N → α) : doobM P X 0 ω = X 0 ω := by simp [doobM]

theorem doobInc_adapted (hX : ∀ k, Adapted k (X k)) (j : ℕ) : Adapted j (doobInc P X j) := by
  intro ω ω' h
  unfold doobInc
  split_ifs with hj
  · refine sum_congr rfl fun a _ => ?_
    rw [hX j ω ω' h]
    congr 2
    apply hX
    intro i hi
    by_cases hij : i = ⟨j, hj⟩
    · subst hij; simp
    · rw [Function.update_of_ne hij, Function.update_of_ne hij]
      exact h i (by
        have : (i : ℕ) ≠ j := fun h' => hij (Fin.ext h')
        omega)
  · rfl

theorem doobM_adapted (hX : ∀ k, Adapted k (X k)) (k : ℕ) : Adapted k (doobM P X k) := by
  intro ω ω' h
  unfold doobM
  rw [hX k ω ω' h]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  exact (doobInc_adapted hX j).mono (by simp at hj; omega) ω ω' h

/-- The increment of the Doob martingale at step `i`. -/
theorem doobM_succ_update (hX : ∀ k, Adapted k (X k)) (i : Fin N) (ω : Fin N → α) (a : α) :
    doobM P X (i + 1) (Function.update ω i a) - doobM P X i ω =
      X (i + 1) (Function.update ω i a) - X i ω - doobInc P X i ω := by
  unfold doobM
  rw [sum_range_succ]
  have h1 : ∀ j ∈ range (i : ℕ), doobInc P X j (Function.update ω i a) = doobInc P X j ω :=
    fun j hj => (doobInc_adapted hX j).update i (by simp at hj; omega) ω a
  have h2 : doobInc P X i (Function.update ω i a) = doobInc P X i ω :=
    (doobInc_adapted hX i).update i le_rfl ω a
  rw [sum_congr rfl h1, h2]
  ring

theorem doobM_martingale (hP : IsPMF P) (hX : ∀ k, Adapted k (X k)) (i : Fin N)
    (ω : Fin N → α) :
    doobM P X i ω = ∑ a, P i a * doobM P X (i + 1) (Function.update ω i a) := by
  have : ∀ a, doobM P X (i + 1) (Function.update ω i a) =
      doobM P X i ω + (X (i + 1) (Function.update ω i a) - X i ω - doobInc P X i ω) := by
    intro a; rw [← doobM_succ_update hX i ω a]; ring
  simp_rw [this, mul_add, sum_add_distrib, ← sum_mul, hP.2 i, one_mul, mul_sub, sum_sub_distrib,
    ← sum_mul, hP.2 i, one_mul]
  have hd : doobInc P X i ω = ∑ a, P i a * (X (i + 1) (Function.update ω i a) - X i ω) := by
    simp [doobInc, i.2]
  rw [hd]
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, hP.2 i, one_mul]
  ring

theorem abs_doobInc_le (hP : IsPMF P) (i : Fin N) (ω : Fin N → α) :
    |doobInc P X i ω| ≤ ∑ a, P i a * |X (i + 1) (Function.update ω i a) - X i ω| := by
  have hd : doobInc P X i ω = ∑ a, P i a * (X (i + 1) (Function.update ω i a) - X i ω) := by
    simp [doobInc, i.2]
  rw [hd]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun a _ => ?_))
  rw [abs_mul, abs_of_nonneg (hP.1 i a)]

theorem pProb_false {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : ι → α → ℝ) :
    pProb Q (fun _ => False) = 0 := by
  simp [pProb, pE]

/-- **Freedman's inequality for the Doob martingale of `X`, stopped at time `k`.** -/
theorem doob_freedman (hP : IsPMF P) (hX : ∀ k, Adapted k (X k))
    (Good : ℕ → (Fin N → α) → Prop) (hG : ∀ j, Adapted j (Good j)) (k : ℕ) (hk : k ≤ N)
    (c v lam : ℝ) (hc : 0 < c) (hv : 0 < v) (hlam : 0 < lam)
    (hinc : ∀ j : Fin N, (j : ℕ) < k → ∀ ω, (∀ j' ≤ (j : ℕ), Good j' ω) → ∀ a,
      |X (j + 1) (Function.update ω j a) - X j ω| ≤ c)
    (hvar : ∀ j : Fin N, (j : ℕ) < k → ∀ ω, (∀ j' ≤ (j : ℕ), Good j' ω) →
      ∑ a, P j a * |X (j + 1) (Function.update ω j a) - X j ω| ≤ v) :
    pProb P (fun ω => lam ≤ |doobM P X k ω - doobM P X 0 ω| ∧ ∀ j < k, Good j ω) ≤
      2 * Real.exp (-(lam ^ 2 / (2 * (2 * c) * (lam + 2 * k * v)))) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine le_trans (pProb_mono hP (T := fun _ => False) fun ω h => ?_) ?_
    · simp at h; linarith
    · rw [pProb_false]; positivity
  set X' : ℕ → (Fin N → α) → ℝ := fun j => doobM P X (min j k) with hX'
  set G' : ℕ → (Fin N → α) → Prop := fun j => Good (min j (k - 1)) with hG'
  have hX'mart : IsExposureMartingale P X' := by
    refine ⟨fun j => (doobM_adapted hX (min j k)).mono (min_le_left _ _), fun i ω => ?_⟩
    simp only [hX']
    by_cases hik : (i : ℕ) < k
    · rw [min_eq_left hik.le, min_eq_left (show (i : ℕ) + 1 ≤ k by omega)]
      exact doobM_martingale hP hX i ω
    · push Not at hik
      rw [min_eq_right hik, min_eq_right (show k ≤ (i : ℕ) + 1 by omega)]
      have : ∀ a, doobM P X k (Function.update ω i a) = doobM P X k ω :=
        fun a => (doobM_adapted hX k).update i hik ω a
      simp_rw [this, ← sum_mul, hP.2 i, one_mul]
  have hG'ad : ∀ j, Adapted j (G' j) := fun j => (hG _).mono (min_le_left _ _)
  have halive : ∀ (i : Fin N) ω, Alive G' i ω → (i : ℕ) < k → ∀ j' ≤ (i : ℕ), Good j' ω := by
    intro i ω h hik j' hj'
    have := h j' hj'
    simp only [hG'] at this
    rwa [min_eq_left (by omega)] at this
  have hincr : ∀ (i : Fin N) ω a, (i : ℕ) < k →
      X' (i + 1) (Function.update ω i a) - X' i ω =
        X (i + 1) (Function.update ω i a) - X i ω - doobInc P X i ω := by
    intro i ω a hik
    simp only [hX']
    rw [min_eq_left hik.le, min_eq_left (show (i : ℕ) + 1 ≤ k by omega)]
    exact doobM_succ_update hX i ω a
  have hincz : ∀ (i : Fin N) ω a, k ≤ (i : ℕ) →
      X' (i + 1) (Function.update ω i a) - X' i ω = 0 := by
    intro i ω a hik
    simp only [hX']
    rw [min_eq_right hik, min_eq_right (show k ≤ (i : ℕ) + 1 by omega),
      (doobM_adapted hX k).update i hik ω a, sub_self]
  have hF := freedman_two_sided hP hX'mart hG'ad (2 * c) (2 * k * v) lam (by positivity)
    (by positivity) hlam
    (by
      intro i ω hal a _
      by_cases hik : (i : ℕ) < k
      · rw [hincr i ω a hik]
        have hg := halive i ω hal hik
        have h1 := hinc i hik ω hg a
        have h2 := (abs_doobInc_le (X := X) hP i ω).trans (hvar i hik ω hg)
        have h3 : ∑ b, P i b * |X (i + 1) (Function.update ω i b) - X i ω| ≤ c := by
          calc _ ≤ ∑ b, P i b * c :=
                sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hinc i hik ω hg b) (hP.1 i b)
            _ = c := by rw [← sum_mul, hP.2 i, one_mul]
        have h4 := (abs_doobInc_le (X := X) hP i ω).trans h3
        calc _ ≤ |X (i + 1) (Function.update ω i a) - X i ω| + |doobInc P X i ω| :=
              abs_sub _ _
          _ ≤ 2 * c := by linarith
      · push Not at hik
        rw [hincz i ω a hik, abs_zero]; positivity)
    (by
      intro i ω hal
      have hterm : ∀ j : Fin N, j ≤ i → condAbsInc P X' j ω ≤
          if (j : ℕ) < k then 2 * v else 0 := by
        intro j hji
        unfold condAbsInc
        split_ifs with hjk
        · have hg : ∀ j' ≤ (j : ℕ), Good j' ω := by
            intro j' hj'
            have := hal j' (hj'.trans (Fin.le_def.1 hji))
            simp only [hG'] at this
            rwa [min_eq_left (by omega)] at this
          calc _ = ∑ a, P j a * |X (j + 1) (Function.update ω j a) - X j ω -
                doobInc P X j ω| := by
                refine sum_congr rfl fun a _ => ?_; rw [hincr j ω a hjk]
            _ ≤ ∑ a, P j a * (|X (j + 1) (Function.update ω j a) - X j ω| +
                |doobInc P X j ω|) :=
                sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (abs_sub _ _) (hP.1 j a)
            _ = ∑ a, P j a * |X (j + 1) (Function.update ω j a) - X j ω| +
                |doobInc P X j ω| := by
                simp_rw [mul_add]; rw [sum_add_distrib, ← sum_mul, hP.2 j, one_mul]
            _ ≤ v + v := add_le_add (hvar j hjk ω hg)
                ((abs_doobInc_le hP j ω).trans (hvar j hjk ω hg))
            _ = 2 * v := by ring
        · push Not at hjk
          refine le_of_eq (sum_eq_zero fun a _ => ?_)
          rw [hincz j ω a hjk, abs_zero, mul_zero]
      calc _ ≤ ∑ j : Fin N with j ≤ i, (if (j : ℕ) < k then 2 * v else 0) :=
            sum_le_sum fun j hj => hterm j (mem_filter.1 hj).2
        _ ≤ ∑ j : Fin N, (if (j : ℕ) < k then 2 * v else 0) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun j _ _ => by split_ifs <;> positivity)
        _ = (univ.filter (fun j : Fin N => (j : ℕ) < k)).card * (2 * v) := by
            rw [← sum_filter, sum_const, nsmul_eq_mul]
        _ ≤ k * (2 * v) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have : (univ.filter (fun j : Fin N => (j : ℕ) < k)).card ≤ k := by
              calc _ ≤ (range k).card := by
                    apply card_le_card_of_injOn (fun j : Fin N => (j : ℕ))
                    · intro j hj
                      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj
                      simpa using hj
                    · intro a _ b _ hab; exact Fin.ext hab
                _ = k := card_range k
            exact_mod_cast this
        _ = 2 * k * v := by ring)
  refine le_trans (pProb_mono hP fun ω h => ⟨?_, ?_⟩) hF
  · simp only [hX', min_eq_right hk, Nat.zero_min]
    exact h.1
  · intro i
    exact h.2 _ (by have := min_le_right (i : ℕ) (k - 1); omega)

end Pseudorandom
