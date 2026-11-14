/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-! # Keevash, *Counting Steiner triple systems*, Lemma 2.6

Azuma's inequality for Lipschitz functions of a uniformly random permutation
(McDiarmid, *Concentration*, 1998, discussion after Theorem 3.7).

A function `f : Sₙ → ℝ` is `b`-Lipschitz (`IsLipschitzPerm f b`) if composing on the left with
a transposition changes it by at most `b`. Under the uniform distribution on `Sₙ`,
`P(|f - 𝔼 f| > t) ≤ 2 exp(-t² / (2 n b²))` (`keevash_lemma_2_6`); the right-composition
version is `keevash_lemma_2_6_right`.

## Proof

We prove the exponential moment bound `∑_σ exp(λ (f σ - 𝔼 f)) ≤ n! exp(n λ² b² / 2)` by
induction on `n` (`perm_mgf_le`). This is the Doob martingale argument exposing `σ(0)` first:
via `Equiv.Perm.decomposeFin`, every `σ' ∈ S_{n+1}` is uniquely `swap 0 p * liftPerm σ` with
`p = σ'(0)` and `σ ∈ Sₙ`. For fixed `p`, `σ ↦ f (swap 0 p * liftPerm σ)` is again `b`-Lipschitz
(induction hypothesis), and its means `m p` for different `p` differ by at most `b`, because the
completions with `σ'(0) = p` and with `σ'(0) = q` are matched by the left composition with
`swap p q`. Hence the martingale difference `m p - 𝔼 f` has mean zero and absolute value at most
`b`, and the convexity bound `𝔼 exp(λ D) ≤ cosh(λ b) ≤ exp(λ² b² / 2)` applies. A Chernoff bound
with `λ = t / (n b²)` and a union bound over both tails finish the proof. The constant
`2 n b²` is exactly the one of the paper.
-/

@[expose] public section

namespace Pseudorandom

namespace Keevash

open Finset Equiv

/-- `f` is `b`-Lipschitz: composing with a transposition changes it by at most `b`. -/
def IsLipschitzPerm {n : ℕ} (f : Equiv.Perm (Fin n) → ℝ) (b : ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (i j : Fin n), |f (Equiv.swap i j * σ) - f σ| ≤ b

/-- Mean of `f` under the uniform distribution on `Sₙ`. -/
noncomputable def permMean {n : ℕ} (f : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  (∑ σ, f σ) / (Nat.factorial n : ℝ)

open Classical in
/-- Probability, under the uniform distribution on `Sₙ`, of an event. -/
noncomputable def permProb {n : ℕ} (A : Equiv.Perm (Fin n) → Prop) : ℝ :=
  ((Finset.univ.filter A).card : ℝ) / (Nat.factorial n : ℝ)

/-! ### Embedding `Sₙ` into `S_{n+1}` as the stabiliser of `0` -/

/-- `Sₙ` acting on `Fin (n + 1)` by fixing `0` and acting on the successors. -/
def liftPerm {n : ℕ} (τ : Perm (Fin n)) : Perm (Fin (n + 1)) := Perm.decomposeFin.symm (0, τ)

theorem liftPerm_zero {n : ℕ} (τ : Perm (Fin n)) : liftPerm τ 0 = 0 :=
  Perm.decomposeFin_symm_apply_zero _ _

theorem liftPerm_succ {n : ℕ} (τ : Perm (Fin n)) (x : Fin n) :
    liftPerm τ x.succ = (τ x).succ := by
  simp [liftPerm, Perm.decomposeFin_symm_apply_succ]

theorem decomposeFin_symm_eq {n : ℕ} (p : Fin (n + 1)) (τ : Perm (Fin n)) :
    Perm.decomposeFin.symm (p, τ) = swap 0 p * liftPerm τ := by
  ext x
  refine Fin.cases ?_ (fun x => ?_) x
  · simp [liftPerm_zero]
  · simp [liftPerm_succ, Perm.decomposeFin_symm_apply_succ]

theorem liftPerm_mul {n : ℕ} (σ τ : Perm (Fin n)) :
    liftPerm (σ * τ) = liftPerm σ * liftPerm τ := by
  ext x
  refine Fin.cases ?_ (fun x => ?_) x
  · simp [liftPerm_zero]
  · simp [liftPerm_succ]

theorem liftPerm_swap {n : ℕ} (i j : Fin n) : liftPerm (swap i j) = swap i.succ j.succ := by
  ext x
  refine Fin.cases ?_ (fun x => ?_) x
  · rw [liftPerm_zero,
      swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm]
  · rw [liftPerm_succ, (Fin.succ_injective n).swap_apply]

theorem exists_liftPerm_of_fix_zero {n : ℕ} (π : Perm (Fin (n + 1))) (h : π 0 = 0) :
    ∃ τ, π = liftPerm τ := by
  refine ⟨(Perm.decomposeFin π).2, ?_⟩
  have h1 : Perm.decomposeFin π = (0, (Perm.decomposeFin π).2) := by
    ext1
    · simp [Perm.decomposeFin, Perm.decomposeOption, h]
    · rfl
  conv_lhs => rw [← Perm.decomposeFin.symm_apply_apply π, h1]
  rfl

/-- Summing over `S_{n+1}` is summing over `σ'(0) = p` and the remaining `σ ∈ Sₙ`. -/
theorem sum_perm_succ {n : ℕ} (h : Perm (Fin (n + 1)) → ℝ) :
    ∑ σ', h σ' = ∑ p, ∑ σ : Perm (Fin n), h (swap 0 p * liftPerm σ) := by
  rw [← _root_.Equiv.sum_comp Perm.decomposeFin.symm, Fintype.sum_prod_type]
  simp [decomposeFin_symm_eq]

/-! ### The convexity (Hoeffding-type) bound -/

/-- If `d` has mean zero and `|d i| ≤ b`, then `∑ exp(λ dᵢ) ≤ |ι| exp(λ² b² / 2)`. -/
theorem sum_exp_le_of_sum_eq_zero {ι : Type*} [Fintype ι] (d : ι → ℝ) (hd : ∑ i, d i = 0)
    {b : ℝ} (hb : 0 < b) (hdb : ∀ i, |d i| ≤ b) (l : ℝ) :
    ∑ i, Real.exp (l * d i) ≤ Fintype.card ι * Real.exp (l ^ 2 * b ^ 2 / 2) := by
  have hpt : ∀ i, Real.exp (l * d i) ≤
      (Real.exp (l * b) + Real.exp (-(l * b))) / 2 +
        d i * ((Real.exp (l * b) - Real.exp (-(l * b))) / (2 * b)) := by
    intro i
    have h1 := abs_le.1 (hdb i)
    have ha : 0 ≤ (b - d i) / (2 * b) := div_nonneg (by linarith) (by linarith)
    have hb' : 0 ≤ (b + d i) / (2 * b) := div_nonneg (by linarith) (by linarith)
    have hab : (b - d i) / (2 * b) + (b + d i) / (2 * b) = 1 := by field_simp; ring
    have := convexOn_exp.2 (Set.mem_univ (-(l * b))) (Set.mem_univ (l * b)) ha hb' hab
    simp only [smul_eq_mul] at this
    have heq : (b - d i) / (2 * b) * -(l * b) + (b + d i) / (2 * b) * (l * b) = l * d i := by
      field_simp; ring
    rw [heq] at this
    calc Real.exp (l * d i) ≤ _ := this
      _ = _ := by field_simp; ring
  calc ∑ i, Real.exp (l * d i)
      ≤ ∑ i, ((Real.exp (l * b) + Real.exp (-(l * b))) / 2 +
        d i * ((Real.exp (l * b) - Real.exp (-(l * b))) / (2 * b))) := sum_le_sum fun i _ => hpt i
    _ = Fintype.card ι * Real.cosh (l * b) := by
      rw [sum_add_distrib, ← sum_mul, hd, Real.cosh_eq]; simp
    _ ≤ Fintype.card ι * Real.exp (l ^ 2 * b ^ 2 / 2) := by
      gcongr
      calc Real.cosh (l * b) ≤ Real.exp ((l * b) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
        _ = _ := by rw [mul_pow]

/-! ### The induction step -/

theorem IsLipschitzPerm.comp_lift {n : ℕ} {f : Perm (Fin (n + 1)) → ℝ} {b : ℝ}
    (hf : IsLipschitzPerm f b) (p : Fin (n + 1)) :
    IsLipschitzPerm (fun σ => f (swap 0 p * liftPerm σ)) b := by
  intro σ i j
  change |f (swap 0 p * liftPerm (swap i j * σ)) - f (swap 0 p * liftPerm σ)| ≤ b
  have : swap 0 p * liftPerm (swap i j * σ) =
      swap (swap 0 p i.succ) (swap 0 p j.succ) * (swap 0 p * liftPerm σ) := by
    rw [liftPerm_mul, liftPerm_swap, swap_apply_apply]
    simp [mul_assoc]
  rw [this]
  exact hf _ _ _

theorem card_perm_real (n : ℕ) :
    ((univ : Finset (Perm (Fin n))).card : ℝ) = (n.factorial : ℝ) := by
  rw [card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Completions with `σ'(0) = p` and `σ'(0) = q` are matched by composing with `swap p q`. -/
theorem sum_lift_sub_le {n : ℕ} {f : Perm (Fin (n + 1)) → ℝ} {b : ℝ}
    (hf : IsLipschitzPerm f b) (p q : Fin (n + 1)) :
    |∑ σ : Perm (Fin n), f (swap 0 q * liftPerm σ) -
      ∑ σ : Perm (Fin n), f (swap 0 p * liftPerm σ)| ≤ n.factorial * b := by
  obtain ⟨τ, hτ⟩ := exists_liftPerm_of_fix_zero (swap 0 q * swap p q * swap 0 p) (by simp)
  have hkey : ∀ σ, swap 0 q * liftPerm (τ * σ) = swap p q * (swap 0 p * liftPerm σ) := by
    intro σ
    rw [liftPerm_mul, ← hτ]
    simp [mul_assoc]
  have hs : ∑ σ : Perm (Fin n), f (swap 0 q * liftPerm σ) =
      ∑ σ : Perm (Fin n), f (swap p q * (swap 0 p * liftPerm σ)) := by
    rw [← _root_.Equiv.sum_comp (Equiv.mulLeft τ)]
    simp only [Equiv.coe_mulLeft, hkey]
  rw [hs, ← sum_sub_distrib]
  calc _ ≤ ∑ σ : Perm (Fin n),
        |f (swap p q * (swap 0 p * liftPerm σ)) - f (swap 0 p * liftPerm σ)| :=
          abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Perm (Fin n), b := sum_le_sum fun σ _ => hf _ _ _
    _ = n.factorial * b := by rw [sum_const, nsmul_eq_mul, card_perm_real]

/-- The exponential moment bound for Lipschitz functions of a uniform permutation. -/
theorem perm_mgf_le : ∀ (n : ℕ) (f : Perm (Fin n) → ℝ) {b : ℝ} (_hb : 0 < b)
    (_hf : IsLipschitzPerm f b) (l : ℝ),
    ∑ σ, Real.exp (l * (f σ - permMean f)) ≤ n.factorial * Real.exp (n * (l ^ 2 * b ^ 2) / 2)
  | 0, f, b, hb, hf, l => by
    simp [permMean]
  | n + 1, f, b, hb, hf, l => by
    set F : Fin (n + 1) → Perm (Fin n) → ℝ := fun p σ => f (swap 0 p * liftPerm σ) with hF
    set m : Fin (n + 1) → ℝ := fun p => permMean (F p) with hm
    set M := permMean f with hMdef
    have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hM : M = (∑ p, m p) / (n + 1) := by
      rw [hMdef, hm, permMean, sum_perm_succ]
      simp only [permMean, Nat.factorial_succ, Nat.cast_mul, ← sum_div, hF]
      push_cast
      field_simp
    have hd : ∑ p, (m p - M) = 0 := by
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hM]
      push_cast
      field_simp
      ring
    have hmm : ∀ p q, |m q - m p| ≤ b := by
      intro p q
      have h := sum_lift_sub_le hf p q
      have : m q - m p = (∑ σ, F q σ - ∑ σ, F p σ) / n.factorial := by
        simp only [hm, permMean]; ring
      rw [this, abs_div, abs_of_pos hfac, div_le_iff₀ hfac]
      linarith
    have hdb : ∀ p, |m p - M| ≤ b := by
      intro p
      have : m p - M = (∑ q, (m p - m q)) / (n + 1) := by
        rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hM]
        push_cast
        field_simp
      rw [this, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1),
        div_le_iff₀ (by positivity)]
      calc |∑ q, (m p - m q)| ≤ ∑ q, |m p - m q| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _q : Fin (n + 1), b := sum_le_sum fun q _ => by rw [abs_sub_comm]; exact hmm p q
        _ = b * (n + 1) := by simp; ring
    have hIH : ∀ p, ∑ σ, Real.exp (l * (F p σ - m p)) ≤
        n.factorial * Real.exp (n * (l ^ 2 * b ^ 2) / 2) :=
      fun p => perm_mgf_le n (F p) hb (hf.comp_lift p) l
    have hH := sum_exp_le_of_sum_eq_zero (fun p => m p - M) hd hb hdb l
    rw [Fintype.card_fin] at hH
    calc ∑ σ, Real.exp (l * (f σ - M))
        = ∑ p, Real.exp (l * (m p - M)) * ∑ σ, Real.exp (l * (F p σ - m p)) := by
          rw [sum_perm_succ]
          refine sum_congr rfl fun p _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun σ _ => ?_
          rw [← Real.exp_add]
          congr 1
          simp only [hF]
          ring
      _ ≤ ∑ p, Real.exp (l * (m p - M)) * (n.factorial * Real.exp (n * (l ^ 2 * b ^ 2) / 2)) :=
          sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hIH p) (Real.exp_pos _).le
      _ = (∑ p, Real.exp (l * (m p - M))) * (n.factorial * Real.exp (n * (l ^ 2 * b ^ 2) / 2)) :=
          by rw [sum_mul]
      _ ≤ ((n + 1 : ℕ) * Real.exp (l ^ 2 * b ^ 2 / 2)) *
            (n.factorial * Real.exp (n * (l ^ 2 * b ^ 2) / 2)) := by
          gcongr
      _ = (n + 1).factorial * Real.exp ((n + 1 : ℕ) * (l ^ 2 * b ^ 2) / 2) := by
          rw [Nat.factorial_succ]
          push_cast
          rw [show ((n : ℝ) + 1) * (l ^ 2 * b ^ 2) / 2 =
            l ^ 2 * b ^ 2 / 2 + n * (l ^ 2 * b ^ 2) / 2 by ring, Real.exp_add]
          ring

/-! ### Tail bounds -/

open Classical in
/-- Upper tail: `#{σ : f σ - 𝔼 f > t} ≤ n! exp(-t² / (2 n b²))`. -/
theorem card_upper_tail_le {n : ℕ} (f : Perm (Fin n) → ℝ) {b : ℝ} (hb : 0 < b)
    (hf : IsLipschitzPerm f b) {t : ℝ} (ht : 0 < t) :
    ((univ.filter (fun σ => t < f σ - permMean f)).card : ℝ) ≤
      n.factorial * Real.exp (-(t ^ 2 / (2 * n * b ^ 2))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : univ.filter (fun σ : Perm (Fin 0) => t < f σ - permMean f) = ∅ := by
      apply filter_false_of_mem
      intro σ _
      have : f σ - permMean f = 0 := by
        simp [permMean, Subsingleton.elim (1 : Perm (Fin 0)) σ]
      rw [this]; exact not_lt.2 ht.le
    rw [this, card_empty, Nat.cast_zero]; positivity
  set M := permMean f
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set l := t / (n * b ^ 2) with hl
  have hl0 : 0 < l := by positivity
  have hmarkov : ((univ.filter (fun σ => t < f σ - M)).card : ℝ) * Real.exp (l * t) ≤
      ∑ σ, Real.exp (l * (f σ - M)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    calc ∑ _σ ∈ univ.filter (fun σ => t < f σ - M), Real.exp (l * t)
        ≤ ∑ σ ∈ univ.filter (fun σ => t < f σ - M), Real.exp (l * (f σ - M)) := by
          refine sum_le_sum fun σ hσ => ?_
          rw [mem_filter] at hσ
          exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hσ.2.le hl0.le)
      _ ≤ ∑ σ, Real.exp (l * (f σ - M)) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (Real.exp_pos _).le
  have hmgf := perm_mgf_le n f hb hf l
  have hexp : Real.exp (n * (l ^ 2 * b ^ 2) / 2) =
      Real.exp (-(t ^ 2 / (2 * n * b ^ 2))) * Real.exp (l * t) := by
    rw [← Real.exp_add]
    congr 1
    rw [hl]
    field_simp
    ring
  rw [hexp, ← mul_assoc] at hmgf
  exact le_of_mul_le_mul_right (hmarkov.trans hmgf) (Real.exp_pos _)

theorem IsLipschitzPerm.neg {n : ℕ} {f : Perm (Fin n) → ℝ} {b : ℝ} (hf : IsLipschitzPerm f b) :
    IsLipschitzPerm (fun σ => -f σ) b := by
  intro σ i j
  rw [show -f (swap i j * σ) - -f σ = -(f (swap i j * σ) - f σ) by ring, abs_neg]
  exact hf σ i j

theorem permMean_neg {n : ℕ} (f : Perm (Fin n) → ℝ) :
    permMean (fun σ => -f σ) = -permMean f := by
  simp [permMean, sum_neg_distrib, neg_div]

/-- **Keevash, Lemma 2.6** (Azuma's inequality for uniformly random permutations). If
`f : Sₙ → ℝ` changes by at most `b` under left composition with any transposition, then for a
uniformly random `σ ∈ Sₙ`, `P(|f(σ) - 𝔼 f| > t) ≤ 2 exp(-t² / (2 n b²))`. -/
theorem keevash_lemma_2_6 {n : ℕ} (f : Equiv.Perm (Fin n) → ℝ) {b : ℝ} (hb : 0 < b)
    (hf : IsLipschitzPerm f b) (t : ℝ) (ht : 0 < t) :
    permProb (fun σ => t < |f σ - permMean f|) ≤ 2 * Real.exp (-(t ^ 2 / (2 * n * b ^ 2))) := by
  classical
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h1 := card_upper_tail_le f hb hf ht
  have h2 := card_upper_tail_le (fun σ => -f σ) hb hf.neg ht
  rw [permMean_neg] at h2
  have hsub : univ.filter (fun σ => t < |f σ - permMean f|) ⊆
      univ.filter (fun σ => t < f σ - permMean f) ∪
        univ.filter (fun σ => t < -f σ - -permMean f) := by
    intro σ hσ
    simp only [mem_filter, mem_univ, true_and, mem_union] at hσ ⊢
    rcases lt_abs.1 hσ with h | h
    · exact Or.inl h
    · right; linarith
  have hcard : ((univ.filter (fun σ => t < |f σ - permMean f|)).card : ℝ) ≤
      2 * (n.factorial * Real.exp (-(t ^ 2 / (2 * n * b ^ 2)))) := by
    calc ((univ.filter (fun σ => t < |f σ - permMean f|)).card : ℝ)
        ≤ ((univ.filter (fun σ => t < f σ - permMean f) ∪
            univ.filter (fun σ => t < -f σ - -permMean f)).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ ((univ.filter (fun σ => t < f σ - permMean f)).card : ℝ) +
            (univ.filter (fun σ => t < -f σ - -permMean f)).card := by
          exact_mod_cast card_union_le _ _
      _ ≤ _ := by linarith
  unfold permProb
  rw [div_le_iff₀ hfac]
  linear_combination hcard

/-- **Keevash, Lemma 2.6**, right-composition version: if `f` changes by at most `b` under
right composition with any transposition, the same concentration bound holds. -/
theorem keevash_lemma_2_6_right {n : ℕ} (f : Equiv.Perm (Fin n) → ℝ) {b : ℝ} (hb : 0 < b)
    (hf : ∀ (σ : Equiv.Perm (Fin n)) (i j : Fin n), |f (σ * Equiv.swap i j) - f σ| ≤ b)
    (t : ℝ) (ht : 0 < t) :
    permProb (fun σ => t < |f σ - permMean f|) ≤ 2 * Real.exp (-(t ^ 2 / (2 * n * b ^ 2))) := by
  classical
  set g : Perm (Fin n) → ℝ := fun σ => f σ⁻¹ with hg
  have hgL : IsLipschitzPerm g b := by
    intro σ i j
    simp only [hg, mul_inv_rev, swap_inv]
    exact hf _ _ _
  have hmean : permMean g = permMean f := by
    simp only [permMean, hg]
    congr 1
    exact _root_.Equiv.sum_comp (Equiv.inv (Perm (Fin n))) f
  have h := keevash_lemma_2_6 g hb hgL t ht
  rw [hmean] at h
  convert h using 1
  unfold permProb
  congr 2
  refine card_bij' (fun σ _ => σ⁻¹) (fun σ _ => σ⁻¹) ?_ ?_ ?_ ?_ <;> simp [hg]

end Keevash

end Pseudorandom
