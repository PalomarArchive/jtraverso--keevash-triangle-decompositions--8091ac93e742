/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PseudorandomLib.Freedman

/-! # Keevash, *Counting Steiner triple systems*, Lemma 2.8 (domination)

We work in the finite product space `Fin m → α` with independent coordinates (distribution
`P i` at coordinate `i`), revealed in the order `0, 1, …, m - 1`, as in `Freedman.lean`.

* `condExpPrefix P i f ω` is the conditional expectation of `f` given the first `i`
  coordinates: the coordinates `≥ i` are averaged out (resampled independently).
* `IsDominated P Y C μ` is Keevash's notion: `Y = ∑_{i<m} Y i` is `(C, μ)`-dominated if
  `|Y i| ≤ C`, `Y i` depends only on the first `i + 1` coordinates, and the conditional
  expectation of `|Y i|` given the first `i` coordinates is at most `μ i` with `∑ μ i ≤ μ`.

**Lemma 2.8** (`keevash_lemma_2_8`): if `Y` is `(C, μ)`-dominated and `0 < c`, then
`P(|Y| > (1 + c) μ) ≤ 2 exp(-μ c² / (2 (1 + 2c) C))`.

The proof is an exponential-moment (Chernoff/Bennett type) argument for the nonnegative
variables `|Y i|` (`dominated_upper_tail`), which in fact gives the stronger one-sided bound
`P(∑ |Y i| ≥ (1 + c) μ) ≤ exp(-μ c² / (2 (1 + c) C))`; no restriction such as `c ≤ 1` is needed.
-/

@[expose] public section

namespace Pseudorandom

namespace Keevash

open Finset

variable {α : Type*} [Fintype α] {m : ℕ}

/-- Conditional expectation of `f` given the first `i` coordinates: the coordinates `≥ i` are
averaged over (resampled independently from their distributions). -/
noncomputable def condExpPrefix (P : Fin m → α → ℝ) (i : ℕ) (f : (Fin m → α) → ℝ)
    (ω : Fin m → α) : ℝ :=
  pE P (fun ω' => f (fun j => if (j : ℕ) < i then ω j else ω' j))

/-- Keevash's `(C, μ)`-domination of `Y = ∑_{i<m} Y i`: each `|Y i| ≤ C`, `Y i` depends only
on the first `i + 1` coordinates, and there are `μ i` with `∑ μ i ≤ μ` bounding the
conditional expectation of `|Y i|` given the first `i` coordinates. -/
def IsDominated (P : Fin m → α → ℝ) (Y : Fin m → (Fin m → α) → ℝ) (C μ : ℝ) : Prop :=
  (∀ i ω, |Y i ω| ≤ C) ∧ (∀ i : Fin m, Adapted ((i : ℕ) + 1) (Y i)) ∧
    ∃ μs : Fin m → ℝ,
      (∀ (i : Fin m) ω, condExpPrefix P i (fun ω' => |Y i ω'|) ω ≤ μs i) ∧ ∑ i, μs i ≤ μ

/-- For a function of the first `i + 1` coordinates, the conditional expectation given the
first `i` coordinates only averages coordinate `i`. -/
theorem condExpPrefix_eq_of_adapted {P : Fin m → α → ℝ} (hP : IsPMF P) (i : Fin m)
    {f : (Fin m → α) → ℝ} (hf : Adapted ((i : ℕ) + 1) f) (ω : Fin m → α) :
    condExpPrefix P i f ω = ∑ a, P i a * f (Function.update ω i a) := by
  unfold condExpPrefix
  rw [← pE_coord hP i (fun a => f (Function.update ω i a))]
  congr 1
  funext ω'
  apply hf
  intro j hj
  by_cases hji : j = i
  · subst hji; simp
  · have hlt : (j : ℕ) < i := by
      have : (j : ℕ) ≠ i := fun h => hji (Fin.ext h)
      omega
    simp [hlt, Function.update_of_ne hji]

/-- Convexity of `exp`: `e^{θ z} ≤ 1 + z (e^{θ C} - 1) / C` for `0 ≤ z ≤ C`. -/
theorem exp_le_chord {θ C z : ℝ} (hC : 0 < C) (hz0 : 0 ≤ z) (hzC : z ≤ C) :
    Real.exp (θ * z) ≤ 1 + z * (Real.exp (θ * C) - 1) / C := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (θ * C))
    (show (0 : ℝ) ≤ 1 - z / C by rw [sub_nonneg, div_le_one hC]; exact hzC)
    (show (0 : ℝ) ≤ z / C by positivity) (show 1 - z / C + z / C = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  have e1 : z / C * (θ * C) = θ * z := by field_simp
  rw [e1] at h
  have e2 : 1 - z / C + z / C * Real.exp (θ * C) = 1 + z * (Real.exp (θ * C) - 1) / C := by
    field_simp; ring
  linarith

/-- The exponential-moment bound: for `θ ≥ 0` and `g = (e^{θ C} - 1) / C`,
`E exp(θ ∑_{i<k} |Y i| - g ∑_{i<k} μ i) ≤ 1`. -/
theorem pE_exp_partial_le_one {P : Fin m → α → ℝ} (hP : IsPMF P)
    {Y : Fin m → (Fin m → α) → ℝ} {C : ℝ} (hC : 0 < C) (μs : Fin m → ℝ)
    (hbd : ∀ i ω, |Y i ω| ≤ C) (had : ∀ i : Fin m, Adapted ((i : ℕ) + 1) (Y i))
    (hμ : ∀ (i : Fin m) ω, condExpPrefix P i (fun ω' => |Y i ω'|) ω ≤ μs i)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∀ k, k ≤ m → pE P (fun ω => Real.exp (θ * ∑ i ∈ univ.filter (fun i : Fin m => (i : ℕ) < k),
      |Y i ω| - (Real.exp (θ * C) - 1) / C *
        ∑ i ∈ univ.filter (fun i : Fin m => (i : ℕ) < k), μs i)) ≤ 1
  | 0, _ => by simp [pE_const hP]
  | k + 1, hk => by
    set i : Fin m := ⟨k, by omega⟩ with hi
    set g : ℝ := (Real.exp (θ * C) - 1) / C with hg
    have hg0 : 0 ≤ g := by
      rw [hg]
      apply div_nonneg _ hC.le
      have := Real.add_one_le_exp (θ * C)
      nlinarith [mul_nonneg hθ hC.le]
    set F : (Fin m → α) → ℝ := fun ω => Real.exp (θ * ∑ j ∈ univ.filter
      (fun j : Fin m => (j : ℕ) < k), |Y j ω| - g * ∑ j ∈ univ.filter
        (fun j : Fin m => (j : ℕ) < k), μs j) with hF
    have hfilt : univ.filter (fun j : Fin m => (j : ℕ) < k + 1) =
        insert i (univ.filter (fun j : Fin m => (j : ℕ) < k)) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, hi]
      constructor
      · intro h
        by_cases hj : (j : ℕ) = k
        · left; exact Fin.ext hj
        · right; omega
      · rintro (h | h)
        · subst h; simp
        · omega
    have hnot : i ∉ univ.filter (fun j : Fin m => (j : ℕ) < k) := by simp [hi]
    have hsplit : ∀ ω, Real.exp (θ * ∑ j ∈ univ.filter (fun j : Fin m => (j : ℕ) < k + 1),
        |Y j ω| - g * ∑ j ∈ univ.filter (fun j : Fin m => (j : ℕ) < k + 1), μs j) =
        F ω * Real.exp (θ * |Y i ω| - g * μs i) := by
      intro ω
      rw [hfilt, sum_insert hnot, sum_insert hnot, hF, ← Real.exp_add]
      congr 1; ring
    have hFupd : ∀ ω a, F (Function.update ω i a) = F ω := by
      intro ω a
      simp only [hF]
      congr 3
      refine sum_congr rfl fun j hj => ?_
      simp only [mem_filter, mem_univ, true_and] at hj
      rw [(had j).update i (by simp [hi]; omega) ω a]
    have hcoord : ∀ ω, ∑ a, P i a * Real.exp (θ * |Y i (Function.update ω i a)| - g * μs i)
        ≤ 1 := by
      intro ω
      have hce := hμ i ω
      rw [condExpPrefix_eq_of_adapted hP i (fun ω₁ ω₂ h => by
        rw [had i ω₁ ω₂ h]) ω] at hce
      have hstep : ∀ a, P i a * Real.exp (θ * |Y i (Function.update ω i a)| - g * μs i) ≤
          Real.exp (-(g * μs i)) * (P i a * (1 + g * |Y i (Function.update ω i a)|)) := by
        intro a
        rw [sub_eq_add_neg, Real.exp_add]
        have h1 := exp_le_chord (θ := θ) hC (abs_nonneg (Y i (Function.update ω i a)))
          (hbd i _)
        have h2 : |Y i (Function.update ω i a)| * (Real.exp (θ * C) - 1) / C =
            g * |Y i (Function.update ω i a)| := by rw [hg]; ring
        rw [h2] at h1
        have hPa := hP.1 i a
        calc P i a * (Real.exp (θ * |Y i (Function.update ω i a)|) * Real.exp (-(g * μs i)))
            = Real.exp (-(g * μs i)) * (P i a *
                Real.exp (θ * |Y i (Function.update ω i a)|)) := by ring
          _ ≤ _ := by gcongr
      calc ∑ a, P i a * Real.exp (θ * |Y i (Function.update ω i a)| - g * μs i)
          ≤ ∑ a, Real.exp (-(g * μs i)) * (P i a * (1 + g * |Y i (Function.update ω i a)|)) :=
            sum_le_sum fun a _ => hstep a
        _ = Real.exp (-(g * μs i)) * (1 + g * ∑ a, P i a * |Y i (Function.update ω i a)|) := by
            rw [← mul_sum]
            congr 1
            simp only [mul_add, mul_one, sum_add_distrib, hP.2 i, mul_sum]
            congr 1
            refine sum_congr rfl fun a _ => by ring
        _ ≤ Real.exp (-(g * μs i)) * (1 + g * μs i) := by gcongr
        _ ≤ Real.exp (-(g * μs i)) * Real.exp (g * μs i) := by
            gcongr; linarith [Real.add_one_le_exp (g * μs i)]
        _ = 1 := by rw [← Real.exp_add]; simp
    have ih := pE_exp_partial_le_one hP hC μs hbd had hμ hθ k (by omega)
    calc pE P (fun ω => Real.exp (θ * ∑ j ∈ univ.filter (fun j : Fin m => (j : ℕ) < k + 1),
          |Y j ω| - (Real.exp (θ * C) - 1) / C *
            ∑ j ∈ univ.filter (fun j : Fin m => (j : ℕ) < k + 1), μs j))
        = pE P (fun ω => F ω * Real.exp (θ * |Y i ω| - g * μs i)) := by
          congr 1; funext ω; exact hsplit ω
      _ = pE P (fun ω => ∑ a, P i a * (F (Function.update ω i a) *
            Real.exp (θ * |Y i (Function.update ω i a)| - g * μs i))) :=
          (pE_resample hP i _).symm
      _ = pE P (fun ω => F ω * ∑ a, P i a *
            Real.exp (θ * |Y i (Function.update ω i a)| - g * μs i)) := by
          congr 1; funext ω
          rw [mul_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [hFupd]; ring
      _ ≤ pE P F := by
          refine pE_mono hP fun ω => ?_
          have := hcoord ω
          have hF0 : 0 ≤ F ω := (Real.exp_pos _).le
          nlinarith
      _ ≤ 1 := ih

/-- Strong one-sided form of Lemma 2.8: if `Y` is `(C, μ)`-dominated, then
`P(∑ |Y i| ≥ (1 + c) μ) ≤ exp(-μ c² / (2 (1 + c) C))`. -/
theorem dominated_upper_tail {P : Fin m → α → ℝ} (hP : IsPMF P)
    {Y : Fin m → (Fin m → α) → ℝ} {C μ c : ℝ} (hdom : IsDominated P Y C μ)
    (hc : 0 < c) (hC : 0 < C) (hμ0 : 0 < μ) :
    pProb P (fun ω => (1 + c) * μ ≤ ∑ i, |Y i ω|) ≤
      Real.exp (-(μ * c ^ 2 / (2 * (1 + c) * C))) := by
  obtain ⟨hbd, had, μs, hμ, hsum⟩ := hdom
  set t : ℝ := c / (1 + c) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by rw [ht, div_lt_one (by linarith)]; linarith
  set θ : ℝ := t / C with hθ
  have hθ0 : 0 < θ := by positivity
  have hθC : θ * C = t := by rw [hθ]; field_simp
  set g : ℝ := (Real.exp (θ * C) - 1) / C with hg
  have hg0 : 0 ≤ g := by
    rw [hg]
    apply div_nonneg _ hC.le
    linarith [Real.add_one_le_exp (θ * C), mul_pos hθ0 hC]
  have hall : univ.filter (fun i : Fin m => (i : ℕ) < m) = univ := by
    ext i; simp
  have hE := pE_exp_partial_le_one hP hC μs hbd had hμ hθ0.le m le_rfl
  rw [hall] at hE
  set F : (Fin m → α) → ℝ := fun ω => Real.exp (θ * ∑ i, |Y i ω| - g * ∑ i, μs i) with hF
  set T : ℝ := Real.exp (θ * ((1 + c) * μ) - g * μ) with hT
  have hT0 : 0 < T := Real.exp_pos _
  have hmono : ∀ ω, (1 + c) * μ ≤ ∑ i, |Y i ω| → T ≤ F ω := by
    intro ω h
    simp only [hT, hF]
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left h hθ0.le
    have h2 := mul_le_mul_of_nonneg_left hsum hg0
    linarith
  have hprob : pProb P (fun ω => (1 + c) * μ ≤ ∑ i, |Y i ω|) ≤ 1 / T := by
    calc pProb P (fun ω => (1 + c) * μ ≤ ∑ i, |Y i ω|)
        ≤ pProb P (fun ω => T ≤ F ω) := pProb_mono hP hmono
      _ ≤ pE P F / T := pProb_ge_le_markov hP (fun ω => (Real.exp_pos _).le) hT0
      _ ≤ 1 / T := by gcongr
  refine hprob.trans ?_
  rw [hT, one_div, ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  have hexp := exp_le_one_add_add_sq_div t t (by rw [abs_of_pos ht0]) ht1
  rw [← hθC] at hexp
  have hgle : g ≤ (t + t ^ 2 / (2 * (1 - t))) / C := by
    rw [hg]; gcongr; rw [hθC] at hexp ⊢; linarith
  have key : t + t ^ 2 / (2 * (1 - t)) - t * (1 + c) = -(c ^ 2 / (2 * (1 + c))) := by
    rw [ht]; field_simp; ring
  have hθ' : θ = t / C := hθ
  calc -(θ * ((1 + c) * μ) - g * μ) = g * μ - t / C * ((1 + c) * μ) := by rw [hθ']; ring
    _ ≤ (t + t ^ 2 / (2 * (1 - t))) / C * μ - t / C * ((1 + c) * μ) := by gcongr
    _ = μ / C * (t + t ^ 2 / (2 * (1 - t)) - t * (1 + c)) := by field_simp
    _ = -(μ * c ^ 2 / (2 * (1 + c) * C)) := by rw [key]; field_simp

/-- **Lemma 2.8** (Keevash, *Counting Steiner triple systems*). If `Y = ∑_{i<m} Y i` is
`(C, μ)`-dominated (`IsDominated`), then for every `c > 0`
`P(|Y| > (1 + c) μ) ≤ 2 exp(-μ c² / (2 (1 + 2c) C))`.
The hypotheses `0 < C` and `0 < μ` are those of the request. -/
theorem keevash_lemma_2_8 {P : Fin m → α → ℝ} (hP : IsPMF P)
    {Y : Fin m → (Fin m → α) → ℝ} {C μ c : ℝ} (hdom : IsDominated P Y C μ)
    (hc : 0 < c) (hC : 0 < C) (hμ0 : 0 < μ) :
    pProb P (fun ω => (1 + c) * μ < |∑ i, Y i ω|) ≤
      2 * Real.exp (-(μ * c ^ 2 / (2 * (1 + 2 * c) * C))) := by
  have h1 := dominated_upper_tail hP hdom hc hC hμ0
  have h2 : pProb P (fun ω => (1 + c) * μ < |∑ i, Y i ω|) ≤
      pProb P (fun ω => (1 + c) * μ ≤ ∑ i, |Y i ω|) :=
    pProb_mono hP fun ω h => le_trans h.le (abs_sum_le_sum_abs _ _)
  have h3 : Real.exp (-(μ * c ^ 2 / (2 * (1 + c) * C))) ≤
      Real.exp (-(μ * c ^ 2 / (2 * (1 + 2 * c) * C))) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have h4 := Real.exp_pos (-(μ * c ^ 2 / (2 * (1 + 2 * c) * C)))
  linarith

end Keevash

end Pseudorandom
