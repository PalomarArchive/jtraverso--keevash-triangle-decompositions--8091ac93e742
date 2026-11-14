/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# A deterministic greedy lemma with an exponential potential

The random greedy algorithms of Keevash's *Counting designs* (Cover, the Octahedral Elimination
Algorithm, the shuffle algorithm) all follow one pattern: at step `k` a configuration is chosen
among the candidates `cand k h` that are still *available* (`avail k h`); both may depend on the
previous choices `h 0, …, h (k - 1)`. As long as some loads stay bounded, at least half of the
candidates are available, and the expected load added to each test set `w` (a vertex star, a
line, a plane, …) is bounded. Instead of concentration inequalities we use the method of
pessimistic estimators: the exponential potential `∑_w exp(ℓ_w / K - (e - 1)/K ∑_{j<k} q_j(w))`
does not increase on average over the available choices, so some choice keeps it below its
initial value `|W|`. This gives a run of the algorithm with every load at most
`K log |W| + (e - 1) μ_w` (`exists_greedy_run`), where
`μ_w = ∑_k 2 ∑_{c ∈ cand k h} hit_k(w, c) / |cand k h|` and `K` bounds the individual hits.
-/

@[expose] public section

namespace KeevashRAC

open Finset Real

variable {C W : Type*} [Fintype W]

/-- The load of the test set `w` after the choices `h 0, …, h (k - 1)`. -/
noncomputable def load (hit : ℕ → (ℕ → C) → W → C → ℝ) (k : ℕ) (h : ℕ → C) (w : W) : ℝ :=
  ∑ i ∈ range k, hit i h w (h i)

/-- Twice the average hit of `w` over the candidates of step `k`: an upper bound on the expected
hit of a uniformly random available candidate when at least half of them are available. -/
noncomputable def qStep (cand : ℕ → (ℕ → C) → Finset C) (hit : ℕ → (ℕ → C) → W → C → ℝ) (k : ℕ)
    (h : ℕ → C) (w : W) : ℝ :=
  2 * (∑ c ∈ cand k h, hit k h w c) / (cand k h).card

/-- The total expected hit `μ_w = ∑_{k < T} qStep k w`. -/
noncomputable def muTot (cand : ℕ → (ℕ → C) → Finset C) (hit : ℕ → (ℕ → C) → W → C → ℝ) (T : ℕ)
    (h : ℕ → C) (w : W) : ℝ :=
  ∑ k ∈ range T, qStep cand hit k h w

/-- The potential. -/
noncomputable def pot (cand : ℕ → (ℕ → C) → Finset C) (hit : ℕ → (ℕ → C) → W → C → ℝ) (K : ℝ) (k : ℕ)
    (h : ℕ → C) : ℝ :=
  ∑ w, exp (load hit k h w / K - (exp 1 - 1) / K * muTot cand hit k h w)

variable {cand : ℕ → (ℕ → C) → Finset C} {hit : ℕ → (ℕ → C) → W → C → ℝ}

theorem qStep_nonneg (hpos : ∀ k h w c, 0 ≤ hit k h w c) (k : ℕ) (h : ℕ → C) (w : W) :
    0 ≤ qStep cand hit k h w := by
  unfold qStep
  exact div_nonneg (mul_nonneg zero_le_two (sum_nonneg fun c _ => hpos k h w c)) (Nat.cast_nonneg _)

theorem muTot_mono (hpos : ∀ k h w c, 0 ≤ hit k h w c) {k T : ℕ} (hkT : k ≤ T) (h : ℕ → C) (w : W) :
    muTot cand hit k h w ≤ muTot cand hit T h w := by
  unfold muTot
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hkT)
    fun j _ _ => qStep_nonneg hpos j h w

/-- `exp (x / K) ≤ 1 + (e - 1) x / K` for `0 ≤ x ≤ K` (convexity). -/
theorem exp_div_le {K x : ℝ} (hK : 0 < K) (hx0 : 0 ≤ x) (hxK : x ≤ K) :
    exp (x / K) ≤ 1 + (exp 1 - 1) / K * x := by
  obtain ⟨t, ht⟩ : ∃ t, t = x / K := ⟨_, rfl⟩
  rw [← ht]
  have ht0 : 0 ≤ t := ht ▸ div_nonneg hx0 hK.le
  have ht1 : t ≤ 1 := ht ▸ (div_le_one hK).2 hxK
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (show (0 : ℝ) ≤ 1 - t by linarith) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, exp_zero] at hconv
  have : (exp 1 - 1) / K * x = (exp 1 - 1) * t := by rw [ht]; field_simp
  rw [this]
  linarith

/-- A load bound from a bound on the potential. -/
theorem load_le_of_pot_le {K : ℝ} (hK : 0 < K) {k : ℕ} {h : ℕ → C}
    (hP : pot cand hit K k h ≤ Fintype.card W) (w : W) :
    load hit k h w ≤ K * log (Fintype.card W) + (exp 1 - 1) * muTot cand hit k h w := by
  have hterm : exp (load hit k h w / K - (exp 1 - 1) / K * muTot cand hit k h w) ≤
      Fintype.card W :=
    le_trans (single_le_sum (f := fun w => exp (load hit k h w / K -
      (exp 1 - 1) / K * muTot cand hit k h w)) (fun _ _ => (exp_pos _).le) (mem_univ w)) hP
  have hcard : (0 : ℝ) < Fintype.card W := lt_of_lt_of_le (exp_pos _) hterm
  have := (le_log_iff_exp_le hcard).2 hterm
  have h2 : load hit k h w / K ≤
      log (Fintype.card W) + (exp 1 - 1) / K * muTot cand hit k h w := by
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hK.le
  rw [mul_div_cancel₀ _ hK.ne', mul_add, ← mul_assoc, mul_div_cancel₀ _ hK.ne'] at h3
  linarith

/-- The potential does not increase for the best available choice. -/
theorem exists_step {avail : ℕ → (ℕ → C) → Finset C} {K : ℝ} (hK : 0 < K)
    (hpos : ∀ k h w c, 0 ≤ hit k h w c) (hle : ∀ k h w c, hit k h w c ≤ K)
    (hdepc : ∀ k h h', (∀ i < k, h i = h' i) → cand k h = cand k h')
    (hdeph : ∀ k h h', (∀ i < k, h i = h' i) → hit k h = hit k h') {k : ℕ} {h : ℕ → C}
    (hsub : avail k h ⊆ cand k h) (hhalf : (cand k h).card ≤ 2 * (avail k h).card)
    (hne : (avail k h).Nonempty) :
    ∃ c ∈ avail k h, pot cand hit K (k + 1) (Function.update h k c) ≤ pot cand hit K k h := by
  classical
  obtain ⟨A, hAdef⟩ : ∃ A, A = avail k h := ⟨_, rfl⟩
  rw [← hAdef] at hsub hhalf hne ⊢
  have hload : ∀ c w, load hit (k + 1) (Function.update h k c) w = load hit k h w + hit k h w c := by
    intro c w
    unfold load
    rw [sum_range_succ, Function.update_self, hdeph k (Function.update h k c) h fun i hi =>
      Function.update_of_ne (by omega) _ _]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Nat.ne_of_lt (mem_range.1 hi)),
      hdeph i (Function.update h k c) h fun j hj =>
        Function.update_of_ne (by have := mem_range.1 hi; omega) _ _]
  have hq : ∀ c, ∀ j ≤ k, ∀ w, qStep cand hit j (Function.update h k c) w = qStep cand hit j h w := by
    intro c j hj w
    unfold qStep
    rw [hdepc j (Function.update h k c) h fun i hi =>
      Function.update_of_ne (by omega) _ _]
    congr 2
    refine sum_congr rfl fun c' _ => ?_
    rw [hdeph j (Function.update h k c) h fun i hi => Function.update_of_ne (by omega) _ _]
  have hmu : ∀ c w, muTot cand hit (k + 1) (Function.update h k c) w =
      muTot cand hit k h w + qStep cand hit k h w := by
    intro c w; unfold muTot; rw [sum_range_succ, hq c k le_rfl w]
    congr 1
    exact sum_congr rfl fun j hj => hq c j (by have := mem_range.1 hj; omega) w
  obtain ⟨α, hα⟩ : ∃ α, α = (exp 1 - 1) / K := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := hα ▸ div_nonneg (by linarith [add_one_le_exp (1 : ℝ)]) hK.le
  have key : ∀ w, ∑ c ∈ A, exp (hit k h w c / K) ≤ A.card * exp (α * qStep cand hit k h w) := by
    intro w
    calc ∑ c ∈ A, exp (hit k h w c / K) ≤ ∑ c ∈ A, (1 + α * hit k h w c) :=
          sum_le_sum fun c _ => hα ▸ exp_div_le hK (hpos k h w c) (hle k h w c)
      _ = A.card + α * ∑ c ∈ A, hit k h w c := by rw [sum_add_distrib, mul_sum]; simp
      _ ≤ A.card + α * ∑ c ∈ cand k h, hit k h w c := by
          have := sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => hpos k h w c
          have := mul_le_mul_of_nonneg_left this hα0
          linarith
      _ ≤ A.card * (1 + α * qStep cand hit k h w) := by
          rw [mul_add, mul_one]
          have hc : ((cand k h).card : ℝ) ≤ 2 * A.card := by exact_mod_cast hhalf
          have hs : 0 ≤ α * ∑ c ∈ cand k h, hit k h w c :=
            mul_nonneg hα0 (sum_nonneg fun c _ => hpos k h w c)
          suffices α * ∑ c ∈ cand k h, hit k h w c ≤ A.card * (α * qStep cand hit k h w) by
            linarith
          unfold qStep
          rcases (cand k h).eq_empty_or_nonempty with hce | hce
          · rw [hce]; simp
          have hcpos : (0 : ℝ) < (cand k h).card := by exact_mod_cast hce.card_pos
          rw [mul_div_assoc', mul_div_assoc', le_div_iff₀ hcpos]
          nlinarith
      _ ≤ A.card * exp (α * qStep cand hit k h w) := by
          gcongr
          linarith [add_one_le_exp (α * qStep cand hit k h w)]
  have havg : ∑ c ∈ A, pot cand hit K (k + 1) (Function.update h k c) ≤
      A.card * pot cand hit K k h := by
    unfold pot
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun w _ => ?_
    have heq : ∀ c, exp (load hit (k + 1) (Function.update h k c) w / K -
        (exp 1 - 1) / K * muTot cand hit (k + 1) (Function.update h k c) w) =
        exp (load hit k h w / K - α * muTot cand hit k h w - α * qStep cand hit k h w) *
          exp (hit k h w c / K) := by
      intro c
      rw [← exp_add, hload, hmu, ← hα]
      congr 1
      ring
    simp_rw [heq]
    rw [← mul_sum]
    calc exp (load hit k h w / K - α * muTot cand hit k h w - α * qStep cand hit k h w) *
          ∑ c ∈ A, exp (hit k h w c / K)
        ≤ exp (load hit k h w / K - α * muTot cand hit k h w - α * qStep cand hit k h w) *
          (A.card * exp (α * qStep cand hit k h w)) :=
          mul_le_mul_of_nonneg_left (key w) (exp_pos _).le
      _ = A.card * exp (load hit k h w / K - (exp 1 - 1) / K * muTot cand hit k h w) := by
          rw [mul_left_comm, ← exp_add, ← hα]; congr 2; ring
  obtain ⟨c, hc, hcle⟩ := exists_le_of_sum_le hne (f := fun c =>
    pot cand hit K (k + 1) (Function.update h k c)) (g := fun _ => pot cand hit K k h)
    (by rw [sum_const, nsmul_eq_mul]; exact havg)
  exact ⟨c, hc, hcle⟩

/-- **The greedy lemma.** Suppose `cand k h` and `avail k h ⊆ cand k h` depend only on
`h 0, …, h (k - 1)`, every hit lies in `[0, K]`, and whenever every load is at most `B w` at least
half of the candidates are available (and some is). If `K log |W| + (e - 1) μ_w(h) ≤ B w` for
every `w` and every history `h`, there is a run choosing an available candidate at each step
`k < T` and ending with every load at most `K log |W| + (e - 1) μ_w`. -/
theorem exists_greedy_run [Nonempty W] (cand avail : ℕ → (ℕ → C) → Finset C)
    (hit : ℕ → (ℕ → C) → W → C → ℝ) {K : ℝ} (hK : 0 < K) (hpos : ∀ k h w c, 0 ≤ hit k h w c)
    (hle : ∀ k h w c, hit k h w c ≤ K) (T : ℕ) (B : W → ℝ)
    (hdepc : ∀ k h h', (∀ i < k, h i = h' i) → cand k h = cand k h')
    (hdeph : ∀ k h h', (∀ i < k, h i = h' i) → hit k h = hit k h')
    (hdep : ∀ k h h', (∀ i < k, h i = h' i) → avail k h = avail k h')
    (hsub : ∀ k h, avail k h ⊆ cand k h)
    (hhalf : ∀ k < T, ∀ h, (∀ w, load hit k h w ≤ B w) →
      (cand k h).card ≤ 2 * (avail k h).card ∧ (avail k h).Nonempty)
    (hB : ∀ h w, K * log (Fintype.card W) + (exp 1 - 1) * muTot cand hit T h w ≤ B w)
    (h₀ : ℕ → C) :
    ∃ h : ℕ → C, (∀ k < T, h k ∈ avail k h) ∧
      ∀ w, load hit T h w ≤ K * log (Fintype.card W) + (exp 1 - 1) * muTot cand hit T h w := by
  have main : ∀ k ≤ T, ∃ h : ℕ → C, (∀ i < k, h i ∈ avail i h) ∧
      pot cand hit K k h ≤ Fintype.card W := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨h₀, fun i hi => absurd hi (Nat.not_lt_zero _), ?_⟩
      unfold pot load muTot
      simp
    | succ k ih =>
      intro hk
      obtain ⟨h, hav, hP⟩ := ih (Nat.le_of_succ_le hk)
      have hloads : ∀ w, load hit k h w ≤ B w := by
        intro w
        refine le_trans (load_le_of_pot_le hK hP w) (le_trans ?_ (hB h w))
        gcongr
        · linarith [add_one_le_exp (1 : ℝ)]
        · exact muTot_mono hpos (Nat.le_of_succ_le hk) h w
      obtain ⟨hh, hne⟩ := hhalf k hk h hloads
      obtain ⟨c, hc, hcle⟩ := exists_step hK hpos hle hdepc hdeph (hsub k h) hh hne
      refine ⟨Function.update h k c, fun i hi => ?_, hcle.trans hP⟩
      have hagree : ∀ j < i, h j = Function.update h k c j := fun j hj =>
        (Function.update_of_ne (by omega) _ _).symm
      rw [← hdep i h _ (fun j hj => hagree j hj)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [Function.update_of_ne (Nat.ne_of_lt hi)]; exact hav i hi
      · rw [Function.update_self]; exact hc
  obtain ⟨h, hav, hP⟩ := main T le_rfl
  exact ⟨h, hav, fun w => load_le_of_pot_le hK hP w⟩

end KeevashRAC
