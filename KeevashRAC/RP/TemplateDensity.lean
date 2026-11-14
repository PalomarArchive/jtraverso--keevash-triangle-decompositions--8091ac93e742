/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.TemplatePairMean

/-!
# Keevash, Lemma 2.4: the density of `G*`

We follow the paper: `E|G*| = Σ_{e ∈ G} P(e ∈ G*)` with
`P(xy ∈ G*) = |G(x) ∩ G(y)| / (2^a - 3)` exactly (the events `π z = π x + π y` for the different
common neighbours `z` are disjoint, and each has probability `1 / (2^a - 3)`).  We obtain this from
the general conditional expectation formula with `S = S* = {x}`: summing over `x` gives
`E[2|G*|] = (1 ± (2c + c/10)) γ d(G)³ n (n - 1)` (`permMean_twice_edges_near`), using that
`Σ_x |G(x)| = 2|G| = d(G) n (n - 1)` exactly.  A transposition of positions changes `2|G*|` by at
most `6n` (`twice_edges_lipschitz`), so Lemma 2.6 gives `d(G*) = (1 ± 5c/2) γ d(G)³` except with
probability `2 exp(-t² / (2 m (6n)²))`, `t = (2/5) c γ d(G)³ n (n - 1)`
(`permProb_density_bad_le`).
-/

@[expose] public section

namespace Keevash

open Finset Equiv Pseudorandom.Keevash

variable {n m : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [DecidableEq F]
variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
variable (e : Fin m ≃ {v : F // v ≠ 0}) (ι : Fin n ↪ Fin m)

omit [Module (ZMod 2) F] [DecidableEq F] in
lemma pairNbhd_singleton (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] (x : Fin n) :
    pairNbhd G Gs {x} {x} = Gs.neighborFinset x := by
  ext w
  simp [pairNbhd, SimpleGraph.mem_neighborFinset]

omit [Module (ZMod 2) F] [DecidableEq F] in
/-- `Σ_x |G*(x)| = 2 |G*|`. -/
lemma sum_card_pairNbhd_singleton (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] :
    ∑ x, ((pairNbhd G Gs {x} {x}).card : ℝ) = 2 * Gs.edgeFinset.card := by
  simp only [pairNbhd_singleton, SimpleGraph.card_neighborFinset_eq_degree]
  exact_mod_cast Gs.sum_degrees_eq_twice_card_edges

omit [Module (ZMod 2) F] [DecidableEq F] in
/-- `d(G*) = 2 |G*| / (n (n - 1))`. -/
lemma density_eq_sum (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] :
    density Gs = (∑ x, ((pairNbhd G Gs {x} {x}).card : ℝ)) / (n * (n - 1)) := by
  rw [sum_card_pairNbhd_singleton, density, Nat.cast_choose_two]
  rcases eq_or_ne ((n : ℝ) * (n - 1)) 0 with h | h
  · rw [h]; simp
  · field_simp

omit [Module (ZMod 2) F] [DecidableEq F] in
/-- `Σ_x |G(x)| = d(G) n (n - 1)`. -/
lemma sum_card_commonNbhd_singleton :
    ∑ x, ((commonNbhd G {x}).card : ℝ) = density G * (n * (n - 1)) := by
  have h := sum_card_pairNbhd_singleton G G
  have h2 : ∀ x, commonNbhd G {x} = pairNbhd G G {x} {x} := by
    intro x; ext w; simp [commonNbhd, pairNbhd]
  simp only [h2, h, density, Nat.cast_choose_two]
  rcases eq_or_ne ((n : ℝ) * (n - 1)) 0 with h | h
  · rw [h]; simp only [mul_zero, zero_div]
    have : n = 0 ∨ n = 1 := by
      rcases mul_eq_zero.1 h with h | h
      · left; exact_mod_cast h
      · right; have : (n : ℝ) = 1 := by linarith
        exact_mod_cast this
    have : G.edgeFinset.card = 0 := by
      have := G.card_edgeFinset_le_card_choose_two
      rw [Fintype.card_fin] at this
      rcases ‹n = 0 ∨ n = 1› with rfl | rfl <;> simpa using this
    rw [this]; simp
  · have hn0 : (n : ℝ) ≠ 0 := left_ne_zero_of_mul h
    have hn1 : (n : ℝ) - 1 ≠ 0 := right_ne_zero_of_mul h
    field_simp

/-- The class mean of `|G*(x)|` (conditioning on `π x`): with `Q_x = Σ_{y ∈ G(x)} |G(x) ∩ G(y)|`,
it lies in `[(Q_x - 2 |G(x)|) / (m - 1), Q_x / (m - 2) + 1]`. -/
theorem classMean_degree_bounds (x : Fin n) (hm : 3 ≤ m) (σ : Perm (Fin m)) :
    (∑ y ∈ commonNbhd G {x}, ((commonNbhd G {x, y}).card : ℝ) -
        2 * (commonNbhd G {x}).card) / ((m : ℝ) - 1) ≤
      classMean (Finset.map ι {x})
        (fun σ' => ((pairNbhd G (templateGraph G (piOf e ι σ')) {x} {x}).card : ℝ)) σ ∧
    classMean (Finset.map ι {x})
        (fun σ' => ((pairNbhd G (templateGraph G (piOf e ι σ')) {x} {x}).card : ℝ)) σ ≤
      (∑ y ∈ commonNbhd G {x}, ((commonNbhd G {x, y}).card : ℝ)) / ((m : ℝ) - 2) + 1 := by
  obtain ⟨hlo, hhi⟩ := classMean_card_pairNbhd_bounds G e ι {x} {x} σ subset_rfl
  simp only [card_singleton] at hlo hhi
  rw [factorial_ratio_eq (by omega : 1 + 1 ≤ m - 1)] at hlo hhi
  obtain ⟨hg1, hg2⟩ := card_goodVals_bounds e ι {x} {x} σ
  simp only [card_singleton] at hg1 hg2
  set g := (goodVals e ι {x} {x} σ).card
  have hdesc : (((m - 1).descFactorial (1 + 1) : ℕ) : ℝ) = ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one]
    push_cast [show 1 ≤ m by omega, show 1 ≤ m - 1 by omega, Nat.cast_sub]
    ring
  rw [hdesc] at hlo hhi
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hg1' : (g : ℝ) ≤ m - 1 := by
    have : ((g + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hg1
    push_cast at this; linarith
  have hg2' : (m : ℝ) - 2 ≤ g := by
    have : (m : ℝ) ≤ ((g + 1 + 1 * 1 : ℕ) : ℝ) := by exact_mod_cast hg2
    push_cast at this; linarith
  set I := ∑ y ∈ commonNbhd G {x}, ((injTup G {x} {x} y).card : ℝ)
  set Q := ∑ y ∈ commonNbhd G {x}, ((commonNbhd G {x, y}).card : ℝ)
  have hI0 : 0 ≤ I := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hprod : ∀ y, ∏ x' ∈ ({x} : Finset (Fin n)), ((commonNbhd G {x', y}).card) =
      (commonNbhd G {x, y}).card := fun y => prod_singleton _ _
  have hIQ : I ≤ Q := by
    refine sum_le_sum fun y _ => ?_
    have := (card_injTup_bounds G {x} {x} y).1
    rw [hprod] at this
    exact_mod_cast this
  have hQI : Q - 2 * (commonNbhd G {x}).card ≤ I := by
    have : Q ≤ ∑ y ∈ commonNbhd G {x}, (((injTup G {x} {x} y).card : ℝ) + 2) := by
      refine sum_le_sum fun y _ => ?_
      have := (card_injTup_bounds G {x} {x} y).2
      rw [hprod] at this
      simp only [card_singleton] at this
      have h' : ((commonNbhd G {x, y}).card : ℝ) ≤ ((injTup G {x} {x} y).card : ℝ) + 2 := by
        exact_mod_cast this
      exact h'
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at this
    linarith
  have hm1 : (0 : ℝ) < m - 1 := by linarith
  have hm2 : (0 : ℝ) < m - 2 := by linarith
  constructor
  · calc (Q - 2 * (commonNbhd G {x}).card) / ((m : ℝ) - 1) ≤ I / ((m : ℝ) - 1) := by gcongr
      _ ≤ (g : ℝ) / (((m : ℝ) - 1) * ((m : ℝ) - 2)) * I := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hm1 (by positivity)]
          have : I * ((m : ℝ) - 2) ≤ g * I := by nlinarith
          nlinarith
      _ ≤ _ := hlo
  · calc _ ≤ (g : ℝ) / (((m : ℝ) - 1) * ((m : ℝ) - 2)) * I + 1 * 1 := by
          have := hhi; push_cast at this; linarith
      _ ≤ Q / ((m : ℝ) - 2) + 1 := by
          have h1 : (g : ℝ) / (((m : ℝ) - 1) * ((m : ℝ) - 2)) ≤ 1 / ((m : ℝ) - 2) := by
            rw [div_le_div_iff₀ (by positivity) hm2]; nlinarith
          have h2 : (g : ℝ) / (((m : ℝ) - 1) * ((m : ℝ) - 2)) * I ≤ 1 / ((m : ℝ) - 2) * Q :=
            mul_le_mul h1 hIQ hI0 (by positivity)
          rw [one_div_mul_eq_div] at h2
          linarith

/-- `2 |G*|` as a function of the permutation. -/
noncomputable def twiceEdges (σ : Perm (Fin m)) : ℝ :=
  ∑ x, ((pairNbhd G (templateGraph G (piOf e ι σ)) {x} {x}).card : ℝ)

/-- **Lipschitz property of `2|G*|`**: a transposition of positions changes it by at most `6n`. -/
theorem twice_edges_lipschitz (σ : Perm (Fin m)) (i j : Fin m) :
    |twiceEdges G e ι (σ * swap i j) - twiceEdges G e ι σ| ≤ 6 * n := by
  unfold twiceEdges
  rw [← sum_sub_distrib]
  set U := swapAffected ι i j
  have hU := card_swapAffected_le ι i j
  have hbound : ∀ x, |((pairNbhd G (templateGraph G (piOf e ι (σ * swap i j))) {x} {x}).card : ℝ) -
      (pairNbhd G (templateGraph G (piOf e ι σ)) {x} {x}).card| ≤
        4 + if x ∈ U then (n : ℝ) else 0 := by
    intro x
    by_cases hx : x ∈ U
    · simp only [hx, ↓reduceIte]
      have h1 : ((pairNbhd G (templateGraph G (piOf e ι (σ * swap i j))) {x} {x}).card : ℝ) ≤ n :=
        by exact_mod_cast (card_le_univ _).trans (by simp)
      have h2 : ((pairNbhd G (templateGraph G (piOf e ι σ)) {x} {x}).card : ℝ) ≤ n := by
        exact_mod_cast (card_le_univ _).trans (by simp)
      rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ)
        (pairNbhd G (templateGraph G (piOf e ι σ)) {x} {x}).card,
        Nat.cast_nonneg (α := ℝ) (pairNbhd G (templateGraph G (piOf e ι (σ * swap i j)))
          {x} {x}).card]
    · simp only [hx, ↓reduceIte, add_zero]
      simp only [U, swapAffected, mem_filter, mem_univ, true_and, not_or] at hx
      have h := card_pairNbhd_lipschitz G e ι (S := {x}) (Ss := {x}) subset_rfl σ
        (i := i) (j := j) (by simpa using Ne.symm hx.1) (by simpa using Ne.symm hx.2)
      simp only [card_singleton] at h
      push_cast at h
      linarith
  calc _ ≤ ∑ x, |((pairNbhd G (templateGraph G (piOf e ι (σ * swap i j))) {x} {x}).card : ℝ) -
        (pairNbhd G (templateGraph G (piOf e ι σ)) {x} {x}).card| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, (4 + if x ∈ U then (n : ℝ) else 0) := sum_le_sum fun x _ => hbound x
    _ = 4 * n + U.card * n := by
        rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, card_univ,
          Fintype.card_fin]
        simp only [nsmul_eq_mul]; ring
    _ ≤ 6 * n := by
        have : (U.card : ℝ) ≤ 2 := by exact_mod_cast hU
        nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- The real-number core of `permMean_twice_edges_near`. -/
theorem density_mean_core {c ε d n m Dn L U Esum : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 100000)
    (hε0 : 0 ≤ ε) (hεc : 10 ^ 15 * ε ≤ c) (hd0 : 0 < d) (hd1 : d ≤ 1) (hn : 300 ≤ n)
    (hm1 : 2 * n ≤ m + 1) (hm2 : m + 1 ≤ 4 * n) (hDn : Dn = n * (n - 1))
    (hεd : 1 ≤ ε * (d ^ 2 * n)) (hεd' : 1 ≤ ε * d ^ 3 * n)
    (hL : L ≤ Esum) (hU : Esum ≤ U)
    (hLdef : ((1 - 2 * c) * (d ^ 2 * n) - 2) * (d * Dn) / (m - 1) ≤ L)
    (hUdef : U ≤ (1 + 2 * c) * (d ^ 2 * n) * (d * Dn) / (m - 2) + n) :
    |Esum - (n / (m + 1)) * d ^ 3 * Dn| ≤ (2 * c + c / 10) * ((n / (m + 1)) * d ^ 3 * Dn) := by
  have hn0 : 0 < n := by linarith
  have hDn0 : 0 < Dn := by rw [hDn]; nlinarith
  have hM : 0 < m + 1 := by linarith
  have hm1' : 0 < m - 1 := by linarith
  have hm2' : 0 < m - 2 := by linarith
  set D := (n / (m + 1)) * d ^ 3 * Dn with hD
  have hD0 : 0 < D := by positivity
  have hεs : ε ≤ c / 10 ^ 15 := by rw [le_div_iff₀ (by norm_num)]; linarith
  rw [abs_le]
  constructor
  · -- lower bound
    have h1 : 0 ≤ (1 - 2 * c) * (d ^ 2 * n) - 2 := by
      have : 1 ≤ ε * (d ^ 2 * n) := hεd
      have h3 : ε * (d ^ 2 * n) ≤ c / 10 ^ 15 * (d ^ 2 * n) := by gcongr
      nlinarith [mul_nonneg hc0 (by positivity : (0 : ℝ) ≤ d ^ 2 * n)]
    have h2 : ((1 - 2 * c) * (d ^ 2 * n) - 2) * (d * Dn) / (m + 1) ≤
        ((1 - 2 * c) * (d ^ 2 * n) - 2) * (d * Dn) / (m - 1) := by
      apply div_le_div_of_nonneg_left (by positivity) hm1' (by linarith)
    have h3 : ((1 - 2 * c) * (d ^ 2 * n) - 2) * (d * Dn) / (m + 1) =
        (1 - 2 * c) * D - 2 * (d * Dn) / (m + 1) := by
      rw [hD]; field_simp
    have h4 : 2 * (d * Dn) / (m + 1) ≤ 2 * ε * D := by
      rw [hD, div_le_iff₀ hM]
      have : 2 * (d * Dn) = 2 * (d * Dn) * 1 := by ring
      rw [this]
      have h5 : 2 * (d * Dn) * 1 ≤ 2 * (d * Dn) * (ε * (d ^ 2 * n)) :=
        mul_le_mul_of_nonneg_left hεd (by positivity)
      calc 2 * (d * Dn) * 1 ≤ 2 * (d * Dn) * (ε * (d ^ 2 * n)) := h5
        _ = 2 * ε * (n / (m + 1) * d ^ 3 * Dn) * (m + 1) := by field_simp
    have h6 : 2 * ε * D ≤ c / 10 * D := by
      have : 2 * ε ≤ c / 10 := by linarith
      exact mul_le_mul_of_nonneg_right this hD0.le
    have : 0 ≤ c * D := by positivity
    nlinarith
  · -- upper bound
    have h1 : (1 + 2 * c) * (d ^ 2 * n) * (d * Dn) / (m - 2) =
        (1 + 2 * c) * D * ((m + 1) / (m - 2)) := by
      rw [hD]; field_simp
    have h2 : (m + 1) / (m - 2) ≤ 1 + 3 * ε := by
      rw [div_le_iff₀ hm2']
      have : 3 ≤ 3 * ε * (m - 2) := by
        have h7 : ε * n ≤ ε * (m - 2) := by gcongr; linarith
        have h8 : 1 ≤ ε * n := by
          have : d ^ 3 ≤ 1 := pow_le_one₀ hd0.le hd1
          have h9 : (ε * n) * d ^ 3 ≤ (ε * n) * 1 :=
            mul_le_mul_of_nonneg_left this (by positivity)
          linarith [show ε * d ^ 3 * n = (ε * n) * d ^ 3 by ring]
        linarith
      nlinarith
    have h3 : n ≤ 8 * ε * D := by
      rw [hD, hDn]
      have h9 : n ≤ ε * d ^ 3 * n * n := by nlinarith
      have h10 : n * n ≤ 8 * (n / (m + 1) * (n * (n - 1))) := by
        rw [div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ hM]
        nlinarith
      have h11 : 0 ≤ ε * d ^ 3 := by positivity
      calc n ≤ ε * d ^ 3 * (n * n) := by linarith
        _ ≤ ε * d ^ 3 * (8 * (n / (m + 1) * (n * (n - 1)))) := by gcongr
        _ = _ := by ring
    have h4 : (1 + 2 * c) * D * ((m + 1) / (m - 2)) ≤ (1 + 2 * c) * D * (1 + 3 * ε) := by
      gcongr
    have h5 : (1 + 2 * c) * D * (1 + 3 * ε) + 8 * ε * D ≤ (1 + 2 * c + c / 10) * D := by
      have : (1 + 2 * c) * (1 + 3 * ε) + 8 * ε ≤ 1 + 2 * c + c / 10 := by nlinarith
      nlinarith
    linarith

/-- **Expected density.** `E[2|G*|] = (1 ± (2c + c/10)) γ d(G)³ n (n - 1)`. -/
theorem permMean_twice_edges_near {c : ℝ} (hm1 : 2 * n ≤ m + 1) (hm2 : m + 1 ≤ 4 * n)
    (hn : 300 ≤ n) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 100000) (hd0 : 0 < density G)
    (hcd : 10 ^ 15 ≤ c * density G ^ 48 * n) (htyp : IsCHTypical G c 16) :
    |Pseudorandom.Keevash.permMean (twiceEdges G e ι) -
        (n / (m + 1) : ℝ) * density G ^ 3 * (n * (n - 1))| ≤
      (2 * c + c / 10) * ((n / (m + 1) : ℝ) * density G ^ 3 * (n * (n - 1))) := by
  set d := density G with hd
  have hd1 : d ≤ 1 := density_le_one G
  have hm3 : 3 ≤ m := by omega
  have hn' : (300 : ℝ) ≤ n := by exact_mod_cast hn
  have hm1' : (2 : ℝ) * n ≤ m + 1 := by exact_mod_cast hm1
  have hm2' : (m : ℝ) + 1 ≤ 4 * n := by exact_mod_cast hm2
  set ε : ℝ := 1 / (d ^ 48 * n) with hε
  have hd48 : 0 < d ^ 48 := pow_pos hd0 48
  have hε0 : 0 < ε := by positivity
  have hεc : 10 ^ 15 * ε ≤ c := by
    rw [hε, mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hεk : ∀ k ≤ 48, 1 ≤ ε * (d ^ k * n) := by
    intro k hk
    rw [hε, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), one_mul]
    have : d ^ 48 ≤ d ^ k := pow_le_pow_of_le_one hd0.le hd1 hk
    have : (0 : ℝ) ≤ n := by linarith
    nlinarith
  -- per-vertex bounds on the expectation
  set Qx : Fin n → ℝ := fun x => ∑ y ∈ commonNbhd G {x}, ((commonNbhd G {x, y}).card : ℝ)
  set Nx : Fin n → ℝ := fun x => ((commonNbhd G {x}).card : ℝ)
  have hmean : Pseudorandom.Keevash.permMean (twiceEdges G e ι) =
      ∑ x, (∑ σ, classMean (Finset.map ι {x})
        (fun σ' => ((pairNbhd G (templateGraph G (piOf e ι σ')) {x} {x}).card : ℝ)) σ) /
          (m.factorial : ℝ) := by
    unfold Pseudorandom.Keevash.permMean twiceEdges
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_sum_classMean (Finset.map ι {x})]
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hcard : ((univ : Finset (Perm (Fin m))).card : ℝ) = m.factorial := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  have hper : ∀ x, (Qx x - 2 * Nx x) / ((m : ℝ) - 1) ≤
      (∑ σ, classMean (Finset.map ι {x})
        (fun σ' => ((pairNbhd G (templateGraph G (piOf e ι σ')) {x} {x}).card : ℝ)) σ) /
          (m.factorial : ℝ) ∧
      (∑ σ, classMean (Finset.map ι {x})
        (fun σ' => ((pairNbhd G (templateGraph G (piOf e ι σ')) {x} {x}).card : ℝ)) σ) /
          (m.factorial : ℝ) ≤ Qx x / ((m : ℝ) - 2) + 1 := by
    intro x
    constructor
    · rw [le_div_iff₀ hfac]
      calc (Qx x - 2 * Nx x) / ((m : ℝ) - 1) * m.factorial =
            ∑ _σ : Perm (Fin m), (Qx x - 2 * Nx x) / ((m : ℝ) - 1) := by
            rw [sum_const, nsmul_eq_mul, hcard, mul_comm]
        _ ≤ _ := sum_le_sum fun σ _ => (classMean_degree_bounds G e ι x hm3 σ).1
    · rw [div_le_iff₀ hfac]
      calc _ ≤ ∑ _σ : Perm (Fin m), (Qx x / ((m : ℝ) - 2) + 1) :=
            sum_le_sum fun σ _ => (classMean_degree_bounds G e ι x hm3 σ).2
        _ = _ := by rw [sum_const, nsmul_eq_mul, hcard, mul_comm]
  -- the sums
  have hNsum : ∑ x, Nx x = d * (n * (n - 1)) := sum_card_commonNbhd_singleton G
  have hQsum : (1 - 2 * c) * (d ^ 2 * n) * (d * (n * (n - 1))) ≤ ∑ x, Qx x ∧
      ∑ x, Qx x ≤ (1 + 2 * c) * (d ^ 2 * n) * (d * (n * (n - 1))) := by
    have hb : ∀ x, ∀ y ∈ commonNbhd G {x}, (1 - 2 * c) * (d ^ 2 * n) ≤
        ((commonNbhd G {x, y}).card : ℝ) ∧ ((commonNbhd G {x, y}).card : ℝ) ≤
          (1 + 2 * c) * (d ^ 2 * n) := by
      intro x y hy
      have hxy : x ≠ y := fun h => not_mem_of_mem_commonNbhd G {x} hy (by simp [h])
      exact codeg_bounds G htyp hxy
    rw [← hNsum, mul_sum, mul_sum]
    constructor
    · refine sum_le_sum fun x _ => ?_
      calc (1 - 2 * c) * (d ^ 2 * n) * Nx x =
            ∑ _y ∈ commonNbhd G {x}, (1 - 2 * c) * (d ^ 2 * n) := by
            rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ Qx x := sum_le_sum fun y hy => (hb x y hy).1
    · refine sum_le_sum fun x _ => ?_
      calc Qx x ≤ ∑ _y ∈ commonNbhd G {x}, (1 + 2 * c) * (d ^ 2 * n) :=
            sum_le_sum fun y hy => (hb x y hy).2
        _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  rw [hmean]
  have hm1r : (0 : ℝ) < m - 1 := by linarith
  have hm2r : (0 : ℝ) < m - 2 := by linarith
  refine density_mean_core hc0 hc hε0.le hεc hd0 hd1 hn' hm1' hm2' rfl (hεk 2 (by norm_num))
    (by have := hεk 3 (by norm_num); linarith [show ε * (d ^ 3 * n) = ε * d ^ 3 * n by ring])
    (sum_le_sum fun x _ => (hper x).1) (sum_le_sum fun x _ => (hper x).2) ?_ ?_
  · rw [← sum_div]
    rw [sum_sub_distrib, ← mul_sum, hNsum]
    gcongr
    linarith [hQsum.1]
  · rw [sum_add_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    gcongr
    exact hQsum.2

end Keevash
