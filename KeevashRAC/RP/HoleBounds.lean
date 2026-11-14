/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.HoleAlgo

/-!
# Lemma 3.1, Steps 0 and 1: total masses and sharper degree bounds

* `sum_load`: the total load `∑_v load(v)` is the total weight `∑_k w_k` (deterministic).
* `sum_absDeg_J0_le`: `∑_v |J⁰|(v) ≤ 2 ∑_v |S|(v)`.
* `bd2_Phi1_eq`: on edges, `∂₂ Φ₁ = ∑_i ({x⁺_i a_i} + {x⁺_i b_i} - {x⁻_i a_i} - {x⁻_i b_i})`
  (the edges `a_i b_i` cancel).
* `absDeg_J1_le'`: `|J¹|(v) ≤ |J|(v) + |J*_v| + 2 load₁(v)`.
* `sum_absDeg_J1_le`: `∑_v |J¹|(v) ≤ 3 ∑_v |J|(v)`.
-/

@[expose] public section

open Finset Pseudorandom Equiv

namespace Keevash

namespace Hole

variable {n : ℕ}

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `|·|`-degree of a single edge. -/
theorem absDeg_ind_pair {p q : V} (hpq : p ≠ q) (v : V) :
    absDeg (ind {p, q}) v = (if p = v then 1 else 0) + (if q = v then 1 else 0) := by
  unfold absDeg ind
  have h : ∀ e : Finset V, |(if e = ({p, q} : Finset V) then (1 : ℤ) else 0)| =
      if e = {p, q} then 1 else 0 := fun e => by split_ifs <;> simp
  simp only [h]
  rw [sum_ite_eq']
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and, card_pair hpq, mem_insert,
    mem_singleton]
  by_cases h1 : p = v <;> by_cases h2 : q = v
  · exact absurd (h1.trans h2.symm) hpq
  · simp [h1, h2]
  · simp [h2, h1]
  · simp [h1, h2, Ne.symm h1, Ne.symm h2]

end General

variable [NeZero n]

/-- The total load is the total weight. -/
theorem sum_load (F : Rule n) {T : ℕ} (w : ℕ → ℝ) (ω : Fin T → Perm (Fin n)) :
    ∑ v, load F w ω v = ∑ k ∈ range T, w k := by
  unfold load
  rw [sum_comm, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum]
  simp

/-! ### Step 0 -/

theorem sum_triCount_Psi0 (hn : 5 ≤ n) (S : Finset (Fin n) → ℤ)
    (ω : Fin (3 * m0 S) → Perm (Fin n)) : ∑ v, triCount (Psi0 S ω) v = 3 * m0 S := by
  have h : ∑ v, (triCount (Psi0 S ω) v : ℝ) = 3 * m0 S := by
    rw [sum_congr rfl fun v _ => triCount_Psi0 hn S ω v, sum_load]
    simp
  exact_mod_cast h

/-- `∑_v |J⁰|(v) ≤ 2 ∑_v |S|(v)`. -/
theorem sum_absDeg_J0_le (hn : 5 ≤ n) (S : Finset (Fin n) → ℤ)
    (ω : Fin (3 * m0 S) → Perm (Fin n)) : ∑ v, absDeg (J0 S ω) v ≤ 2 * ∑ v, absDeg S v := by
  have h3 := three_m0_le S
  calc ∑ v, absDeg (J0 S ω) v ≤ ∑ v, (absDeg S v + 2 * triCount (Psi0 S ω) v) :=
        sum_le_sum fun v _ => absDeg_J0_le S ω v
    _ = ∑ v, absDeg S v + 2 * (3 * m0 S) := by
        rw [sum_add_distrib, ← mul_sum, sum_triCount_Psi0 hn S ω]
    _ ≤ 2 * ∑ v, absDeg S v := by linarith

/-! ### Step 1 -/

/-- The edge part of the `i`-th pair of triangles of Step 1:
`{x⁺_i a_i} + {x⁺_i b_i} - {x⁻_i a_i} - {x⁻_i b_i}`. -/
noncomputable def K1 (J : Finset (Fin n) → ℤ) (ω : Fin (2 * m1 J) → Perm (Fin n)) (i : ℕ) :
    Finset (Fin n) → ℤ :=
  ind {xp J i, pa J ω i} + ind {xp J i, pb J ω i} - ind {xm J i, pa J ω i} -
    ind {xm J i, pb J ω i}

/-- On edges, `∂₂ Φ₁ = ∑_i K1_i`: the edges `a_i b_i` cancel. -/
theorem bd2_Phi1_eq (hn : 5 ≤ n) {J : Finset (Fin n) → ℤ} (ω : Fin (2 * m1 J) → Perm (Fin n))
    {e : Finset (Fin n)} (he : e.card = 2) :
    bd2 (Phi1 J ω) e = (∑ i ∈ range (m1 J), K1 J ω i) e := by
  unfold Phi1 PsiP1 PsiM1
  rw [bd2_sub, bd2_sum, bd2_sum, Pi.sub_apply, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_apply, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  obtain ⟨h1, h2, h3, h4, h5⟩ := pair_spec hn ω hi'
  rw [bd2_ind (triple_card_p hn ω hi'), bd2_ind (triple_card_m hn ω hi'),
    triE_eq (Ne.symm h1) (Ne.symm h3) (Ne.symm h5) he,
    triE_eq (Ne.symm h2) (Ne.symm h4) (Ne.symm h5) he]
  simp only [K1, Pi.add_apply, Pi.sub_apply]
  ring

theorem absDeg_K1_le (hn : 5 ≤ n) {J : Finset (Fin n) → ℤ} (ω : Fin (2 * m1 J) → Perm (Fin n))
    {i : ℕ} (hi : i < m1 J) (v : Fin n) :
    absDeg (K1 J ω i) v ≤ 2 * ((if xp J i = v then 1 else 0) + (if xm J i = v then 1 else 0) +
      ((if pa J ω i = v then 1 else 0) + (if pb J ω i = v then 1 else 0))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := pair_spec hn ω hi
  unfold K1
  have a1 := absDeg_add_le (ind {xp J i, pa J ω i}) (ind {xp J i, pb J ω i}) v
  have a2 := absDeg_sub_le (ind {xp J i, pa J ω i} + ind {xp J i, pb J ω i})
    (ind {xm J i, pa J ω i}) v
  have a3 := absDeg_sub_le (ind {xp J i, pa J ω i} + ind {xp J i, pb J ω i} -
    ind {xm J i, pa J ω i}) (ind {xm J i, pb J ω i}) v
  have e1 := absDeg_ind_pair (Ne.symm h1) v
  have e2 := absDeg_ind_pair (Ne.symm h3) v
  have e3 := absDeg_ind_pair (Ne.symm h2) v
  have e4 := absDeg_ind_pair (Ne.symm h4) v
  linarith

/-- The pointwise bound for `|∂₂ Φ₁|`. -/
theorem absDeg_bd2_Phi1_le (hn : 5 ≤ n) {J : Finset (Fin n) → ℤ}
    (ω : Fin (2 * m1 J) → Perm (Fin n)) (v : Fin n) :
    absDeg (bd2 (Phi1 J ω)) v ≤ ∑ i ∈ range (m1 J),
      2 * ((if xp J i = v then 1 else 0) + (if xm J i = v then 1 else 0) +
        ((if pa J ω i = v then 1 else 0) + (if pb J ω i = v then 1 else 0))) := by
  rw [absDeg_congr (fun e he => bd2_Phi1_eq hn ω he) v]
  exact (absDeg_sum_le _ _ v).trans
    (sum_le_sum fun i hi => absDeg_K1_le hn ω (mem_range.1 hi) v)

/-- `|J¹|(v) ≤ |J|(v) + |J*_v| + 2 load₁(v)`. -/
theorem absDeg_J1_le' (hn : 5 ≤ n) {J : Finset (Fin n) → ℤ} (hJ : Tridivisible J)
    (h0 : total J = 0) (ω : Fin (2 * m1 J) → Perm (Fin n)) (v : Fin n) :
    (absDeg (J1 J ω) v : ℝ) ≤ absDeg J v + |deg v J| + 2 * load (rule1 J) (fun _ => 1) ω v := by
  have h1 : absDeg (J1 J ω) v ≤ absDeg J v + absDeg (bd2 (Phi1 J ω)) v := absDeg_sub_le _ _ v
  have h2 := absDeg_bd2_Phi1_le hn ω v
  rw [← mul_sum, sum_add_distrib, sum_add_distrib] at h2
  have hp : ∑ i ∈ range (m1 J), (if xp J i = v then (1 : ℤ) else 0) = (xpList J).count v := by
    rw [m1]; exact sum_getD_eq_count _ _ _
  have hm : ∑ i ∈ range (m1 J), (if xm J i = v then (1 : ℤ) else 0) = (xmList J).count v := by
    rw [← length_xm_eq hJ h0]; exact sum_getD_eq_count _ _ _
  have hc := two_mul_counts J hJ v
  rw [hp, hm] at h2
  have hl := load1_eq J ω v
  rw [← Int.cast_sum] at hl
  have h3 : absDeg (J1 J ω) v ≤ absDeg J v + |deg v J| + 2 * ∑ i ∈ range (m1 J),
      ((if pa J ω i = v then 1 else 0) + (if pb J ω i = v then 1 else 0)) := by linarith
  rw [hl]
  exact_mod_cast h3

/-- `∑_v |J¹|(v) ≤ 3 ∑_v |J|(v)`. -/
theorem sum_absDeg_J1_le (hn : 5 ≤ n) {J : Finset (Fin n) → ℤ} (hJ : Tridivisible J)
    (h0 : total J = 0) (ω : Fin (2 * m1 J) → Perm (Fin n)) :
    ∑ v, absDeg (J1 J ω) v ≤ 3 * ∑ v, absDeg J v := by
  have h1 : ∀ v, absDeg (J1 J ω) v ≤ absDeg J v + ∑ i ∈ range (m1 J),
      2 * ((if xp J i = v then 1 else 0) + (if xm J i = v then 1 else 0) +
        ((if pa J ω i = v then 1 else 0) + (if pb J ω i = v then 1 else 0))) := fun v =>
    (absDeg_sub_le _ _ v).trans (by linarith [absDeg_bd2_Phi1_le hn ω v])
  have h2 : ∑ v, ∑ i ∈ range (m1 J),
      2 * ((if xp J i = v then (1 : ℤ) else 0) + (if xm J i = v then 1 else 0) +
        ((if pa J ω i = v then 1 else 0) + (if pb J ω i = v then 1 else 0))) =
      8 * m1 J := by
    rw [sum_comm]
    rw [sum_congr rfl fun i _ => (show ∑ v, 2 * ((if xp J i = v then (1 : ℤ) else 0) +
        (if xm J i = v then 1 else 0) + ((if pa J ω i = v then 1 else 0) +
        (if pb J ω i = v then 1 else 0))) = 8 by
      rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib]; simp)]
    simp [mul_comm]
  have h3 := four_m1_le hJ h0
  calc ∑ v, absDeg (J1 J ω) v ≤ ∑ v, (absDeg J v + ∑ i ∈ range (m1 J),
      2 * ((if xp J i = v then 1 else 0) + (if xm J i = v then 1 else 0) +
        ((if pa J ω i = v then 1 else 0) + (if pb J ω i = v then 1 else 0)))) :=
        sum_le_sum fun v _ => h1 v
    _ = ∑ v, absDeg J v + 8 * m1 J := by rw [sum_add_distrib, h2]
    _ ≤ 3 * ∑ v, absDeg J v := by linarith

omit [NeZero n] in
/-- `count_{x⁺}(v) ≤ |J|(v) / 2`. -/
theorem two_mul_count_xp_le (J : Finset (Fin n) → ℤ) (hJ : Tridivisible J) (v : Fin n) :
    (2 * (xpList J).count v : ℤ) ≤ absDeg J v := by
  have hc := two_mul_counts J hJ v
  have hd := abs_deg_le_absDeg J v
  have : (0 : ℤ) ≤ (xmList J).count v := Nat.cast_nonneg _
  linarith

end Hole

end Keevash
