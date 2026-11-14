/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.HoleChoice
public import KeevashRAC.RP.HoleDefs

/-!
# Lemma 3.1, Steps 0 and 1: the random constructions and their deterministic properties

Throughout, `V(G) = Fin n` and the random choices are made with the engine of
`HoleChoice.lean` (first allowed vertex in a uniformly random ordering).

**Step 0** (`Phi0`).  With `m₀ = |∂₀ S| / 3`, we choose `m₀` independent uniformly random
triangles `t_i = {c_{3i}, c_{3i+1}, c_{3i+2}}` of `K_n` (each vertex chosen uniformly outside
the previously chosen vertices of the same triangle) and put `Φ₀ = ± ∑_i {t_i}` (the sign of
`∂₀ S`; the paper has `S ≥ 0`, we allow integer vectors `S`).  Then `J⁰ = S - ∂₂ Φ₀` satisfies
`∂₀ J⁰ = 0` (`total_J0`) and is tridivisible.  The number of triangles containing `v` is
`load rule0 1 ω v` (`triCount_Psi0`).

**Step 1** (`Phi1`).  For a tridivisible `J` with `∂₀ J = 0` let `J* = ∂₁ J`.  The list `xpList J`
contains every vertex `x` exactly `J*_x⁺ / 2` times, `xmList J` exactly `J*_x⁻ / 2` times; both
have length `m₁` (`length_xmList`), and `x⁺_i ≠ x⁻_i`.  For each `i < m₁` we choose a uniformly
random pair `a_i b_i ⊆ V \ {x⁺_i, x⁻_i}` (as `a_i ∉ {x⁺_i, x⁻_i}`, `b_i ∉ {x⁺_i, x⁻_i, a_i}`)
and put `Φ₁ = ∑_i ({x⁺_i a_i b_i} - {x⁻_i a_i b_i})`.  Then `J¹ = J - ∂₂ Φ₁` has `∂₁ J¹ = 0`
(`deg_J1`).  We also bound `|J¹|(v) ≤ 2 |J|(v) + 4 load₁(v)` (`absDeg_J1_le`).
-/

@[expose] public section

open Finset Pseudorandom Equiv

namespace Keevash

namespace Hole

variable {n : ℕ}

/-! ### Generalities on triangles -/

section Tri

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem total_bd2_ind {t : Finset V} (ht : t.card = 3) : total (bd2 (ind t)) = 3 := by
  rw [total_congr (fun e _ => bd2_ind ht e), total_triE_of_card ht]

theorem deg_bd2_ind {t : Finset V} (ht : t.card = 3) (v : V) :
    deg v (bd2 (ind t)) = if v ∈ t then 2 else 0 := by
  rw [deg_congr v (fun e _ => bd2_ind ht e), deg_triE_of_card ht]

omit [Fintype V] in
theorem ite_mem_triple {a b c u : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (if u ∈ ({a, b, c} : Finset V) then (1 : ℤ) else 0) =
      (if a = u then 1 else 0) + (if b = u then 1 else 0) + (if c = u then 1 else 0) := by
  by_cases h1 : a = u <;> by_cases h2 : b = u <;> by_cases h3 : c = u <;> simp_all [eq_comm]

/-- `∑_{k < 3m} f k = ∑_{i < m} (f (3i) + f (3i + 1) + f (3i + 2))`. -/
theorem sum_range_three_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ k ∈ range (3 * m), f k = ∑ i ∈ range m, (f (3 * i) + f (3 * i + 1) + f (3 * i + 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, sum_range_succ]
    abel

/-- `∑_{k < 2m} f k = ∑_{i < m} (f (2i) + f (2i + 1))`. -/
theorem sum_range_two_mul' {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ k ∈ range (2 * m), f k = ∑ i ∈ range m, (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

theorem tridivisible_sub {J K : Finset V → ℤ} (hJ : Tridivisible J) (hK : Tridivisible K) :
    Tridivisible (J - K) :=
  ⟨by rw [map_sub]; exact dvd_sub hJ.1 hK.1,
    fun v => by rw [map_sub]; exact dvd_sub (hJ.2 v) (hK.2 v)⟩

end Tri

variable [NeZero n]

theorem load_eq_sum_range (F : Rule n) {T : ℕ} (w : ℕ → ℝ) (ω : Fin T → Perm (Fin n))
    (v : Fin n) :
    load F w ω v = ∑ k ∈ range T, w k * if choice F ω k = v then 1 else 0 := by
  unfold load
  exact Fin.sum_univ_eq_sum_range (fun k => w k * if choice F ω k = v then 1 else 0) T

/-! ### Step 0 -/

/-- The number of random triangles of Step 0, `|∂₀ S| / 3`. -/
def m0 (S : Finset (Fin n) → ℤ) : ℕ := (total S).natAbs / 3

/-- The sign of `∂₀ S`. -/
def sgn0 (S : Finset (Fin n) → ℤ) : ℤ := if 0 ≤ total S then 1 else -1

/-- The forbidden set in Step 0: the vertices already chosen in the current triangle. -/
def rule0 : Rule n := fun k h => (range (k % 3)).image (fun j => h (k - k % 3 + j))

/-- The `i`-th random triangle of Step 0. -/
noncomputable def tri0 {T : ℕ} (ω : Fin T → Perm (Fin n)) (i : ℕ) : Finset (Fin n) :=
  {choice rule0 ω (3 * i), choice rule0 ω (3 * i + 1), choice rule0 ω (3 * i + 2)}

/-- `Ψ₀ = ∑_i {t_i}` (the triangles of Step 0, without sign). -/
noncomputable def Psi0 (S : Finset (Fin n) → ℤ) (ω : Fin (3 * m0 S) → Perm (Fin n)) :
    Finset (Fin n) → ℤ :=
  ∑ i ∈ range (m0 S), ind (tri0 ω i)

/-- `Φ₀ = ± ∑_i {t_i}`. -/
noncomputable def Phi0 (S : Finset (Fin n) → ℤ) (ω : Fin (3 * m0 S) → Perm (Fin n)) :
    Finset (Fin n) → ℤ :=
  sgn0 S • Psi0 S ω

/-- `J⁰ = S - ∂₂ Φ₀`. -/
noncomputable def J0 (S : Finset (Fin n) → ℤ) (ω : Fin (3 * m0 S) → Perm (Fin n)) :
    Finset (Fin n) → ℤ :=
  S - bd2 (Phi0 S ω)

omit [NeZero n] in
theorem rule0_card (k : ℕ) (h : ℕ → Fin n) : (rule0 k h).card ≤ 4 := by
  unfold rule0
  refine card_image_le.trans ?_
  rw [card_range]
  have := Nat.mod_lt k (show 0 < 3 by norm_num)
  omega

theorem tri0_spec (hn : 5 ≤ n) {T : ℕ} (ω : Fin T → Perm (Fin n)) {i : ℕ} (hi : 3 * i + 2 < T) :
    choice rule0 ω (3 * i) ≠ choice rule0 ω (3 * i + 1) ∧
      choice rule0 ω (3 * i) ≠ choice rule0 ω (3 * i + 2) ∧
      choice rule0 ω (3 * i + 1) ≠ choice rule0 ω (3 * i + 2) := by
  have hc : ∀ k, (rule0 k (pre rule0 ω k)).card < n := fun k => by
    have := rule0_card k (pre rule0 ω k); omega
  have h1 := choice_notMem rule0 ω (show 3 * i + 1 < T by omega) (hc _)
  have h2 := choice_notMem rule0 ω (show 3 * i + 2 < T by omega) (hc _)
  have e1 : (3 * i + 1) % 3 = 1 := by omega
  have e2 : (3 * i + 2) % 3 = 2 := by omega
  simp only [rule0, e1, e2, mem_image, mem_range, not_exists, not_and] at h1 h2
  have a1 := h1 0 (by norm_num)
  have a2 := h2 0 (by norm_num)
  have a3 := h2 1 (by norm_num)
  rw [show 3 * i + 1 - 1 + 0 = 3 * i by omega, pre_apply_of_lt rule0 ω (by omega)] at a1
  rw [show 3 * i + 2 - 2 + 0 = 3 * i by omega, pre_apply_of_lt rule0 ω (by omega)] at a2
  rw [show 3 * i + 2 - 2 + 1 = 3 * i + 1 by omega, pre_apply_of_lt rule0 ω (by omega)] at a3
  exact ⟨a1, a2, a3⟩

theorem tri0_card (hn : 5 ≤ n) {T : ℕ} (ω : Fin T → Perm (Fin n)) {i : ℕ} (hi : 3 * i + 2 < T) :
    (tri0 ω i).card = 3 := by
  obtain ⟨h1, h2, h3⟩ := tri0_spec hn ω hi
  exact card_triple h1 h2 h3

omit [NeZero n] in
theorem total_eq_sgn0 {S : Finset (Fin n) → ℤ} (h3 : 3 ∣ total S) :
    total S = sgn0 S * (3 * m0 S) := by
  have hdvd : 3 ∣ (total S).natAbs := by
    rw [← Int.natCast_dvd_natCast, Int.natCast_natAbs]; exact (dvd_abs _ _).2 h3
  have hm : 3 * m0 S = (total S).natAbs := Nat.mul_div_cancel' hdvd
  have hm' : (3 : ℤ) * (m0 S : ℤ) = |total S| := by
    rw [← Int.natCast_natAbs, ← hm]; push_cast; ring
  unfold sgn0
  rw [hm']
  split_ifs with h
  · rw [abs_of_nonneg h, one_mul]
  · rw [abs_of_neg (not_le.1 h)]; ring

theorem Psi0_nonneg (S : Finset (Fin n) → ℤ) (ω : Fin (3 * m0 S) → Perm (Fin n))
    (t : Finset (Fin n)) :
    0 ≤ Psi0 S ω t := by
  unfold Psi0
  rw [Finset.sum_apply]
  exact sum_nonneg fun i _ => by unfold ind; split_ifs <;> norm_num

theorem total_J0 (hn : 5 ≤ n) {S : Finset (Fin n) → ℤ} (hS : Tridivisible S)
    (ω : Fin (3 * m0 S) → Perm (Fin n)) : total (J0 S ω) = 0 := by
  unfold J0 Phi0 Psi0
  rw [map_sub, bd2_zsmul, bd2_sum, map_zsmul, map_sum, sum_congr rfl fun i hi =>
    total_bd2_ind (tri0_card hn ω (by have := mem_range.1 hi; omega)), sum_const, card_range,
    total_eq_sgn0 hS.1, smul_eq_mul, nsmul_eq_mul]
  ring

theorem tridivisible_J0 {S : Finset (Fin n) → ℤ} (hS : Tridivisible S)
    (ω : Fin (3 * m0 S) → Perm (Fin n)) : Tridivisible (J0 S ω) :=
  tridivisible_sub hS (tridivisible_bd2 _)

/-- The number of Step 0 triangles containing `v` is the load of `v`. -/
theorem triCount_Psi0 (hn : 5 ≤ n) (S : Finset (Fin n) → ℤ) (ω : Fin (3 * m0 S) → Perm (Fin n))
    (v : Fin n) : (triCount (Psi0 S ω) v : ℝ) = load rule0 (fun _ => 1) ω v := by
  rw [load_eq_sum_range, sum_range_three_mul]
  unfold Psi0
  rw [triCount_sum]
  push_cast
  refine sum_congr rfl fun i hi => ?_
  have hi' : 3 * i + 2 < 3 * m0 S := by have := mem_range.1 hi; omega
  obtain ⟨h1, h2, h3⟩ := tri0_spec hn ω hi'
  rw [triCount_ind (tri0_card hn ω hi'), tri0, ite_mem_triple h1 h2 h3]
  push_cast
  simp only [one_mul]

theorem absDeg_J0_le (S : Finset (Fin n) → ℤ) (ω : Fin (3 * m0 S) → Perm (Fin n)) (v : Fin n) :
    absDeg (J0 S ω) v ≤ absDeg S v + 2 * triCount (Psi0 S ω) v := by
  unfold J0
  refine (absDeg_sub_le _ _ v).trans ?_
  have : absDeg (bd2 (Phi0 S ω)) v = absDeg (bd2 (Psi0 S ω)) v := by
    unfold Phi0
    rw [bd2_zsmul]
    unfold absDeg
    refine sum_congr rfl fun e _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    unfold sgn0; split_ifs <;> simp
  rw [this, absDeg_bd2_of_nonneg (Psi0_nonneg S ω)]

theorem Phi0_le_Psi0 (S : Finset (Fin n) → ℤ) (ω : Fin (3 * m0 S) → Perm (Fin n))
    (t : Finset (Fin n)) : Phi0 S ω t ≤ Psi0 S ω t := by
  unfold Phi0 sgn0
  have := Psi0_nonneg S ω t
  split_ifs <;> simp <;> linarith

omit [NeZero n] in
/-- `3 m₀ ≤ ∑_v |S|(v) / 2`. -/
theorem three_m0_le (S : Finset (Fin n) → ℤ) : (2 * (3 * m0 S) : ℤ) ≤ ∑ v, absDeg S v := by
  rw [sum_absDeg]
  have h1 := abs_total_le S
  have h2 : ((3 * m0 S : ℕ) : ℤ) ≤ |total S| := by
    rw [← Int.natCast_natAbs]; exact_mod_cast Nat.mul_div_le _ 3
  push_cast at h2
  linarith

/-! ### Step 1 -/

/-- The list of the `x⁺`: every vertex `x` occurs `(∂₁ J)_x⁺ / 2` times. -/
noncomputable def xpList (J : Finset (Fin n) → ℤ) : List (Fin n) :=
  (univ : Finset (Fin n)).toList.flatMap fun v => List.replicate ((deg v J).toNat / 2) v

/-- The list of the `x⁻`: every vertex `x` occurs `(∂₁ J)_x⁻ / 2` times. -/
noncomputable def xmList (J : Finset (Fin n) → ℤ) : List (Fin n) :=
  (univ : Finset (Fin n)).toList.flatMap fun v => List.replicate ((-deg v J).toNat / 2) v

/-- The number `m₁ = |J*⁺| / 2` of pairs in Step 1. -/
noncomputable def m1 (J : Finset (Fin n) → ℤ) : ℕ := (xpList J).length

/-- `x⁺_i`. -/
noncomputable def xp (J : Finset (Fin n) → ℤ) (i : ℕ) : Fin n := (xpList J).getD i 0

/-- `x⁻_i`. -/
noncomputable def xm (J : Finset (Fin n) → ℤ) (i : ℕ) : Fin n := (xmList J).getD i 0

/-- The forbidden set in Step 1: `{x⁺_i, x⁻_i}` for `a_i`, `{x⁺_i, x⁻_i, a_i}` for `b_i`. -/
noncomputable def rule1 (J : Finset (Fin n) → ℤ) : Rule n := fun k h =>
  {xp J (k / 2), xm J (k / 2)} ∪ (if k % 2 = 1 then {h (k - 1)} else ∅)

/-- `a_i`. -/
noncomputable def pa (J : Finset (Fin n) → ℤ) (ω : Fin (2 * m1 J) → Perm (Fin n)) (i : ℕ) : Fin n :=
  choice (rule1 J) ω (2 * i)

/-- `b_i`. -/
noncomputable def pb (J : Finset (Fin n) → ℤ) (ω : Fin (2 * m1 J) → Perm (Fin n)) (i : ℕ) : Fin n :=
  choice (rule1 J) ω (2 * i + 1)

/-- The positive triangles `∑_i {x⁺_i a_i b_i}` of Step 1. -/
noncomputable def PsiP1 (J : Finset (Fin n) → ℤ) (ω : Fin (2 * m1 J) → Perm (Fin n)) :
    Finset (Fin n) → ℤ :=
  ∑ i ∈ range (m1 J), ind {xp J i, pa J ω i, pb J ω i}

/-- The negative triangles `∑_i {x⁻_i a_i b_i}` of Step 1. -/
noncomputable def PsiM1 (J : Finset (Fin n) → ℤ) (ω : Fin (2 * m1 J) → Perm (Fin n)) :
    Finset (Fin n) → ℤ :=
  ∑ i ∈ range (m1 J), ind {xm J i, pa J ω i, pb J ω i}

/-- `Φ₁ = ∑_i ({x⁺_i a_i b_i} - {x⁻_i a_i b_i})`. -/
noncomputable def Phi1 (J : Finset (Fin n) → ℤ) (ω : Fin (2 * m1 J) → Perm (Fin n)) :
    Finset (Fin n) → ℤ :=
  PsiP1 J ω - PsiM1 J ω

/-- `J¹ = J - ∂₂ Φ₁`. -/
noncomputable def J1 (J : Finset (Fin n) → ℤ) (ω : Fin (2 * m1 J) → Perm (Fin n)) :
    Finset (Fin n) → ℤ :=
  J - bd2 (Phi1 J ω)

omit [NeZero n] in
theorem count_xpList (J : Finset (Fin n) → ℤ) (v : Fin n) :
    (xpList J).count v = (deg v J).toNat / 2 := by
  unfold xpList
  rw [List.count_flatMap]
  simp only [List.count_replicate, beq_iff_eq, Function.comp_def]
  rw [Finset.sum_map_toList]
  simp

omit [NeZero n] in
theorem count_xmList (J : Finset (Fin n) → ℤ) (v : Fin n) :
    (xmList J).count v = (-deg v J).toNat / 2 := by
  unfold xmList
  rw [List.count_flatMap]
  simp only [List.count_replicate, beq_iff_eq, Function.comp_def]
  rw [Finset.sum_map_toList]
  simp

omit [NeZero n] in
theorem length_xpList (J : Finset (Fin n) → ℤ) :
    (xpList J).length = ∑ v, (deg v J).toNat / 2 := by
  unfold xpList
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  rw [Finset.sum_map_toList]

omit [NeZero n] in
theorem length_xmList (J : Finset (Fin n) → ℤ) :
    (xmList J).length = ∑ v, (-deg v J).toNat / 2 := by
  unfold xmList
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  rw [Finset.sum_map_toList]

theorem two_mul_toNat_div_two {d : ℤ} (h : 2 ∣ d) : 2 * (d.toNat / 2) = d.toNat := by
  omega

theorem two_mul_neg_toNat_div_two {d : ℤ} (h : 2 ∣ d) : 2 * ((-d).toNat / 2) = (-d).toNat := by
  omega

omit [NeZero n] in
/-- `∑_x J*⁺_x = ∑_x J*⁻_x` when `∂₀ J = 0`. -/
theorem sum_toNat_deg {J : Finset (Fin n) → ℤ} (h0 : total J = 0) :
    ∑ v, ((deg v J).toNat : ℤ) = ∑ v, ((-deg v J).toNat : ℤ) := by
  have h := sum_deg J
  rw [h0, mul_zero] at h
  have hpt : ∀ v, ((deg v J).toNat : ℤ) - ((-deg v J).toNat : ℤ) = deg v J := fun v => by omega
  have : ∑ v, (((deg v J).toNat : ℤ) - ((-deg v J).toNat : ℤ)) = 0 := by
    rw [sum_congr rfl fun v _ => hpt v, h]
  rw [sum_sub_distrib] at this
  linarith

omit [NeZero n] in
theorem length_xm_eq {J : Finset (Fin n) → ℤ} (hJ : Tridivisible J) (h0 : total J = 0) :
    (xmList J).length = m1 J := by
  unfold m1
  rw [length_xpList, length_xmList]
  have h : ∑ v, (deg v J).toNat = ∑ v, (-deg v J).toNat := by exact_mod_cast sum_toNat_deg h0
  have : 2 * ∑ v, (-deg v J).toNat / 2 = 2 * ∑ v, (deg v J).toNat / 2 := by
    rw [mul_sum, mul_sum, sum_congr rfl fun v _ => two_mul_toNat_div_two (hJ.2 v),
      sum_congr rfl fun v _ => two_mul_neg_toNat_div_two (hJ.2 v), h]
  omega

omit [NeZero n] in
/-- `2 m₁ = ∑_x |J*_x| / 2`. -/
theorem four_m1_eq {J : Finset (Fin n) → ℤ} (hJ : Tridivisible J) (h0 : total J = 0) :
    (4 * m1 J : ℤ) = ∑ v, |deg v J| := by
  unfold m1
  rw [length_xpList]
  have h := sum_toNat_deg h0
  have e1 : 2 * ∑ v, (deg v J).toNat / 2 = ∑ v, (deg v J).toNat := by
    rw [mul_sum]; exact sum_congr rfl fun v _ => two_mul_toNat_div_two (hJ.2 v)
  have e1' : (2 * ((∑ v, (deg v J).toNat / 2 : ℕ) : ℤ)) = ∑ v, ((deg v J).toNat : ℤ) := by
    exact_mod_cast e1
  have habs : ∑ v, |deg v J| = ∑ v, ((deg v J).toNat : ℤ) + ∑ v, ((-deg v J).toNat : ℤ) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => by rw [abs_eq_max_neg]; omega
  linarith

omit [NeZero n] in
theorem mem_xpList {J : Finset (Fin n) → ℤ} {x : Fin n} (h : x ∈ xpList J) : 0 < deg x J := by
  unfold xpList at h
  simp only [List.mem_flatMap, mem_toList, mem_univ, true_and, List.mem_replicate] at h
  obtain ⟨v, hv, rfl⟩ := h
  omega

omit [NeZero n] in
theorem mem_xmList {J : Finset (Fin n) → ℤ} {x : Fin n} (h : x ∈ xmList J) : deg x J < 0 := by
  unfold xmList at h
  simp only [List.mem_flatMap, mem_toList, mem_univ, true_and, List.mem_replicate] at h
  obtain ⟨v, hv, rfl⟩ := h
  omega

theorem xp_ne_xm {J : Finset (Fin n) → ℤ} (hJ : Tridivisible J) (h0 : total J = 0) {i : ℕ}
    (hi : i < m1 J) : xp J i ≠ xm J i := by
  have h1 : xp J i ∈ xpList J := by
    unfold xp; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  have h2 : xm J i ∈ xmList J := by
    unfold xm; rw [List.getD_eq_getElem _ _ (by rw [length_xm_eq hJ h0]; exact hi)]
    exact List.getElem_mem _
  intro h
  have := mem_xpList h1
  rw [h] at this
  have := mem_xmList h2
  omega

omit [NeZero n] in
/-- `∑_{i < |l|} [l_i = u] = count u l`. -/
theorem sum_getD_eq_count (l : List (Fin n)) (u : Fin n) (d : Fin n) :
    ∑ i ∈ range l.length, (if l.getD i d = u then (1 : ℤ) else 0) = l.count u := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, sum_range_succ', List.count_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, beq_iff_eq]
    push_cast
    split_ifs <;> simp

theorem rule1_card (J : Finset (Fin n) → ℤ) (k : ℕ) (h : ℕ → Fin n) : (rule1 J k h).card ≤ 4 := by
  unfold rule1
  refine (card_union_le _ _).trans ?_
  have := card_le_two (a := xp J (k / 2)) (b := xm J (k / 2))
  split_ifs <;> simp <;> omega

theorem pair_spec (hn : 5 ≤ n) {J : Finset (Fin n) → ℤ} (ω : Fin (2 * m1 J) → Perm (Fin n))
    {i : ℕ} (hi : i < m1 J) :
    pa J ω i ≠ xp J i ∧ pa J ω i ≠ xm J i ∧ pb J ω i ≠ xp J i ∧ pb J ω i ≠ xm J i ∧
      pb J ω i ≠ pa J ω i := by
  have hc : ∀ k, (rule1 J k (pre (rule1 J) ω k)).card < n := fun k => by
    have := rule1_card J k (pre (rule1 J) ω k); omega
  have h1 := choice_notMem (rule1 J) ω (show 2 * i < 2 * m1 J by omega) (hc _)
  have h2 := choice_notMem (rule1 J) ω (show 2 * i + 1 < 2 * m1 J by omega) (hc _)
  have e1 : (2 * i) % 2 = 0 := by omega
  have e2 : (2 * i + 1) % 2 = 1 := by omega
  have e3 : (2 * i) / 2 = i := by omega
  have e4 : (2 * i + 1) / 2 = i := by omega
  simp only [rule1, e1, e2, e3, e4, zero_ne_one, ite_false, ite_true, union_empty, mem_union,
    mem_insert, mem_singleton, not_or] at h1 h2
  rw [show 2 * i + 1 - 1 = 2 * i by omega, pre_apply_of_lt (rule1 J) ω (by omega)] at h2
  exact ⟨h1.1, h1.2, h2.1.1, h2.1.2, h2.2⟩

theorem triple_card_p (hn : 5 ≤ n) {J : Finset (Fin n) → ℤ} (ω : Fin (2 * m1 J) → Perm (Fin n))
    {i : ℕ} (hi : i < m1 J) : ({xp J i, pa J ω i, pb J ω i} : Finset (Fin n)).card = 3 := by
  obtain ⟨h1, -, h3, -, h5⟩ := pair_spec hn ω hi
  exact card_triple (Ne.symm h1) (Ne.symm h3) (Ne.symm h5)

theorem triple_card_m (hn : 5 ≤ n) {J : Finset (Fin n) → ℤ} (ω : Fin (2 * m1 J) → Perm (Fin n))
    {i : ℕ} (hi : i < m1 J) : ({xm J i, pa J ω i, pb J ω i} : Finset (Fin n)).card = 3 := by
  obtain ⟨-, h2, -, h4, h5⟩ := pair_spec hn ω hi
  exact card_triple (Ne.symm h2) (Ne.symm h4) (Ne.symm h5)

/-- After Step 1, all vertex sums vanish: `∂₁ J¹ = 0`. -/
theorem deg_J1 (hn : 5 ≤ n) {J : Finset (Fin n) → ℤ} (hJ : Tridivisible J) (h0 : total J = 0)
    (ω : Fin (2 * m1 J) → Perm (Fin n)) (u : Fin n) : deg u (J1 J ω) = 0 := by
  have hstep : ∀ i ∈ range (m1 J), deg u (bd2 (ind {xp J i, pa J ω i, pb J ω i} -
      ind {xm J i, pa J ω i, pb J ω i})) =
      2 * ((if xp J i = u then 1 else 0) - (if xm J i = u then 1 else 0)) := by
    intro i hi
    have hi' := mem_range.1 hi
    obtain ⟨h1, h2, h3, h4, h5⟩ := pair_spec hn ω hi'
    rw [bd2_sub, show bd2 (ind {xp J i, pa J ω i, pb J ω i}) = triE {xp J i, pa J ω i, pb J ω i}
      from funext (bd2_ind (triple_card_p hn ω hi')),
      show bd2 (ind {xm J i, pa J ω i, pb J ω i}) = triE {xm J i, pa J ω i, pb J ω i}
      from funext (bd2_ind (triple_card_m hn ω hi')),
      deg_triE_diff (xp_ne_xm hJ h0 hi') (Ne.symm h5) h1 h3 h2 h4 u]
    simp only [eq_comm (a := u)]
    split_ifs <;> ring
  unfold J1 Phi1 PsiP1 PsiM1
  rw [← sum_sub_distrib, bd2_sum, map_sub, map_sum, sum_congr rfl hstep, ← mul_sum,
    sum_sub_distrib]
  have hp : ∑ i ∈ range (m1 J), (if xp J i = u then (1 : ℤ) else 0) =
      (((deg u J).toNat / 2 : ℕ) : ℤ) := by
    rw [m1, show (fun i => if xp J i = u then (1 : ℤ) else 0) =
      (fun i => if (xpList J).getD i 0 = u then 1 else 0) from rfl, sum_getD_eq_count,
      count_xpList]
  have hm : ∑ i ∈ range (m1 J), (if xm J i = u then (1 : ℤ) else 0) =
      (((-deg u J).toNat / 2 : ℕ) : ℤ) := by
    rw [← length_xm_eq hJ h0, show (fun i => if xm J i = u then (1 : ℤ) else 0) =
      (fun i => if (xmList J).getD i 0 = u then 1 else 0) from rfl, sum_getD_eq_count,
      count_xmList]
  rw [hp, hm]
  have := hJ.2 u
  omega

theorem PsiP1_nonneg (J : Finset (Fin n) → ℤ) (ω : Fin (2 * m1 J) → Perm (Fin n))
    (t : Finset (Fin n)) : 0 ≤ PsiP1 J ω t := by
  unfold PsiP1; rw [Finset.sum_apply]
  exact sum_nonneg fun i _ => by unfold ind; split_ifs <;> norm_num

theorem PsiM1_nonneg (J : Finset (Fin n) → ℤ) (ω : Fin (2 * m1 J) → Perm (Fin n))
    (t : Finset (Fin n)) : 0 ≤ PsiM1 J ω t := by
  unfold PsiM1; rw [Finset.sum_apply]
  exact sum_nonneg fun i _ => by unfold ind; split_ifs <;> norm_num

theorem Phi1_le_PsiP1 (J : Finset (Fin n) → ℤ) (ω : Fin (2 * m1 J) → Perm (Fin n))
    (t : Finset (Fin n)) : Phi1 J ω t ≤ PsiP1 J ω t := by
  unfold Phi1
  have := PsiM1_nonneg J ω t
  simp only [Pi.sub_apply]
  linarith

/-- The load of `v` in Step 1: the number of `i` with `v ∈ {a_i, b_i}`. -/
theorem load1_eq (J : Finset (Fin n) → ℤ) (ω : Fin (2 * m1 J) → Perm (Fin n)) (v : Fin n) :
    load (rule1 J) (fun _ => 1) ω v = ∑ i ∈ range (m1 J),
      (((if pa J ω i = v then 1 else 0) + (if pb J ω i = v then 1 else 0) : ℤ) : ℝ) := by
  rw [load_eq_sum_range, sum_range_two_mul']
  push_cast
  simp only [one_mul]
  rfl

theorem triCount_PsiP1 (hn : 5 ≤ n) {J : Finset (Fin n) → ℤ} (ω : Fin (2 * m1 J) → Perm (Fin n))
    (v : Fin n) : (triCount (PsiP1 J ω) v : ℝ) =
      (xpList J).count v + load (rule1 J) (fun _ => 1) ω v := by
  rw [load1_eq]
  unfold PsiP1
  rw [triCount_sum]
  have h : ∀ i ∈ range (m1 J), triCount (ind {xp J i, pa J ω i, pb J ω i}) v =
      (if xp J i = v then 1 else 0) +
        ((if pa J ω i = v then 1 else 0) + (if pb J ω i = v then 1 else 0)) := by
    intro i hi
    have hi' := mem_range.1 hi
    obtain ⟨h1, -, h3, -, h5⟩ := pair_spec hn ω hi'
    rw [triCount_ind (triple_card_p hn ω hi'), ite_mem_triple (Ne.symm h1) (Ne.symm h3)
      (Ne.symm h5)]
    ring
  rw [sum_congr rfl h, sum_add_distrib]
  have hc : ∑ i ∈ range (m1 J), (if xp J i = v then (1 : ℤ) else 0) = (xpList J).count v := by
    rw [m1]; exact sum_getD_eq_count _ _ _
  rw [hc]
  push_cast
  rfl

theorem triCount_PsiM1 (hn : 5 ≤ n) {J : Finset (Fin n) → ℤ} (hJ : Tridivisible J)
    (h0 : total J = 0) (ω : Fin (2 * m1 J) → Perm (Fin n)) (v : Fin n) :
    (triCount (PsiM1 J ω) v : ℝ) = (xmList J).count v + load (rule1 J) (fun _ => 1) ω v := by
  rw [load1_eq]
  unfold PsiM1
  rw [triCount_sum]
  have h : ∀ i ∈ range (m1 J), triCount (ind {xm J i, pa J ω i, pb J ω i}) v =
      (if xm J i = v then 1 else 0) +
        ((if pa J ω i = v then 1 else 0) + (if pb J ω i = v then 1 else 0)) := by
    intro i hi
    have hi' := mem_range.1 hi
    obtain ⟨-, h2, -, h4, h5⟩ := pair_spec hn ω hi'
    rw [triCount_ind (triple_card_m hn ω hi'), ite_mem_triple (Ne.symm h2) (Ne.symm h4)
      (Ne.symm h5)]
    ring
  rw [sum_congr rfl h, sum_add_distrib]
  have hc : ∑ i ∈ range (m1 J), (if xm J i = v then (1 : ℤ) else 0) = (xmList J).count v := by
    rw [← length_xm_eq hJ h0]; exact sum_getD_eq_count _ _ _
  rw [hc]
  push_cast
  rfl

omit [NeZero n] in
/-- `count_{x⁺}(v) + count_{x⁻}(v) = |J*_v| / 2 ≤ |J|(v) / 2`. -/
theorem two_mul_counts (J : Finset (Fin n) → ℤ) (hJ : Tridivisible J) (v : Fin n) :
    (2 * ((xpList J).count v + (xmList J).count v) : ℤ) = |deg v J| := by
  rw [count_xpList, count_xmList, abs_eq_max_neg]
  have := hJ.2 v
  omega

/-- `|J¹|(v) ≤ |J|(v) + |J*_v| + 4 load₁(v) ≤ 2 |J|(v) + 4 load₁(v)`. -/
theorem absDeg_J1_le (hn : 5 ≤ n) {J : Finset (Fin n) → ℤ} (hJ : Tridivisible J)
    (h0 : total J = 0) (ω : Fin (2 * m1 J) → Perm (Fin n)) (v : Fin n) :
    (absDeg (J1 J ω) v : ℝ) ≤ 2 * absDeg J v + 4 * load (rule1 J) (fun _ => 1) ω v := by
  have h1 : absDeg (J1 J ω) v ≤ absDeg J v + (absDeg (bd2 (PsiP1 J ω)) v +
      absDeg (bd2 (PsiM1 J ω)) v) := by
    unfold J1 Phi1
    rw [bd2_sub]
    have := absDeg_sub_le (bd2 (PsiP1 J ω)) (bd2 (PsiM1 J ω)) v
    exact (absDeg_sub_le _ _ v).trans (by linarith)
  rw [absDeg_bd2_of_nonneg (PsiP1_nonneg J ω), absDeg_bd2_of_nonneg (PsiM1_nonneg J ω)] at h1
  have hc := two_mul_counts J hJ v
  have hd := abs_deg_le_absDeg J v
  have e1 := triCount_PsiP1 hn ω v
  have e2 := triCount_PsiM1 hn hJ h0 ω v
  have h1r : (absDeg (J1 J ω) v : ℝ) ≤ absDeg J v + (2 * (triCount (PsiP1 J ω) v : ℝ) +
      2 * (triCount (PsiM1 J ω) v : ℝ)) := by exact_mod_cast h1
  have hcr : (2 * (((xpList J).count v : ℝ) + (xmList J).count v)) = (|deg v J| : ℤ) := by
    exact_mod_cast hc
  have hdr : ((|deg v J| : ℤ) : ℝ) ≤ absDeg J v := by exact_mod_cast hd
  rw [e1, e2] at h1r
  linarith

omit [NeZero n] in
/-- `2 m₁ ≤ ∑_v |J|(v) / 2`. -/
theorem four_m1_le {J : Finset (Fin n) → ℤ} (hJ : Tridivisible J) (h0 : total J = 0) :
    (4 * m1 J : ℤ) ≤ ∑ v, absDeg J v := by
  rw [four_m1_eq hJ h0]
  exact sum_le_sum fun v _ => abs_deg_le_absDeg J v

end Hole

end Keevash
