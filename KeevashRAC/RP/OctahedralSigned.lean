/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.OctahedralDefs

/-! # Signed families of triangles

A *signed family* is a finite family `(T a, sgn a)_{a ∈ A}` of triangles with signs `±1`; its
weighting is `R = ∑_{a ∈ A} sgn a · {T a}`.  For an edge `e`, `posCnt e` (`negCnt e`) is the number
of positive (negative) members containing `e`, so `∂₂ R (e) = posCnt e - negCnt e`
(`bd2_signedSum`).

`signed_hole`: if every member is a triangle of `G*`, every edge lies in at most one positive
member, and `∂₂ R = S`, then `R` takes values in `{-1, 0, 1}`, vanishes outside `K₃(G*)`, and
`M^o = {R = 1}`, `M^i = {R = -1}` are edge-disjoint families with `cover M^o = S + cover M^i`;
moreover every edge of `⋃ M^o` lies in a positive member.  This reduces the deterministic part of
Lemma 3.2 to the bound `posCnt e ≤ 1`.
-/

@[expose] public section

namespace Keevash

namespace Octa

open Finset

variable {n : ℕ}

/-! ### Linearity of `∂₂` -/

theorem bd2_add (Φ Ψ : Finset (Fin n) → ℤ) : bd2 (Φ + Ψ) = bd2 Φ + bd2 Ψ := by
  funext e; simp [bd2, sum_add_distrib]

theorem bd2_smul (c : ℤ) (Φ : Finset (Fin n) → ℤ) : bd2 (c • Φ) = c • bd2 Φ := by
  funext e; simp [bd2, mul_sum]

theorem bd2_sum {ι : Type*} (s : Finset ι) (F : ι → Finset (Fin n) → ℤ) :
    bd2 (∑ a ∈ s, F a) = ∑ a ∈ s, bd2 (F a) := by
  funext e; simp only [bd2, Finset.sum_apply]; exact sum_comm

theorem bd2_single (T e : Finset (Fin n)) :
    bd2 (Pi.single T 1) e = if T.card = 3 ∧ e ⊆ T then 1 else 0 := by
  simp only [bd2]
  rw [sum_pi_single']
  congr 1
  simp [mem_filter, mem_powersetCard, and_comm]

/-! ### Signed families -/

variable {ι : Type*} [DecidableEq ι] (A : Finset ι) (sgn : ι → ℤ) (T : ι → Finset (Fin n))

/-- The weighting `∑_{a ∈ A} sgn a · {T a}`. -/
def signedSum : Finset (Fin n) → ℤ := ∑ a ∈ A, sgn a • Pi.single (T a) 1

/-- The number of positive members containing `e`. -/
def posCnt (e : Finset (Fin n)) : ℕ := (A.filter fun a => sgn a = 1 ∧ e ⊆ T a).card

/-- The number of negative members containing `e`. -/
def negCnt (e : Finset (Fin n)) : ℕ := (A.filter fun a => sgn a = -1 ∧ e ⊆ T a).card

variable {A sgn T}

theorem sum_sign_eq {P : ι → Prop} [DecidablePred P] (hs : ∀ a ∈ A, sgn a = 1 ∨ sgn a = -1) :
    ∑ a ∈ A, (if P a then sgn a else 0) =
      ((A.filter fun a => sgn a = 1 ∧ P a).card : ℤ) - (A.filter fun a => sgn a = -1 ∧ P a).card := by
  rw [card_eq_sum_ones, card_eq_sum_ones, sum_filter, sum_filter]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun a ha => ?_
  rcases hs a ha with h | h <;> by_cases hP : P a <;> simp [h, hP]

theorem signedSum_apply (hs : ∀ a ∈ A, sgn a = 1 ∨ sgn a = -1) (f : Finset (Fin n)) :
    signedSum A sgn T f = ((A.filter fun a => sgn a = 1 ∧ T a = f).card : ℤ) -
      (A.filter fun a => sgn a = -1 ∧ T a = f).card := by
  rw [← sum_sign_eq hs]
  simp only [signedSum, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  simp_rw [eq_comm (a := f)]

theorem bd2_signedSum (hs : ∀ a ∈ A, sgn a = 1 ∨ sgn a = -1) (hT : ∀ a ∈ A, (T a).card = 3)
    (e : Finset (Fin n)) :
    bd2 (signedSum A sgn T) e = (posCnt A sgn T e : ℤ) - negCnt A sgn T e := by
  rw [signedSum, bd2_sum, Finset.sum_apply]
  have h : ∀ a ∈ A, bd2 (sgn a • Pi.single (T a) 1) e = if e ⊆ T a then sgn a else 0 := by
    intro a ha
    rw [bd2_smul, Pi.smul_apply, bd2_single, smul_eq_mul]
    simp [hT a ha]
  rw [sum_congr rfl h, sum_sign_eq hs]
  rfl

theorem exists_pair_subset {f : Finset (Fin n)} (hf : f.card = 3) :
    ∃ u v, u ≠ v ∧ ({u, v} : Finset (Fin n)) ⊆ f := by
  obtain ⟨e, he, hec⟩ := exists_subset_card_eq (show 2 ≤ f.card by omega)
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hec
  exact ⟨u, v, huv, he⟩

/-- **Signed families give the output of Hole.** -/
theorem signed_hole (Gs S : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] [DecidableRel S.Adj]
    (hs : ∀ a ∈ A, sgn a = 1 ∨ sgn a = -1) (hT : ∀ a ∈ A, T a ∈ Gs.cliqueFinset 3)
    (hpos : ∀ u v : Fin n, u ≠ v → posCnt A sgn T {u, v} ≤ 1)
    (hbd : ∀ u v : Fin n, u ≠ v → bd2 (signedSum A sgn T) {u, v} = if S.Adj u v then 1 else 0) :
    (∀ f, signedSum A sgn T f = -1 ∨ signedSum A sgn T f = 0 ∨ signedSum A sgn T f = 1) ∧
    (∀ f, f ∉ Gs.cliqueFinset 3 → signedSum A sgn T f = 0) ∧
    (∀ T' ∈ posTri (signedSum A sgn T), T' ∈ Gs.cliqueFinset 3) ∧
    (∀ T' ∈ negTri (signedSum A sgn T), T' ∈ Gs.cliqueFinset 3) ∧
    (∀ u v : Fin n, u ≠ v → cover (posTri (signedSum A sgn T)) {u, v} ≤ 1) ∧
    (∀ u v : Fin n, u ≠ v → cover (negTri (signedSum A sgn T)) {u, v} ≤ 1) ∧
    (∀ u v : Fin n, u ≠ v → cover (posTri (signedSum A sgn T)) {u, v} =
      (if S.Adj u v then 1 else 0) + cover (negTri (signedSum A sgn T)) {u, v}) ∧
    (∀ x y, (shadow (posTri (signedSum A sgn T))).Adj x y → 1 ≤ posCnt A sgn T {x, y}) := by
  set R := signedSum A sgn T with hR
  have hcard : ∀ a ∈ A, (T a).card = 3 := fun a ha =>
    ((SimpleGraph.mem_cliqueFinset_iff).1 (hT a ha)).card_eq
  have hneg : ∀ u v : Fin n, u ≠ v → negCnt A sgn T {u, v} ≤ 1 := by
    intro u v huv
    have h1 := bd2_signedSum hs hcard {u, v}
    rw [hbd u v huv] at h1
    have h2 := hpos u v huv
    split_ifs at h1 <;> omega
  -- members with the same triangle and sign
  have hposT : ∀ f, (A.filter fun a => sgn a = 1 ∧ T a = f).card ≤ 1 := by
    intro f
    rw [card_le_one]
    intro a ha b hb
    simp only [mem_filter] at ha hb
    by_contra hab
    obtain ⟨u, v, huv, hsub⟩ := exists_pair_subset (hcard a ha.1 ▸ ha.2.2 ▸ rfl : f.card = 3)
    have := hpos u v huv
    rw [posCnt, card_le_one] at this
    exact hab (this a (by simp [ha.1, ha.2.1, ha.2.2, hsub]) b (by simp [hb.1, hb.2.1, hb.2.2, hsub]))
  have hnegT : ∀ f, (A.filter fun a => sgn a = -1 ∧ T a = f).card ≤ 1 := by
    intro f
    rw [card_le_one]
    intro a ha b hb
    simp only [mem_filter] at ha hb
    by_contra hab
    obtain ⟨u, v, huv, hsub⟩ := exists_pair_subset (hcard a ha.1 ▸ ha.2.2 ▸ rfl : f.card = 3)
    have := hneg u v huv
    rw [negCnt, card_le_one] at this
    exact hab (this a (by simp [ha.1, ha.2.1, ha.2.2, hsub]) b (by simp [hb.1, hb.2.1, hb.2.2, hsub]))
  have hval : ∀ f, R f = -1 ∨ R f = 0 ∨ R f = 1 := by
    intro f
    rw [hR, signedSum_apply hs]
    have := hposT f
    have := hnegT f
    omega
  -- a nonzero value comes from a member
  have hmem : ∀ f, R f ≠ 0 → ∃ a ∈ A, T a = f := by
    intro f hf
    rw [hR, signedSum_apply hs] at hf
    by_contra hno
    push Not at hno
    apply hf
    rw [card_eq_zero.2, card_eq_zero.2]
    · simp
    · exact filter_eq_empty_iff.2 fun a ha h => hno a ha h.2
    · exact filter_eq_empty_iff.2 fun a ha h => hno a ha h.2
  have hpos_mem : ∀ f, R f = 1 → ∃ a ∈ A, sgn a = 1 ∧ T a = f := by
    intro f hf
    rw [hR, signedSum_apply hs] at hf
    have : 0 < (A.filter fun a => sgn a = 1 ∧ T a = f).card := by omega
    obtain ⟨a, ha⟩ := card_pos.1 this
    simp only [mem_filter] at ha
    exact ⟨a, ha.1, ha.2⟩
  have hneg_mem : ∀ f, R f = -1 → ∃ a ∈ A, sgn a = -1 ∧ T a = f := by
    intro f hf
    rw [hR, signedSum_apply hs] at hf
    have : 0 < (A.filter fun a => sgn a = -1 ∧ T a = f).card := by omega
    obtain ⟨a, ha⟩ := card_pos.1 this
    simp only [mem_filter] at ha
    exact ⟨a, ha.1, ha.2⟩
  have hzero : ∀ f, f ∉ Gs.cliqueFinset 3 → R f = 0 := by
    intro f hf
    by_contra h
    obtain ⟨a, ha, rfl⟩ := hmem f h
    exact hf (hT a ha)
  -- covers are bounded by the counts
  have hcovP : ∀ e, cover (posTri R) e ≤ posCnt A sgn T e := by
    intro e
    unfold cover posCnt
    calc ((posTri R).filter fun f => e ⊆ f).card
        ≤ ((A.filter fun a => sgn a = 1 ∧ e ⊆ T a).image T).card := by
          apply card_le_card
          intro f hf
          simp only [posTri, mem_filter, mem_univ, true_and] at hf
          obtain ⟨a, ha, hsa, rfl⟩ := hpos_mem f hf.1
          exact mem_image.2 ⟨a, by simp [ha, hsa, hf.2], rfl⟩
      _ ≤ _ := card_image_le
  have hcovN : ∀ e, cover (negTri R) e ≤ negCnt A sgn T e := by
    intro e
    unfold cover negCnt
    calc ((negTri R).filter fun f => e ⊆ f).card
        ≤ ((A.filter fun a => sgn a = -1 ∧ e ⊆ T a).image T).card := by
          apply card_le_card
          intro f hf
          simp only [negTri, mem_filter, mem_univ, true_and] at hf
          obtain ⟨a, ha, hsa, rfl⟩ := hneg_mem f hf.1
          exact mem_image.2 ⟨a, by simp [ha, hsa, hf.2], rfl⟩
      _ ≤ _ := card_image_le
  refine ⟨hval, hzero, ?_, ?_, fun u v huv => (hcovP _).trans (hpos u v huv),
    fun u v huv => (hcovN _).trans (hneg u v huv), ?_, ?_⟩
  · intro f hf
    simp only [posTri, mem_filter, mem_univ, true_and] at hf
    by_contra h
    rw [hzero f h] at hf
    exact absurd hf (by norm_num)
  · intro f hf
    simp only [negTri, mem_filter, mem_univ, true_and] at hf
    by_contra h
    rw [hzero f h] at hf
    exact absurd hf (by norm_num)
  · -- the partition, from `∂₂ R = S`
    intro u v huv
    have hb := hbd u v huv
    have key : bd2 R {u, v} = ((cover (posTri R) {u, v} : ℕ) : ℤ) - cover (negTri R) {u, v} := by
      have k1 : bd2 R {u, v} = ∑ f : Finset (Fin n), if {u, v} ⊆ f then R f else 0 := by
        unfold bd2
        rw [← sum_filter]
        apply sum_subset
        · intro f hf
          simp only [mem_filter, mem_univ, true_and] at hf ⊢
          exact hf.2
        · intro f hf hf'
          apply hzero
          intro hc
          apply hf'
          simp only [mem_filter, mem_univ, true_and] at hf
          simp [mem_powersetCard, ((SimpleGraph.mem_cliqueFinset_iff).1 hc).card_eq, hf]
      rw [k1]
      simp only [cover, posTri, negTri, filter_filter]
      rw [card_eq_sum_ones, card_eq_sum_ones, sum_filter, sum_filter]
      push_cast
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun f _ => ?_
      rcases hval f with h | h | h <;> by_cases hs' : ({u, v} : Finset (Fin n)) ⊆ f <;>
        simp [h, hs']
    rw [key] at hb
    split_ifs at hb ⊢ <;> omega
  · rintro x y ⟨hxy, f, hf, hx, hy⟩
    have := hcovP {x, y}
    have h1 : 1 ≤ cover (posTri R) {x, y} := by
      unfold cover
      apply card_pos.2
      refine ⟨f, mem_filter.2 ⟨hf, ?_⟩⟩
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    omega

end Octa

end Keevash
