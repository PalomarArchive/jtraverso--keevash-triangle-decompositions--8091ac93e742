/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.PhaseIICand
public import KeevashRAC.PhaseIIMult

/-!
# The hypotheses of the Phase II count, from a run of Phase I

For a pair `i = ((k, j), (k', j'))` with constants `β = (A, B, Y, Y')` (`A, B` the ends of the
shared edge, `Y = h₁ k j`, `Y' = h₁ k' j'`), a run of Phase I gives:

* `nd_pair`: the thirteen sums of `shapeII.ndSets` are nonzero. The labels of one step are
  injective; `Y ≠ Y'` because the new edges `AY` (step `k`) and `AY'` (step `k'`) are distinct;
  `A + B + Y' ≠ 0` is the member condition for the shallow triangle of step `k'`; and
  `A + Y + Y' ≠ 0`, `B + Y + Y' ≠ 0` are the cross conditions (`CrossOK`) of the later step.
* `base_pair`: the base of the Phase II shape embeds in `G`: the vertices `A, Y', A + Y'`
  (and `B, Y', B + Y'`) are vertices of the reserved triangles of the negative step `k'`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset Keevash Keevash.Octa Keevash.Completion

namespace Comp

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]

/-! ### Shape facts -/

theorem shI_base_var_new (s : ℤ) : ∀ l j : Fin 3, l ≠ j → ∃ p ∈ (shI s).newE,
    s(p.1, p.2) = s((l.castLE (by norm_num) : Fin 15), 3 + (j.castLE (by norm_num) : Fin 15)) := by
  unfold shI; split_ifs <;> decide +kernel

theorem castLE_ne_var : ∀ l j : Fin 3,
    (l.castLE (by norm_num) : Fin 15) ≠ 3 + (j.castLE (by norm_num) : Fin 15) := by decide

theorem memI_unitV : ∀ j l : Fin 3, memI' (unitV j) l =
    if l = j then 3 + (l.castLE (by norm_num) : Fin 15) else l.castLE (by norm_num) := by decide

theorem shapeII_baseAdj : ∀ a b : Fin 15, a < 6 → b < 6 → shapeII.H.Adj a b →
    s(a, b) ∈ ({s(0, 3), s(0, 4), s(3, 4), s(1, 3), s(1, 5), s(3, 5)} : Finset (Sym2 (Fin 15))) := by
  decide +kernel

theorem cstII_vals (β : Fin 4 → F) : shapeII.cst β 0 = β 0 ∧ shapeII.cst β 1 = β 1 ∧
    shapeII.cst β 2 = β 2 ∧ shapeII.cst β 3 = β 3 ∧ shapeII.cst β 4 = β 0 + β 3 ∧
    shapeII.cst β 5 = β 1 + β 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [CShape.cst, scst, shapeII, vxII]

theorem sum_ite_three (y f : Fin 3 → F) (j : Fin 3) :
    ∑ i, (if i = j then y i else f i) = y j + (f (j + 1) + f (j + 2)) := by
  fin_cases j <;> simp [Fin.sum_univ_three] <;> abel

/-- The thirteen nondegeneracy sums, from the corresponding facts. -/
theorem nd13 {A B Y Y' : F} (h0 : A ≠ 0) (h1 : B ≠ 0) (h2 : Y ≠ 0) (h3 : Y' ≠ 0)
    (h01 : A + B ≠ 0) (h02 : A + Y ≠ 0) (h03 : A + Y' ≠ 0) (h12 : B + Y ≠ 0) (h13 : B + Y' ≠ 0)
    (h23 : Y + Y' ≠ 0) (h013 : A + B + Y' ≠ 0) (h023 : A + Y + Y' ≠ 0) (h123 : B + Y + Y' ≠ 0) :
    ∀ D ∈ ({{0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}, {0, 1, 3},
      {0, 2, 3}, {1, 2, 3}} : Finset (Finset (Fin 4))), ∑ b ∈ D, ![A, B, Y, Y'] b ≠ 0 := by
  intro D hD
  simp only [mem_insert, mem_singleton] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using h0
  · simpa using h1
  · simpa using h2
  · simpa using h3
  · simpa using h01
  · simpa using h02
  · simpa using h03
  · simpa using h12
  · simpa using h13
  · simpa using h23
  · simpa [add_assoc] using h013
  · simpa [add_assoc] using h023
  · simpa [add_assoc] using h123

/-! ### A run of Phase I -/

variable [NeZero n] (π : Fin n → F) (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] {t r : ℕ}
  (tri : Fin t → Fin 3 → Fin n) (sg : Fin t → ℤ) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3))
  (old : Finset (Sym2 F)) (h₁ : ℕ → Fin 3 → F)

/-- A run of Phase I. -/
def Run1 : Prop := ∀ k < t, h₁ k ∈ availI π Gs tri sg pr (fun _ _ _ => True) old k h₁

variable {π Gs tri sg pr old h₁}

theorem Run1.good (hR : Run1 π Gs tri sg pr old h₁) (k : Fin t) :
    GoodI π Gs tri sg pr k h₁ (h₁ k) := by
  classical
  have := hR k k.2
  unfold availI at this; rw [dif_pos k.2] at this
  have := (mem_filter.1 this).1
  unfold candI at this; rw [dif_pos k.2] at this
  exact ((@mem_filter _ _ _ _ _).1 this).2.1

theorem Run1.fresh (hR : Run1 π Gs tri sg pr old h₁) (k : Fin t) :
    Disjoint (newLabI π tri sg k (h₁ k)) (prevI π tri sg k h₁) := by
  classical
  have := hR k k.2
  unfold availI at this; rw [dif_pos k.2] at this
  exact (mem_filter.1 this).2.1

theorem Run1.disj (hR : Run1 π Gs tri sg pr old h₁) {k k' : Fin t} (h : k ≠ k') :
    Disjoint (newLabI π tri sg k (h₁ k)) (newLabI π tri sg k' (h₁ k')) := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hlt
  · exact (disjoint_of_subset_left (newLabI_sub_prevI tri sg h₁ k.2 hlt) (hR.fresh k').symm)
  · exact (disjoint_of_subset_left (newLabI_sub_prevI tri sg h₁ k'.2 hlt) (hR.fresh k).symm).symm

theorem labI_mem_newLab (k : Fin t) (y : Fin 3 → F) {p : Fin 15 × Fin 15}
    (hp : p ∈ (shI (sg k)).newE) {u v : Fin 15} (he : s(p.1, p.2) = s(u, v)) :
    s(labI π tri sg k y u, labI π tri sg k y v) ∈ newLabI π tri sg k y := by
  have : Sym2.map (labI π tri sg k y) s(p.1, p.2) = Sym2.map (labI π tri sg k y) s(u, v) := by rw [he]
  rw [Sym2.map_mk, Sym2.map_mk] at this
  rw [← this]
  exact mem_image_of_mem _ hp

theorem sum_member_unitV (k : Fin t) (y : Fin 3 → F) (j : Fin 3) :
    ∑ i, labI π tri sg k y (memI (unitV j) i) = y j + (π (tri k (j + 1)) + π (tri k (j + 2))) := by
  have e : ∀ i, labI π tri sg k y (memI (unitV j) i) = if i = j then y i else π (tri k i) := by
    intro i
    show labI π tri sg k y (memI' (unitV j) i) = _
    rw [memI_unitV]
    split_ifs
    · exact labI_var π tri sg k y i
    · exact labI_base1 π tri sg k y i
  simp only [e]
  exact sum_ite_three y (fun i => π (tri k i)) j

/-! ### The pair conditions -/

variable {Φ : Finset (Fin n) → ℤ} {L : SimpleGraph (Fin n)}

/-- The ends of the shared edge of a pair, as vertices of the negative step. -/
theorem shared_end (hP : IsPairing tri sg L pr) (i : Fin r) {k k' : Fin t} {j j' : Fin 3}
    (hpi : pr i = ((k, j), (k', j'))) (m : Fin 3) (hm : m = j + 1 ∨ m = j + 2) :
    ∃ l, (l = j' + 1 ∨ l = j' + 2) ∧ tri k m = tri k' l := by
  have hedge : oppEdge (tri k) j = oppEdge (tri k') j' := by
    have := hP.edge i; rwa [hpi] at this
  have hmem : tri k m ∈ oppEdge (tri k') j' := by
    rw [← hedge]; unfold oppEdge; rcases hm with rfl | rfl <;> simp
  unfold oppEdge at hmem
  rcases mem_insert.1 hmem with h | h
  · exact ⟨j' + 1, Or.inl rfl, h⟩
  · exact ⟨j' + 2, Or.inr rfl, mem_singleton.1 h⟩

theorem l_ne {j' l : Fin 3} (hl : l = j' + 1 ∨ l = j' + 2) : l ≠ j' := by
  rcases hl with rfl | rfl
  · exact ne_add_one j'
  · exact ne_add_two j'

/-- **The nondegeneracy conditions of the Phase II count.** -/
theorem nd_pair (hπ : Function.Injective π) (hπ0 : ∀ x, π x ≠ 0) (hL : IsSignedListing Φ tri sg)
    (hP : IsPairing tri sg L pr) (hR : Run1 π Gs tri sg pr old h₁) (i : Fin r) :
    ∀ D ∈ shapeII.ndSets, ∑ b ∈ D, betaII π tri pr h₁ i b ≠ 0 := by
  classical
  rcases hpi : pr i with ⟨⟨k, j⟩, ⟨k', j'⟩⟩
  have hsk : sg k = 1 := by have := hP.pos i; rwa [hpi] at this
  have hsk' : sg k' = -1 := by have := hP.neg i; rwa [hpi] at this
  have hkk : k ≠ k' := fun h => by rw [h, hsk'] at hsk; norm_num at hsk
  have hedge : oppEdge (tri k) j = oppEdge (tri k') j' := by
    have := hP.edge i; rwa [hpi] at this
  have gk := hR.good k
  have gk' := hR.good k'
  have injk : Function.Injective (labI π tri sg k (h₁ k)) := gk.1.2.1
  have injk' : Function.Injective (labI π tri sg k' (h₁ k')) := gk'.1.2.1
  obtain ⟨lA, hlA, hA⟩ := shared_end hP i hpi (j + 1) (Or.inl rfl)
  obtain ⟨lB, hlB, hB⟩ := shared_end hP i hpi (j + 2) (Or.inr rfl)
  -- the four constants
  have eA : π (tri k (j + 1)) = labI π tri sg k (h₁ k) ((j + 1).castLE (by norm_num)) :=
    (labI_base1 π tri sg k _ _).symm
  have eB : π (tri k (j + 2)) = labI π tri sg k (h₁ k) ((j + 2).castLE (by norm_num)) :=
    (labI_base1 π tri sg k _ _).symm
  have eY : h₁ k j = labI π tri sg k (h₁ k) (3 + (j.castLE (by norm_num) : Fin 15)) :=
    (labI_var π tri sg k _ _).symm
  have eA' : π (tri k (j + 1)) = labI π tri sg k' (h₁ k') (lA.castLE (by norm_num)) := by
    rw [hA]; exact (labI_base1 π tri sg k' _ _).symm
  have eB' : π (tri k (j + 2)) = labI π tri sg k' (h₁ k') (lB.castLE (by norm_num)) := by
    rw [hB]; exact (labI_base1 π tri sg k' _ _).symm
  have eY' : h₁ k' j' = labI π tri sg k' (h₁ k') (3 + (j'.castLE (by norm_num) : Fin 15)) :=
    (labI_var π tri sg k' _ _).symm
  -- the facts
  have hA0 : π (tri k (j + 1)) ≠ 0 := hπ0 _
  have hB0 : π (tri k (j + 2)) ≠ 0 := hπ0 _
  have hY0 : h₁ k j ≠ 0 := by
    obtain ⟨x, hx⟩ := gk.1.1 (3 + (j.castLE (by norm_num) : Fin 15))
    exact fun h => hπ0 x (hx.trans (eY.symm.trans h))
  have hY0' : h₁ k' j' ≠ 0 := by
    obtain ⟨x, hx⟩ := gk'.1.1 (3 + (j'.castLE (by norm_num) : Fin 15))
    exact fun h => hπ0 x (hx.trans (eY'.symm.trans h))
  have hAB : π (tri k (j + 1)) + π (tri k (j + 2)) ≠ 0 :=
    add_ne_zero_of_ne (hπ.ne ((hL.inj k).ne (Shuf.add_one_ne_add_two j)))
  have hAY : π (tri k (j + 1)) + h₁ k j ≠ 0 := by
    rw [eA, eY]; exact add_ne_zero_of_ne (injk.ne (castLE_ne_var _ _))
  have hBY : π (tri k (j + 2)) + h₁ k j ≠ 0 := by
    rw [eB, eY]; exact add_ne_zero_of_ne (injk.ne (castLE_ne_var _ _))
  have hAY' : π (tri k (j + 1)) + h₁ k' j' ≠ 0 := by
    rw [eA', eY']; exact add_ne_zero_of_ne (injk'.ne (castLE_ne_var _ _))
  have hBY' : π (tri k (j + 2)) + h₁ k' j' ≠ 0 := by
    rw [eB', eY']; exact add_ne_zero_of_ne (injk'.ne (castLE_ne_var _ _))
  have hYY' : h₁ k j + h₁ k' j' ≠ 0 := by
    refine add_ne_zero_of_ne fun heq => ?_
    obtain ⟨p, hp, hpe⟩ := shI_base_var_new (sg k) (j + 1) j (ne_add_one j)
    obtain ⟨p', hp', hpe'⟩ := shI_base_var_new (sg k') lA j' (l_ne hlA)
    have m1 := labI_mem_newLab (π := π) (tri := tri) k (h₁ k) hp hpe
    have m2 := labI_mem_newLab (π := π) (tri := tri) k' (h₁ k') hp' hpe'
    rw [← eA, ← eY] at m1
    rw [← eA', ← eY', ← heq] at m2
    exact disjoint_left.1 (hR.disj hkk) m1 m2
  have hABY' : π (tri k (j + 1)) + π (tri k (j + 2)) + h₁ k' j' ≠ 0 := by
    have hm := gk'.2.1 (unitV j') (fun h => by
      have := congrFun h j'; simp [unitV] at this)
    rw [sum_member_unitV] at hm
    have hs : π (tri k' (j' + 1)) + π (tri k' (j' + 2)) =
        π (tri k (j + 1)) + π (tri k (j + 2)) := by
      have h1 : ∑ x ∈ oppEdge (tri k') j', π x = π (tri k' (j' + 1)) + π (tri k' (j' + 2)) := by
        unfold oppEdge
        rw [sum_pair ((hL.inj k').ne (Shuf.add_one_ne_add_two j'))]
      have h2 : ∑ x ∈ oppEdge (tri k) j, π x = π (tri k (j + 1)) + π (tri k (j + 2)) := by
        unfold oppEdge
        rw [sum_pair ((hL.inj k).ne (Shuf.add_one_ne_add_two j))]
      rw [← h1, ← h2, hedge]
    rw [hs] at hm
    intro h0
    exact hm (by rw [← h0]; abel)
  -- the cross conditions
  have hcross : π (tri k (j + 1)) + h₁ k j + h₁ k' j' ≠ 0 ∧
      π (tri k (j + 2)) + h₁ k j + h₁ k' j' ≠ 0 := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkk) with hlt | hlt
    · -- `k < k'`: the cross condition of step `k'`
      have hc := gk'.2.2 j'
      have hmem : ∀ l, (l = j' + 1 ∨ l = j' + 2) →
          π (tri k' l) + h₁ k j ∈ forbVals π tri pr k' h₁ j' := by
        intro l hl
        refine mem_union_right _ (mem_biUnion.2 ⟨i, mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, ?_⟩)
        · rw [hpi]
        · rw [hpi]; exact hlt
        · rw [hpi]
          rcases hl with rfl | rfl <;> simp
      constructor
      · intro h0
        refine hc ?_
        have : h₁ k' j' = π (tri k' lA) + h₁ k j := by
          rw [← hA]; exact eq_of_add_eq_zero (by rw [← h0]; abel)
        rw [this]; exact hmem lA hlA
      · intro h0
        refine hc ?_
        have : h₁ k' j' = π (tri k' lB) + h₁ k j := by
          rw [← hB]; exact eq_of_add_eq_zero (by rw [← h0]; abel)
        rw [this]; exact hmem lB hlB
    · -- `k' < k`: the cross condition of step `k`
      have hc := gk.2.2 j
      have hmem : ∀ m, (m = j + 1 ∨ m = j + 2) →
          π (tri k m) + h₁ k' j' ∈ forbVals π tri pr k h₁ j := by
        intro m hm
        refine mem_union_left _ (mem_biUnion.2 ⟨i, mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, ?_⟩)
        · rw [hpi]
        · rw [hpi]; exact hlt
        · rw [hpi]
          rcases hm with rfl | rfl <;> simp
      constructor
      · intro h0
        refine hc ?_
        have : h₁ k j = π (tri k (j + 1)) + h₁ k' j' := eq_of_add_eq_zero (by rw [← h0]; abel)
        rw [this]; exact hmem _ (Or.inl rfl)
      · intro h0
        refine hc ?_
        have : h₁ k j = π (tri k (j + 2)) + h₁ k' j' := eq_of_add_eq_zero (by rw [← h0]; abel)
        rw [this]; exact hmem _ (Or.inr rfl)
  obtain ⟨hAYY', hBYY'⟩ := hcross
  have hβ : betaII π tri pr h₁ i =
      ![π (tri k (j + 1)), π (tri k (j + 2)), h₁ k j, h₁ k' j'] := by
    funext b; fin_cases b <;> simp [betaII, hpi]
  intro D hD
  rw [hβ]
  exact nd13 hA0 hB0 hY0 hY0' hAB hAY hAY' hBY hBY' hYY' hABY' hAYY' hBYY' D (shapeII_ndSets hD)

/-- **The base of the Phase II shape embeds in `G`.** -/
theorem base_pair {G : SimpleGraph (Fin n)} (hGs : Gs ≤ G) (hP : IsPairing tri sg L pr)
    (hR : Run1 π Gs tri sg pr old h₁) (i : Fin r) :
    BaseEmbedded G π shapeII.H (shapeII.cst (betaII π tri pr h₁ i)) (baseSet shapeII.vs) := by
  classical
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := cstII_vals (betaII π tri pr h₁ i)
  rcases hpi : pr i with ⟨⟨k, j⟩, ⟨k', j'⟩⟩
  have hsk' : sg k' = -1 := by have := hP.neg i; rwa [hpi] at this
  have hneg : sg k' ≠ 1 := by rw [hsk']; decide
  have gk := hR.good k
  have gk' := hR.good k'
  obtain ⟨lA, hlA, hA⟩ := shared_end hP i hpi (j + 1) (Or.inl rfl)
  obtain ⟨lB, hlB, hB⟩ := shared_end hP i hpi (j + 2) (Or.inr rfl)
  have b0 : betaII π tri pr h₁ i 0 = π (tri k' lA) := by simp [betaII, hpi, hA]
  have b1 : betaII π tri pr h₁ i 1 = π (tri k' lB) := by simp [betaII, hpi, hB]
  have b2 : betaII π tri pr h₁ i 2 = h₁ k j := by simp [betaII, hpi]
  have b3 : betaII π tri pr h₁ i 3 = h₁ k' j' := by simp [betaII, hpi]
  have lAb : labI π tri sg k' (h₁ k') (lA.castLE (by norm_num)) = π (tri k' lA) :=
    labI_base1 π tri sg k' _ lA
  have lBb : labI π tri sg k' (h₁ k') (lB.castLE (by norm_num)) = π (tri k' lB) :=
    labI_base1 π tri sg k' _ lB
  have lY : labI π tri sg k' (h₁ k') (3 + (j'.castLE (by norm_num) : Fin 15)) = h₁ k' j' :=
    labI_var π tri sg k' _ j'
  have lAc : labI π tri sg k' (h₁ k') (compIdx lA j') = π (tri k' lA) + h₁ k' j' :=
    labI_comp tri sg k' hneg _ (l_ne hlA)
  have lBc : labI π tri sg k' (h₁ k') (compIdx lB j') = π (tri k' lB) + h₁ k' j' :=
    labI_comp tri sg k' hneg _ (l_ne hlB)
  have adj : ∀ u v : Fin 15, s(u, v) ∈ unord (resIdx j') →
      G.Adj (vOf π (labI π tri sg k' (h₁ k') u)) (vOf π (labI π tri sg k' (h₁ k') v)) := by
    intro u v huv
    refine hGs (gk'.1.2.2 u v (adj_of_mem_unord (shI_ordered (sg k')) ?_))
    rw [shI_neg hneg]
    exact mem_union_left _ (resIdx_newE j' huv)
  have rA := resIdx_eq j' lA (l_ne hlA)
  have rB := resIdx_eq j' lB (l_ne hlB)
  have e03 : G.Adj (vOf π (shapeII.cst (betaII π tri pr h₁ i) 0))
      (vOf π (shapeII.cst (betaII π tri pr h₁ i) 3)) := by
    rw [c0, c3, b0, b3, ← lAb, ← lY]; exact adj _ _ rA.1
  have e04 : G.Adj (vOf π (shapeII.cst (betaII π tri pr h₁ i) 0))
      (vOf π (shapeII.cst (betaII π tri pr h₁ i) 4)) := by
    rw [c0, c4, b0, b3, ← lAc, ← lAb]; exact adj _ _ rA.2.1
  have e34 : G.Adj (vOf π (shapeII.cst (betaII π tri pr h₁ i) 3))
      (vOf π (shapeII.cst (betaII π tri pr h₁ i) 4)) := by
    rw [c3, c4, b0, b3, ← lAc, ← lY]; exact adj _ _ rA.2.2
  have e13 : G.Adj (vOf π (shapeII.cst (betaII π tri pr h₁ i) 1))
      (vOf π (shapeII.cst (betaII π tri pr h₁ i) 3)) := by
    rw [c1, c3, b1, b3, ← lBb, ← lY]; exact adj _ _ rB.1
  have e15 : G.Adj (vOf π (shapeII.cst (betaII π tri pr h₁ i) 1))
      (vOf π (shapeII.cst (betaII π tri pr h₁ i) 5)) := by
    rw [c1, c5, b1, b3, ← lBc, ← lBb]; exact adj _ _ rB.2.1
  have e35 : G.Adj (vOf π (shapeII.cst (betaII π tri pr h₁ i) 3))
      (vOf π (shapeII.cst (betaII π tri pr h₁ i) 5)) := by
    rw [c3, c5, b1, b3, ← lBc, ← lY]; exact adj _ _ rB.2.2
  refine ⟨fun v => vOf π (shapeII.cst (betaII π tri pr h₁ i) v), fun v hv => ?_, ?_⟩
  · rw [shapeII_base] at hv
    have hrange : ∃ x, π x = shapeII.cst (betaII π tri pr h₁ i) v := by
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [c0, b0]; exact ⟨_, rfl⟩
      · rw [c1, b1]; exact ⟨_, rfl⟩
      · rw [c2, b2]
        obtain ⟨x, hx⟩ := gk.1.1 (3 + (j.castLE (by norm_num) : Fin 15))
        exact ⟨x, hx.trans (labI_var π tri sg k _ j)⟩
      · rw [c3, b3]
        obtain ⟨x, hx⟩ := gk'.1.1 (3 + (j'.castLE (by norm_num) : Fin 15))
        exact ⟨x, hx.trans lY⟩
      · rw [c4, b0, b3]
        obtain ⟨x, hx⟩ := gk'.1.1 (compIdx lA j')
        exact ⟨x, hx.trans lAc⟩
      · rw [c5, b1, b3]
        obtain ⟨x, hx⟩ := gk'.1.1 (compIdx lB j')
        exact ⟨x, hx.trans lBc⟩
    exact Function.invFun_eq hrange
  · intro a ha b hb hab
    rw [shapeII_base] at ha hb
    have ha6 : a < 6 := by
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hb6 : b < 6 := by
      simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hs := shapeII_baseAdj a b ha6 hb6 hab
    simp only [mem_insert, mem_singleton] at hs
    show G.Adj (vOf π (shapeII.cst (betaII π tri pr h₁ i) a))
      (vOf π (shapeII.cst (betaII π tri pr h₁ i) b))
    rcases hs with h | h | h | h | h | h <;> rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [e03, e03.symm, e04, e04.symm, e34, e34.symm, e13, e13.symm, e15, e15.symm, e35,
      e35.symm]

end Comp

end KeevashRAC
