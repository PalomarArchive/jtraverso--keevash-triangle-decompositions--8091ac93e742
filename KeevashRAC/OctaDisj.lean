/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.OctaOut

/-!
# The associated octahedra are edge-disjoint (property (P1))

The label pairs of the edges of the associated octahedron of a negative member (`memLab`) lie in
the new labels of its step, except, for Phase II, the base edges `hb`, which are reserved edges of
the negative Phase I step of the pair. Distinct members have disjoint label sets
(`memLab_disjoint`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset Keevash Keevash.Octa

namespace Comp

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]
variable [NeZero n] {π : Fin n → F} {t r : ℕ} (tri : Fin t → Fin 3 → Fin n) (sg : Fin t → ℤ)
  (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)) (h₁ : ℕ → Fin 3 → F) (h₂ : ℕ → Fin 2 → F)

/-- The member keys: Phase I steps with admissible members, Phase II steps with weight-two members. -/
abbrev Key (t r : ℕ) := (Fin t × (Fin 3 → Fin 2)) ⊕ (Fin r × (Fin 3 → Fin 2))

/-- The labels of the edges of the associated octahedron of a member. -/
def memLab (π : Fin n → F) : Key t r → Finset (Sym2 F)
  | Sum.inl (k, x) => (octPairs (octPos1 (sg k) x)).image (Sym2.map (labI π tri sg k (h₁ k)))
  | Sum.inr (i, x) => (octPairs (octPII x)).image (Sym2.map (labII π tri pr h₁ i (h₂ i)))

/-- Admissible keys. -/
def KeyOK (sg : Fin t → ℤ) : Key t r → Prop
  | Sum.inl (k, x) => AdmI (sg k) x
  | Sum.inr (_, x) => W2 x

/-- The labels of the reserved edges used by pair `i`. -/
def resLab (π : Fin n → F) (i : Fin r) : Finset (Sym2 F) :=
  (unord shapeII.hb).image (Sym2.map (labII π tri pr h₁ i (h₂ i)))

theorem image_unord_newE {nb g : ℕ} (σ : CShape nb g 15) (β : Fin nb → F) (y : Fin g → F) :
    (unord σ.newE).image (Sym2.map fun v => sval β y (σ.vx v)) = σ.toL.labs β y := by
  unfold unord LShape.labs CShape.toL
  rw [image_image]
  rfl

/-- Disjoint index pairs have disjoint labels when the labels are injective. -/
theorem disjoint_labels {lab : Fin 15 → F} (hlab : Function.Injective lab)
    {A B : Finset (Sym2 (Fin 15))} (h : Disjoint A B) :
    Disjoint (A.image (Sym2.map lab)) (B.image (Sym2.map lab)) :=
  (disjoint_image (Sym2.map.injective hlab)).2 h

theorem memLab_inl_sub (k : Fin t) {x : Fin 3 → Fin 2} (hx : AdmI (sg k) x) :
    memLab tri sg pr h₁ h₂ π (Sum.inl (k, x)) ⊆ newLabI π tri sg k (h₁ k) := by
  intro e he
  unfold memLab at he
  obtain ⟨f, hf, rfl⟩ := mem_image.1 he
  have := octPos1_newE hx hf
  rw [newLabI_eq, ← image_unord_newE]
  exact mem_image.2 ⟨f, this, rfl⟩

theorem memLab_inr_sub (i : Fin r) {x : Fin 3 → Fin 2} (hx : W2 x) :
    memLab tri sg pr h₁ h₂ π (Sum.inr (i, x)) ⊆
      newLabII π tri pr h₁ i (h₂ i) ∪ resLab tri pr h₁ h₂ π i := by
  intro e he
  unfold memLab at he
  obtain ⟨f, hf, rfl⟩ := mem_image.1 he
  rcases mem_union.1 (octPII_hE x hx hf) with h | h
  · refine mem_union_left _ ?_
    rw [newLabII_eq, ← image_unord_newE]
    exact mem_image.2 ⟨f, h, rfl⟩
  · exact mem_union_right _ (mem_image.2 ⟨f, h, rfl⟩)

theorem shapeII_vx45 : shapeII.vx 4 = ({0, 3}, ∅) ∧ shapeII.vx 5 = ({1, 3}, ∅) := by decide +kernel

theorem labII_base (i : Fin r) (y : Fin 2 → F) :
    labII π tri pr h₁ i y 0 = π (tri (pr i).1.1 ((pr i).1.2 + 1)) ∧
    labII π tri pr h₁ i y 1 = π (tri (pr i).1.1 ((pr i).1.2 + 2)) ∧
    labII π tri pr h₁ i y 3 = h₁ (pr i).2.1 (pr i).2.2 ∧
    labII π tri pr h₁ i y 4 = π (tri (pr i).1.1 ((pr i).1.2 + 1)) + h₁ (pr i).2.1 (pr i).2.2 ∧
    labII π tri pr h₁ i y 5 = π (tri (pr i).1.1 ((pr i).1.2 + 2)) + h₁ (pr i).2.1 (pr i).2.2 := by
  obtain ⟨l0, l1, -, l3, -, -⟩ := shapeII_low
  obtain ⟨l4, l5⟩ := shapeII_vx45
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [labII, sval, betaII, l0, l1, l3, l4, l5, sum_pair]

theorem shI_neg {s : ℤ} (hs : s ≠ 1) : shI s = shapeIN := by unfold shI; rw [if_neg hs]

theorem labI_comp (k : Fin t) (hk : sg k ≠ 1) (y : Fin 3 → F) {l j : Fin 3} (hlj : l ≠ j) :
    labI π tri sg k y (compIdx l j) = π (tri k l) + y j := by
  unfold labI
  rw [shI_neg hk]
  show sval (betaI π tri k) y (vxIN (compIdx l j)) = _
  rw [compIdx_vx j l hlj]
  simp [sval, betaI]

/-- One end of the shared edge of a pair, in the negative step. -/
theorem end_of_pair {L : SimpleGraph (Fin n)} [DecidableRel L.Adj] (hP : IsPairing tri sg L pr)
    (i : Fin r) (m : Fin 3) (hm : m = (pr i).1.2 + 1 ∨ m = (pr i).1.2 + 2) :
    ∃ l : Fin 3, l ≠ (pr i).2.2 ∧ tri (pr i).1.1 m = tri (pr i).2.1 l := by
  have he := hP.edge i
  have hmem : tri (pr i).1.1 m ∈ oppEdge (tri (pr i).1.1) (pr i).1.2 := by
    unfold oppEdge
    rcases hm with rfl | rfl <;> simp
  rw [he] at hmem
  unfold oppEdge at hmem
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with h | h
  · exact ⟨(pr i).2.2 + 1, by
      intro h'; have : ((pr i).2.2 + 1 : Fin 3) ≠ (pr i).2.2 := by
        generalize (pr i).2.2 = j; fin_cases j <;> decide
      exact this h', h⟩
  · exact ⟨(pr i).2.2 + 2, by
      intro h'; have : ((pr i).2.2 + 2 : Fin 3) ≠ (pr i).2.2 := by
        generalize (pr i).2.2 = j; fin_cases j <;> decide
      exact this h', h⟩

/-- **The reserved edges of a pair are reserved edges of its negative step.** -/
theorem resLab_sub {L : SimpleGraph (Fin n)} [DecidableRel L.Adj] (hP : IsPairing tri sg L pr)
    (i : Fin r) :
    resLab tri pr h₁ h₂ π i ⊆ (unord (resIdx (pr i).2.2)).image
      (Sym2.map (labI π tri sg (pr i).2.1 (h₁ (pr i).2.1))) := by
  have hneg : sg (pr i).2.1 ≠ 1 := by rw [hP.neg i]; norm_num
  obtain ⟨b0, b1, b3, b4, b5⟩ := labII_base tri pr h₁ i (h₂ i)
  obtain ⟨la, hla, ha⟩ := end_of_pair tri sg pr hP i _ (Or.inl rfl)
  obtain ⟨lb, hlb, hb⟩ := end_of_pair tri sg pr hP i _ (Or.inr rfl)
  set k1 := (pr i).2.1
  set j1 := (pr i).2.2
  have hres : ∀ l : Fin 3, l ≠ j1 →
      s(π (tri k1 l), h₁ k1 j1) ∈ (unord (resIdx j1)).image (Sym2.map (labI π tri sg k1 (h₁ k1))) ∧
      s(π (tri k1 l), π (tri k1 l) + h₁ k1 j1) ∈
        (unord (resIdx j1)).image (Sym2.map (labI π tri sg k1 (h₁ k1))) ∧
      s(h₁ k1 j1, π (tri k1 l) + h₁ k1 j1) ∈
        (unord (resIdx j1)).image (Sym2.map (labI π tri sg k1 (h₁ k1))) := by
    intro l hl
    obtain ⟨e1, e2, e3⟩ := resIdx_eq j1 l hl
    refine ⟨mem_image.2 ⟨_, e1, ?_⟩, mem_image.2 ⟨_, e2, ?_⟩, mem_image.2 ⟨_, e3, ?_⟩⟩
    · rw [Sym2.map_mk, labI_base, labI_top]
    · rw [Sym2.map_mk, labI_base, labI_comp tri sg k1 hneg _ hl]
    · rw [Sym2.map_mk, labI_top, labI_comp tri sg k1 hneg _ hl]
  intro e he
  unfold resLab at he
  rw [shapeII_hb] at he
  simp only [image_insert, image_singleton, mem_insert, mem_singleton, Sym2.map_mk] at he
  rw [b0, b1, b3, b4, b5, ha, hb] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hres la hla).1
  · exact (hres la hla).2.1
  · exact (hres la hla).2.2
  · exact (hres lb hlb).1
  · exact (hres lb hlb).2.1
  · exact (hres lb hlb).2.2

section Disj

variable {Gs L : SimpleGraph (Fin n)} [DecidableRel Gs.Adj] [DecidableRel L.Adj]

theorem newLabI_disj (hR : RunsOK Gs tri sg pr h₁ h₂ π) {k k' : Fin t} (h : k ≠ k') :
    Disjoint (newLabI π tri sg k (h₁ k)) (newLabI π tri sg k' (h₁ k')) := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hlt
  · exact (disjoint_of_subset_left (newLabI_sub_prevI tri sg h₁ k.2 hlt) (hR.fresh1 k').1.symm)
  · exact (disjoint_of_subset_left (newLabI_sub_prevI tri sg h₁ k'.2 hlt) (hR.fresh1 k).1.symm).symm

theorem newLabII_disj (hR : RunsOK Gs tri sg pr h₁ h₂ π) {i i' : Fin r} (h : i ≠ i') :
    Disjoint (newLabII π tri pr h₁ i (h₂ i)) (newLabII π tri pr h₁ i' (h₂ i')) := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hlt
  · exact (disjoint_of_subset_left (newLabII_sub_prevII tri pr h₁ h₂ _ i.2 hlt)
      (hR.fresh2 i').1.symm)
  · exact (disjoint_of_subset_left (newLabII_sub_prevII tri pr h₁ h₂ _ i'.2 hlt)
      (hR.fresh2 i).1.symm).symm

theorem newLabI_II_disj (hR : RunsOK Gs tri sg pr h₁ h₂ π) (k : Fin t) (i : Fin r) :
    Disjoint (newLabI π tri sg k (h₁ k)) (newLabII π tri pr h₁ i (h₂ i)) := by
  have h1 : newLabI π tri sg k (h₁ k) ⊆ prevII π tri pr h₁ (preI π tri sg h₁) i h₂ :=
    fun e he => mem_union_left _ (newLabI_sub_prevI tri sg h₁ k.2 k.2 he)
  exact (disjoint_of_subset_left h1 (hR.fresh2 i).1.symm)

theorem resLab_sub_newLabI (hP : IsPairing tri sg L pr) (i : Fin r) :
    resLab tri pr h₁ h₂ π i ⊆ newLabI π tri sg (pr i).2.1 (h₁ (pr i).2.1) := by
  intro e he
  obtain ⟨f, hf, rfl⟩ := mem_image.1 (resLab_sub tri sg pr h₁ h₂ hP i he)
  have hneg : sg (pr i).2.1 ≠ 1 := by rw [hP.neg i]; norm_num
  have := resIdx_newE _ hf
  rw [newLabI_eq, ← image_unord_newE]
  refine mem_image.2 ⟨f, ?_, rfl⟩
  rw [shI_neg hneg]
  exact this

theorem labI_inj (hR : RunsOK Gs tri sg pr h₁ h₂ π) (k : Fin t) :
    Function.Injective (labI π tri sg k (h₁ k)) := (hR.good1 k).1.2.1

theorem labII_inj (hR : RunsOK Gs tri sg pr h₁ h₂ π) (i : Fin r) :
    Function.Injective (labII π tri pr h₁ i (h₂ i)) := (hR.good2 i).1.2.1

theorem disj_inl_inr (hR : RunsOK Gs tri sg pr h₁ h₂ π) (hP : IsPairing tri sg L pr)
    (k : Fin t) {x : Fin 3 → Fin 2} (hx : AdmI (sg k) x) (i : Fin r) {x' : Fin 3 → Fin 2}
    (hx' : W2 x') :
    Disjoint (memLab tri sg pr h₁ h₂ π (Sum.inl (k, x))) (memLab tri sg pr h₁ h₂ π (Sum.inr (i, x'))) := by
  refine disjoint_of_subset_right (memLab_inr_sub tri sg pr h₁ h₂ i hx') ?_
  refine disjoint_union_right.2 ⟨?_, ?_⟩
  · exact disjoint_of_subset_left (memLab_inl_sub tri sg pr h₁ h₂ k hx) (newLabI_II_disj tri sg pr h₁ h₂ hR k i)
  · by_cases hk : k = (pr i).2.1
    · -- the same step: `x = (1,1,1)`, index-disjoint from the reserved edges
      have hneg : sg k ≠ 1 := by rw [hk, hP.neg i]; norm_num
      have hx1 : x = fun _ => 1 := by
        rcases hx with ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd h hneg
        · exact h
      subst hx1
      refine disjoint_of_subset_right (resLab_sub tri sg pr h₁ h₂ hP i) ?_
      simp only [memLab]
      rw [show octPos1 (sg k) (fun _ => 1) = octPN by unfold octPos1; rw [if_neg hneg]]
      rw [← hk]
      exact disjoint_labels (labI_inj tri sg pr h₁ h₂ hR k) (resIdx_octPN _).symm
    · exact disjoint_of_subset_left (memLab_inl_sub tri sg pr h₁ h₂ k hx)
        (disjoint_of_subset_right (resLab_sub_newLabI tri sg pr h₁ h₂ hP i)
          (newLabI_disj tri sg pr h₁ h₂ hR hk))

/-- **(P1): the associated octahedra of distinct members are edge-disjoint.** -/
theorem memLab_disjoint (hR : RunsOK Gs tri sg pr h₁ h₂ π) (hP : IsPairing tri sg L pr)
    {κ κ' : Key t r} (hκ : KeyOK sg κ) (hκ' : KeyOK sg κ') (hne : κ ≠ κ') :
    Disjoint (memLab tri sg pr h₁ h₂ π κ) (memLab tri sg pr h₁ h₂ π κ') := by
  rcases κ with ⟨k, x⟩ | ⟨i, x⟩ <;> rcases κ' with ⟨k', x'⟩ | ⟨i', x'⟩
  · simp only [KeyOK] at hκ hκ'
    by_cases hkk : k = k'
    · subst hkk
      have hxx : x ≠ x' := fun h => hne (by rw [h])
      rcases hκ with ⟨hs, hw⟩ | ⟨hs, rfl⟩
      · rcases hκ' with ⟨-, hw'⟩ | ⟨hs', -⟩
        · simp only [memLab]
          rw [show octPos1 (sg k) x = octPI x by unfold octPos1; rw [if_pos hs],
            show octPos1 (sg k) x' = octPI x' by unfold octPos1; rw [if_pos hs]]
          exact disjoint_labels (labI_inj tri sg pr h₁ h₂ hR k) (octPI_disj x x' hw hw' hxx)
        · exact absurd hs hs'
      · rcases hκ' with ⟨hs', -⟩ | ⟨-, h'⟩
        · exact absurd hs' hs
        · exact absurd h'.symm hxx
    · exact disjoint_of_subset_left (memLab_inl_sub tri sg pr h₁ h₂ k hκ)
        (disjoint_of_subset_right (memLab_inl_sub tri sg pr h₁ h₂ k' hκ')
          (newLabI_disj tri sg pr h₁ h₂ hR hkk))
  · exact disj_inl_inr tri sg pr h₁ h₂ hR hP k hκ i' hκ'
  · exact (disj_inl_inr tri sg pr h₁ h₂ hR hP k' hκ' i hκ).symm
  · simp only [KeyOK] at hκ hκ'
    by_cases hii : i = i'
    · subst hii
      have hxx : x ≠ x' := fun h => hne (by rw [h])
      simp only [memLab]
      exact disjoint_labels (labII_inj tri sg pr h₁ h₂ hR i) (octPII_disj x x' hκ hκ' hxx)
    · refine disjoint_of_subset_left (memLab_inr_sub tri sg pr h₁ h₂ i hκ)
        (disjoint_of_subset_right (memLab_inr_sub tri sg pr h₁ h₂ i' hκ') ?_)
      refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨newLabII_disj tri sg pr h₁ h₂ hR hii,
        ?_⟩, disjoint_union_right.2 ⟨?_, ?_⟩⟩
      · exact disjoint_of_subset_right (resLab_sub_newLabI tri sg pr h₁ h₂ hP i')
          (newLabI_II_disj tri sg pr h₁ h₂ hR _ i).symm
      · exact disjoint_of_subset_left (resLab_sub_newLabI tri sg pr h₁ h₂ hP i)
          (newLabI_II_disj tri sg pr h₁ h₂ hR _ i')
      · by_cases hk : (pr i).2.1 = (pr i').2.1
        · have hj : (pr i).2.2 ≠ (pr i').2.2 := by
            intro hj
            exact hii (hP.injn (Prod.ext hk hj))
          refine disjoint_of_subset_left (resLab_sub tri sg pr h₁ h₂ hP i)
            (disjoint_of_subset_right (resLab_sub tri sg pr h₁ h₂ hP i') ?_)
          rw [← hk]
          exact disjoint_labels (labI_inj tri sg pr h₁ h₂ hR _) (resIdx_disj _ _ hj)
        · exact disjoint_of_subset_left (resLab_sub_newLabI tri sg pr h₁ h₂ hP i)
            (disjoint_of_subset_right (resLab_sub_newLabI tri sg pr h₁ h₂ hP i')
              (newLabI_disj tri sg pr h₁ h₂ hR hk))

end Disj

end Comp

end KeevashRAC
