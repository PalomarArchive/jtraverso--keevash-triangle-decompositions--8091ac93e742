/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.CT.CompPIIG
public import KeevashRAC.CompGlue
public import KeevashRAC.CT.Lemma41Good

/-!
# Runs of the Completion phases with good configurations

`RunG`: both phases chose available candidates for the filters `QIG` and `QIIG`. Then
* the runs are runs of the unfiltered phases (`RunG.runsOK`);
* the base of every Phase II shape is good (`RunG.baseGood2`): the base neighbours of `z₁`, `z₂`
  are `{b, c, c'}` and `{a, c, c'}`, good by the partner condition at the later of the two steps;
* every associated octahedron of an admissible key is `HG16`, so its bottom triangle is octahedral
  through a good octahedron (`RunG.isOctahedralG_zOf`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset Keevash Keevash.Completion Keevash.Octa KeevashRAC.CT Pseudorandom.Keevash

namespace Comp

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]

/-! ### Subsets of a good configuration -/

section Cfg

variable [NeZero n] {G Gs : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c' : ℝ} {π : Fin n → F}
  {nb g m : ℕ} (σ : CShape nb g m) (β : Fin nb → F)

/-- A subset of the vertices `P` of a configuration that is good relative to its base is good if
every subset of the base vertices in `P` is good. -/
theorem _root_.KeevashRAC.CShape.goodSet_sub_cfg {y : Fin g → F} (hy : σ.GoodY β π Gs y)
    (hR : GoodRel G c' (σ.bSet β π y) (σ.cfgSet β π y)) {P : Finset (Fin m)}
    (hB : ∀ S ⊆ (P.filter fun v => v ∈ baseSet σ.vs).image (fun v => vOf π (sval β y (σ.vx v))),
      S.card ≤ 16 → GoodSet G c' S)
    {T : Finset (Fin n)} (hT : T ⊆ P.image (fun v => vOf π (sval β y (σ.vx v))))
    (hT16 : T.card ≤ 16) : GoodSet G c' T := by
  classical
  have hpf : ∀ v, π (vOf π (sval β y (σ.vx v))) = sval β y (σ.vx v) := fun v =>
    Function.invFun_eq (hy.1 v)
  have hfinj : ∀ u v, vOf π (sval β y (σ.vx u)) = vOf π (sval β y (σ.vx v)) → u = v :=
    fun u v h => hy.2.1 (show sval β y (σ.vx u) = sval β y (σ.vx v) by rw [← hpf u, ← hpf v, h])
  have hsub : T ∩ σ.bSet β π y ⊆
      (P.filter fun v => v ∈ baseSet σ.vs).image (fun v => vOf π (sval β y (σ.vx v))) := by
    intro x hx
    obtain ⟨hxT, hxB⟩ := mem_inter.1 hx
    obtain ⟨p, hp, rfl⟩ := mem_image.1 (hT hxT)
    unfold CShape.bSet at hxB
    obtain ⟨v, hv, hfv⟩ := mem_image.1 hxB
    have := hfinj _ _ hfv
    subst this
    exact mem_image.2 ⟨v, mem_filter.2 ⟨hp, hv⟩, rfl⟩
  refine hR T (hT.trans ?_) hT16 (hB _ hsub ((card_le_card inter_subset_left).trans hT16))
  unfold CShape.cfgSet
  exact image_subset_image (subset_univ P)

theorem _root_.KeevashRAC.CShape.goodSet_sub_cfg2
    (hpair : ∀ S : Finset (Fin n), S.card ≤ 2 → GoodSet G c' S)
    {y : Fin g → F} (hy : σ.GoodY β π Gs y)
    (hR : GoodRel G c' (σ.bSet β π y) (σ.cfgSet β π y)) {P : Finset (Fin m)}
    (hP : (P.filter fun v => v ∈ baseSet σ.vs).card ≤ 2)
    {T : Finset (Fin n)} (hT : T ⊆ P.image (fun v => vOf π (sval β y (σ.vx v))))
    (hT16 : T.card ≤ 16) : GoodSet G c' T :=
  σ.goodSet_sub_cfg β hy hR (fun S hS _ => hpair S ((card_le_card hS).trans
    (card_image_le.trans hP))) hT hT16

end Cfg

/-! ### Runs -/

variable [NeZero n] {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c' : ℝ} {π : Fin n → F}
  {t r : ℕ} {tri : Fin t → Fin 3 → Fin n} {sg : Fin t → ℤ}
  {pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)} {h₁ : ℕ → Fin 3 → F} {h₂ : ℕ → Fin 2 → F}
  {Gs : SimpleGraph (Fin n)} [DecidableRel Gs.Adj]

/-- Phase I chose available candidates for the filter `QIG`. -/
def RunG1 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c' : ℝ) (Gs : SimpleGraph (Fin n))
    [DecidableRel Gs.Adj] (tri : Fin t → Fin 3 → Fin n) (sg : Fin t → ℤ)
    (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)) (h₁ : ℕ → Fin 3 → F) (π : Fin n → F) :
    Prop :=
  ∀ k < t, h₁ k ∈ availI π Gs tri sg pr (QIG G c' π tri sg pr) (oldLab tri π) k h₁

/-- Both phases chose available candidates for the filters `QIG` and `QIIG`. -/
structure RunG (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c' : ℝ) (Gs : SimpleGraph (Fin n))
    [DecidableRel Gs.Adj] (tri : Fin t → Fin 3 → Fin n) (sg : Fin t → ℤ)
    (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)) (h₁ : ℕ → Fin 3 → F) (h₂ : ℕ → Fin 2 → F)
    (π : Fin n → F) : Prop where
  run1 : ∀ k < t, h₁ k ∈ availI π Gs tri sg pr (QIG G c' π tri sg pr) (oldLab tri π) k h₁
  run2 : ∀ i < r, h₂ i ∈ availII π Gs tri pr (QIIG G c' π tri pr h₁) h₁ (oldLab tri π)
    (preI π tri sg h₁) i h₂

theorem availI_true {QI : Fin t → (ℕ → Fin 3 → F) → (Fin 3 → F) → Prop} {old : Finset (Sym2 F)}
    {k : ℕ} {h : ℕ → Fin 3 → F} {y : Fin 3 → F} (hy : y ∈ availI π Gs tri sg pr QI old k h) :
    y ∈ availI π Gs tri sg pr (fun _ _ _ => True) old k h := by
  classical
  unfold availI candI at hy ⊢
  split_ifs at hy ⊢ with hk
  · simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact ⟨⟨hy.1.1, trivial⟩, hy.2⟩
  · exact hy

theorem availII_true {QII : Fin r → (Fin 2 → F) → Prop} {old pre : Finset (Sym2 F)}
    {i : ℕ} {h : ℕ → Fin 2 → F} {y : Fin 2 → F}
    (hy : y ∈ availII π Gs tri pr QII h₁ old pre i h) :
    y ∈ availII π Gs tri pr (fun _ _ => True) h₁ old pre i h := by
  classical
  unfold availII candII at hy ⊢
  split_ifs at hy ⊢ with hi
  · simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact ⟨⟨hy.1.1, trivial⟩, hy.2⟩
  · exact hy

theorem RunG.runsOK (hR : RunG G c' Gs tri sg pr h₁ h₂ π) : RunsOK Gs tri sg pr h₁ h₂ π :=
  ⟨fun k hk => availI_true (hR.run1 k hk), fun i hi => availII_true (hR.run2 i hi)⟩

theorem RunG.toG1 (hR : RunG G c' Gs tri sg pr h₁ h₂ π) : RunG1 G c' Gs tri sg pr h₁ π := hR.run1

theorem RunG1.run1' (hR : RunG1 G c' Gs tri sg pr h₁ π) :
    Run1 π Gs tri sg pr (oldLab tri π) h₁ := fun k hk => availI_true (hR k hk)

theorem RunG1.q1 (hR : RunG1 G c' Gs tri sg pr h₁ π) (k : Fin t) :
    QIG G c' π tri sg pr k h₁ (h₁ k) := by
  classical
  have := hR k k.2
  unfold availI at this; rw [dif_pos k.2] at this
  have := (mem_filter.1 this).1
  unfold candI at this; rw [dif_pos k.2] at this
  have hq := ((@mem_filter _ _ _ _ _).1 this).2.2
  refine ⟨hq.1, ?_⟩
  have h2 := hq.2
  simp only [Fin.eta, stOf_trunc] at h2
  exact h2

theorem RunG.q1 (hR : RunG G c' Gs tri sg pr h₁ h₂ π) (k : Fin t) :
    QIG G c' π tri sg pr k h₁ (h₁ k) := hR.toG1.q1 k

theorem RunG.q2 (hR : RunG G c' Gs tri sg pr h₁ h₂ π) (i : Fin r) :
    QIIG G c' π tri pr h₁ i (h₂ i) := by
  classical
  have := hR.run2 i i.2
  unfold availII at this; rw [dif_pos i.2] at this
  have := (mem_filter.1 this).1
  unfold candII at this; rw [dif_pos i.2] at this
  exact ((@mem_filter _ _ _ _ _).1 this).2.2

/-! ### The base of Phase II -/

/-- A triple `{b, v, u}` inside `{v} ∪ {u} ∪ B₂` (`|B₂| ≤ 2`, `v ∉ B₂`), good relative to
`{u} ∪ B₂`, is good. -/
theorem good_three (hpair : ∀ S : Finset (Fin n), S.card ≤ 2 → GoodSet G c' S)
    {B2 : Finset (Fin n)} {u v b : Fin n} (hv : v ∉ B2)
    (hGR : GoodRel G c' (insert u B2) (insert v (insert u B2))) (hb : b ∈ B2) :
    GoodSet G c' {b, v, u} := by
  by_cases hvu : v = u
  · subst hvu
    exact hpair _ ((card_insert_le _ _).trans (by simp))
  · have hvB : v ∉ insert u B2 := by
      rw [mem_insert, not_or]; exact ⟨hvu, hv⟩
    refine good_of_rel3 hpair hGR hvB ?_ (by simp) card_le_three
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_insert_of_mem (mem_insert_of_mem hb)
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert_self _ _)

/-- The apex `z_j` of a Phase I configuration is not on the opposite edge. -/
theorem apex_not_mem {old : Finset (Sym2 F)}
    (hR : Run1 π Gs tri sg pr old h₁) (k : Fin t)
    (j : Fin 3) : vOf π (h₁ k j) ∉ oppEdge (tri k) j := by
  have hg := (hR.good k).1
  have hy : π (vOf π (h₁ k j)) = h₁ k j := by
    obtain ⟨x, hx⟩ := hg.1 (3 + (j.castLE (by norm_num) : Fin 15))
    exact Function.invFun_eq ⟨x, hx.trans (labI_var π tri sg k _ j)⟩
  have hne : ∀ m : Fin 3, labI π tri sg k (h₁ k) (3 + (j.castLE (by norm_num) : Fin 15)) ≠
      labI π tri sg k (h₁ k) (m.castLE (by norm_num)) := fun m h => by
    have := hg.2.1 h
    revert this
    fin_cases j <;> fin_cases m <;> decide
  unfold oppEdge
  simp only [mem_insert, mem_singleton, not_or]
  constructor
  · intro h
    apply hne (j + 1)
    rw [labI_var, labI_base1, ← hy, h]
  · intro h
    apply hne (j + 2)
    rw [labI_var, labI_base1, ← hy, h]

/-- **The base neighbours of `z₁`, `z₂` in Phase II are good**: for the pair `abc, abc'`, the
triples `{b, c, c'}` and `{a, c, c'}` are good. -/
theorem RunG1.pair_good (hR : RunG1 G c' Gs tri sg pr h₁ π)
    (hpair : ∀ S : Finset (Fin n), S.card ≤ 2 → GoodSet G c' S) {L : SimpleGraph (Fin n)}
    (hP : IsPairing tri sg L pr) (i : Fin r) {k k' : Fin t} {j j' : Fin 3}
    (hpi : pr i = ((k, j), (k', j'))) :
    GoodSet G c' {tri k (j + 2), vOf π (h₁ k j), vOf π (h₁ k' j')} ∧
      GoodSet G c' {tri k (j + 1), vOf π (h₁ k j), vOf π (h₁ k' j')} := by
  have hedge : oppEdge (tri k) j = oppEdge (tri k') j' := by
    have := hP.edge i; rwa [hpi] at this
  have hkk : k ≠ k' := by
    intro h
    have h1 := hP.pos i
    have h2 := hP.neg i
    rw [hpi] at h1 h2
    simp only at h1 h2
    rw [h] at h1; rw [h1] at h2; norm_num at h2
  have hb1 : tri k (j + 1) ∈ oppEdge (tri k) j := by unfold oppEdge; simp
  have hb2 : tri k (j + 2) ∈ oppEdge (tri k) j := by unfold oppEdge; simp
  have hc2 : (oppEdge (tri k) j).card ≤ 2 := card_oppEdge_le _ _
  rcases lt_or_gt_of_ne (show (k : ℕ) ≠ k' from fun h => hkk (Fin.ext h)) with hlt | hlt
  · -- the negative step came later: partner condition at `k'`
    have hq := (hR.q1 k').2 j' i (fun j => vOf π (h₁ k j))
    have hGR := hq.2 (by rw [hpi]) (by rw [hpi]; simp [stOf, (show k < k' from hlt)])
    rw [hpi] at hGR
    simp only at hGR
    rw [← hedge] at hGR
    have hv : vOf π (h₁ k' j') ∉ oppEdge (tri k) j := by
      rw [hedge]; exact apex_not_mem hR.run1' k' j'
    have e : ∀ b : Fin n, ({b, vOf π (h₁ k' j'), vOf π (h₁ k j)} : Finset (Fin n)) =
        {b, vOf π (h₁ k j), vOf π (h₁ k' j')} := fun b => by
      ext x; simp only [mem_insert, mem_singleton]; tauto
    exact ⟨by rw [← e]; exact good_three hpair hv hGR hb2,
      by rw [← e]; exact good_three hpair hv hGR hb1⟩
  · -- the positive step came later: partner condition at `k`
    have hq := (hR.q1 k).2 j i (fun j => vOf π (h₁ k' j))
    have hGR := hq.1 (by rw [hpi]) (by rw [hpi]; simp [stOf, (show k' < k from hlt)])
    rw [hpi] at hGR
    simp only at hGR
    have hv : vOf π (h₁ k j) ∉ oppEdge (tri k) j := apex_not_mem hR.run1' k j
    exact ⟨good_three hpair hv hGR hb2, good_three hpair hv hGR hb1⟩

theorem shapeII_bnbr6 : (({0, 1, 2, 3, 4, 5} : Finset (Fin 15)).filter fun u =>
    (u, 6) ∈ shapeII.hE ∨ (6, u) ∈ shapeII.hE) = {1, 2, 3} := by decide +kernel
theorem shapeII_bnbr7 : (({0, 1, 2, 3, 4, 5} : Finset (Fin 15)).filter fun u =>
    (u, 7) ∈ shapeII.hE ∨ (7, u) ∈ shapeII.hE) = {0, 2, 3} := by decide +kernel
theorem shapeII_bnbr8 : ∀ v : Fin 15, 8 ≤ v → (({0, 1, 2, 3, 4, 5} : Finset (Fin 15)).filter fun u =>
    (u, v) ∈ shapeII.hE ∨ (v, u) ∈ shapeII.hE).card ≤ 2 := by decide +kernel

theorem shapeII_adj_filter (v : Fin 15) (hv : 6 ≤ v) :
    (({0, 1, 2, 3, 4, 5} : Finset (Fin 15)).filter fun u => shapeII.H.Adj u v) =
      ({0, 1, 2, 3, 4, 5} : Finset (Fin 15)).filter fun u =>
        (u, v) ∈ shapeII.hE ∨ (v, u) ∈ shapeII.hE := by
  refine filter_congr fun u hu => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro rfl
  simp only [mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> revert hv <;> decide

/-- **The base of every Phase II shape is good.** -/
theorem RunG1.baseGood2 (hπ : Function.Injective π) (hR : RunG1 G c' Gs tri sg pr h₁ π)
    (hpair : ∀ S : Finset (Fin n), S.card ≤ 2 → GoodSet G c' S) (hGs : Gs ≤ G)
    {L : SimpleGraph (Fin n)} (hP : IsPairing tri sg L pr) (i : Fin r) :
    BaseGood G c' π shapeII.H (shapeII.cst (betaII π tri pr h₁ i)) (baseSet shapeII.vs) := by
  classical
  have hR1 : Run1 π Gs tri sg pr (oldLab tri π) h₁ := hR.run1'
  obtain ⟨φ₀, hlab, hadj⟩ := base_pair hGs hP hR1 i
  refine ⟨φ₀, hlab, hadj, fun v hv => ?_⟩
  rw [shapeII_base] at hv ⊢
  have hv6 : 6 ≤ v := by
    by_contra h
    push Not at h
    apply hv
    revert h; revert v; decide
  rcases hpi : pr i with ⟨⟨k, j⟩, ⟨k', j'⟩⟩
  obtain ⟨c0, c1, c2, c3, -, -⟩ := cstII_vals (betaII π tri pr h₁ i)
  have hφ : ∀ w ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 15)),
      φ₀ w = vOf π (shapeII.cst (betaII π tri pr h₁ i) w) := fun w hw => by
    rw [← hlab w (by rw [shapeII_base]; exact hw), vOf_apply hπ]
  have e1 : φ₀ 1 = tri k (j + 2) := by
    rw [hφ 1 (by decide), c1]; simp [betaII, hpi, vOf_apply hπ]
  have e0 : φ₀ 0 = tri k (j + 1) := by
    rw [hφ 0 (by decide), c0]; simp [betaII, hpi, vOf_apply hπ]
  have e2 : φ₀ 2 = vOf π (h₁ k j) := by rw [hφ 2 (by decide), c2]; simp [betaII, hpi]
  have e3 : φ₀ 3 = vOf π (h₁ k' j') := by rw [hφ 3 (by decide), c3]; simp [betaII, hpi]
  obtain ⟨g1, g0⟩ := hR.pair_good hpair hP i hpi
  rw [shapeII_adj_filter v hv6]
  rcases eq_or_lt_of_le hv6 with h6 | h6
  · subst h6
    rw [shapeII_bnbr6, image_insert, image_insert, image_singleton, e1, e2, e3]
    exact g1
  have h7v : (7 : Fin 15) ≤ v := by simp only [Fin.lt_def, Fin.le_def] at h6 ⊢; simp at h6 ⊢; omega
  rcases eq_or_lt_of_le h7v with h7 | h7
  · subst h7
    rw [shapeII_bnbr7, image_insert, image_insert, image_singleton, e0, e2, e3]
    exact g0
  · have h8 : (8 : Fin 15) ≤ v := by simp only [Fin.lt_def, Fin.le_def] at h7 ⊢; simp at h7 ⊢; omega
    exact hpair _ (card_image_le.trans (shapeII_bnbr8 v h8))

end Comp

end KeevashRAC
