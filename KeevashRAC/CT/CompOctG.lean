/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.CT.CompGoodRun

/-!
# The associated octahedra of a good run are good

For a run of the Completion phases with the filters `QIG`, `QIIG` (`RunG`), the bottom triangle of
the associated octahedron of every admissible key is octahedral through an octahedron whose vertex
set is `HG16` (`RunG.isOctahedralG_zOf`):
* Phase I: the octahedron contains at most two base vertices of its configuration, which is good
  relative to its base;
* Phase II: the base vertices of the octahedron are `{a, c', a + c'}`, `{b, c', b + c'}` or
  `{c}`; the first two lie in the configuration of the negative Phase I step of the pair, where
  they meet the base `tri k'` in one vertex (`RunG.res_good`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset Keevash Keevash.Completion Keevash.Octa KeevashRAC.CT Pseudorandom.Keevash

namespace Comp

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]

theorem octPI_base : ∀ x : Fin 3 → Fin 2, W2 x →
    (((univ : Finset Pos).image (octPI x)).filter fun v => v ∈ ({0, 1, 2} : Finset (Fin 15))).card ≤
      2 := by decide +kernel

theorem octPN_base :
    (((univ : Finset Pos).image octPN).filter fun v => v ∈ ({0, 1, 2} : Finset (Fin 15))).card ≤
      2 := by decide +kernel

theorem octPos1_base {s : ℤ} {x : Fin 3 → Fin 2} (hx : AdmI s x) :
    (((univ : Finset Pos).image (octPos1 s x)).filter fun v => v ∈ baseSet (shI s).vs).card ≤ 2 := by
  rw [shI_base]
  unfold octPos1
  rcases hx with ⟨h1, hw⟩ | ⟨h1, rfl⟩
  · rw [if_pos h1]; exact octPI_base x hw
  · rw [if_neg h1]; exact octPN_base

theorem octPII_base : ∀ x : Fin 3 → Fin 2, W2 x →
    (((univ : Finset Pos).image (octPII x)).filter
        fun v => v ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 15))) ⊆ {0, 3, 4} ∨
      (((univ : Finset Pos).image (octPII x)).filter
        fun v => v ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 15))) ⊆ {1, 3, 5} ∨
      (((univ : Finset Pos).image (octPII x)).filter
        fun v => v ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 15))).card ≤ 2 := by decide +kernel

variable [NeZero n] {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c' : ℝ} {π : Fin n → F}
  {t r : ℕ} {tri : Fin t → Fin 3 → Fin n} {sg : Fin t → ℤ}
  {pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)} {h₁ : ℕ → Fin 3 → F} {h₂ : ℕ → Fin 2 → F}
  {Gs : SimpleGraph (Fin n)} [DecidableRel Gs.Adj]

/-- The vertices `a`, `c'`, `a + c'` of a reserved template triangle of a negative Phase I step span
only good subsets. -/
theorem RunG.res_good (hR : RunG G c' Gs tri sg pr h₁ h₂ π)
    (hpair : ∀ S : Finset (Fin n), S.card ≤ 2 → GoodSet G c' S) (k' : Fin t) (hk' : sg k' ≠ 1)
    {l j' : Fin 3} (hl : l ≠ j') {S : Finset (Fin n)}
    (hS : S ⊆ {vOf π (π (tri k' l)), vOf π (h₁ k' j'), vOf π (π (tri k' l) + h₁ k' j')}) :
    GoodSet G c' S := by
  classical
  have hy := (hR.runsOK.good1 k').1
  have hq := (hR.q1 k').1
  refine (shI (sg k')).goodSet_sub_cfg2 (betaI π tri k') hpair hy hq
    (P := {l.castLE (by norm_num), 3 + (j'.castLE (by norm_num) : Fin 15), compIdx l j'}) ?_ ?_
    ((card_le_card hS).trans (card_le_three.trans (by norm_num)))
  · rw [shI_base]
    have hn : (3 + (j'.castLE (by norm_num) : Fin 15)) ∉ ({0, 1, 2} : Finset (Fin 15)) := by
      fin_cases j' <;> decide
    calc _ ≤ (({l.castLE (by norm_num), 3 + (j'.castLE (by norm_num) : Fin 15), compIdx l j'} :
          Finset (Fin 15)).erase (3 + (j'.castLE (by norm_num) : Fin 15))).card :=
          card_le_card fun v hv => mem_erase.2 ⟨fun h => hn (h ▸ (mem_filter.1 hv).2),
            (mem_filter.1 hv).1⟩
      _ ≤ 2 := by
          rw [card_erase_of_mem (by simp)]
          have : ({l.castLE (by norm_num), 3 + (j'.castLE (by norm_num) : Fin 15), compIdx l j'} :
              Finset (Fin 15)).card ≤ 3 := card_le_three
          omega
  · intro x hx
    have hx' := hS hx
    simp only [mem_insert, mem_singleton] at hx'
    simp only [image_insert, image_singleton, mem_insert, mem_singleton]
    rcases hx' with rfl | rfl | rfl
    · left
      show _ = vOf π (labI π tri sg k' (h₁ k') (l.castLE (by norm_num)))
      rw [labI_base1]
    · right; left
      show _ = vOf π (labI π tri sg k' (h₁ k') (3 + (j'.castLE (by norm_num) : Fin 15)))
      rw [labI_var]
    · right; right
      show _ = vOf π (labI π tri sg k' (h₁ k') (compIdx l j'))
      rw [labI_comp tri sg k' hk' _ hl]

/-- The base values of the Phase II shape. -/
theorem svalII_base (β : Fin 4 → F) (y : Fin 2 → F) :
    sval β y (shapeII.vx 0) = β 0 ∧ sval β y (shapeII.vx 1) = β 1 ∧
      sval β y (shapeII.vx 2) = β 2 ∧ sval β y (shapeII.vx 3) = β 3 ∧
      sval β y (shapeII.vx 4) = β 0 + β 3 ∧ sval β y (shapeII.vx 5) = β 1 + β 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [sval, shapeII, vxII, Finset.sum_pair (show (0 : Fin 4) ≠ 3 by decide),
      Finset.sum_pair (show (1 : Fin 4) ≠ 3 by decide)]

/-- **The associated octahedra of a good run are good.** -/
theorem RunG.isOctahedralG_zOf (hGs : Gs ≤ G) (hπ : Function.Injective π)
    (hR : RunG G c' Gs tri sg pr h₁ h₂ π)
    (hpair : ∀ S : Finset (Fin n), S.card ≤ 2 → GoodSet G c' S) {L : SimpleGraph (Fin n)}
    (hP : IsPairing tri sg L pr) {a : (Fin t ⊕ Fin r) × (Fin 3 → Fin 2)}
    (hκ : KeyOK sg (keyOf a)) (ha0 : a.2 ≠ 0) :
    IsOctahedralG G c' π (zOf tri sg pr h₁ h₂ π (keyOf a)) := by
  classical
  obtain ⟨K, hinj, hadj, hpi, -, hsum⟩ := key_spec tri sg pr h₁ h₂ hπ hR.runsOK hκ ha0
  refine ⟨hsum, K, hinj, fun j => ⟨?_, ?_⟩, fun p q hpq => hGs (hadj p q hpq), ?_⟩
  · rw [hpi]; simp [octL]
  · rw [hpi]; simp [octL]
  intro T hT hT16
  obtain ⟨s, x⟩ := a
  rcases s with k | i
  · simp only [keyOf, KeyOK] at hκ hpi
    have hK : ∀ q, K q = vOf π (labI π tri sg k (h₁ k) (octPos1 (sg k) x q)) := fun q => by
      rw [labI_oct tri sg pr h₁ h₂ hκ q, ← hpi q, vOf_apply hπ]
    refine (shI (sg k)).goodSet_sub_cfg2 (betaI π tri k) hpair (hR.runsOK.good1 k).1 (hR.q1 k).1
      (octPos1_base hκ) ?_ hT16
    intro v hv
    obtain ⟨q, -, rfl⟩ := mem_image.1 (hT hv)
    rw [hK q]
    exact mem_image.2 ⟨octPos1 (sg k) x q, mem_image_of_mem _ (mem_univ _), rfl⟩
  · simp only [keyOf, KeyOK] at hκ hpi
    have hK : ∀ q, K q = vOf π (labII π tri pr h₁ i (h₂ i) (octPII x q)) := fun q => by
      rw [labII_oct tri sg pr h₁ h₂ hκ q, ← hpi q, vOf_apply hπ]
    refine shapeII.goodSet_sub_cfg (betaII π tri pr h₁ i) (hR.runsOK.good2 i).1 (hR.q2 i)
      (P := (univ : Finset Pos).image (octPII x)) ?_ ?_
      hT16
    · intro S hS _
      rw [shapeII_base] at hS
      rcases hpi' : pr i with ⟨⟨k, j⟩, ⟨k', j'⟩⟩
      have hk' : sg k' ≠ 1 := by
        have := hP.neg i; rw [hpi'] at this; simp only at this; rw [this]; decide
      obtain ⟨v0, v1, -, v3, v4, v5⟩ := svalII_base (betaII π tri pr h₁ i) (h₂ i)
      have b0 : betaII π tri pr h₁ i 0 = π (tri k (j + 1)) := by simp [betaII, hpi']
      have b1 : betaII π tri pr h₁ i 1 = π (tri k (j + 2)) := by simp [betaII, hpi']
      have b3 : betaII π tri pr h₁ i 3 = h₁ k' j' := by simp [betaII, hpi']
      rcases octPII_base x hκ with h | h | h
      · obtain ⟨lA, hlA, hA⟩ := shared_end hP i hpi' (j + 1) (Or.inl rfl)
        refine hR.res_good hpair k' hk' (l_ne hlA) (hS.trans ((image_subset_image h).trans ?_))
        intro v hv
        simp only [image_insert, image_singleton, mem_insert, mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl
        · left; rw [v0, b0, hA]
        · right; left; rw [v3, b3]
        · right; right; rw [v4, b0, b3, hA]
      · obtain ⟨lB, hlB, hB⟩ := shared_end hP i hpi' (j + 2) (Or.inr rfl)
        refine hR.res_good hpair k' hk' (l_ne hlB) (hS.trans ((image_subset_image h).trans ?_))
        intro v hv
        simp only [image_insert, image_singleton, mem_insert, mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl
        · left; rw [v1, b1, hB]
        · right; left; rw [v3, b3]
        · right; right; rw [v5, b1, b3, hB]
      · exact hpair S ((card_le_card hS).trans (card_image_le.trans h))
    · intro v hv
      obtain ⟨q, -, rfl⟩ := mem_image.1 (hT hv)
      rw [hK q]
      exact mem_image.2 ⟨octPII x q, mem_image_of_mem _ (mem_univ _), rfl⟩

end Comp

end KeevashRAC
