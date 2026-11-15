/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.CT.CompPIG
public import KeevashRAC.Phase2Hyp

/-!
# Completion, Phase II, with good configurations

The filter `QIIG` of Phase II: the configuration is good relative to its base. If the base is good
(`BaseGood`), `LinExtOKG` gives at least `(1 - 40c) d^30 γ^9 |F|^2 - 3 |F|` candidates
(`card_candIIG_ge`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset Keevash Keevash.Completion KeevashRAC.CT Pseudorandom.Keevash

namespace Comp

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]

/-- **The filter of Phase II**: the configuration is good relative to its base. -/
def QIIG [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c' : ℝ) (π : Fin n → F)
    {t r : ℕ} (tri : Fin t → Fin 3 → Fin n) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3))
    (h₁ : ℕ → Fin 3 → F) (i : Fin r) (y : Fin 2 → F) : Prop :=
  GoodRel G c' (shapeII.bSet (betaII π tri pr h₁ i) π y) (shapeII.cfgSet (betaII π tri pr h₁ i) π y)

variable [NeZero n] {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {π : Fin n → F} {t r : ℕ}
  (tri : Fin t → Fin 3 → Fin n) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3))
  (h₁ : ℕ → Fin 3 → F)

open Classical in
/-- **The candidates of Phase II with good configurations.** -/
theorem card_candIIG_ge (hπ : Function.Injective π) {a : ℕ} {c c' : ℝ}
    (hOK : LinExtOKG G c' π a c) (hF : Fintype.card F = 2 ^ a) (hc : 0 ≤ c)
    (hd0 : 0 ≤ Pseudorandom.Keevash.density G) (hd1 : Pseudorandom.Keevash.density G ≤ 1)
    (i : ℕ) (hi : i < r)
    (hnd : ∀ D ∈ shapeII.ndSets, ∑ b ∈ D, betaII π tri pr h₁ ⟨i, hi⟩ b ≠ 0)
    (hbase : BaseGood G c' π shapeII.H (shapeII.cst (betaII π tri pr h₁ ⟨i, hi⟩))
      (baseSet shapeII.vs)) (h : ℕ → Fin 2 → F) :
    (1 - 40 * c) * (Pseudorandom.Keevash.density G ^ 30 * ((n : ℝ) / 2 ^ a) ^ 9 *
        (Fintype.card F : ℝ) ^ 2) - 3 * (Fintype.card F : ℝ) ≤
      (candII π (templateGraph G π) tri pr (QIIG G c' π tri pr h₁) h₁ i h).card := by
  classical
  set β := betaII π tri pr h₁ ⟨i, hi⟩
  have hck := shapeII_checks
  have hmo := shapeII_more
  have hcount := shapeII.card_good_geG β hπ hOK (by norm_num) hnd hck.2.1 hck.2.2.1
    hck.2.2.2.2.2.2 hmo.2.2.1 (fun j => hmo.2.2.2.1 j) (by norm_num)
    (by rw [hmo.2.2.2.2]; norm_num) (by rw [hmo.2.2.2.2]; norm_num) hbase
  rw [shapeII.newEdges_eq hmo.2.2.1, shapeII_base, shapeII_newEdges, hmo.2.2.2.2] at hcount
  have hcardB : ({0, 1, 2, 3, 4, 5} : Finset (Fin 15)).card = 6 := by decide
  rw [hcardB] at hcount
  unfold mainTerm at hcount
  have hFa : ((2 : ℝ) ^ a) = Fintype.card F := by rw [hF]; push_cast; ring
  rw [show ((2 : ℝ) ^ a) ^ 2 = (Fintype.card F : ℝ) ^ 2 by rw [hFa]] at hcount
  norm_num at hcount
  set A := univ.filter fun y : Fin 2 → F => shapeII.GoodYG β G c' π (templateGraph G π) y
  set B := ((univ : Finset (Fin 4)).filter fun o : Fin 4 => (o : ℕ) ≠ 0).biUnion fun o =>
    univ.filter fun y : Fin 2 → F => sval β y (sadd (sadd (shapeII.vx (shapeII.oct o (0, 0)))
      (shapeII.vx (shapeII.oct o (1, 0)))) (shapeII.vx (shapeII.oct o (2, 0)))) = 0
  have hsub : A ⊆ candII π (templateGraph G π) tri pr (QIIG G c' π tri pr h₁) h₁ i h ∪ B := by
    intro y hy
    by_cases h2 : ∀ o : Fin 4, (o : ℕ) ≠ 0 →
        ∑ j : Fin 3, labII π tri pr h₁ ⟨i, hi⟩ y (shapeII.oct o (j, 0)) ≠ 0
    · refine mem_union_left _ ?_
      unfold candII; rw [dif_pos hi]
      exact (@mem_filter _ _ _ _ _).2 ⟨mem_univ _, ⟨(mem_filter.1 hy).2.1, h2⟩, (mem_filter.1 hy).2.2⟩
    · push Not at h2
      obtain ⟨o, ho, hs⟩ := h2
      refine mem_union_right _ (mem_biUnion.2 ⟨o, mem_filter.2 ⟨mem_univ _, ho⟩,
        mem_filter.2 ⟨mem_univ _, ?_⟩⟩)
      rw [sval_sadd, sval_sadd, ← hs, Fin.sum_univ_three]
      rfl
  have hB : (B.card : ℝ) ≤ 3 * (Fintype.card F : ℝ) := by
    have : B.card ≤ 3 * Fintype.card F := by
      refine card_biUnion_le.trans (le_of_eq ?_)
      calc ∑ o ∈ (univ : Finset (Fin 4)).filter (fun o : Fin 4 => (o : ℕ) ≠ 0),
            (univ.filter fun y : Fin 2 → F => sval β y (sadd (sadd (shapeII.vx (shapeII.oct o (0, 0)))
              (shapeII.vx (shapeII.oct o (1, 0)))) (shapeII.vx (shapeII.oct o (2, 0)))) = 0).card
          = ∑ _o ∈ (univ : Finset (Fin 4)).filter (fun o : Fin 4 => (o : ℕ) ≠ 0), Fintype.card F ^ 1 :=
            sum_congr rfl fun o ho => card_vx_eq β (shapeII_mu.2.2 o (mem_filter.1 ho).2) 0
        _ = 3 * Fintype.card F := by
            rw [sum_const, smul_eq_mul, pow_one]
            rfl
    exact_mod_cast this
  have hc' : (A.card : ℝ) ≤ (candII π (templateGraph G π) tri pr (QIIG G c' π tri pr h₁) h₁ i h).card + B.card := by
    have := (card_le_card hsub).trans (card_union_le _ _)
    exact_mod_cast this
  set d := Pseudorandom.Keevash.density G
  set γ := (n : ℝ) / 2 ^ a
  have hX0 : 0 ≤ d ^ 30 * γ ^ 9 * (Fintype.card F : ℝ) ^ 2 := by positivity
  have hcoef : (1 - 40 * c) ≤ 1 - 11 / 10 * 36 * c := by nlinarith
  have : (1 - 40 * c) * (d ^ 30 * γ ^ 9 * (Fintype.card F : ℝ) ^ 2) ≤
      (1 - 11 / 10 * 36 * c) * (d ^ 30 * γ ^ 9 * (Fintype.card F : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right hcoef hX0
  nlinarith

end Comp

end KeevashRAC
