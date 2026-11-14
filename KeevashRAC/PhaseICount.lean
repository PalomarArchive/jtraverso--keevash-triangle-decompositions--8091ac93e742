/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.PhaseIRun
public import KeevashRAC.LinExt

/-!
# Phase I: the number of candidates

From Lemma 4.2 (`LinExtOK`), every step of Phase I has at least
`(1 - 40 c) d(G)^36 γ^12 |F|^3 - 19 |F|^2` candidates (`card_candI_ge`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset Keevash.Completion

namespace Comp

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]

theorem shI_low (s : ℤ) (j : Fin 3) : (shI s).vx (j.castLE (by norm_num)) = ({j}, ∅) ∧
    (shI s).vx (3 + (j.castLE (by norm_num) : Fin 15)) = (∅, {j}) := by
  unfold shI; split_ifs
  · exact shapeIP_low j
  · exact shapeIN_low j

theorem shI_checks (s : ℤ) : (shI s).OctLabels ∧ (shI s).TrisOK ∧ (shI s).TrisCover ∧
    (shI s).VxInj ∧ (shI s).BaseOK ∧ (shI s).NewNonconst ∧ (shI s).DegLe16 := by
  unfold shI; split_ifs
  · exact shapeIP_checks
  · exact shapeIN_checks

theorem shI_more (s : ℤ) : (shI s).OctInH ∧ (shI s).OctDisj ∧ (shI s).Ordered ∧ (shI s).Rank ∧
    ((shI s).hE.card = 36 ∨ (shI s).hE.card = 30) := by
  unfold shI; split_ifs
  · exact ⟨shapeIP_more.1, shapeIP_more.2.1, shapeIP_more.2.2.1, shapeIP_more.2.2.2.1,
      Or.inl shapeIP_more.2.2.2.2⟩
  · exact ⟨shapeIN_more.1, shapeIN_more.2.1, shapeIN_more.2.2.1, shapeIN_more.2.2.2.1,
      Or.inr shapeIN_more.2.2.2.2⟩

theorem shapeIP_nd : ∀ D ∈ shapeIP.ndSets, D.card = 1 ∨ D.card = 2 := by decide +kernel
theorem shapeIN_nd : ∀ D ∈ shapeIN.ndSets, D.card = 1 ∨ D.card = 2 := by decide +kernel

theorem shI_nd (s : ℤ) : ∀ D ∈ (shI s).ndSets, D.card = 1 ∨ D.card = 2 := by
  unfold shI; split_ifs
  · exact shapeIP_nd
  · exact shapeIN_nd

theorem shapeIP_base : baseSet (CShape.vs shapeIP) = {0, 1, 2} := by decide +kernel
theorem shapeIN_base : baseSet (CShape.vs shapeIN) = {0, 1, 2} := by decide +kernel

theorem shI_base (s : ℤ) : baseSet (CShape.vs (shI s)) = {0, 1, 2} := by
  unfold shI; split_ifs
  · exact shapeIP_base
  · exact shapeIN_base

theorem shapeIP_newEdges : (shapeIP.hE.filter fun p =>
    ¬ (p.1 ∈ ({0, 1, 2} : Finset (Fin 15)) ∧ p.2 ∈ ({0, 1, 2} : Finset (Fin 15)))).card = 36 := by
  decide +kernel
theorem shapeIN_newEdges : (shapeIN.hE.filter fun p =>
    ¬ (p.1 ∈ ({0, 1, 2} : Finset (Fin 15)) ∧ p.2 ∈ ({0, 1, 2} : Finset (Fin 15)))).card = 30 := by
  decide +kernel

theorem shapeIP_noBaseEdge : ∀ p ∈ shapeIP.hE,
    ¬ (p.1 ∈ ({0, 1, 2} : Finset (Fin 15)) ∧ p.2 ∈ ({0, 1, 2} : Finset (Fin 15))) := by
  decide +kernel
theorem shapeIN_noBaseEdge : ∀ p ∈ shapeIN.hE,
    ¬ (p.1 ∈ ({0, 1, 2} : Finset (Fin 15)) ∧ p.2 ∈ ({0, 1, 2} : Finset (Fin 15))) := by
  decide +kernel

theorem shI_noBaseEdge (s : ℤ) : ∀ p ∈ (shI s).hE,
    ¬ (p.1 ∈ ({0, 1, 2} : Finset (Fin 15)) ∧ p.2 ∈ ({0, 1, 2} : Finset (Fin 15))) := by
  unfold shI; split_ifs
  · exact shapeIP_noBaseEdge
  · exact shapeIN_noBaseEdge

/-- The member triangles other than `f` have nonconstant label sums. -/
theorem shapeIP_memSum : ∀ x : Fin 3 → Fin 2, x ≠ 0 →
    (sadd (sadd (shapeIP.vx (memI x 0)) (shapeIP.vx (memI x 1))) (shapeIP.vx (memI x 2))).2.Nonempty := by
  decide +kernel
theorem shapeIN_memSum : ∀ x : Fin 3 → Fin 2, x ≠ 0 →
    (sadd (sadd (shapeIN.vx (memI x 0)) (shapeIN.vx (memI x 1))) (shapeIN.vx (memI x 2))).2.Nonempty := by
  decide +kernel

theorem shI_memSum (s : ℤ) : ∀ x : Fin 3 → Fin 2, x ≠ 0 →
    (sadd (sadd ((shI s).vx (memI x 0)) ((shI s).vx (memI x 1))) ((shI s).vx (memI x 2))).2.Nonempty := by
  unfold shI; split_ifs
  · exact shapeIP_memSum
  · exact shapeIN_memSum

end Comp

end KeevashRAC
