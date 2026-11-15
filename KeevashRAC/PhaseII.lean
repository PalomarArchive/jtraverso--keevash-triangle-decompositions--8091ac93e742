/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.PhaseIRun

/-!
# Phase II of the Completion step

Pair `i` of the pairing has a positive shallow triangle `abc` (step `k₀ = (pr i).1.1`, apex
`c = Y k₀ j₀`) and a negative one `abc'` (step `k₁ = (pr i).2.1`, apex `c' = Y k₁ j₁`). Given the
labels `h₁` chosen in Phase I, step `i` of Phase II chooses `y ∈ F²`, the labels of the new
vertices `z₁, z₂` of `O_{ff'}`. The base labels are `a, b, c, c'` (`betaII`).

The greedy run is as in Phase I, with the new edges of Phase I added to the forbidden labels.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset

namespace Comp

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]

section Data

variable [NeZero n] (π : Fin n → F) (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] {t r : ℕ}
  (tri : Fin t → Fin 3 → Fin n) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3))
  (QII : Fin r → (Fin 2 → F) → Prop)
  (h₁ : ℕ → Fin 3 → F) (old pre : Finset (Sym2 F))

/-- The base labels `a, b, c, c'` of pair `i`. -/
def betaII (i : Fin r) : Fin 4 → F :=
  ![π (tri (pr i).1.1 ((pr i).1.2 + 1)), π (tri (pr i).1.1 ((pr i).1.2 + 2)),
    h₁ (pr i).1.1 (pr i).1.2, h₁ (pr i).2.1 (pr i).2.2]

/-- The label of vertex `v` of pair `i`. -/
def labII (i : Fin r) (y : Fin 2 → F) (v : Fin 15) : F := sval (betaII π tri pr h₁ i) y (shapeII.vx v)

/-- The label pairs of the new edges of pair `i`. -/
def newLabII (i : Fin r) (y : Fin 2 → F) : Finset (Sym2 F) :=
  shapeII.toL.labs (betaII π tri pr h₁ i) y

/-- The `O_{ff'}` part of the Phase II shape: new edges inside `{a, b, c, c', z₁, z₂}`. -/
def oLII : LShape 4 2 15 :=
  ⟨shapeII.vx, shapeII.newE.filter fun p => p.1 ∈ ({0, 1, 2, 3, 6, 7} : Finset (Fin 15)) ∧
    p.2 ∈ ({0, 1, 2, 3, 6, 7} : Finset (Fin 15))⟩

/-- The label pairs of the new edges of `O_{ff'}`. -/
def oLabII (i : Fin r) (y : Fin 2 → F) : Finset (Sym2 F) :=
  oLII.labs (betaII π tri pr h₁ i) y

/-- The candidates of pair `i`: good labels, and the three triangles that end with negative sign
are not template triangles. -/
def GoodII (i : Fin r) (y : Fin 2 → F) : Prop :=
  shapeII.GoodY (betaII π tri pr h₁ i) π Gs y ∧
    ∀ o : Fin 4, (o : ℕ) ≠ 0 → ∑ j : Fin 3, labII π tri pr h₁ i y (shapeII.oct o (j, 0)) ≠ 0

/-- A candidate of step `i`: a good value satisfying the extra filter `QII`. -/
def CandIIP (i : Fin r) (y : Fin 2 → F) : Prop := GoodII π Gs tri pr h₁ i y ∧ QII i y

open Classical in
/-- The candidates of step `i`. -/
noncomputable def candII (i : ℕ) (_h : ℕ → Fin 2 → F) : Finset (Fin 2 → F) :=
  if hi : i < r then univ.filter (CandIIP π Gs tri pr QII h₁ ⟨i, hi⟩) else ∅

/-- The new edges chosen before step `i` (with the edges `pre` of Phase I). -/
def prevII (i : ℕ) (h : ℕ → Fin 2 → F) : Finset (Sym2 F) :=
  pre ∪ (range i).biUnion fun i' => if hi' : i' < r then newLabII π tri pr h₁ ⟨i', hi'⟩ (h i')
    else ∅

open Classical in
/-- The available candidates. -/
noncomputable def availII (i : ℕ) (h : ℕ → Fin 2 → F) : Finset (Fin 2 → F) :=
  if hi : i < r then (candII π Gs tri pr QII h₁ i h).filter fun y =>
      Disjoint (newLabII π tri pr h₁ ⟨i, hi⟩ y) (prevII π tri pr h₁ pre i h) ∧
        Disjoint (oLabII π tri pr h₁ ⟨i, hi⟩ y) old
  else ∅

/-- The hits. -/
def hitII (i : ℕ) (_h : ℕ → Fin 2 → F) (w : TestW F) (y : Fin 2 → F) : ℝ :=
  if hi : i < r then
    match w with
    | Sum.inl u => (shapeII.toL.hitV (betaII π tri pr h₁ ⟨i, hi⟩) y u : ℝ)
    | Sum.inr (Sum.inl s) => (shapeII.toL.hitL (betaII π tri pr h₁ ⟨i, hi⟩) y s : ℝ)
    | Sum.inr (Sum.inr v) => (shapeII.hitT (betaII π tri pr h₁ ⟨i, hi⟩) y v : ℝ)
  else 0

end Data

end Comp

end KeevashRAC
