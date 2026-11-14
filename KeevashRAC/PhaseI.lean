/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.ShapeCount
public import KeevashRAC.Greedy

/-!
# Phase I of the Completion step: the candidates

The data of Phase I: a signed listing `tri, sg` of the triangles of `Φ = M^c + M^i - M^o` and a
pairing `pr` (as in `Keevash.Octa`), the labelling `π : V(G) → F` and the template graph `G*`.
Step `k` chooses `y ∈ F³`, the labels of the new vertices `z₀, z₁, z₂` of `O_f`, `f = tri k`.

* `labI k y v`: the label of vertex `v` of the configuration;
* `GoodI`: the labels are labels of vertices, pairwise distinct, every edge of `H` is an edge of
  `G*`, the seven triangles of `O_f` other than `f` are not template triangles, and the
  cross-step conditions that make the base of Phase II nondegenerate;
* `newLabI k y`: the label pairs of the new edges; `oLabI k y`: those of the edges of `O_f`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset

namespace Comp

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]

/-- The shape of a Phase I step with sign `s`. -/
def shI (s : ℤ) : CShape 3 3 15 := if s = 1 then shapeIP else shapeIN

/-- The members of `O_f` other than `f`, as triples of vertex indices (one in each part). -/
abbrev memI (x : Fin 3 → Fin 2) : Fin 3 → Fin 15 := memI' x

section Data

variable (π : Fin n → F) (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] {t r : ℕ}
  (tri : Fin t → Fin 3 → Fin n) (sg : Fin t → ℤ) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3))

/-- The base labels of step `k`. -/
def betaI (k : Fin t) : Fin 3 → F := fun j => π (tri k j)

/-- The label of vertex `v` of step `k` for the variables `y`. -/
def labI (k : Fin t) (y : Fin 3 → F) (v : Fin 15) : F := sval (betaI π tri k) y ((shI (sg k)).vx v)

/-- The label pairs of the new edges of step `k`. -/
def newLabI (k : Fin t) (y : Fin 3 → F) : Finset (Sym2 F) :=
  (shI (sg k)).newE.image fun p => s(labI π tri sg k y p.1, labI π tri sg k y p.2)

/-- The label pairs of the new edges of `O_f` (indices `< 6`). -/
def oLabI (k : Fin t) (y : Fin 3 → F) : Finset (Sym2 F) :=
  ((shI (sg k)).newE.filter fun p => p.1 < 6 ∧ p.2 < 6).image
    fun p => s(labI π tri sg k y p.1, labI π tri sg k y p.2)

/-- The values forbidden for `y j` at step `k` given the earlier choices `h`: for a pair `i` whose
two shallow triangles `abc` (positive) and `abc'` (negative) come from step `k` (vertex `j`) and an
earlier step, `a + c + c'` and `b + c + c'` must be nonzero. -/
def forbVals (k : Fin t) (h : ℕ → Fin 3 → F) (j : Fin 3) : Finset F :=
  ((univ.filter fun i : Fin r => (pr i).1 = (k, j) ∧ ((pr i).2.1 : ℕ) < k).biUnion fun i =>
    {π (tri k (j + 1)) + h (pr i).2.1 (pr i).2.2, π (tri k (j + 2)) + h (pr i).2.1 (pr i).2.2}) ∪
  ((univ.filter fun i : Fin r => (pr i).2 = (k, j) ∧ ((pr i).1.1 : ℕ) < k).biUnion fun i =>
    {π (tri k (j + 1)) + h (pr i).1.1 (pr i).1.2, π (tri k (j + 2)) + h (pr i).1.1 (pr i).1.2})

/-- The cross-step conditions. -/
def CrossOK (k : Fin t) (h : ℕ → Fin 3 → F) (y : Fin 3 → F) : Prop :=
  ∀ j, y j ∉ forbVals π tri pr k h j

/-- The candidates of step `k`. -/
def GoodI [NeZero n] (k : Fin t) (h : ℕ → Fin 3 → F) (y : Fin 3 → F) : Prop :=
  (shI (sg k)).GoodY (betaI π tri k) π Gs y ∧
    (∀ x : Fin 3 → Fin 2, x ≠ 0 → ∑ i, labI π tri sg k y (memI x i) ≠ 0) ∧
    CrossOK π tri pr k h y

end Data

end Comp

end KeevashRAC
