/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.PhaseShapes

/-!
# The associated octahedra of the negative members, at the level of indices

For a member `x` of weight two of `O_f` (positive step) or of `O_{ff'}`, and for the member
`(1, 1, 1)` of `O_f` (negative step), the associated octahedron of the shape; and the reserved
edges `resIdx j` of a negative Phase I step (the edges of the template triangles on the shallow
edges at `z_j`). All checks are by `decide`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset

/-- Weight two. -/
abbrev W2 (x : Fin 3 → Fin 2) : Prop := (x 0 : ℕ) + x 1 + x 2 = 2

/-- The octahedron index of a weight-two member. -/
def idxP (x : Fin 3 → Fin 2) : Fin 4 := if x = ![0, 1, 1] then 1 else if x = ![1, 0, 1] then 2 else 3

/-- The associated octahedron of a weight-two member of `O_f`, positive step. -/
def octPI (x : Fin 3 → Fin 2) : Pos → Fin 15 := octIP (idxP x)

/-- The associated octahedron of `z₀z₁z₂`, negative step. -/
def octPN : Pos → Fin 15 := octIN 1

/-- The associated octahedron of a weight-two member of `O_{ff'}`. -/
def octPII (x : Fin 3 → Fin 2) : Pos → Fin 15 := octII (idxP x)

/-- The reserved edges of the shallow member at `z_j` of a negative step: for `l = j + 1, j + 2`,
the edges `a_l z_j`, `a_l (a_l + z_j)`, `z_j (a_l + z_j)`. -/
def resIdx (j : Fin 3) : Finset (Fin 15 × Fin 15) :=
  match j with
  | 0 => {(1, 3), (1, 12), (3, 12), (2, 3), (2, 13), (3, 13)}
  | 1 => {(2, 4), (2, 14), (4, 14), (0, 4), (0, 9), (4, 9)}
  | 2 => {(0, 5), (0, 10), (5, 10), (1, 5), (1, 11), (5, 11)}

/-- The completion vertex `a_l + z_j` of the negative shape. -/
def compIdx (l j : Fin 3) : Fin 15 :=
  if l = j + 1 then (if j = 0 then 12 else if j = 1 then 14 else 10)
  else (if j = 0 then 13 else if j = 1 then 9 else 11)

/-- The unordered index pairs of an octahedron. -/
def octPairs (φ : Pos → Fin 15) : Finset (Sym2 (Fin 15)) :=
  ((univ : Finset (Pos × Pos)).filter fun pq => pq.1.1 ≠ pq.2.1).image fun pq => s(φ pq.1, φ pq.2)

/-- The unordered index pairs of a set of ordered pairs. -/
def unord (A : Finset (Fin 15 × Fin 15)) : Finset (Sym2 (Fin 15)) := A.image fun p => s(p.1, p.2)

theorem octPI_bottom : ∀ x, W2 x → ∀ j, octPI x (j, 0) = memI' x j := by decide +kernel
theorem octPN_bottom : ∀ j, octPN (j, 0) = memI' (fun _ => 1) j := by decide +kernel
theorem octPII_bottom : ∀ x, W2 x → ∀ j, octPII x (j, 0) = memII x j := by decide +kernel

theorem octPI_labels : ∀ x, W2 x → ∀ j : Fin 3,
    vxIP (octPI x (j, 1)) = sadd (vxIP (octPI x (j + 1, 0))) (vxIP (octPI x (j + 2, 0))) := by
  decide +kernel
theorem octPN_labels : ∀ j : Fin 3,
    vxIN (octPN (j, 1)) = sadd (vxIN (octPN (j + 1, 0))) (vxIN (octPN (j + 2, 0))) := by
  decide +kernel
theorem octPII_labels : ∀ x, W2 x → ∀ j : Fin 3,
    vxII (octPII x (j, 1)) = sadd (vxII (octPII x (j + 1, 0))) (vxII (octPII x (j + 2, 0))) := by
  decide +kernel

theorem octPI_inj : ∀ x, W2 x → Function.Injective (octPI x) := by decide +kernel
theorem octPN_inj : Function.Injective octPN := by decide +kernel
theorem octPII_inj : ∀ x, W2 x → Function.Injective (octPII x) := by decide +kernel

/-- The octahedra edges are edges of `H` (in the new edges for Phase I). -/
theorem octPI_newE : ∀ x, W2 x → octPairs (octPI x) ⊆ unord shapeIP.newE := by decide +kernel
theorem octPN_newE : octPairs octPN ⊆ unord shapeIN.newE := by decide +kernel
theorem octPII_hE : ∀ x, W2 x → octPairs (octPII x) ⊆ unord shapeII.newE ∪ unord shapeII.hb := by
  decide +kernel

/-- Distinct members of one step have edge-disjoint octahedra. -/
theorem octPI_disj : ∀ x x', W2 x → W2 x' → x ≠ x' →
    Disjoint (octPairs (octPI x)) (octPairs (octPI x')) := by decide +kernel
theorem octPII_disj : ∀ x x', W2 x → W2 x' → x ≠ x' →
    Disjoint (octPairs (octPII x)) (octPairs (octPII x')) := by decide +kernel

/-- The reserved edges of a negative step: new edges, pairwise disjoint for different apices,
disjoint from the associated octahedron of `z₀z₁z₂`. -/
theorem resIdx_newE : ∀ j, unord (resIdx j) ⊆ unord shapeIN.newE := by decide +kernel
theorem resIdx_disj : ∀ j j', j ≠ j' → Disjoint (unord (resIdx j)) (unord (resIdx j')) := by
  decide +kernel
theorem resIdx_octPN : ∀ j, Disjoint (unord (resIdx j)) (octPairs octPN) := by decide +kernel

/-- The reserved edges in terms of the completion vertices. -/
theorem resIdx_eq : ∀ j l : Fin 3, l ≠ j → s(l.castLE (by norm_num), 3 + j.castLE (by norm_num)) ∈
    unord (resIdx j) ∧ s(l.castLE (by norm_num), compIdx l j) ∈ unord (resIdx j) ∧
    s(3 + j.castLE (by norm_num), compIdx l j) ∈ unord (resIdx j) := by decide +kernel

theorem compIdx_vx : ∀ j l : Fin 3, l ≠ j → vxIN (compIdx l j) = ({l}, {j}) := by decide +kernel

/-- The base edges of the Phase II shape. -/
theorem shapeII_hb : unord shapeII.hb = {s(0, 3), s(0, 4), s(3, 4), s(1, 3), s(1, 5), s(3, 5)} := by
  decide +kernel

end KeevashRAC
