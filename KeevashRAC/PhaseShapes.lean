/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.ShapeExcl

/-!
# The configurations of the Completion step

The extended configurations of the two phases of the Octahedral Elimination Algorithm of the
Completion step (Keevash, *Counting designs*, §4.4), as linear shapes.

* **Phase I, positive triangle** `f = a₀a₁a₂` (`shapeIP`): the octahedron `O_f` with new vertices
  `z₀, z₁, z₂` (variables) and the associated octahedra of the three far triangles
  `a_j z_{j+1} z_{j+2}` that end with negative sign; `15` vertices, `36` new edges.
* **Phase I, negative triangle** (`shapeIN`): `O_f`, the associated octahedron of `z₀z₁z₂` and the
  template triangles `a_j z_l (a_j + z_l)` on the six edges between `f` and the new vertices
  (reserved for Phase II); `15` vertices, `30` new edges.
* **Phase II** (`shapeII`): for the pair `abc, abc'`, the octahedron `O_{ff'}` with new vertices
  `z₁, z₂` and the associated octahedra of `az₂c'`, `z₁bc'`, `z₁z₂c`; the base contains the third
  vertices `a + c'`, `b + c'` of the template triangles reserved in Phase I. `15` vertices,
  `30` new edges.

Vertex `i` of a shape is the symbolic vertex `vx i`; `adj` is the graph `H` of the configuration,
`tris` a decomposition of `H` into template triangles (`L_x + L_y = L_z`), `octs` the associated
octahedra (as maps from the positions `Fin 3 × Fin 2`) of the triangles that end with negative
sign.

**Erratum.** In the paper the validity of `O_f` asks *all* far triangles to be octahedral with
associated octahedra sharing edges only inside `O_f`; this is impossible, since the associated
octahedra of `z₀z₁z₂` and `z₀z₁a₂` share the edges `z₀(z₀ + z₁)` and `z₁(z₀ + z₁)`. Only the
triangles that end in `M₂` (negative sign) need associated octahedra, and within one configuration
those are edge-disjoint.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset

/-- The positions of `K_{2,2,2}`. -/
abbrev Pos := Fin 3 × Fin 2

/-- A configuration shape. -/
structure CShape (nb g m : ℕ) where
  vx : Fin m → SVtx nb g
  /-- the octahedra: `oct o` maps the positions of `K_{2,2,2}` to vertices. -/
  nOct : ℕ
  oct : Fin nOct → Pos → Fin m
  /-- the extra edges (besides the octahedra). -/
  extra : Finset (Fin m × Fin m)
  /-- the vertices whose value is constant (the base). -/
  isBase : Fin m → Bool
  /-- the edges inside the base that belong to the graph `H` of Lemma 4.2. -/
  hb : Finset (Fin m × Fin m)
  /-- template triangles besides those of the associated octahedra. -/
  etris : Finset (Fin m × Fin m × Fin m)

namespace CShape

variable {nb g m : ℕ} (σ : CShape nb g m)

/-- Adjacency of the configuration graph `H`. -/
def adjB (u v : Fin m) : Bool :=
  u ≠ v && (decide ((u, v) ∈ σ.extra ∨ (v, u) ∈ σ.extra) ||
    (List.finRange σ.nOct).any fun o =>
      (List.finRange 3).any fun i => (List.finRange 2).any fun l =>
        (List.finRange 3).any fun i' => (List.finRange 2).any fun l' =>
          i ≠ i' && σ.oct o (i, l) = u && σ.oct o (i', l') = v)

/-- The new edges: edges of `H` not inside the base, as ordered pairs `u < v`. -/
def newE : Finset (Fin m × Fin m) :=
  univ.filter fun p => p.1 < p.2 ∧ σ.adjB p.1 p.2 = true ∧ ¬ (σ.isBase p.1 ∧ σ.isBase p.2)

/-- The underlying linear shape. -/
def toL : LShape nb g m := ⟨σ.vx, σ.newE⟩

/-- The edges of the graph `H` of Lemma 4.2: the new edges and the base edges `hb`. -/
def hE : Finset (Fin m × Fin m) := σ.newE ∪ σ.hb

/-- The graph `H`. -/
def H : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ σ.hE ∨ (v, u) ∈ σ.hE)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel σ.H.Adj := fun u v =>
  decidable_of_iff (u ≠ v ∧ ((u, v) ∈ σ.hE ∨ (v, u) ∈ σ.hE)) Iff.rfl

/-- The four template triangles of an octahedron with top row `w_i = p_{i+1} + p_{i+2}`. -/
def octTris (φ : Pos → Fin m) : Finset (Fin m × Fin m × Fin m) :=
  {(φ (0, 0), φ (1, 0), φ (2, 1)), (φ (0, 0), φ (2, 0), φ (1, 1)), (φ (1, 0), φ (2, 0), φ (0, 1)),
    (φ (0, 1), φ (1, 1), φ (2, 1))}

/-- The template decomposition of `H`: the triangles of the associated octahedra (all octahedra
but the first, which is `O_f` or `O_{ff'}`) and `etris`. -/
def tris : Finset (Fin m × Fin m × Fin m) :=
  σ.etris ∪ (univ.filter fun o : Fin σ.nOct => (o : ℕ) ≠ 0).biUnion fun o => octTris (σ.oct o)

/-! Decidable checks. -/

/-- The associated octahedra have the octahedral labels `w_i = p_{i+1} + p_{i+2}`. -/
abbrev OctLabels : Prop :=
  ∀ o : Fin σ.nOct, (o : ℕ) ≠ 0 → ∀ i : Fin 3,
    σ.vx (σ.oct o (i, 1)) = sadd (σ.vx (σ.oct o (i + 1, 0))) (σ.vx (σ.oct o (i + 2, 0)))

/-- Every template triangle is a triangle of `H` with `L_x + L_y = L_z`. -/
abbrev TrisOK : Prop :=
  ∀ t ∈ σ.tris, σ.H.Adj t.1 t.2.1 ∧ σ.H.Adj t.1 t.2.2 ∧ σ.H.Adj t.2.1 t.2.2 ∧
    sadd (σ.vx t.1) (σ.vx t.2.1) = σ.vx t.2.2

/-- Every edge of `H` lies in exactly one template triangle. -/
abbrev TrisCover : Prop :=
  ∀ u v : Fin m, σ.H.Adj u v →
    (σ.tris.filter fun t => (u = t.1 ∨ u = t.2.1 ∨ u = t.2.2) ∧
      (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2)).card = 1

/-- The symbolic vertices are distinct. -/
abbrev VxInj : Prop := Function.Injective σ.vx

/-- The base vertices are exactly those without variables. -/
abbrev BaseOK : Prop := ∀ i, σ.isBase i = true ↔ (σ.vx i).2 = ∅

/-- Every new edge has a nonconstant end. -/
abbrev NewNonconst : Prop := ∀ p ∈ σ.newE, (σ.vx p.1).2.Nonempty ∨ (σ.vx p.2).2.Nonempty

/-- Degeneracy: every vertex has degree at most `16` in `H`. -/
abbrev DegLe16 : Prop := ∀ v : Fin m, (univ.filter fun u => σ.H.Adj u v).card ≤ 16

end CShape

/-! ### Phase I, positive triangle -/

/-- Vertices: `a_j` (`j`), `z_j` (`3 + j`), and for the far triangle `a_j z_{j+1} z_{j+2}` the
vertices `z_{j+1} + z_{j+2}` (`6 + 3j`), `a_j + z_{j+2}` (`7 + 3j`), `a_j + z_{j+1}` (`8 + 3j`). -/
def vxIP : Fin 15 → SVtx 3 3 :=
  ![({0}, ∅), ({1}, ∅), ({2}, ∅), (∅, {0}), (∅, {1}), (∅, {2}),
    (∅, {1, 2}), ({0}, {2}), ({0}, {1}),
    (∅, {2, 0}), ({1}, {0}), ({1}, {2}),
    (∅, {0, 1}), ({2}, {1}), ({2}, {0})]

/-- The octahedron with bottom row `p` and top row `w`. -/
def mkOct {m : ℕ} (p w : Fin 3 → Fin m) : Pos → Fin m := fun q => if q.2 = 0 then p q.1 else w q.1

/-- The octahedron `O_f` (`o = 0`) and the associated octahedra of the far triangles
`a₀z₁z₂`, `z₀a₁z₂`, `z₀z₁a₂` (`o = 1, 2, 3`), each with bottom row the triangle (one vertex in
each part) and top row `w_i = p_{i+1} + p_{i+2}`. -/
def octIP : Fin 4 → Pos → Fin 15 :=
  ![mkOct ![0, 1, 2] ![3, 4, 5], mkOct ![0, 4, 5] ![6, 7, 8], mkOct ![3, 1, 5] ![11, 9, 10],
    mkOct ![3, 4, 2] ![13, 14, 12]]

/-- Phase I, positive triangle. -/
def shapeIP : CShape 3 3 15 where
  vx := vxIP
  nOct := 4
  oct := octIP
  extra := ∅
  isBase := fun i => decide (i < 3)
  hb := ∅
  etris := ∅

/-! ### Phase I, negative triangle -/

/-- Vertices: `a_j` (`j`), `z_j` (`3 + j`), `z_{p+1} + z_{p+2}` (`6 + p`), and `a_j + z_{j+1}`
(`9 + 2j`), `a_j + z_{j+2}` (`10 + 2j`). -/
def vxIN : Fin 15 → SVtx 3 3 :=
  ![({0}, ∅), ({1}, ∅), ({2}, ∅), (∅, {0}), (∅, {1}), (∅, {2}),
    (∅, {1, 2}), (∅, {2, 0}), (∅, {0, 1}),
    ({0}, {1}), ({0}, {2}), ({1}, {2}), ({1}, {0}), ({2}, {0}), ({2}, {1})]

/-- `O_f` and the associated octahedron of `z₀z₁z₂`. -/
def octIN : Fin 2 → Pos → Fin 15 :=
  ![mkOct ![0, 1, 2] ![3, 4, 5], mkOct ![3, 4, 5] ![6, 7, 8]]

/-- The reserved template triangles `a_j z_l (a_j + z_l)`, as edges. -/
def extraIN : Finset (Fin 15 × Fin 15) :=
  {(0, 9), (4, 9), (0, 10), (5, 10), (1, 11), (5, 11), (1, 12), (3, 12), (2, 13), (3, 13),
    (2, 14), (4, 14)}

/-- Phase I, negative triangle. -/
def shapeIN : CShape 3 3 15 where
  vx := vxIN
  nOct := 2
  oct := octIN
  extra := extraIN
  isBase := fun i => decide (i < 3)
  hb := ∅
  etris := {(0, 4, 9), (0, 5, 10), (1, 5, 11), (1, 3, 12), (2, 3, 13), (2, 4, 14)}

/-! ### Phase II -/

/-- Vertices: `a, b, c, c'` (`0, 1, 2, 3`), `a + c'` (`4`), `b + c'` (`5`), `z₁, z₂` (`6, 7`),
`z₂ + c'` (`8`), `a + z₂` (`9`), `z₁ + c'` (`10`), `z₁ + b` (`11`), `z₂ + c` (`12`), `z₁ + c`
(`13`), `z₁ + z₂` (`14`). -/
def vxII : Fin 15 → SVtx 4 2 :=
  ![({0}, ∅), ({1}, ∅), ({2}, ∅), ({3}, ∅), ({0, 3}, ∅), ({1, 3}, ∅), (∅, {0}), (∅, {1}),
    ({3}, {1}), ({0}, {1}), ({3}, {0}), ({1}, {0}), ({2}, {1}), ({2}, {0}), (∅, {0, 1})]

/-- `O_{ff'}` (bottom row `a, b, c`, top row `z₁, z₂, c'`) and the associated octahedra of
`a z₂ c'`, `z₁ b c'`, `z₁ z₂ c`. -/
def octII : Fin 4 → Pos → Fin 15 :=
  ![mkOct ![0, 1, 2] ![6, 7, 3], mkOct ![0, 7, 3] ![8, 4, 9], mkOct ![6, 1, 3] ![5, 10, 11],
    mkOct ![6, 7, 2] ![12, 13, 14]]

/-- Phase II. -/
def shapeII : CShape 4 2 15 where
  vx := vxII
  nOct := 4
  oct := octII
  extra := ∅
  isBase := fun i => decide (i < 6)
  hb := {(0, 3), (0, 4), (3, 4), (1, 3), (1, 5), (3, 5)}
  etris := ∅

/-! ### Checks -/

theorem shapeIP_card_newE : shapeIP.newE.card = 36 := by decide +kernel
theorem shapeIN_card_newE : shapeIN.newE.card = 30 := by decide +kernel
theorem shapeII_card_newE : shapeII.newE.card = 30 := by decide +kernel

theorem shapeIP_checks : shapeIP.OctLabels ∧ shapeIP.TrisOK ∧ shapeIP.TrisCover ∧ shapeIP.VxInj ∧
    shapeIP.BaseOK ∧ shapeIP.NewNonconst ∧ shapeIP.DegLe16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem shapeIN_checks : shapeIN.OctLabels ∧ shapeIN.TrisOK ∧ shapeIN.TrisCover ∧ shapeIN.VxInj ∧
    shapeIN.BaseOK ∧ shapeIN.NewNonconst ∧ shapeIN.DegLe16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem shapeII_checks : shapeII.OctLabels ∧ shapeII.TrisOK ∧ shapeII.TrisCover ∧
    shapeII.VxInj ∧ shapeII.BaseOK ∧ shapeII.NewNonconst ∧ shapeII.DegLe16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

namespace CShape

variable {nb g m : ℕ} (σ : CShape nb g m)

/-- The associated octahedra lie in `H`. -/
abbrev OctInH : Prop :=
  ∀ o : Fin σ.nOct, (o : ℕ) ≠ 0 → ∀ p q : Pos, p.1 ≠ q.1 → σ.H.Adj (σ.oct o p) (σ.oct o q)

/-- Distinct associated octahedra share no edge. -/
abbrev OctDisj : Prop :=
  ∀ o o' : Fin σ.nOct, (o : ℕ) ≠ 0 → (o' : ℕ) ≠ 0 → o ≠ o' → ∀ p q p' q' : Pos, p.1 ≠ q.1 →
    p'.1 ≠ q'.1 → s(σ.oct o p, σ.oct o q) ≠ s(σ.oct o' p', σ.oct o' q')

/-- Every element of `hE` is ordered. -/
abbrev Ordered : Prop := ∀ p ∈ σ.hE, p.1 < p.2

/-- Every variable is alone in the variables of some vertex. -/
abbrev Rank : Prop := ∀ i : Fin g, ∃ v, (σ.vx v).2 = {i}

end CShape

theorem shapeIP_more : shapeIP.OctInH ∧ shapeIP.OctDisj ∧ shapeIP.Ordered ∧ shapeIP.Rank ∧
    shapeIP.hE.card = 36 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem shapeIN_more : shapeIN.OctInH ∧ shapeIN.OctDisj ∧ shapeIN.Ordered ∧ shapeIN.Rank ∧
    shapeIN.hE.card = 30 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem shapeII_more : shapeII.OctInH ∧ shapeII.OctDisj ∧ shapeII.Ordered ∧ shapeII.Rank ∧
    shapeII.hE.card = 36 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The new edges of `O_f` (indices `< 6`) have ends with different variables. -/
theorem shapeIP_oDistinct : ∀ p ∈ shapeIP.newE, p.1 < 6 → p.2 < 6 →
    (shapeIP.vx p.1).2 ≠ (shapeIP.vx p.2).2 := by decide +kernel

theorem shapeIN_oDistinct : ∀ p ∈ shapeIN.newE, p.1 < 6 → p.2 < 6 →
    (shapeIN.vx p.1).2 ≠ (shapeIN.vx p.2).2 := by decide +kernel

theorem shapeIP_oCard : (shapeIP.newE.filter fun p => p.1 < 6 ∧ p.2 < 6).card = 9 := by
  decide +kernel

theorem shapeIN_oCard : (shapeIN.newE.filter fun p => p.1 < 6 ∧ p.2 < 6).card = 9 := by
  decide +kernel

namespace CShape

variable {nb g m : ℕ} (σ : CShape nb g m)

/-- Constant vertices are single base vertices. -/
abbrev ConstSingle : Prop := ∀ v, (σ.vx v).2 = ∅ → ∃ j, (σ.vx v).1 = {j}

/-- New edges with constant label sum have a single base vertex as sum. -/
abbrev SumSingle : Prop :=
  ∀ p ∈ σ.newE, (sadd (σ.vx p.1) (σ.vx p.2)).2 = ∅ → ∃ j, (sadd (σ.vx p.1) (σ.vx p.2)).1 = {j}

/-- The triangles of the associated octahedra have nonconstant label sums. -/
abbrev TriNonconst : Prop :=
  ∀ o : Fin σ.nOct, (o : ℕ) ≠ 0 →
    (sadd (sadd (σ.vx (σ.oct o (0, 0))) (σ.vx (σ.oct o (1, 0)))) (σ.vx (σ.oct o (2, 0)))).2.Nonempty

end CShape

theorem shapeIP_mu : shapeIP.ConstSingle ∧ shapeIP.SumSingle ∧ shapeIP.TriNonconst := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem shapeIN_mu : shapeIN.ConstSingle ∧ shapeIN.SumSingle ∧ shapeIN.TriNonconst := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem shapeIP_low : ∀ j : Fin 3, shapeIP.vx (j.castLE (by norm_num)) = ({j}, ∅) ∧
    shapeIP.vx (3 + (j.castLE (by norm_num) : Fin 15)) = (∅, {j}) := by decide +kernel

theorem shapeIN_low : ∀ j : Fin 3, shapeIN.vx (j.castLE (by norm_num)) = ({j}, ∅) ∧
    shapeIN.vx (3 + (j.castLE (by norm_num) : Fin 15)) = (∅, {j}) := by decide +kernel

/-- The index of a position of `O_f` in the Phase I shapes. -/
def posIdx (p : Pos) : Fin 15 := if p.2 = 0 then (p.1.castLE (by norm_num)) else 3 + p.1.castLE (by norm_num)

/-- The new edges of `O_f` are new edges of the shape, inside the first six indices. -/
abbrev OEdgesI (σ : CShape 3 3 15) : Prop :=
  ∀ p q : Pos, p.1 ≠ q.1 → ¬ (p.2 = 0 ∧ q.2 = 0) →
    ((posIdx p, posIdx q) ∈ σ.newE ∨ (posIdx q, posIdx p) ∈ σ.newE) ∧ posIdx p < 6 ∧ posIdx q < 6

theorem shapeIP_oEdges : OEdgesI shapeIP := by decide +kernel
theorem shapeIN_oEdges : OEdgesI shapeIN := by decide +kernel

/-- The base sets of the constant vertices of the Phase II shape. -/
def constII : Finset (Finset (Fin 4)) := {{0}, {1}, {2}, {3}, {0, 3}, {1, 3}}

theorem shapeII_mu : (∀ v, (shapeII.vx v).2 = ∅ → (shapeII.vx v).1 ∈ constII) ∧
    (∀ p ∈ shapeII.newE, (sadd (shapeII.vx p.1) (shapeII.vx p.2)).2 = ∅ →
      (sadd (shapeII.vx p.1) (shapeII.vx p.2)).1 ∈ constII) ∧ shapeII.TriNonconst := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem shapeII_oDistinct : ∀ p ∈ shapeII.newE,
    p.1 ∈ ({0, 1, 2, 3, 6, 7} : Finset (Fin 15)) → p.2 ∈ ({0, 1, 2, 3, 6, 7} : Finset (Fin 15)) →
    (shapeII.vx p.1).2 ≠ (shapeII.vx p.2).2 := by decide +kernel

theorem shapeII_oCard : (shapeII.newE.filter fun p => p.1 ∈ ({0, 1, 2, 3, 6, 7} : Finset (Fin 15)) ∧
    p.2 ∈ ({0, 1, 2, 3, 6, 7} : Finset (Fin 15))).card = 7 := by decide +kernel

/-- The members of `O_{ff'}` as triples of vertex indices of the Phase II shape. -/
def memII (x : Fin 3 → Fin 2) : Fin 3 → Fin 15 := fun i => if x i = 0 then ![0, 1, 2] i else ![6, 7, 3] i

/-- The members of `O_f` as triples of vertex indices of the Phase I shapes. -/
def memI' (x : Fin 3 → Fin 2) : Fin 3 → Fin 15 := fun i => if x i = 0 then i.castLE (by norm_num)
  else 3 + i.castLE (by norm_num)

/-- In the positive Phase I shape, the members with two top vertices have associated octahedra. -/
theorem shapeIP_memOct : ∀ x : Fin 3 → Fin 2, x ≠ 0 → (x 0 : ℕ) + x 1 + x 2 = 2 →
    ∃ o : Fin 4, (o : ℕ) ≠ 0 ∧ ∀ i, octIP o (i, 0) = memI' x i := by decide +kernel

/-- In the negative Phase I shape, the member `z₀z₁z₂` has an associated octahedron. -/
theorem shapeIN_memOct : ∀ i : Fin 3, octIN 1 (i, 0) = memI' (fun _ => 1) i := by decide +kernel

/-- In the Phase II shape, the members with an even number of top vertices (other than `f`) have
associated octahedra. -/
theorem shapeII_memOct : ∀ x : Fin 3 → Fin 2, x ≠ 0 → (x 0 : ℕ) + x 1 + x 2 = 2 →
    ∃ o : Fin 4, (o : ℕ) ≠ 0 ∧ ∀ i, octII o (i, 0) = memII x i := by decide +kernel

/-- The index of a position of `O_{ff'}` in the Phase II shape. -/
def posIdxII (p : Pos) : Fin 15 := if p.2 = 0 then ![0, 1, 2] p.1 else ![6, 7, 3] p.1

set_option synthInstance.maxSize 1000 in
/-- The new edges of `O_{ff'}` are new edges of the Phase II shape inside `{0, 1, 2, 3, 6, 7}`. -/
theorem shapeII_oEdges : ∀ p q : Pos, p.1 ≠ q.1 → ¬ ((p.2 = 0 ∨ p.1 = 2) ∧ (q.2 = 0 ∨ q.1 = 2)) →
    ((posIdxII p, posIdxII q) ∈ shapeII.newE ∨ (posIdxII q, posIdxII p) ∈ shapeII.newE) ∧
      posIdxII p ∈ ({0, 1, 2, 3, 6, 7} : Finset (Fin 15)) ∧
      posIdxII q ∈ ({0, 1, 2, 3, 6, 7} : Finset (Fin 15)) := by decide +kernel

theorem shapeII_low : shapeII.vx 0 = ({0}, ∅) ∧ shapeII.vx 1 = ({1}, ∅) ∧
    shapeII.vx 2 = ({2}, ∅) ∧ shapeII.vx 3 = ({3}, ∅) ∧ shapeII.vx 6 = (∅, {0}) ∧
    shapeII.vx 7 = (∅, {1}) := by decide +kernel

theorem posIdxII_inj : Function.Injective posIdxII := by decide +kernel

theorem posIdx_inj : Function.Injective posIdx := by decide +kernel

end KeevashRAC
