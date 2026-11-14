/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.PL.Defs
public import KeevashRAC.PL.Domination

/-! # Keevash, *Counting Steiner triple systems*, §2.5: definitions for the Cover step

* `IsPairTypical G Gs c h`: the paper's `(c, h)`-typicality of the pair `(G, G*)` (§2.3):
  for all `S* ⊆ S ⊆ V(G)` with `|S| ≤ h`,
  `|⋂_{x ∈ S*} G*(x) ∩ ⋂_{x ∈ S \ S*} G(x)| = (1 ± |S| c) d(G*)^{|S*|} d(G)^{|S| - |S*|} n`.
  `IsTypicalH G c h := IsPairTypical G G c h` is the `(c, h)`-typicality of a single graph.
  (`CoverSanity.lean` relates `(c, 2)`-typicality to `Pseudorandom.Keevash.IsTypical`.)
* `IsEdgeOrdering L ends`: `ends : Fin t → Fin n × Fin n` lists the edges `e₁, …, e_t` of `L`,
  each exactly once (the arbitrary ordering of the algorithm).
* The random greedy algorithm.  The random input is `ω : Fin t → Equiv.Perm (Fin n)`, one
  uniformly random permutation (a uniformly random ordering of the vertices) per step, with
  the uniform product distribution `unifPerm`.  At step `k`, with `U` the set of `G*`-edges
  used so far, the available apexes are the common `G*`-neighbours `z` of the ends of `e_k`
  with both edges to `z` unused (`available`), and the algorithm takes the first available
  apex in the random order `ω k` (`pickFirst`), which is a uniformly random available apex
  (`CoverUniform.lean`).  `usedAfter k ω` is the set of `G*`-edges used after `k` steps
  (`none` if the algorithm has aborted), `apex k ω` the apex chosen at step `k`, and
  `coverTriangles ω` the family `M^c` of chosen triangles.
* `coveredPart Gs M`: the graph `S = G* ∩ ⋃ M`.
-/

@[expose] public section

namespace Keevash

namespace CoverStep

open Finset Pseudorandom Pseudorandom.Keevash

variable {n : ℕ}

/-- The paper's `(c, h)`-typicality of the pair `(G, G*)`. -/
def IsPairTypical (G Gs : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel Gs.Adj]
    (c : ℝ) (h : ℕ) : Prop :=
  ∀ S Ss : Finset (Fin n), Ss ⊆ S → S.card ≤ h →
    |((univ.filter fun y => (∀ x ∈ Ss, Gs.Adj x y) ∧ ∀ x ∈ S \ Ss, G.Adj x y).card : ℝ) -
        density Gs ^ Ss.card * density G ^ (S.card - Ss.card) * n| ≤
      S.card * c * (density Gs ^ Ss.card * density G ^ (S.card - Ss.card) * n)

/-- The paper's `(c, h)`-typicality of a single graph `G`, i.e. of the pair `(G, G)`. -/
def IsTypicalH (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ) (h : ℕ) : Prop :=
  IsPairTypical G G c h

/-- `ends` lists the edges of `L`, each exactly once. -/
structure IsEdgeOrdering (L : SimpleGraph (Fin n)) {t : ℕ} (ends : Fin t → Fin n × Fin n) :
    Prop where
  adj : ∀ i, L.Adj (ends i).1 (ends i).2
  inj : ∀ i j, s((ends i).1, (ends i).2) = s((ends j).1, (ends j).2) → i = j
  surj : ∀ x y, L.Adj x y → ∃ i, s(x, y) = s((ends i).1, (ends i).2)

/-- The graph `S = G* ∩ ⋃ M` of edges of `G*` lying in some member of `M`. -/
def coveredPart (Gs : SimpleGraph (Fin n)) (M : Finset (Finset (Fin n))) :
    SimpleGraph (Fin n) where
  Adj x y := Gs.Adj x y ∧ ∃ T ∈ M, x ∈ T ∧ y ∈ T
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hT => ⟨hT.1, hT.2.2, hT.2.1⟩⟩⟩
  loopless := ⟨fun x h => Gs.loopless.irrefl x h.1⟩

instance (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] (M : Finset (Finset (Fin n))) :
    DecidableRel (coveredPart Gs M).Adj := fun x y =>
  decidable_of_iff (Gs.Adj x y ∧ ∃ T ∈ M, x ∈ T ∧ y ∈ T) Iff.rfl

variable (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj]

/-- The candidate apexes for the edge `p = (u, v)`: the common `G*`-neighbours of `u` and `v`,
i.e. the triangles consisting of `uv` and two edges of `G*`. -/
def candidates (p : Fin n × Fin n) : Finset (Fin n) :=
  univ.filter fun z => Gs.Adj p.1 z ∧ Gs.Adj p.2 z

/-- The two `G*`-edges of the triangle on `p` with apex `z`. -/
def newEdges (p : Fin n × Fin n) (z : Fin n) : Finset (Sym2 (Fin n)) :=
  {s(p.1, z), s(p.2, z)}

/-- The available apexes for `p` when the `G*`-edges in `U` are already used. -/
def available (U : Finset (Sym2 (Fin n))) (p : Fin n × Fin n) : Finset (Fin n) :=
  (candidates Gs p).filter fun z => s(p.1, z) ∉ U ∧ s(p.2, z) ∉ U

/-- The first element of `A` in the random order `σ` (the `a ∈ A` minimising `σ a`), or `none`
if `A` is empty. -/
def pickFirst (A : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : Option (Fin n) :=
  if h : A.Nonempty then some (σ.symm ((A.map σ.toEmbedding).min' (h.map))) else none

variable {t : ℕ} (ends : Fin t → Fin n × Fin n)

/-- The set of `G*`-edges used by the first `k` triangles, or `none` if the algorithm aborted
during the first `k` steps. -/
def usedAfter : ℕ → (Fin t → Equiv.Perm (Fin n)) → Option (Finset (Sym2 (Fin n)))
  | 0, _ => some ∅
  | k + 1, ω =>
    if h : k < t then
      (usedAfter k ω).bind fun U =>
        (pickFirst (available Gs U (ends ⟨k, h⟩)) (ω ⟨k, h⟩)).map fun z =>
          U ∪ newEdges (ends ⟨k, h⟩) z
    else usedAfter k ω

/-- The apex chosen at step `k` (`none` if the algorithm aborts at or before step `k`). -/
def apex (k : Fin t) (ω : Fin t → Equiv.Perm (Fin n)) : Option (Fin n) :=
  (usedAfter Gs ends k ω).bind fun U => pickFirst (available Gs U (ends k)) (ω k)

/-- The triangle `T_k` chosen at step `k`. -/
def triangleAt (k : Fin t) (ω : Fin t → Equiv.Perm (Fin n)) : Option (Finset (Fin n)) :=
  (apex Gs ends k ω).map fun z => {(ends k).1, (ends k).2, z}

/-- The family `M^c = {T_k}` of chosen triangles. -/
def coverTriangles (ω : Fin t → Equiv.Perm (Fin n)) : Finset (Finset (Fin n)) :=
  univ.biUnion fun k => (triangleAt Gs ends k ω).toFinset

/-- The algorithm aborts. -/
def Aborts (ω : Fin t → Equiv.Perm (Fin n)) : Prop := usedAfter Gs ends t ω = none

/-- The uniform distribution on permutations, at every step. -/
noncomputable def unifPerm (t n : ℕ) : Fin t → Equiv.Perm (Fin n) → ℝ :=
  fun _ _ => 1 / (Nat.factorial n : ℝ)

/-- The number of neighbours of `x` along edges in `U`. -/
def degIn (U : Finset (Sym2 (Fin n))) (x : Fin n) : ℕ :=
  (univ.filter fun w => s(x, w) ∈ U).card

end CoverStep

end Keevash
