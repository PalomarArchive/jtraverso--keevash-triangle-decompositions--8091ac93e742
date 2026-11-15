/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.OctahedralPick
public import KeevashRAC.RP.Octahedron
public import KeevashRAC.RP.Strategy
public import KeevashRAC.RP.CoverDefs
public import KeevashRAC.RP.TemplateDefs

/-! # Keevash, §3.2: definitions for the Octahedral Elimination Algorithm (Lemma 3.2)

## Input
* `Φ : Finset (Fin n) → ℤ`, an integer weighting of the triangles of `K_n` (Lemma 3.1), and `S` a
  graph with `∂₂ Φ = S`.
* `IsSignedListing Φ tri sg`: the signed elements of `Φ` listed in an arbitrary fixed order:
  `tri k : Fin 3 → Fin n` is an injective triple and `sg k = ±1`, and every triangle `f` occurs
  exactly `Φ⁺(f)` times with sign `+1` and `Φ⁻(f)` times with sign `-1`.
* `IsPairing tri sg S pr`: the sequence of pairs of Phase II.  After Phase I, the signed element
  `k` of `Φ` has been replaced by seven signed triangles; three of them, the *shallow* triangles
  `(k, j)` (`j : Fin 3`), contain the old edge `oppEdge (tri k) j = {tri k (j+1), tri k (j+2)}`
  and have the sign `sg k` of `k`.  A pair `pr i = ((k, j), (k', j'))` consists of a positive
  shallow triangle and a negative shallow triangle on the same old edge.  Every negative shallow
  triangle is paired, each shallow triangle at most once, and an unpaired positive shallow
  triangle lies on an edge of `S`.  (This is the paper's sequence `S` of pairs `ff'`.)

## Octahedra
Positions of `K_{2,2,2}` are `Pos = Fin 3 × Fin 2`; `emb a w` sends `(j, 0) ↦ a j` and
`(j, 1) ↦ w j`.  The *new edges* of an embedded octahedron with fixed positions `F` are the images
of the pairs of positions in different parts, not both fixed (`newEdges`).

* Phase I, step `k`: the configuration is the top row `y : Fin 3 → Fin n`; the octahedron is
  `emb (tri k) y` (so `f₀₀₀ = tri k`), fixed positions `fixed1 = {(j, 0)}`, 9 new edges; the
  algorithm adds `-sg k · Ω`.
* Phase II, pair `i = ((k, j), (k', j'))`: with `a, b` the two vertices of the old edge,
  `x = y_k j` and `x' = y_{k'} j'` the new vertices of the two shallow triangles, the octahedron has
  bottom row `(a, b, x)` and top row `(y 0, y 1, x')` (so `f₀₀₀ = abx`, `f₀₀₁ = abx'`), fixed
  positions `fixed2 = {(j, 0)} ∪ {(2, 1)}`, 7 new edges; the algorithm adds `-Ω`.  The
  configuration is encoded by `y : Fin 3 → Fin n` with `y 2 = y 0`.

## The random greedy algorithm (`run`)
There are `t + r` steps (`t` steps of Phase I, then `r` of Phase II).  The randomness is
`ω : Fin (t + r) → Perm (Fin 3 → Fin n)` with the uniform product distribution `unifP`; at step `k`
the algorithm takes the first available configuration in the random order `ω k` (`pick`), which is
uniform among the available ones (`OctahedralPick.lean`).  A configuration is *available* if the
octahedron is injective (a copy of `K_{2,2,2}`) and its new edges lie in `G*`, avoid the old edges
`oldEdges tri` (the edges of the triangles of `Φ`, i.e. of `∂₂ Φ⁺`) and all new edges of earlier
steps.  The state records the new edges `U₁` of Phase I (the graph `Γ`), `U₂` of Phase II
(the graph `Γ'`) and the top rows chosen in Phase I.  The output is
`psi ω = Φ + ∑_k ε_k Ω_k` (`ε_k = -sg k` in Phase I, `-1` in Phase II).
-/

@[expose] public section

namespace Keevash

namespace Octa

open Finset Pseudorandom Pseudorandom.Keevash Equiv

/-- Positions of `K_{2,2,2}`: part `p.1`, level `p.2`. -/
abbrev Pos := Fin 3 × Fin 2

variable {n : ℕ}

/-- Configurations: triples of vertices. -/
abbrev Cfg (n : ℕ) := Fin 3 → Fin n

/-- The vertex set `{a 0, a 1, a 2}` of a triple. -/
def triSet (a : Fin 3 → Fin n) : Finset (Fin n) := {a 0, a 1, a 2}

/-- The old edge of the shallow triangle `(k, j)`: the edge of `tri k` opposite to `tri k j`. -/
def oppEdge (a : Fin 3 → Fin n) (j : Fin 3) : Finset (Fin n) := {a (j + 1), a (j + 2)}

/-- The embedding of `K_{2,2,2}` with bottom row `a` and top row `w`. -/
def emb (a w : Fin 3 → Fin n) : Pos → Fin n := fun p => if p.2 = 0 then a p.1 else w p.1

/-- The new edges of the embedded octahedron `φ` with fixed positions `F`. -/
def newEdges (φ : Pos → Fin n) (F : Finset Pos) : Finset (Sym2 (Fin n)) :=
  ((univ : Finset (Pos × Pos)).filter
    (fun pq => pq.1.1 ≠ pq.2.1 ∧ ¬ (pq.1 ∈ F ∧ pq.2 ∈ F))).image fun pq => s(φ pq.1, φ pq.2)

/-- Fixed positions in Phase I: the bottom row (the triangle being eliminated). -/
def fixed1 : Finset Pos := univ.filter fun p => p.2 = 0

/-- Fixed positions in Phase II: the bottom row and `(2, 1)` (the two triangles of the pair). -/
def fixed2 : Finset Pos := univ.filter fun p => p.2 = 0 ∨ p.1 = 2

/-- The bottom row `(a, b, x)` of the Phase II octahedron for a pair whose positive member is the
shallow triangle `(k, j)` with `tri k = a₀`, and `x = y_k j`. -/
def base2 (a₀ : Fin 3 → Fin n) (j : Fin 3) (x : Fin n) : Fin 3 → Fin n :=
  ![a₀ (j + 1), a₀ (j + 2), x]

/-- The top row `(y 0, y 1, x')` of the Phase II octahedron. -/
def top2 (y : Cfg n) (x' : Fin n) : Fin 3 → Fin n := Function.update y 2 x'

/-- The old edges: the edges of the listed triangles (the support of `∂₂ Φ⁺`). -/
def oldEdges {t : ℕ} (tri : Fin t → Fin 3 → Fin n) : Finset (Sym2 (Fin n)) :=
  univ.filter fun e => ¬ e.IsDiag ∧ ∃ k, ∀ x ∈ e, x ∈ triSet (tri k)

/-- The number of listed triangles containing `v`. -/
def listDeg {t : ℕ} (tri : Fin t → Fin 3 → Fin n) (v : Fin n) : ℕ :=
  (univ.filter fun k => v ∈ triSet (tri k)).card

/-- The unit vector `x` with `x j = 1` and `x i = 0` otherwise. -/
def unitV (j : Fin 3) : Fin 3 → Fin 2 := fun i => if i = j then 1 else 0

/-! ### Input hypotheses -/

/-- `tri, sg` list the signed elements of `Φ`: each `f` occurs `Φ⁺(f)` times with sign `1` and
`Φ⁻(f)` times with sign `-1`. -/
structure IsSignedListing (Φ : Finset (Fin n) → ℤ) {t : ℕ} (tri : Fin t → Fin 3 → Fin n)
    (sg : Fin t → ℤ) : Prop where
  inj : ∀ k, Function.Injective (tri k)
  sign : ∀ k, sg k = 1 ∨ sg k = -1
  count_pos : ∀ f, ((univ.filter fun k => triSet (tri k) = f ∧ sg k = 1).card : ℤ) = max (Φ f) 0
  count_neg : ∀ f, ((univ.filter fun k => triSet (tri k) = f ∧ sg k = -1).card : ℤ) =
    max (-Φ f) 0

/-- The sequence of pairs of Phase II (see the module docstring). -/
structure IsPairing {t r : ℕ} (tri : Fin t → Fin 3 → Fin n) (sg : Fin t → ℤ)
    (S : SimpleGraph (Fin n)) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)) : Prop where
  pos : ∀ i, sg (pr i).1.1 = 1
  neg : ∀ i, sg (pr i).2.1 = -1
  edge : ∀ i, oppEdge (tri (pr i).1.1) (pr i).1.2 = oppEdge (tri (pr i).2.1) (pr i).2.2
  injp : Function.Injective fun i => (pr i).1
  injn : Function.Injective fun i => (pr i).2
  neg_paired : ∀ k j, sg k = -1 → ∃ i, (pr i).2 = (k, j)
  unpaired : ∀ k j, sg k = 1 → (∀ i, (pr i).1 ≠ (k, j)) → S.Adj (tri k (j + 1)) (tri k (j + 2))

/-- The positive part `Φ⁺`. -/
def posPart (Φ : Finset (Fin n) → ℤ) : Finset (Fin n) → ℤ := fun f => max (Φ f) 0

/-- Boundedness of an integer multigraph `J` (values on pairs): `∑_u J(uv) < c n` for all `v`. -/
def IsMultiBounded (J : Finset (Fin n) → ℤ) (c : ℝ) : Prop :=
  ∀ v, (((univ.erase v).sum fun u => J {u, v} : ℤ) : ℝ) < c * n

/-! ### The abstract output of the two phases -/

section Abstract

variable {t r : ℕ} (tri : Fin t → Fin 3 → Fin n) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3))
  (Y₁ : Fin t → Cfg n) (Y₂ : Fin r → Cfg n)

/-- The Phase I octahedron of step `k` (top row `Y₁ k`). -/
def E1 (k : Fin t) : Pos → Fin n := emb (tri k) (Y₁ k)

/-- The Phase II octahedron of pair `i` (configuration `Y₂ i`). -/
def E2 (i : Fin r) : Pos → Fin n :=
  emb (base2 (tri (pr i).1.1) (pr i).1.2 (Y₁ (pr i).1.1 (pr i).1.2))
    (top2 (Y₂ i) (Y₁ (pr i).2.1 (pr i).2.2))

/-- The output `Ψ = Φ - ∑_k sg_k Ω(E1 k) - ∑_i Ω(E2 i)` of the two phases. -/
def psiAbs (Φ : Finset (Fin n) → ℤ) (sg : Fin t → ℤ) : Finset (Fin n) → ℤ :=
  Φ + ∑ k, (-sg k) • octahedron (E1 tri Y₁ k) + ∑ i, (-1 : ℤ) • octahedron (E2 tri pr Y₁ Y₂ i)

/-- The validity conditions guaranteed by the algorithm when it does not abort: all octahedra are
injective; all new edges are edges of `G*`, are not old edges, and the new edges of distinct steps
are distinct. -/
structure Valid (Gs : SimpleGraph (Fin n)) : Prop where
  inj1 : ∀ k, Function.Injective (E1 tri Y₁ k)
  inj2 : ∀ i, Function.Injective (E2 tri pr Y₁ Y₂ i)
  gs1 : ∀ k, ∀ e ∈ newEdges (E1 tri Y₁ k) fixed1, e ∈ Gs.edgeSet
  gs2 : ∀ i, ∀ e ∈ newEdges (E2 tri pr Y₁ Y₂ i) fixed2, e ∈ Gs.edgeSet
  old1 : ∀ k, ∀ e ∈ newEdges (E1 tri Y₁ k) fixed1, e ∉ oldEdges tri
  old2 : ∀ i, ∀ e ∈ newEdges (E2 tri pr Y₁ Y₂ i) fixed2, e ∉ oldEdges tri
  disj11 : ∀ k k', k ≠ k' → ∀ e ∈ newEdges (E1 tri Y₁ k) fixed1,
    e ∉ newEdges (E1 tri Y₁ k') fixed1
  disj22 : ∀ i i', i ≠ i' → ∀ e ∈ newEdges (E2 tri pr Y₁ Y₂ i) fixed2,
    e ∉ newEdges (E2 tri pr Y₁ Y₂ i') fixed2
  disj12 : ∀ k i, ∀ e ∈ newEdges (E1 tri Y₁ k) fixed1, e ∉ newEdges (E2 tri pr Y₁ Y₂ i) fixed2

/-- The graph `Γ` of new edges of Phase I. -/
def gamma1 : Finset (Sym2 (Fin n)) := univ.biUnion fun k => newEdges (E1 tri Y₁ k) fixed1

/-- The graph `Γ'` of new edges of Phase II. -/
def gamma2 : Finset (Sym2 (Fin n)) := univ.biUnion fun i => newEdges (E2 tri pr Y₁ Y₂ i) fixed2

end Abstract

/-! ### The output families `M^o`, `M^i` and the conclusion of Hole -/

/-- `M^o = {f : Ψ(f) = 1}`. -/
def posTri (Ψ : Finset (Fin n) → ℤ) : Finset (Finset (Fin n)) := univ.filter fun f => Ψ f = 1

/-- `M^i = {f : Ψ(f) = -1}`. -/
def negTri (Ψ : Finset (Fin n) → ℤ) : Finset (Finset (Fin n)) := univ.filter fun f => Ψ f = -1

/-- The graph `⋃ M` of edges covered by a family of triangles. -/
def shadow (M : Finset (Finset (Fin n))) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ∃ T ∈ M, x ∈ T ∧ y ∈ T
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hT => ⟨hT.1, hT.2.2, hT.2.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (M : Finset (Finset (Fin n))) : DecidableRel (shadow M).Adj := fun x y =>
  decidable_of_iff (x ≠ y ∧ ∃ T ∈ M, x ∈ T ∧ y ∈ T) Iff.rfl

/-- The conclusion of **Hole** for `S`: `M^o`, `M^i` are families of edge-disjoint triangles of
`G*`, `⋃ M^o` is `c₃`-bounded, and `(S, ⋃ M^i)` is a partition of `⋃ M^o` (expressed with edge
multiplicities `cover`). -/
def IsHoleOutput (Gs S : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] [DecidableRel S.Adj] (c₃ : ℝ)
    (Mo Mi : Finset (Finset (Fin n))) : Prop :=
  (∀ T ∈ Mo, T ∈ Gs.cliqueFinset 3) ∧ (∀ T ∈ Mi, T ∈ Gs.cliqueFinset 3) ∧
    (∀ u v : Fin n, u ≠ v → cover Mo {u, v} ≤ 1) ∧ (∀ u v : Fin n, u ≠ v → cover Mi {u, v} ≤ 1) ∧
    (∀ u v : Fin n, u ≠ v → cover Mo {u, v} = (if S.Adj u v then 1 else 0) + cover Mi {u, v}) ∧
    IsBounded (shadow Mo) c₃

/-! ### The random greedy algorithm -/

/-- The state of the algorithm: the new edges of Phase I and of Phase II so far, and the top rows
chosen in Phase I. -/
structure St (n t : ℕ) where
  U₁ : Finset (Sym2 (Fin n))
  U₂ : Finset (Sym2 (Fin n))
  top : Fin t → Option (Cfg n)

section Algorithm

variable {t r : ℕ} (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj]
  (Q : Fin (t + r) → St n t → Cfg n → Prop)
  (tri : Fin t → Fin 3 → Fin n) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3))

/-- The initial state. -/
def initSt : St n t := ⟨∅, ∅, fun _ => none⟩

/-- The forbidden edges in state `s`: old edges and all new edges so far. -/
def forb (s : St n t) : Finset (Sym2 (Fin n)) := oldEdges tri ∪ s.U₁ ∪ s.U₂

/-- The octahedron produced at step `k` by configuration `y` (`none` in Phase II if a needed
Phase I choice is missing, which does not happen in a run). -/
def stepEmb (k : Fin (t + r)) (s : St n t) (y : Cfg n) : Option (Pos → Fin n) :=
  if hk : (k : ℕ) < t then some (emb (tri ⟨k, hk⟩) y)
  else
    have hk' : (k : ℕ) - t < r := by omega
    match s.top (pr ⟨k - t, hk'⟩).1.1, s.top (pr ⟨k - t, hk'⟩).2.1 with
    | some w, some w' =>
      some (emb (base2 (tri (pr ⟨k - t, hk'⟩).1.1) (pr ⟨k - t, hk'⟩).1.2 (w (pr ⟨k - t, hk'⟩).1.2))
        (top2 y (w' (pr ⟨k - t, hk'⟩).2.2)))
    | _, _ => none

/-- The fixed positions at step `k`. -/
def fixedAt (k : Fin (t + r)) : Finset Pos := if (k : ℕ) < t then fixed1 else fixed2

open Classical in
/-- The available configurations at step `k` in state `s` (`Q` is an extra filter on the
configurations; the algorithm of the paper is `Q = True`). -/
noncomputable def avail (k : Fin (t + r)) (s : St n t) : Finset (Cfg n) :=
  univ.filter fun y => (((k : ℕ) < t ∨ y 2 = y 0) ∧ ∃ φ, stepEmb tri pr k s y = some φ ∧
    Function.Injective φ ∧ ∀ e ∈ newEdges φ (fixedAt k), e ∈ Gs.edgeSet ∧ e ∉ forb tri s) ∧
    Q k s y

/-- The state after choosing configuration `y` at step `k`. -/
def nextSt (k : Fin (t + r)) (s : St n t) (y : Cfg n) : St n t :=
  match stepEmb tri pr k s y with
  | some φ =>
    if hk : (k : ℕ) < t then ⟨s.U₁ ∪ newEdges φ fixed1, s.U₂, Function.update s.top ⟨k, hk⟩ (some y)⟩
    else ⟨s.U₁, s.U₂ ∪ newEdges φ fixed2, s.top⟩
  | none => s

/-- The state after `k` steps (`none` if the algorithm aborted). -/
noncomputable def run : ℕ → (Fin (t + r) → Perm (Cfg n)) → Option (St n t)
  | 0, _ => some initSt
  | k + 1, ω =>
    if h : k < t + r then
      (run k ω).bind fun s => (pick (avail Gs Q tri pr ⟨k, h⟩ s) (ω ⟨k, h⟩)).map
        (nextSt tri pr ⟨k, h⟩ s)
    else run k ω

/-- The configuration chosen at step `k`. -/
noncomputable def chosen (k : Fin (t + r)) (ω : Fin (t + r) → Perm (Cfg n)) : Option (Cfg n) :=
  (run Gs Q tri pr k ω).bind fun s => pick (avail Gs Q tri pr k s) (ω k)

/-- The octahedron chosen at step `k`. -/
noncomputable def embAt (k : Fin (t + r)) (ω : Fin (t + r) → Perm (Cfg n)) :
    Option (Pos → Fin n) :=
  (run Gs Q tri pr k ω).bind fun s => (chosen Gs Q tri pr k ω).bind (stepEmb tri pr k s)

/-- The sign `ε_k` with which the octahedron of step `k` is added. -/
def eps (sg : Fin t → ℤ) (k : Fin (t + r)) : ℤ := if hk : (k : ℕ) < t then -sg ⟨k, hk⟩ else -1

/-- **The output** `Ψ = Φ + ∑_k ε_k Ω_k` of the Octahedral Elimination Algorithm. -/
noncomputable def psi (Φ : Finset (Fin n) → ℤ) (sg : Fin t → ℤ)
    (ω : Fin (t + r) → Perm (Cfg n)) : Finset (Fin n) → ℤ :=
  Φ + ∑ k, ((embAt Gs Q tri pr k ω).map fun φ => eps sg k • octahedron φ).getD 0

/-- The algorithm aborts. -/
def Aborts (ω : Fin (t + r) → Perm (Cfg n)) : Prop := run Gs Q tri pr (t + r) ω = none

/-- **Success** of the algorithm (the conclusion of Lemma 3.2): it does not abort and its output
`Ψ` satisfies `∂₂ Ψ = S`, `Ψ(f) = 0` for `f ∉ K₃(G*)`, `Ψ(f) ∈ {-1, 0, 1}`, and
`M^o = {Ψ = 1}`, `M^i = {Ψ = -1}` are as in Hole with `⋃ M^o` `c₃`-bounded. -/
def Succeeds (Φ : Finset (Fin n) → ℤ) (sg : Fin t → ℤ) (S : SimpleGraph (Fin n))
    [DecidableRel S.Adj] (c₃ : ℝ) (ω : Fin (t + r) → Perm (Cfg n)) : Prop :=
  ¬ Aborts Gs Q tri pr ω ∧
    (∀ u v : Fin n, u ≠ v → bd2 (psi Gs Q tri pr Φ sg ω) {u, v} = if S.Adj u v then 1 else 0) ∧
    (∀ f, f ∉ Gs.cliqueFinset 3 → psi Gs Q tri pr Φ sg ω f = 0) ∧
    (∀ f, psi Gs Q tri pr Φ sg ω f = -1 ∨ psi Gs Q tri pr Φ sg ω f = 0 ∨
      psi Gs Q tri pr Φ sg ω f = 1) ∧
    IsHoleOutput Gs S c₃ (posTri (psi Gs Q tri pr Φ sg ω)) (negTri (psi Gs Q tri pr Φ sg ω))

end Algorithm

end Octa

end Keevash
