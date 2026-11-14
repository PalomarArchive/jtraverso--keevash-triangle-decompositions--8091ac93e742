/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.TemplateDefs

/-!
# Keevash, §4.1–4.2: definitions for the shuffle counts

Throughout, `F` is an `𝔽₂`-vector space (in the paper `F = 𝔽_{2^a}`), `G` is a graph on `Fin n`
and `π : Fin n → F` is the (injective, nonzero-valued) embedding of Construction 2.3; the template
graph `G* = templateGraph G π` is the one of `TemplateDefs.lean`.

## Linear extensions (§4.2)

A *linear extension* `E = (L, H)` consists of a graph `H` on a finite vertex type `κ`, variables
`y = (yᵢ : i ∈ [g])` and for every `v ∈ V(H)` a linear form `L_v(y) = c_v + ∑_{i ∈ S_v} yᵢ`
(`linForm cst S v y`).  Its base is `F = {v : S_v = ∅}` (`baseSet S`).

* `DistinctForms cst S`: the forms `L_v` are pairwise distinct;
* `IsDegenerateExt H B D`: `E` is `D`-degenerate — the vertices outside the base can be added one at
  a time (in the order given by an injective rank `r`), each adjacent to at most `D` vertices that
  are in the base or were added earlier;
* `IsLinTriangleDecomp H L M`: `M` is a triangle decomposition of `H` with `L_x + L_y = L_z` for
  every `xyz ∈ M` (first bullet of Lemma 4.2);
* `incidence S` is the incidence matrix of `{S_v : v ∈ V(H)}` over `𝔽₂` and
  `HasFullColumnRank S` says that it has full column rank `g`, i.e. linearly independent columns
  (second bullet of Lemma 4.2);
* `numEdges H = |H|` and `newEdges H B = |H \ H[B]|`;
* `IsLEmbedding G* π H L φ`: `φ` is an *`L`-embedding* of `H` in `G*`, i.e. an embedding of `H` in
  `G*` such that for some `y ∈ F^g` we have `π (φ v) = L_v(y)` for all `v`;
  `extCount G* π H L = X_E(G*)` is the number of such `φ`;
* `BaseEmbedded G π H cst B`: the base values `c_v` (`v ∈ B`) are images under `π` of vertices that
  span a copy of `H[B]` in `G`.

## Octahedral triangles and shuffles (§4.1)

* `IsOctahedral G π z`: `z₁ + z₂ + z₃ ≠ 0` and there is a copy `K'` of `K_{2,2,2}` in `G` whose
  image under `π` has parts `{z₁, z₂ + z₃}`, `{z₂, z₁ + z₃}`, `{z₃, z₁ + z₂}` (the vertex
  `(j, 0)` of `Fin 3 × Fin 2`, as in `Octahedron.lean`, is sent to `z_j` and `(j, 1)` to
  `z_{j+1} + z_{j+2}`);
* `ShuffleIn G* π x t₁ t₂`: the `xt`-shuffle `S_{xt}` (the complete tripartite graph with parts
  `tᵢ + ⟨x⟩ = shufflePart x t₁ t₂ i`, `t₃ = t₁ + t₂`, of `Shuffle.lean`) is contained in `π(G*)`;
* `shuffleCount G* π z`: the number of shuffles `S_{xt} ⊆ G*` with `tᵢ + xᵢ = zᵢ` for `i ∈ [3]`,
  counted as pairs `(x, t)` with `{x₁, x₂, x₃, t₁, t₂}` linearly independent over `𝔽₂`.
-/

@[expose] public section

namespace Keevash.Completion

open Finset

variable {F : Type*} [AddCommGroup F]
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {g : ℕ}

/-! ### Linear extensions -/

/-- The linear form `L_v(y) = c_v + ∑_{i ∈ S_v} yᵢ`. -/
def linForm (cst : κ → F) (S : κ → Finset (Fin g)) (v : κ) (y : Fin g → F) : F :=
  cst v + ∑ i ∈ S v, y i

/-- The base `F = {v ∈ V(H) : S_v = ∅}` of a linear extension. -/
def baseSet (S : κ → Finset (Fin g)) : Finset κ :=
  univ.filter (fun v => S v = ∅)

/-- The forms `L_v` are pairwise distinct (as formal linear forms). -/
def DistinctForms (cst : κ → F) (S : κ → Finset (Fin g)) : Prop :=
  Function.Injective (fun v => (cst v, S v))

/-- The incidence matrix of `{S_v : v ∈ V(H)}` over `𝔽₂` (rows `v`, columns `i ∈ [g]`). -/
def incidence (S : κ → Finset (Fin g)) : Matrix κ (Fin g) (ZMod 2) :=
  Matrix.of fun v i => if i ∈ S v then 1 else 0

/-- The incidence matrix of `{S_v}` has full column rank `g` (over `𝔽₂`): its `g` columns are
linearly independent, i.e. the only `λ ∈ 𝔽₂^g` with `(incidence S) λ = 0` is `λ = 0`. -/
def HasFullColumnRank (S : κ → Finset (Fin g)) : Prop :=
  ∀ lam : Fin g → ZMod 2, (incidence S).mulVec lam = 0 → lam = 0

open Classical in
/-- `D`-degeneracy of an extension with base `B`: for some injective rank `r`, every vertex
`v ∉ B` is adjacent to at most `D` vertices `u` with `u ∈ B` or `r u < r v`. -/
def IsDegenerateExt (H : SimpleGraph κ) (B : Finset κ) (D : ℕ) : Prop :=
  ∃ r : κ → ℕ, Function.Injective r ∧ ∀ v ∉ B,
    (univ.filter (fun u => H.Adj u v ∧ (u ∈ B ∨ r u < r v))).card ≤ D

/-- `M` is a triangle decomposition of `H` such that `L_x + L_y = L_z` for every `xyz ∈ M`. -/
def IsLinTriangleDecomp (H : SimpleGraph κ) (L : κ → (Fin g → F) → F)
    (M : Finset (Finset κ)) : Prop :=
  (∀ t ∈ M, ∃ x y z, t = {x, y, z} ∧ H.Adj x y ∧ H.Adj x z ∧ H.Adj y z ∧
      ∀ w, L x w + L y w = L z w) ∧
    ∀ a b, H.Adj a b → ∃! t, t ∈ M ∧ a ∈ t ∧ b ∈ t

open Classical in
/-- `|H|`, the number of edges of `H`. -/
noncomputable def numEdges (H : SimpleGraph κ) : ℕ := H.edgeFinset.card

open Classical in
/-- `|H \ H[B]|`, the number of edges of `H` not contained in `B`. -/
noncomputable def newEdges (H : SimpleGraph κ) (B : Finset κ) : ℕ :=
  (H.edgeFinset.filter (fun s => ¬ ∀ v ∈ s, v ∈ B)).card

variable {n : ℕ}

/-- `φ` is an `L`-embedding of `H` in `Gs`: an embedding of `H` in `Gs` such that
`π (φ v) = L_v(y)` for all `v`, for some `y ∈ F^g`. -/
def IsLEmbedding (Gs : SimpleGraph (Fin n)) (π : Fin n → F) (H : SimpleGraph κ)
    (L : κ → (Fin g → F) → F) (φ : κ → Fin n) : Prop :=
  Function.Injective φ ∧ (∀ a b, H.Adj a b → Gs.Adj (φ a) (φ b)) ∧ ∃ y, ∀ v, π (φ v) = L v y

open Classical in
/-- `X_E(Gs)`: the number of `L`-embeddings of `H` in `Gs`. -/
noncomputable def extCount (Gs : SimpleGraph (Fin n)) (π : Fin n → F) (H : SimpleGraph κ)
    (L : κ → (Fin g → F) → F) : ℕ :=
  (univ.filter (IsLEmbedding Gs π H L)).card

/-- The base of the extension is embedded: there are vertices `φ₀ v` (`v ∈ B`) with
`π (φ₀ v) = c_v` spanning a copy of `H[B]` in `G`. -/
def BaseEmbedded (G : SimpleGraph (Fin n)) (π : Fin n → F) (H : SimpleGraph κ) (cst : κ → F)
    (B : Finset κ) : Prop :=
  ∃ φ₀ : κ → Fin n, (∀ v ∈ B, π (φ₀ v) = cst v) ∧
    ∀ a ∈ B, ∀ b ∈ B, H.Adj a b → G.Adj (φ₀ a) (φ₀ b)

/-! ### Octahedral triangles and shuffles -/

variable [Module (ZMod 2) F]

/-- `z₁z₂z₃` is **octahedral**: `z₁ + z₂ + z₃ ≠ 0` and there is a copy `K'` of `K_{2,2,2}` in `G`
(vertices `K (j, ·)` forming the `j`-th part) such that `π(K')` has parts `{z₁, z₂ + z₃}`,
`{z₂, z₁ + z₃}` and `{z₃, z₁ + z₂}`. -/
def IsOctahedral (G : SimpleGraph (Fin n)) (π : Fin n → F) (z : Fin 3 → F) : Prop :=
  z 0 + z 1 + z 2 ≠ 0 ∧ ∃ K : Fin 3 × Fin 2 → Fin n, Function.Injective K ∧
    (∀ j : Fin 3, π (K (j, 0)) = z j ∧ π (K (j, 1)) = z (j + 1) + z (j + 2)) ∧
    ∀ p q : Fin 3 × Fin 2, p.1 ≠ q.1 → G.Adj (K p) (K q)

/-- The `xt`-shuffle `S_{xt}` (complete tripartite with parts `tᵢ + ⟨x⟩`) is contained in
`π(Gs)`: any two labels in different parts are images of adjacent vertices of `Gs`. -/
def ShuffleIn (Gs : SimpleGraph (Fin n)) (π : Fin n → F) (x : Fin 3 → F) (t₁ t₂ : F) : Prop :=
  ∀ i j : Fin 3, i ≠ j → ∀ u ∈ shufflePart x t₁ t₂ i, ∀ v ∈ shufflePart x t₁ t₂ j,
    ∃ a b, π a = u ∧ π b = v ∧ Gs.Adj a b

open Classical in
/-- The number of shuffles `S_{xt} ⊆ Gs` with `tᵢ + xᵢ = zᵢ` for `i ∈ [3]` (where `t₃ = t₁ + t₂` and
`{x₁, x₂, x₃, t₁, t₂}` is linearly independent over `𝔽₂`), counted as pairs `(x, (t₁, t₂))`. -/
noncomputable def shuffleCount [Fintype F] (Gs : SimpleGraph (Fin n)) (π : Fin n → F)
    (z : Fin 3 → F) : ℕ :=
  (univ.filter (fun p : (Fin 3 → F) × F × F =>
    LinearIndependent (ZMod 2) ![p.1 0, p.1 1, p.1 2, p.2.1, p.2.2] ∧
      (∀ i, shuffleT p.2.1 p.2.2 i + p.1 i = z i) ∧ ShuffleIn Gs π p.1 p.2.1 p.2.2)).card

end Keevash.Completion
