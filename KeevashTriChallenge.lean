/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Keevash, *Counting designs*: triangle decompositions of typical graphs (Theorem 2.1)

P. Keevash, *Counting designs*, J. Eur. Math. Soc. 20 (2018), 903–927, arXiv:1504.02909,
Theorem 2.1, in the case `h = 16` of `(c, h)`-typicality (the paper states it for `c`-typical
graphs, i.e. common neighbourhoods of pairs only; here the typicality hypothesis also controls
common neighbourhoods of up to 16 vertices).

The statement is self-contained (Mathlib only); `KeevashTriSolution` proves it.
-/

@[expose] public section

namespace KeevashTri

open Finset

variable {n : ℕ}

/-- The density `d(G) = |E(G)| / C(n, 2)`. -/
noncomputable def density (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  (G.edgeFinset.card : ℝ) / (n.choose 2 : ℝ)

/-- `⋂_{x ∈ S} G(x)`: the vertices adjacent to every vertex of `S`. -/
def commonNbhd (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    Finset (Fin n) :=
  univ.filter (fun w => ∀ x ∈ S, G.Adj x w)

/-- **`(c, h)`-typicality** (Keevash, *Counting designs*, §2):
`|⋂_{x ∈ S} G(x)| = (1 ± |S| c) d(G)^{|S|} n` for every `S ⊆ V(G)` with `|S| ≤ h`. -/
def IsCHTypical (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ) (h : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ h →
    |((commonNbhd G S).card : ℝ) - density G ^ S.card * n| ≤
      S.card * c * (density G ^ S.card * n)

/-- The number of members of the family `M` that contain `e`. -/
def cover {V : Type*} [DecidableEq V] (M : Finset (Finset V)) (e : Finset V) : ℕ :=
  (M.filter (fun t => e ⊆ t)).card

/-- **Keevash, *Counting designs*, Theorem 2.1, for `(c, 16)`-typical graphs.** There are
`c₀ > 0` and `n₀` such that every graph `G` on `n ≥ n₀` vertices with all degrees even and
`3 ∣ e(G)` that is `(c, 16)`-typical with `d(G) > n^{-10^{-7}}` and `c ≤ c₀ d(G)^{10^6}` has a
triangle decomposition: a family `D` of triangles of `G` covering every edge exactly once (and no
non-edge). -/
theorem theorem_2_1 : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ),
      (∀ v, Even (G.degree v)) → 3 ∣ G.edgeFinset.card →
      IsCHTypical G c 16 →
      (n : ℝ) ^ (-(1 / 10 ^ 7 : ℝ)) < density G →
      c ≤ c₀ * density G ^ (10 ^ 6) →
      ∃ D : Finset (Finset (Fin n)), (∀ T ∈ D, T ∈ G.cliqueFinset 3) ∧
        ∀ u v : Fin n, u ≠ v → cover D {u, v} = if G.Adj u v then 1 else 0 := by
  sorry

end KeevashTri
