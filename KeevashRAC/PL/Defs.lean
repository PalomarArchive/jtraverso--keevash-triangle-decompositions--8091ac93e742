/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-! # Keevash, *Counting Steiner triple systems*, §2: graph vocabulary

For a simple graph `G` on `Fin n`:
* `nbrCount G v` is the number of neighbours of `v`, and `commonNbrCount G u v` the number of
  common neighbours of `u` and `v`;
* `density G = |E(G)| / C(n, 2)`;
* `IsTypical G c`: every vertex has `(1 ± c) d(G) n` neighbours and every pair of distinct
  vertices has `(1 ± c) d(G)² n` common neighbours, where `x = (1 ± c) y` means
  `|x - y| ≤ c y`;
* `IsBounded J c`: every vertex has fewer than `c n` neighbours in `J`;
* `leave G N`: the graph `G` minus the edges of the triangles (3-sets) in `N`.
-/

@[expose] public section

namespace Pseudorandom

namespace Keevash

open Finset

variable {n : ℕ}

/-- The number of neighbours of `v` in `G`. -/
def nbrCount (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : ℕ :=
  (univ.filter (fun w => G.Adj v w)).card

/-- The number of common neighbours of `u` and `v` in `G`. -/
def commonNbrCount (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) : ℕ :=
  (univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card

/-- The density `d(G) = |E(G)| / C(n, 2)`. -/
noncomputable def density (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  (G.edgeFinset.card : ℝ) / (n.choose 2 : ℝ)

/-- `G` is `c`-typical: every vertex has `(1 ± c) d(G) n` neighbours and every pair of distinct
vertices has `(1 ± c) d(G)² n` common neighbours. -/
def IsTypical (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ) : Prop :=
  (∀ v, |(nbrCount G v : ℝ) - density G * n| ≤ c * (density G * n)) ∧
    ∀ u v, u ≠ v →
      |(commonNbrCount G u v : ℝ) - density G ^ 2 * n| ≤ c * (density G ^ 2 * n)

/-- `J` is `c`-bounded: every vertex has fewer than `c n` neighbours in `J`. -/
def IsBounded (J : SimpleGraph (Fin n)) [DecidableRel J.Adj] (c : ℝ) : Prop :=
  ∀ v, (nbrCount J v : ℝ) < c * n

/-- The leave `G \ ⋃ N`: the edges of `G` not contained in any member of `N`. -/
def leave (G : SimpleGraph (Fin n)) (N : Finset (Finset (Fin n))) : SimpleGraph (Fin n) where
  Adj x y := G.Adj x y ∧ ∀ t ∈ N, ¬ (x ∈ t ∧ y ∈ t)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun t ht h' => h.2 t ht ⟨h'.2, h'.1⟩⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (N : Finset (Finset (Fin n))) :
    DecidableRel (leave G N).Adj := fun x y =>
  decidable_of_iff (G.Adj x y ∧ ∀ t ∈ N, ¬ (x ∈ t ∧ y ∈ t)) Iff.rfl

end Keevash

end Pseudorandom
