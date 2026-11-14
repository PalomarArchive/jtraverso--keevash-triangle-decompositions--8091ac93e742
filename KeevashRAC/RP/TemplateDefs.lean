/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import KeevashRAC.PL.Defs
public import KeevashRAC.RP.Shuffle

/-!
# Keevash, §2.3: definitions for Lemma 2.4

For a graph `G` on `Fin n`:

* `commonNbhd G S = ⋂_{x ∈ S} G(x)` (for `S = ∅` this is the whole vertex set);
* `IsCHTypical G c h`: **`(c, h)`-typicality** of the paper,
  `|⋂_{x ∈ S} G(x)| = (1 ± |S| c) d(G)^{|S|} n` for every `S` with `|S| ≤ h`.  It is related to
  the `c`-typicality `IsTypical` of `PseudorandomLib` by `isTypical_of_isCHTypical_two`
  (`(c, 2)`-typical ⇒ `2c`-typical) and `isCHTypical_two_of_isTypical`
  (`c`-typical ⇒ `(c, 2)`-typical), matching the paper's remark "c-typical is essentially the
  same as (c, 2)-typical (up to a factor of 2 in c)";
* `templateGraph G π`, the graph `G* = ⋃ T` of Construction 2.3, where
  `T = {xyz ∈ K₃(G) : π x + π y + π z = 0}` (`templateTriangles`); `templateGraph_adj_iff`
  shows that `G*` is exactly the union of the triangles of `T`, with `T` expressed through the
  existing `template` of `Shuffle.lean`;
* `pairNbhd G G* S S* = ⋂_{x ∈ S*} G*(x) ∩ ⋂_{x ∈ S \ S*} G(x)` and `IsPairTypical G G* c h`:
  the paper's **`(c, h)`-typicality of the pair `(G, G*)`**,
  `|⋂_{x ∈ S*} G*(x) ∩ ⋂_{x ∈ S \ S*} G(x)| = (1 ± |S| c) d(G*)^{|S*|} d(G)^{|S| - |S*|} n`
  for all `S* ⊆ S` with `|S| ≤ h`.
-/

@[expose] public section

namespace Pseudorandom

namespace Keevash

open Finset

variable {n : ℕ}

/-- `⋂_{x ∈ S} G(x)`: the vertices adjacent to every vertex of `S`. -/
def commonNbhd (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    Finset (Fin n) :=
  univ.filter (fun w => ∀ x ∈ S, G.Adj x w)

/-- **`(c, h)`-typicality** (Keevash, §2): `|⋂_{x ∈ S} G(x)| = (1 ± |S| c) d(G)^{|S|} n` for every
`S ⊆ V(G)` with `|S| ≤ h`. -/
def IsCHTypical (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ) (h : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ h →
    |((commonNbhd G S).card : ℝ) - density G ^ S.card * n| ≤
      S.card * c * (density G ^ S.card * n)

lemma commonNbhd_singleton (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    (commonNbhd G {v}).card = nbrCount G v := by
  simp [commonNbhd, nbrCount]

lemma commonNbhd_pair (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    (commonNbhd G {u, v}).card = commonNbrCount G u v := by
  simp [commonNbhd, commonNbrCount]

lemma commonNbhd_empty (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    commonNbhd G ∅ = univ := by
  simp [commonNbhd]

/-- `(c, 2)`-typical implies `2c`-typical. -/
theorem isTypical_of_isCHTypical_two {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c : ℝ}
    (h : IsCHTypical G c 2) : IsTypical G (2 * c) := by
  constructor
  · intro v
    have h1 := h {v} (by simp)
    rw [commonNbhd_singleton, card_singleton] at h1
    simp only [Nat.cast_one, pow_one, one_mul] at h1
    have : 0 ≤ c * (density G * n) := (abs_nonneg _).trans h1
    linarith
  · intro u v huv
    have h1 := h {u, v} (by rw [card_pair huv])
    rw [commonNbhd_pair, card_pair huv] at h1
    push_cast at h1
    linarith

/-- `c`-typical implies `(c, 2)`-typical. -/
theorem isCHTypical_two_of_isTypical {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c : ℝ}
    (h : IsTypical G c) : IsCHTypical G c 2 := by
  intro S hS
  interval_cases hc : S.card
  · rw [card_eq_zero.1 hc, commonNbhd_empty]; simp
  · obtain ⟨v, rfl⟩ := card_eq_one.1 hc
    rw [commonNbhd_singleton]
    simpa using h.1 v
  · obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hc
    rw [commonNbhd_pair]
    have h2 := h.2 u v huv
    have : 0 ≤ c * (density G ^ 2 * n) := (abs_nonneg _).trans h2
    push_cast
    linarith

/-- `⋂_{x ∈ S*} G*(x) ∩ ⋂_{x ∈ S \ S*} G(x)`. -/
def pairNbhd (G Gs : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel Gs.Adj]
    (S Ss : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter (fun w => (∀ x ∈ Ss, Gs.Adj x w) ∧ ∀ x ∈ S \ Ss, G.Adj x w)

/-- **`(c, h)`-typicality of a pair `(G, G*)`** (Keevash, §2.3):
`|⋂_{x ∈ S*} G*(x) ∩ ⋂_{x ∈ S \ S*} G(x)| = (1 ± |S| c) d(G*)^{|S*|} d(G)^{|S| - |S*|} n`
for all `S* ⊆ S ⊆ V(G)` with `|S| ≤ h`. -/
def IsPairTypical (G Gs : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel Gs.Adj]
    (c : ℝ) (h : ℕ) : Prop :=
  ∀ S Ss : Finset (Fin n), Ss ⊆ S → S.card ≤ h →
    |((pairNbhd G Gs S Ss).card : ℝ) -
        density Gs ^ Ss.card * density G ^ (S.card - Ss.card) * n| ≤
      S.card * c * (density Gs ^ Ss.card * density G ^ (S.card - Ss.card) * n)

/-- `S` is `c`-good: `|⋂_{x ∈ S} G(x)| = (1 ± |S| c) d(G)^{|S|} n` (the paper's good sets, end of
§4); `IsCHTypical G c h` says that every set of size at most `h` is `c`-good. -/
def GoodSet (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ) (S : Finset (Fin n)) : Prop :=
  |((commonNbhd G S).card : ℝ) - density G ^ S.card * n| ≤ S.card * c * (density G ^ S.card * n)

/-- `(c, h)`-typicality of `(G, G*)` restricted to the sets `S` satisfying `P`. -/
def IsPairTypicalOn (G Gs : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel Gs.Adj]
    (c : ℝ) (h : ℕ) (P : Finset (Fin n) → Prop) : Prop :=
  ∀ S Ss : Finset (Fin n), Ss ⊆ S → S.card ≤ h → P S →
    |((pairNbhd G Gs S Ss).card : ℝ) -
        density Gs ^ Ss.card * density G ^ (S.card - Ss.card) * n| ≤
      S.card * c * (density Gs ^ Ss.card * density G ^ (S.card - Ss.card) * n)

theorem isPairTypical_iff_on (G Gs : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel Gs.Adj] (c : ℝ) (h : ℕ) :
    IsPairTypical G Gs c h ↔ IsPairTypicalOn G Gs c h (fun _ => True) :=
  ⟨fun H S Ss h1 h2 _ => H S Ss h1 h2, fun H S Ss h1 h2 => H S Ss h1 h2 trivial⟩

theorem IsCHTypical.goodSet {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c : ℝ} {h : ℕ}
    (H : IsCHTypical G c h) {S : Finset (Fin n)} (hS : S.card ≤ h) : GoodSet G c S := H S hS

theorem IsCHTypical.mono_h {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c : ℝ} {h h' : ℕ}
    (H : IsCHTypical G c h) (hh : h' ≤ h) : IsCHTypical G c h' := fun S hS => H S (hS.trans hh)

end Keevash

end Pseudorandom

namespace Keevash

open Finset

variable {n : ℕ} {F : Type*} [AddCommGroup F]

/-- The graph `G* = ⋃ T` of Construction 2.3: `xy ∈ G*` iff `xy ∈ G` and there is `z` with
`xyz ∈ K₃(G)` and `π x + π y + π z = 0`. -/
def templateGraph (G : SimpleGraph (Fin n)) (π : Fin n → F) : SimpleGraph (Fin n) where
  Adj x y := G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z ∧ π x + π y + π z = 0
  symm := ⟨fun x y h => ⟨h.1.symm, by
    obtain ⟨z, h1, h2, h3⟩ := h.2
    exact ⟨z, h2, h1, by rw [← h3]; abel⟩⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableEq F] (π : Fin n → F) :
    DecidableRel (templateGraph G π).Adj := fun x y =>
  decidable_of_iff (G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z ∧ π x + π y + π z = 0) Iff.rfl

lemma templateGraph_le (G : SimpleGraph (Fin n)) (π : Fin n → F) : templateGraph G π ≤ G :=
  fun _ _ h => h.1

/-- The template triangles `T = {xyz ∈ K₃(G) : π x + π y + π z = 0}` of Construction 2.3, i.e. the
triangles of `G` lying in the `template` of `Shuffle.lean`. -/
noncomputable def templateTriangles (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (π : Fin n → F) : Finset (Finset (Fin n)) := by
  classical
  exact (G.cliqueFinset 3).filter (fun t => t ∈ template π)

/-- **`G* = ⋃ T`**: `xy` is an edge of `templateGraph G π` iff `x ≠ y` and some template triangle
of `G` contains both `x` and `y`. -/
theorem templateGraph_adj_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (π : Fin n → F)
    (x y : Fin n) :
    (templateGraph G π).Adj x y ↔ x ≠ y ∧ ∃ t ∈ templateTriangles G π, x ∈ t ∧ y ∈ t := by
  classical
  simp only [templateTriangles, mem_filter, SimpleGraph.mem_cliqueFinset_iff]
  constructor
  · rintro ⟨hxy, z, hxz, hyz, hs⟩
    refine ⟨G.ne_of_adj hxy, {x, y, z}, ⟨?_, ?_⟩, by simp, by simp⟩
    · exact SimpleGraph.is3Clique_triple_iff.2 ⟨hxy, hxz, hyz⟩
    · refine ⟨SimpleGraph.is3Clique_triple_iff.2 ⟨hxy, hxz, hyz⟩ |>.card_eq, ?_⟩
      rw [sum_insert (by simp [G.ne_of_adj hxy, G.ne_of_adj hxz]),
        sum_pair (G.ne_of_adj hyz), ← add_assoc, hs]
  · rintro ⟨hne, t, ⟨ht, htemp⟩, hx, hy⟩
    obtain ⟨z, hzx, hzy, rfl⟩ := triple_eq_insert ht.card_eq hx hy hne
    obtain ⟨hxy, hxz, hyz⟩ := SimpleGraph.is3Clique_triple_iff.1 ht
    refine ⟨hxy, z, hxz, hyz, ?_⟩
    have h := htemp.2
    rw [sum_insert (by simp [hne, Ne.symm hzx]), sum_pair (Ne.symm hzy)] at h
    rw [add_assoc, h]

end Keevash
