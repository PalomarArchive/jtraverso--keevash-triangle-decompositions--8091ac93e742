/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.TemplateDefs
public import KeevashRAC.RP.CoverDefs

/-!
# The two formalizations of `(c, h)`-typicality coincide

This workspace contains two independent formalizations of the paper's `(c, h)`-typicality:

* `Pseudorandom.Keevash.IsPairTypical` / `Pseudorandom.Keevash.IsCHTypical`
  (`RequestProject/Keevash/TemplateDefs.lean`, used for Lemma 2.4);
* `Keevash.CoverStep.IsPairTypical` / `Keevash.CoverStep.IsTypicalH`
  (`RequestProject/Keevash/CoverDefs.lean`, used for Lemma 2.9).

We prove that they agree exactly, for every `c` and `h`:

* `isPairTypical_iff` : `Pseudorandom.Keevash.IsPairTypical G Gs c h ↔
  Keevash.CoverStep.IsPairTypical G Gs c h` (the two definitions are definitionally equal);
* `isCHTypical_iff_isTypicalH` : `Pseudorandom.Keevash.IsCHTypical G c h ↔
  Keevash.CoverStep.IsTypicalH G c h`.  Here the right-hand side quantifies over all
  `S* ⊆ S`, but for the pair `(G, G)` the neighbourhood and the target value
  `d(G)^{|S*|} d(G)^{|S| - |S*|} n = d(G)^{|S|} n` do not depend on `S*`.
-/

@[expose] public section

namespace Keevash

namespace Unify

open Finset

variable {n : ℕ}

/-- The two definitions of the `(c, h)`-typicality of a pair `(G, G*)` agree. -/
theorem isPairTypical_iff (G Gs : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel Gs.Adj] (c : ℝ) (h : ℕ) :
    Pseudorandom.Keevash.IsPairTypical G Gs c h ↔ CoverStep.IsPairTypical G Gs c h :=
  Iff.rfl

/-- The pair neighbourhood of `(G, G)` is the common neighbourhood of `S`. -/
theorem filter_self_eq_commonNbhd (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S Ss : Finset (Fin n)} (hS : Ss ⊆ S) :
    (univ.filter fun y => (∀ x ∈ Ss, G.Adj x y) ∧ ∀ x ∈ S \ Ss, G.Adj x y) =
      Pseudorandom.Keevash.commonNbhd G S := by
  ext y
  simp only [Pseudorandom.Keevash.commonNbhd, mem_filter, mem_univ, true_and, mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩ x hx
    by_cases hxs : x ∈ Ss
    · exact h1 x hxs
    · exact h2 x ⟨hx, hxs⟩
  · intro h
    exact ⟨fun x hx => h x (hS hx), fun x hx => h x hx.1⟩

/-- The two definitions of the `(c, h)`-typicality of a single graph agree. -/
theorem isCHTypical_iff_isTypicalH (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ)
    (h : ℕ) : Pseudorandom.Keevash.IsCHTypical G c h ↔ CoverStep.IsTypicalH G c h := by
  constructor
  · intro hG S Ss hSs hS
    rw [filter_self_eq_commonNbhd G hSs, ← pow_add, Nat.add_sub_cancel' (card_le_card hSs)]
    exact hG S hS
  · intro hG S hS
    have := hG S ∅ (empty_subset _) hS
    rw [filter_self_eq_commonNbhd G (empty_subset _)] at this
    simpa using this

end Unify

end Keevash
