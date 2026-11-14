/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.Template

/-!
# Sanity checks for the definitions and statement of Lemma 2.4

Small and degenerate cases of `IsCHTypical`, `IsPairTypical`, `pairNbhd`, `templateGraph` and
`injProb`, checking that the definitions mean what they are supposed to mean.
-/

@[expose] public section

namespace Keevash.TemplateSanity

open Finset Pseudorandom.Keevash

variable {n : ℕ}

/-- `(c, 0)`-typicality is vacuous: only `S = ∅` is allowed, and `|⋂_∅ G(x)| = n`. -/
example (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ) : IsCHTypical G c 0 := by
  intro S hS
  rw [card_eq_zero.1 (Nat.le_zero.1 hS), commonNbhd_empty]
  simp

/-- The empty graph is `(c, h)`-typical for every `c` and `h`
(`d(⊥) = 0` and all neighbourhoods are empty). -/
example (c : ℝ) (h : ℕ) : IsCHTypical (⊥ : SimpleGraph (Fin n)) c h := by
  intro S _
  have hd : density (⊥ : SimpleGraph (Fin n)) = 0 := by simp [density]
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [commonNbhd_empty]; simp
  · have : commonNbhd (⊥ : SimpleGraph (Fin n)) S = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro w hw
      simp only [commonNbhd, mem_filter, mem_univ, true_and] at hw
      exact hw x hx
    rw [this, hd, zero_pow (card_ne_zero.2 ⟨x, hx⟩)]
    simp

/-- The complete graph `K_n` (`n ≥ 2`) has density `1`. -/
lemma density_top (hn : 2 ≤ n) : density (⊤ : SimpleGraph (Fin n)) = 1 := by
  unfold density
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have : (0 : ℝ) < (n.choose 2 : ℕ) := by exact_mod_cast Nat.choose_pos hn
  exact div_self this.ne'

/-- In `K_n`, `|⋂_{x ∈ S} K_n(x)| = n - |S|`. -/
lemma card_commonNbhd_top (S : Finset (Fin n)) :
    (commonNbhd (⊤ : SimpleGraph (Fin n)) S).card = n - S.card := by
  have : commonNbhd (⊤ : SimpleGraph (Fin n)) S = univ \ S := by
    ext w; simp [commonNbhd]
  rw [this, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]

/-- `K_n` is `(c, h)`-typical as soon as `c n ≥ 1`: the error `|S|` is at most `|S| c n`.
(It is not `(c, 1)`-typical when `c n < 1`, see below, so the definition is not vacuous.) -/
example (hn : 2 ≤ n) (c : ℝ) (hc : 1 ≤ c * n) (h : ℕ) :
    IsCHTypical (⊤ : SimpleGraph (Fin n)) c h := by
  intro S _
  rw [card_commonNbhd_top, density_top hn, one_pow, one_mul,
    Nat.cast_sub (by simpa using card_le_univ S)]
  rw [show ((n : ℝ) - S.card - n) = -S.card by ring, abs_neg, Nat.abs_cast]
  nlinarith [Nat.cast_nonneg (α := ℝ) S.card]

/-- `K_n` is not `(c, 1)`-typical when `c n < 1`. -/
example (hn : 2 ≤ n) (c : ℝ) (hc : c * n < 1) :
    ¬ IsCHTypical (⊤ : SimpleGraph (Fin n)) c 1 := by
  intro h
  have h1 := h {⟨0, by omega⟩} (by simp)
  rw [card_commonNbhd_top, density_top hn, card_singleton] at h1
  have hn1 : (1 : ℕ) ≤ n := by omega
  rw [Nat.cast_sub hn1] at h1
  norm_num at h1
  linarith

/-- With `S* = ∅` the pair neighbourhood is the common neighbourhood in `G`. -/
example (G Gs : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel Gs.Adj]
    (S : Finset (Fin n)) : pairNbhd G Gs S ∅ = commonNbhd G S := by
  ext w; simp [pairNbhd, commonNbhd]

/-- With `G* = G` the pair neighbourhood is the common neighbourhood in `G`. -/
lemma pairNbhd_self (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S Ss : Finset (Fin n))
    (h : Ss ⊆ S) : pairNbhd G G S Ss = commonNbhd G S := by
  ext w
  simp only [pairNbhd, commonNbhd, mem_filter, mem_univ, true_and, mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩ x hx
    by_cases hxs : x ∈ Ss
    · exact h1 x hxs
    · exact h2 x ⟨hx, hxs⟩
  · intro h'
    exact ⟨fun x hx => h' x (h hx), fun x hx => h' x hx.1⟩

/-- `(G, G)` is `(c, h)`-typical as a pair iff `G` is `(c, h)`-typical. -/
example (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ) (h : ℕ) :
    IsPairTypical G G c h ↔ IsCHTypical G c h := by
  have key : ∀ S Ss : Finset (Fin n), Ss ⊆ S →
      density G ^ Ss.card * density G ^ (S.card - Ss.card) = density G ^ S.card := by
    intro S Ss hSs
    rw [← pow_add, Nat.add_sub_cancel' (card_le_card hSs)]
  constructor
  · intro hp S hS
    have := hp S ∅ (empty_subset _) hS
    simpa [pairNbhd, commonNbhd] using this
  · intro ht S Ss hSs hS
    rw [pairNbhd_self G S Ss hSs, key S Ss hSs]
    exact ht S hS

/-- The template of the empty graph is empty. -/
example {F : Type*} [AddCommGroup F] (π : Fin n → F) :
    templateGraph (⊥ : SimpleGraph (Fin n)) π = ⊥ := by
  ext x y; simp [templateGraph]

/-- If all labels are `0` then every triangle is a template triangle, so `G*` is the union of the
triangles of `G`. -/
example {F : Type*} [AddCommGroup F] (G : SimpleGraph (Fin n)) (x y : Fin n) :
    (templateGraph G (fun _ => (0 : F))).Adj x y ↔ G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z := by
  simp [templateGraph]

/-- Linear algebra over `𝔽₂`: if `u + v + w = 0` with `u, v, w ≠ 0`, then `u, v, w` are pairwise
distinct (so a template triangle needs three distinct labels). -/
example {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] (u v w : F) (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : w ≠ 0) (h : u + v + w = 0) : u ≠ v ∧ v ≠ w ∧ u ≠ w := by
  have h2 : ∀ x : F, x + x = 0 := fun x => by
    have := CharTwo.add_self_eq_zero (R := ZMod 2) (1 : ZMod 2)
    rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; apply hw; rw [h2, zero_add] at h; exact h
  · rintro rfl; apply hu; rw [add_assoc, h2, add_zero] at h; exact h
  · rintro rfl; apply hv
    rw [show u + v + u = v + (u + u) by abel, h2, add_zero] at h; exact h

/-- A concrete template triangle in `𝔽₂³`: `(1,0,0) + (0,1,0) + (1,1,0) = 0`. -/
example : (![1, 0, 0] : Fin 3 → ZMod 2) + ![0, 1, 0] + ![1, 1, 0] = 0 := by decide

/-- The parameter range of Construction 2.3 is non-empty: `n = 3`, `a = 3`
(`2 < 3 ≤ 4`, `γ = 3/8`). -/
example : 2 ^ (3 - 2) < 3 ∧ 3 ≤ 2 ^ (3 - 1) := by decide

/-- `1/4 < γ = n / 2^a ≤ 1/2` whenever `2^{a-2} < n ≤ 2^{a-1}`. -/
example (a : ℕ) (ha : 2 ≤ a) (h1 : 2 ^ (a - 2) < n) (h2 : n ≤ 2 ^ (a - 1)) :
    1 / 4 < (n / 2 ^ a : ℝ) ∧ (n / 2 ^ a : ℝ) ≤ 1 / 2 := by
  have e1 : (2 : ℝ) ^ a = 4 * 2 ^ (a - 2) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have e2 : (2 : ℝ) ^ a = 2 * 2 ^ (a - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h1' : (2 : ℝ) ^ (a - 2) < n := by exact_mod_cast h1
  have h2' : (n : ℝ) ≤ 2 ^ (a - 1) := by exact_mod_cast h2
  have hp : (0 : ℝ) < 2 ^ a := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_le_iff₀ hp]; linarith

/-- `injProb` is a probability: the sure event has probability `1` (when an injection exists). -/
example {F : Type*} [Fintype F] [DecidableEq F] [Zero F] [Nonempty (Fin n ↪ {v : F // v ≠ 0})] :
    injProb (fun _ : Fin n ↪ {v : F // v ≠ 0} => True) = 1 := by
  unfold injProb
  simp only [filter_true, card_univ]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)

/-- The impossible event has probability `0`. -/
example {F : Type*} [Fintype F] [DecidableEq F] [Zero F] :
    injProb (fun _ : Fin n ↪ {v : F // v ≠ 0} => False) = 0 := by
  simp [injProb]

end Keevash.TemplateSanity
