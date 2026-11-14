/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.TemplateDefs

/-!
# Typicality of `G \ G*`

If `(G, G*)` is `(6c, 2)`-typical with `G* ⊆ G` and `d(G*) ≤ 0.51 d(G)`, then `G \ G*` has density
`d(G) - d(G*)` and is `120c`-typical (`isTypical_sdiff`), by inclusion–exclusion on degrees and
codegrees. (Keevash states `50c`; the codegree estimate `12c (d + d*)² n ≤ 50c (d - d*)² n` needs
`d* ≤ 0.34 d`, which fails for dense `G`. With `d* ≤ 0.51 d` one gets `(d + d*)² ≤ 10 (d - d*)²`,
hence the constant `120c`, which is equally good for the Nibble.)
-/

@[expose] public section

namespace KeevashRAC

open Finset Pseudorandom.Keevash

namespace TypDiff

variable {n : ℕ} (G Gs : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel Gs.Adj]

theorem density_sdiff (hle : Gs ≤ G) : density (G \ Gs) = density G - density Gs := by
  unfold density
  rw [← sub_div]
  congr 1
  rw [← Nat.cast_sub (card_le_card (SimpleGraph.edgeFinset_mono hle))]
  congr 1
  rw [← card_sdiff_of_subset (SimpleGraph.edgeFinset_mono hle)]
  congr 1
  ext x
  simp

theorem nbrCount_sdiff (hle : Gs ≤ G) (v : Fin n) :
    (nbrCount (G \ Gs) v : ℝ) = nbrCount G v - nbrCount Gs v := by
  unfold nbrCount
  have : univ.filter (fun w => (G \ Gs).Adj v w) =
      univ.filter (fun w => G.Adj v w) \ univ.filter (fun w => Gs.Adj v w) := by
    ext w; simp [SimpleGraph.sdiff_adj]
  rw [this, card_sdiff_of_subset (fun w hw => by simp at hw ⊢; exact hle hw),
    Nat.cast_sub (card_le_card (fun w hw => by simp at hw ⊢; exact hle hw))]

theorem card_filter_real (p : Fin n → Prop) [DecidablePred p] :
    ((univ.filter p).card : ℝ) = ∑ w, if p w then (1 : ℝ) else 0 := by
  rw [Finset.natCast_card_filter]

theorem commonNbrCount_sdiff (hle : Gs ≤ G) (u v : Fin n) :
    (commonNbrCount (G \ Gs) u v : ℝ) =
      (univ.filter fun w => G.Adj u w ∧ G.Adj v w).card -
        (univ.filter fun w => Gs.Adj u w ∧ G.Adj v w).card -
        (univ.filter fun w => G.Adj u w ∧ Gs.Adj v w).card +
        (univ.filter fun w => Gs.Adj u w ∧ Gs.Adj v w).card := by
  unfold commonNbrCount
  simp only [card_filter_real, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  have h1 : Gs.Adj u w → G.Adj u w := fun h => hle h
  have h2 : Gs.Adj v w → G.Adj v w := fun h => hle h
  by_cases a : G.Adj u w <;> by_cases b : G.Adj v w <;> by_cases c : Gs.Adj u w <;>
    by_cases d : Gs.Adj v w <;> simp_all [SimpleGraph.sdiff_adj]

/-- The pair-neighbourhood counts used. -/
theorem pairNbhd_one (v : Fin n) :
    (pairNbhd G Gs {v} ∅).card = nbrCount G v ∧ (pairNbhd G Gs {v} {v}).card = nbrCount Gs v := by
  constructor
  · unfold pairNbhd nbrCount; congr 1; ext w; simp
  · unfold pairNbhd nbrCount; congr 1; ext w; simp

theorem pairNbhd_two {u v : Fin n} (huv : u ≠ v) :
    (pairNbhd G Gs {u, v} ∅).card = (univ.filter fun w => G.Adj u w ∧ G.Adj v w).card ∧
    (pairNbhd G Gs {u, v} {u}).card = (univ.filter fun w => Gs.Adj u w ∧ G.Adj v w).card ∧
    (pairNbhd G Gs {u, v} {v}).card = (univ.filter fun w => G.Adj u w ∧ Gs.Adj v w).card ∧
    (pairNbhd G Gs {u, v} {u, v}).card = (univ.filter fun w => Gs.Adj u w ∧ Gs.Adj v w).card := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold pairNbhd; congr 1; ext w)
  · simp
  · simp [Ne.symm huv]
  · simp
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2 huv, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun _ => h1⟩
  · simp

/-- **`G \ G*` is `120c`-typical.** -/
theorem isTypical_sdiff (hle : Gs ≤ G) {c : ℝ} (hc : 0 ≤ c) (hpair : IsPairTypical G Gs (6 * c) 2)
    (hd : 0 ≤ density Gs) (hdd : density Gs ≤ 51 / 100 * density G) :
    IsTypical (G \ Gs) (120 * c) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rw [IsTypical, density_sdiff G Gs hle]
  set a := density G
  set b := density Gs
  have ha : 0 ≤ a := by linarith
  constructor
  · intro v
    rw [nbrCount_sdiff G Gs hle]
    have h1 := hpair {v} ∅ (empty_subset _) (by simp)
    have h2 := hpair {v} {v} subset_rfl (by simp)
    rw [(pairNbhd_one G Gs v).1] at h1
    rw [(pairNbhd_one G Gs v).2] at h2
    simp only [card_singleton, card_empty, pow_zero, one_mul, Nat.sub_zero, pow_one,
      Nat.sub_self, mul_one, Nat.cast_one] at h1 h2
    rw [abs_le] at h1 h2 ⊢
    have hab : a + b ≤ 20 * (a - b) := by linarith
    have hk : 6 * c * ((a + b) * n) ≤ 120 * c * ((a - b) * n) := by
      have := mul_le_mul_of_nonneg_right hab hn
      nlinarith
    constructor <;> nlinarith
  · intro u v huv
    rw [commonNbrCount_sdiff G Gs hle]
    obtain ⟨e0, e1, e2, e3⟩ := pairNbhd_two G Gs huv
    have hcard : ({u, v} : Finset (Fin n)).card = 2 := card_pair huv
    have h0 := hpair {u, v} ∅ (empty_subset _) hcard.le
    have h1 := hpair {u, v} {u} (by simp) hcard.le
    have h2 := hpair {u, v} {v} (by simp) hcard.le
    have h3 := hpair {u, v} {u, v} subset_rfl hcard.le
    rw [e0, hcard] at h0
    rw [e1, hcard] at h1
    rw [e2, hcard] at h2
    rw [e3, hcard] at h3
    simp only [card_singleton, card_empty, pow_zero, one_mul, Nat.sub_zero, pow_one,
      Nat.cast_ofNat] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    rw [abs_le] at h0 h1 h2 h3 ⊢
    have hab : (a + b) ^ 2 ≤ 10 * (a - b) ^ 2 := by nlinarith
    have hk : 12 * c * ((a + b) ^ 2 * n) ≤ 120 * c * ((a - b) ^ 2 * n) := by
      have := mul_le_mul_of_nonneg_right hab hn
      nlinarith
    constructor <;> nlinarith

end TypDiff

end KeevashRAC
