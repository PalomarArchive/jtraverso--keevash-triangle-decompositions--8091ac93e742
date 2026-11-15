/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.Octahedral
public import KeevashRAC.CT.ExtGood

/-!
# The Octahedral Elimination Algorithm with good configurations (Phase I)

For the `c`-typical version of Theorem 2.1 the Octahedral Elimination Algorithm only takes
configurations that keep the vertex sets it will later count in `G*` good (`QG`):

* Phase I, step `k` (triangle `a = tri k`, top row `y`): the octahedron is good relative to `a`
  (`GoodRel (triSet a) (triSet a ∪ triSet y)`), and for every pairing `i` whose other shallow
  triangle was chosen earlier (vertex `z`, old edge `{a', b'}`), `GoodRel {a', b', z} {a', b', z, y j}`.
* Phase II (pair `i`, bottom row `(a, b, x)`, top row `(y 0, y 1, x')`):
  `GoodRel {a, b, x, x'} {a, b, x, x', y 0}`.

`level_geG`: one level of the greedy count of `card_good1_ge` for a good set `S`, after removing
at most `δ^4 n / 16` further vertices, still has `(3/4) δ^s n` elements.
`card_good1G_ge`: the Phase I configurations satisfying `QG` still number `(27/64) δ^9 n^3`.
-/

@[expose] public section

namespace KeevashRAC.CT

open Finset Pseudorandom Pseudorandom.Keevash Keevash Keevash.Octa

variable {n t r : ℕ}

open Classical in
/-- The filter on configurations used for the `c`-typical version (see the module docstring). -/
noncomputable def QG (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ)
    (tri : Fin t → Fin 3 → Fin n) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)) :
    Fin (t + r) → St n t → Cfg n → Prop :=
  fun k s y =>
    if hk : (k : ℕ) < t then
      GoodRel G c (triSet (tri ⟨k, hk⟩)) (triSet (tri ⟨k, hk⟩) ∪ triSet y) ∧
      ∀ (i : Fin r) (j : Fin 3) (w : Cfg n),
        ((pr i).1 = (⟨k, hk⟩, j) → s.top (pr i).2.1 = some w →
          GoodRel G c (insert (w (pr i).2.2) (oppEdge (tri ⟨k, hk⟩) j))
            (insert (y j) (insert (w (pr i).2.2) (oppEdge (tri ⟨k, hk⟩) j)))) ∧
        ((pr i).2 = (⟨k, hk⟩, j) → s.top (pr i).1.1 = some w →
          GoodRel G c (insert (w (pr i).1.2) (oppEdge (tri ⟨k, hk⟩) j))
            (insert (y j) (insert (w (pr i).1.2) (oppEdge (tri ⟨k, hk⟩) j))))
    else
      ∀ (hk' : (k : ℕ) - t < r) (w w' : Cfg n), s.top (pr ⟨k - t, hk'⟩).1.1 = some w →
        s.top (pr ⟨k - t, hk'⟩).2.1 = some w' →
        GoodRel G c (insert (w' (pr ⟨k - t, hk'⟩).2.2)
            (triSet (base2 (tri (pr ⟨k - t, hk'⟩).1.1) (pr ⟨k - t, hk'⟩).1.2
              (w (pr ⟨k - t, hk'⟩).1.2))))
          (insert (y 0) (insert (w' (pr ⟨k - t, hk'⟩).2.2)
            (triSet (base2 (tri (pr ⟨k - t, hk'⟩).1.1) (pr ⟨k - t, hk'⟩).1.2
              (w (pr ⟨k - t, hk'⟩).1.2)))))

variable {G Gs : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel Gs.Adj] {c ε : ℝ}

/-- A common `G*`-neighbourhood of a good set. -/
theorem card_commonGs_geG (hT : IsPairTypicalOn G Gs ε 16 (GoodSet G c)) (S : Finset (Fin n))
    (hS : S.card ≤ 16) (hgood : GoodSet G c S) :
    (1 - S.card * ε) * density Gs ^ S.card * n ≤ ((pairNbhd G Gs S S).card : ℝ) := by
  have h := hT S S subset_rfl hS hgood
  rw [Nat.sub_self, pow_zero, mul_one] at h
  linarith [(abs_le.1 h).1]

/-- One level of the greedy count for a good set, after removing at most `δ^4 n / 16` vertices. -/
theorem level_geG (hT : IsPairTypicalOn G Gs ε 16 (GoodSet G c)) (hε : ε ≤ 1 / 32)
    (hδ : 16 ≤ density Gs ^ 4 * n) {S : Finset (Fin n)} {s : ℕ} (hS : S.card = s) (hs : s ≤ 4)
    (hgood : GoodSet G c S) (z : Fin n) (E : Finset (Fin n))
    (hE : (E.card : ℝ) ≤ density Gs ^ 4 * n / 16) :
    3 / 4 * density Gs ^ s * n ≤ ((((pairNbhd G Gs S S).erase z) \ E).card : ℝ) := by
  have h1 := card_commonGs_geG hT S (by omega) hgood
  rw [hS] at h1
  have h2 : ((pairNbhd G Gs S S).card : ℝ) - 1 - E.card ≤
      ((((pairNbhd G Gs S S).erase z) \ E).card : ℝ) := by
    have h3 : (pairNbhd G Gs S S).card ≤ ((pairNbhd G Gs S S).erase z).card + 1 := by
      have := pred_card_le_card_erase (s := pairNbhd G Gs S S) (a := z); omega
    have h4 : ((pairNbhd G Gs S S).erase z).card ≤
        (((pairNbhd G Gs S S).erase z) \ E).card + E.card := card_le_card_sdiff_add_card
    have : ((pairNbhd G Gs S S).card : ℝ) ≤ (((pairNbhd G Gs S S).erase z) \ E).card + E.card + 1 :=
      by exact_mod_cast (show (pairNbhd G Gs S S).card ≤
        (((pairNbhd G Gs S S).erase z) \ E).card + E.card + 1 by omega)
    linarith
  have hδ0 := dens_nonneg Gs
  have hδ1 := dens_le_one Gs
  have hpow : density Gs ^ 4 ≤ density Gs ^ s := pow_le_pow_of_le_one hδ0 hδ1 hs
  have hs' : (s : ℝ) ≤ 4 := by exact_mod_cast hs
  have hε' : (s : ℝ) * ε ≤ 1 / 8 := by
    rcases le_or_gt 0 ε with he | he
    · nlinarith
    · nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have hX : 16 ≤ density Gs ^ s * n := le_trans hδ (by gcongr)
  have hE' : (E.card : ℝ) ≤ density Gs ^ s * n / 16 := hE.trans (by gcongr)
  nlinarith

end KeevashRAC.CT
