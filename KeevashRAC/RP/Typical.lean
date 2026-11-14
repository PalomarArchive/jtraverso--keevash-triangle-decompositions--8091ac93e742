/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Typicality of `G \ G*` (Keevash, §2.4) — the arithmetic

In §2.4 the paper shows that `G \ G*` is typical, from the typicality of `G` and of `(G, G*)`
and the bound `d(G*) < 0.51 d(G)`.  With `d = d(G)`, `d* = d(G*)`:

* degrees: `|(G \ G*)(v)| = (1 ± c) d n - (1 ± 6c) d* n = (1 ± 20c)(d - d*) n`
  (`complement_degree`), exactly as in the paper;
* codegrees: `|G(u) ∩ G(v)| - |G*(u) ∩ G(v)| - |G(u) ∩ G*(v)| + |G*(u) ∩ G*(v)|`, with the four
  terms `(1 ± 2c) d² n`, `(1 ± 12c) d d* n`, `(1 ± 12c) d d* n`, `(1 ± 12c) d*² n`, is
  `(d - d*)² n ± 12c (d + d*)² n` as in the paper; but the final step "`= (1 ± 50c)(d - d*)² n`"
  only holds with a larger constant.  We prove it with `114c` (`complement_codegree`) and show
  by an explicit instance satisfying all the hypotheses (`d = 1`, `d* = 1/2`, `c = 1/1000`) that
  `50c` does not follow (`complement_codegree_fifty_fails`).  This only changes the absolute
  constant in `c₁ = (50c)^{1/4}` and does not affect the argument.
-/

@[expose] public section

namespace Keevash

/-- Degrees in `G \ G*`: `(1 ± c) d n - (1 ± 6c) d* n = (1 ± 20c)(d - d*) n` when
`0 < d* ≤ 0.51 d`. -/
theorem complement_degree {d ds c n x y : ℝ} (hc : 0 ≤ c) (hn : 0 < n) (hds : 0 < ds)
    (hdds : ds ≤ 0.51 * d) (hx : |x - d * n| ≤ c * d * n) (hy : |y - ds * n| ≤ 6 * c * ds * n) :
    |(x - y) - (d - ds) * n| ≤ 20 * c * (d - ds) * n := by
  rw [abs_le] at *
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have hd : 0 < d := by linarith
  have h1 : 0 ≤ c * n := mul_nonneg hc hn.le
  constructor <;> nlinarith [mul_nonneg h1 (sub_nonneg.2 hdds), mul_nonneg h1 hds.le]

/-- Codegrees in `G \ G*`, with the corrected constant `114c`. -/
theorem complement_codegree {d ds c n A B B' C : ℝ} (hc : 0 ≤ c) (hn : 0 < n) (hds : 0 < ds)
    (hdds : ds ≤ 0.51 * d)
    (hA : |A - d ^ 2 * n| ≤ 2 * c * d ^ 2 * n)
    (hB : |B - d * ds * n| ≤ 12 * c * d * ds * n)
    (hB' : |B' - d * ds * n| ≤ 12 * c * d * ds * n)
    (hC : |C - ds ^ 2 * n| ≤ 12 * c * ds ^ 2 * n) :
    |(A - B - B' + C) - (d - ds) ^ 2 * n| ≤ 114 * c * (d - ds) ^ 2 * n := by
  have hd : 0 < d := by linarith
  have h1 : 0 ≤ c * n := mul_nonneg hc hn.le
  -- the paper's intermediate bound
  have herr : |(A - B - B' + C) - (d - ds) ^ 2 * n| ≤
      c * n * (2 * d ^ 2 + 24 * d * ds + 12 * ds ^ 2) := by
    have : (A - B - B' + C) - (d - ds) ^ 2 * n =
        (A - d ^ 2 * n) - (B - d * ds * n) - (B' - d * ds * n) + (C - ds ^ 2 * n) := by ring
    rw [this]
    calc _ ≤ |A - d ^ 2 * n| + |B - d * ds * n| + |B' - d * ds * n| + |C - ds ^ 2 * n| := by
          have h := abs_add_le ((A - d ^ 2 * n) - (B - d * ds * n) - (B' - d * ds * n))
            (C - ds ^ 2 * n)
          have h' := abs_sub ((A - d ^ 2 * n) - (B - d * ds * n)) (B' - d * ds * n)
          have h'' := abs_sub (A - d ^ 2 * n) (B - d * ds * n)
          linarith
      _ ≤ _ := by nlinarith
  refine herr.trans ?_
  -- `2d² + 24 d d* + 12 d*² ≤ 12 (d + d*)² ≤ 114 (d - d*)²` when `d* ≤ 0.51 d`
  have hpoly : 2 * d ^ 2 + 24 * d * ds + 12 * ds ^ 2 ≤ 114 * (d - ds) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hdds) hd.le, mul_nonneg (sub_nonneg.2 hdds) hds.le,
      sq_nonneg (d - ds)]
  nlinarith [mul_le_mul_of_nonneg_left hpoly h1]

/-- The constant `50c` claimed in the paper does not follow from the stated estimates:
with `d = 1`, `d* = 1/2`, `c = 1/1000`, `n = 1` and the four terms at the extremes of their
allowed ranges, the error exceeds `50c (d - d*)² n`. -/
theorem complement_codegree_fifty_fails :
    ∃ d ds c n A B B' C : ℝ, 0 ≤ c ∧ 0 < n ∧ 0 < ds ∧ ds ≤ 0.51 * d ∧
      |A - d ^ 2 * n| ≤ 2 * c * d ^ 2 * n ∧
      |B - d * ds * n| ≤ 12 * c * d * ds * n ∧
      |B' - d * ds * n| ≤ 12 * c * d * ds * n ∧
      |C - ds ^ 2 * n| ≤ 12 * c * ds ^ 2 * n ∧
      ¬ |(A - B - B' + C) - (d - ds) ^ 2 * n| ≤ 50 * c * (d - ds) ^ 2 * n := by
  refine ⟨1, 1 / 2, 1 / 1000, 1, 1 + 2 / 1000, (1 - 12 / 1000) / 2, (1 - 12 / 1000) / 2,
    (1 + 12 / 1000) / 4, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (rw [abs_le]; norm_num)

end Keevash
