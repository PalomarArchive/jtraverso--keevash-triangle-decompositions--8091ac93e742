/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.Necessary
public import KeevashRAC.RP.DoubleCount
public import KeevashRAC.RP.LowerBound
public import KeevashRAC.RP.Integral
public import KeevashRAC.RP.Octahedron
public import KeevashRAC.RP.Shuffle
public import KeevashRAC.RP.Strategy
public import KeevashRAC.RP.Typical
public import RequestProject.LL.STSMain

/-!
# Keevash, *Counting Steiner Triple Systems* — main statements

Theorem 1.1: `STS(n) = (n/e² + o(n))^{n²/6}` if `n ≡ 1, 3 (mod 6)`, otherwise `0`.

* "otherwise `0`" (`theorem_1_1_zero`): proved, for `n ≥ 1` (for `n = 0` the empty system is an
  STS, `D_zero`).
* upper bound (`theorem_1_1_upper`): proved (this is the Linial–Luria theorem formalised
  previously, `LinialLuria.theorem_1_1`).
* lower bound and the full asymptotic (`theorem_1_1_lower`, `theorem_1_1`): proved assuming the
  explicit hypothesis `RemovalHypothesis`, which packages the two external inputs of the paper
  (the Bohman–Frieze–Lubetzky analysis of the triangle removal process and the completion
  Theorem 2.1, whose proof is only sketched in the paper).
-/

@[expose] public section

namespace Keevash

/-- **Theorem 1.1, vanishing part.** For `n ≥ 1` with `n ≢ 1, 3 (mod 6)`, `STS(n) = 0`. -/
theorem theorem_1_1_zero {n : ℕ} (hn : 1 ≤ n) (h : ¬ (n % 6 = 1 ∨ n % 6 = 3)) : STS.D n = 0 :=
  D_eq_zero_of_not_admissible hn h

/-- **Theorem 1.1, upper bound** (Linial–Luria): for every `ε > 0` and all large `n`,
`STS(n) ≤ ((1 + ε) n / e²)^{n²/6}`. -/
theorem theorem_1_1_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, (STS.D n : ℝ) ≤ ((1 + ε) * n / Real.exp 2) ^ ((n : ℝ) ^ 2 / 6) :=
  LinialLuria.theorem_1_1 ε hε

/-- **Theorem 1.1, lower bound** (assuming `RemovalHypothesis`): for every `0 < ε < 1` and all
large `n ≡ 1, 3 (mod 6)`, `STS(n) ≥ ((1 - ε) n / e²)^{n²/6}`. -/
theorem theorem_1_1_lower (H : RemovalHypothesis) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in Filter.atTop, (n % 6 = 1 ∨ n % 6 = 3) →
      ((1 - ε) * n / Real.exp 2) ^ ((n : ℝ) ^ 2 / 6) ≤ STS.D n :=
  sts_lower_bound H ε hε hε1

/-- **Theorem 1.1** (assuming `RemovalHypothesis` for the lower bound):
`STS(n) = (n/e² + o(n))^{n²/6}` for `n ≡ 1, 3 (mod 6)`, i.e. for every `0 < ε < 1` and all
large admissible `n`, `((1 - ε) n/e²)^{n²/6} ≤ STS(n) ≤ ((1 + ε) n/e²)^{n²/6}`; and
`STS(n) = 0` for all other `n ≥ 1`. -/
theorem theorem_1_1 (H : RemovalHypothesis) :
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ n : ℕ in Filter.atTop, (n % 6 = 1 ∨ n % 6 = 3) →
      ((1 - ε) * n / Real.exp 2) ^ ((n : ℝ) ^ 2 / 6) ≤ STS.D n ∧
      (STS.D n : ℝ) ≤ ((1 + ε) * n / Real.exp 2) ^ ((n : ℝ) ^ 2 / 6)) ∧
    (∀ n : ℕ, 1 ≤ n → ¬ (n % 6 = 1 ∨ n % 6 = 3) → STS.D n = 0) := by
  refine ⟨fun ε hε hε1 => ?_, fun n hn h => theorem_1_1_zero hn h⟩
  filter_upwards [theorem_1_1_lower H ε hε hε1, theorem_1_1_upper ε hε] with n h1 h2 hadm
  exact ⟨h1 hadm, h2⟩

end Keevash
