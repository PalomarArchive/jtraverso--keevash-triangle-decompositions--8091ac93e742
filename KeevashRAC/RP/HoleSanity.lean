/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.HoleMain

/-!
# Sanity checks for the formalization of Lemma 3.1 (`Hole*.lean`)

Small and degenerate cases of the new definitions and statements:

* `IsBoundedZ`: the zero vector is `c`-bounded iff `c > 0`; nothing is `c`-bounded for `c ≤ 0`
  (so the hypothesis `IsBoundedZ S c₂` forces `c₂ > 0`); for edge vectors of simple graphs it is
  the boundedness `IsBounded` of `PseudorandomLib`; a single triangle has `|∂₂{t}|(v) = 2` at
  its vertices.
* Step 0: a single triangle `S = ∂₂ {t}` gives `m₀ = 1`; `S = 0` gives `m₀ = 0`.
* Step 2: the cone over a four-cycle has the four-cycle as boundary; its apex lies in four of
  its triangles and every corner in two; for `J = 0` the ladder is empty (`N = 0`); if
  `∂₁ J ≠ 0` there are no walks.
* The conclusion of Lemma 3.1 holds trivially for `S = 0` (with `Φ = 0`), and `failProb` is a
  probability.
* The numerical budget of `success_of_loads`: `2 · 42.274 < 100`.
-/

@[expose] public section

open Finset Pseudorandom Equiv

namespace Keevash

namespace Hole

namespace Sanity

/-- The zero vector is `c`-bounded iff `c > 0`. -/
theorem isBoundedZ_zero_iff {n : ℕ} [NeZero n] (c : ℝ) :
    IsBoundedZ (0 : Finset (Fin n) → ℤ) c ↔ 0 < c := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h0 : absDeg (0 : Finset (Fin n) → ℤ) 0 = 0 := by simp [absDeg]
  constructor
  · intro h
    have := h 0
    rw [h0, Int.cast_zero] at this
    exact pos_of_mul_pos_left this hn.le
  · intro hc v
    have : absDeg (0 : Finset (Fin n) → ℤ) v = 0 := by simp [absDeg]
    rw [this, Int.cast_zero]
    positivity

/-- Nothing is `c`-bounded for `c ≤ 0`: the hypothesis of Lemma 3.1 forces `c₂ > 0`. -/
theorem not_isBoundedZ_of_nonpos {n : ℕ} [NeZero n] (S : Finset (Fin n) → ℤ) {c : ℝ}
    (hc : c ≤ 0) : ¬ IsBoundedZ S c := by
  intro h
  have h1 := h 0
  have h2 : (0 : ℝ) ≤ absDeg S 0 := by exact_mod_cast absDeg_nonneg S 0
  have h3 : c * (n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (Nat.cast_nonneg n)
  linarith

/-- For simple graphs, `IsBoundedZ` of the edge vector is `IsBounded`. -/
theorem isBoundedZ_edgeVec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ) :
    IsBoundedZ (edgeVec G) c ↔ Pseudorandom.Keevash.IsBounded G c :=
  isBoundedZ_edgeVec_iff G c

/-- A single triangle: `|∂₂ {t}|(v) = 2` at its vertices, `0` elsewhere. -/
theorem absDeg_triangle {V : Type*} [Fintype V] [DecidableEq V] {t : Finset V} (ht : t.card = 3)
    (v : V) : absDeg (bd2 (ind t)) v = if v ∈ t then 2 else 0 := by
  rw [absDeg_bd2_of_nonneg (fun s => ind_nonneg t s), triCount_ind ht]
  split_ifs <;> norm_num

/-- Step 0 on a single triangle: `m₀ = 1`. -/
theorem m0_triangle : m0 (bd2 (ind ({0, 1, 2} : Finset (Fin 5)))) = 1 := by
  unfold m0
  rw [total_bd2_ind (by decide)]
  rfl

/-- Step 0 on `S = 0`: no triangles. -/
theorem m0_zero {n : ℕ} : m0 (0 : Finset (Fin n) → ℤ) = 0 := by
  simp [m0]

/-- The zero vector is tridivisible. -/
theorem tridivisible_zero {n : ℕ} : Tridivisible (0 : Finset (Fin n) → ℤ) :=
  ⟨by simp, fun v => by simp⟩

/-- The cone over the four-cycle `0 1 2 3` with apex `4` has boundary the four-cycle. -/
theorem bd2_cone_example {e : Finset (Fin 5)} (he : e.card = 2) :
    bd2 (cone 4 0 1 2 3) e = cyc 0 1 2 3 e :=
  bd2_cone (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) he

/-- The apex of a cone lies in its four triangles. -/
theorem triCount_cone_apex : triCount (conePos (4 : Fin 5) 0 1 2 3) 4 = 4 := by
  rw [triCount_conePos (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)]
  decide

/-- Every corner of a cone lies in two of its triangles. -/
theorem triCount_cone_corner : triCount (conePos (4 : Fin 5) 0 1 2 3) 0 = 2 := by
  rw [triCount_conePos (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)]
  decide

/-- For `J = 0` the ladder of Step 2 is empty. -/
theorem lad_zero_N {n : ℕ} : (lad (0 : Finset (Fin n) → ℤ)).N = 0 := by
  have h := two_N_le (0 : Finset (Fin n) → ℤ)
  have : ∑ v, absDeg (0 : Finset (Fin n) → ℤ) v = 0 := by simp [absDeg]
  rw [this] at h
  omega

/-- If `∂₁ J ≠ 0` there are no walks (this case does not occur in the proof). -/
theorem walks_of_not_balanced {n : ℕ} {J : Finset (Fin n) → ℤ} (h : ¬ ∀ v, deg v J = 0) :
    walks J = [] := by
  unfold walks
  split_ifs
  rfl

/-- Lemma 3.1 for `S = 0` holds with `Φ = 0`. -/
theorem success_zero {n : ℕ} [NeZero n] {c : ℝ} (hc : 0 < c) :
    Success (0 : Finset (Fin n) → ℤ) c 0 := by
  have hp : posPart (0 : Finset (Fin n) → ℤ) = 0 := by
    funext t; simp [posPart]
  refine ⟨fun e _ => by simp [bd2_zero], ?_⟩
  rw [hp, bd2_zero]
  exact (isBoundedZ_zero_iff c).2 hc

/-- `failProb` is a probability. -/
theorem failProb_mem_Icc {n : ℕ} [NeZero n] (S : Finset (Fin n) → ℤ) (c : ℝ) :
    0 ≤ failProb S c ∧ failProb S c ≤ 1 := by
  have hP := fun t => CoverStep.unifPerm_isPMF t n
  constructor
  · exact pE_nonneg (hP _) fun ω0 => pE_nonneg (hP _) fun ω1 => pProb_nonneg (hP _) _
  · have h1 : ∀ ω0, pE (CoverStep.unifPerm (2 * m1 (J0 S ω0)) n) (fun ω1 =>
        pProb (CoverStep.unifPerm (T2 (J1 (J0 S ω0) ω1)) n)
          (fun ω2 => ¬ Success S c (Phi S ω0 ω1 ω2))) ≤ 1 := fun ω0 => by
      refine (pE_mono (hP _) fun ω1 => pProb_le_one (hP _) _).trans ?_
      rw [pE_const (hP _)]
    refine (pE_mono (hP _) h1).trans ?_
    rw [pE_const (hP _)]

/-- The numerical budget behind `success_of_loads` (with `D = c₂ n = 1`): the load bounds
`0.5555`, `1.111`, `26.664` and the degree bounds `|J⁰| < 2.111`, `|J¹| < 6.444` give
`2 · #{triangles at v} < 84.548 < 100`. -/
theorem budget :
    2 * (11 / 10 * (505 / 1000) + (1 + 2 * (11 / 10 * (505 / 1000))) / 2 + 11 / 10 * (101 / 100) +
      2 * (2 * (1 + 2 * (11 / 10 * (505 / 1000))) + 2 * (11 / 10 * (101 / 100))) +
        11 / 10 * (2424 / 100) : ℝ) < 100 := by
  norm_num

end Sanity

end Hole

end Keevash
