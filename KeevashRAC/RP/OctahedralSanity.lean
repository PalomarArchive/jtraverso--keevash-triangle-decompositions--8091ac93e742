/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.Octahedral

/-! # Keevash, Lemma 3.2: sanity checks

Small and degenerate cases of the definitions and statements of `Octahedral*.lean`.
-/

@[expose] public section

namespace Keevash

namespace Octa

namespace Sanity

open Finset Pseudorandom Pseudorandom.Keevash Equiv

/-- Phase I fixes the three bottom positions. -/
theorem card_fixed1 : fixed1.card = 3 := by decide

/-- Phase II fixes the bottom row and the position `(2, 1)`. -/
theorem card_fixed2 : fixed2.card = 4 := by decide

/-- A Phase I octahedron on six distinct vertices has `9` new edges (the paper: `|H \ H[F]| = 9`
for the extension `E₁` of Phase I). -/
theorem card_newEdges_phase1 :
    (newEdges (emb ![(0 : Fin 6), 1, 2] ![3, 4, 5]) fixed1).card = 9 := by decide

/-- A Phase II octahedron on six distinct vertices has `7` new edges. -/
theorem card_newEdges_phase2 :
    (newEdges (emb ![(0 : Fin 6), 1, 2] ![3, 4, 5]) fixed2).card = 7 := by decide

/-- The whole octahedron has `12` edges (no fixed positions). -/
theorem card_newEdges_all :
    (newEdges (emb ![(0 : Fin 6), 1, 2] ![3, 4, 5]) ∅).card = 12 := by decide

/-- A degenerate (non-injective) top row produces fewer edges: such configurations are never
available. -/
theorem card_newEdges_degenerate :
    (newEdges (emb ![(0 : Fin 6), 1, 2] ![0, 4, 5]) fixed1).card < 9 := by decide

/-- The old edge opposite to `tri k j`. -/
theorem oppEdge_example : oppEdge ![(0 : Fin 6), 1, 2] 0 = {1, 2} := by decide

/-- The empty listing lists `Φ = 0`. -/
theorem isSignedListing_zero {n : ℕ} :
    IsSignedListing (n := n) 0 (Fin.elim0 : Fin 0 → Fin 3 → Fin n) Fin.elim0 where
  inj k := k.elim0
  sign k := k.elim0
  count_pos f := by simp
  count_neg f := by simp

/-- The empty pairing is a pairing of the empty listing. -/
theorem isPairing_empty {n : ℕ} (S : SimpleGraph (Fin n)) :
    IsPairing (Fin.elim0 : Fin 0 → Fin 3 → Fin n) Fin.elim0 S
      (Fin.elim0 : Fin 0 → (Fin 0 × Fin 3) × (Fin 0 × Fin 3)) where
  pos i := i.elim0
  neg i := i.elim0
  edge i := i.elim0
  injp i := i.elim0
  injn i := i.elim0
  neg_paired k := k.elim0
  unpaired k := k.elim0

/-- The trivial Hole output `M^o = M^i = ∅` for `S = ∅`. -/
theorem isHoleOutput_empty {n : ℕ} (hn : 0 < n) (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj]
    {c₃ : ℝ} (hc₃ : 0 < c₃) : IsHoleOutput Gs ⊥ c₃ ∅ ∅ := by
  refine ⟨by simp, by simp, ?_, ?_, ?_, fun v => ?_⟩
  · intro u v _; simp [cover]
  · intro u v _; simp [cover]
  · intro u v _; simp [cover]
  · have : nbrCount (shadow (∅ : Finset (Finset (Fin n)))) v = 0 := by
      simp [nbrCount, shadow]
    rw [this]; push_cast; positivity

/-- For `Φ = 0` (`S = ∅`, nothing to eliminate) the algorithm always succeeds: there are no steps
and its output is `Ψ = 0`. -/
theorem succeeds_zero {n : ℕ} (hn : 0 < n) (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj]
    {c₃ : ℝ} (hc₃ : 0 < c₃) (ω : Fin (0 + 0) → Perm (Cfg n)) :
    Succeeds Gs (fun _ _ _ => True) (Fin.elim0 : Fin 0 → Fin 3 → Fin n) Fin.elim0 0 Fin.elim0 ⊥ c₃ ω := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine succeeds_of_good (c₂ := c₃ / 3) (B₁ := c₃ / 3) (B₂ := c₃ / 3) isSignedListing_zero
    (isPairing_empty ⊥) bot_le (fun u v _ => by simp [bd2]) (fun v => ?_) (by linarith) ?_
  · have : nbrCount (⊥ : SimpleGraph (Fin n)) v = 0 := by simp [nbrCount]
    rw [this]; push_cast; positivity
  · refine ⟨initSt, rfl, fun v => ?_⟩
    have h1 : potA (initSt : St n 0) v = 0 := by
      simp [potA, initSt, degX, CoverStep.degIn, topCnt]
    have h2 : degX (initSt : St n 0).U₂ v = 0 := by simp [initSt, degX, CoverStep.degIn]
    rw [h1, h2]; push_cast
    constructor <;> positivity

/-- The constant: at `d(G) = d(G*) = 1` the boundedness constant of the proof is
`c₂ + B₁ + B₂ = 22001 c₂`, far below the paper's `c₃ = 10²⁰ c₂`. -/
theorem constant_at_one (c₂ : ℝ) :
    c₂ + 80 * (100 * c₂) / 1 ^ 9 + (2 * (100 * c₂) + 138 * (100 * c₂) / 1 ^ 9) = 22001 * c₂ := by
  ring

/-- The hypotheses `n^{-a} ≤ c₂ ≤ d(G)⁵⁴ / 10¹⁸` of `lemma_3_2` are satisfiable: e.g. `d(G) = 1`,
`a = 1/2`, `c₂ = 10⁻¹⁸`, `n = 10³⁶`. -/
theorem hyps_satisfiable :
    ((10 ^ 36 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 10 ^ 18 ∧ (1 / 10 ^ 18 : ℝ) ≤ 1 ^ 54 / 10 ^ 18 := by
  refine ⟨?_, by norm_num⟩
  have h : ((10 ^ 36 : ℕ) : ℝ) = ((10 : ℝ) ^ 18) ^ (2 : ℝ) := by
    rw [Real.rpow_two]; push_cast; ring
  rw [h, ← Real.rpow_mul (by positivity)]
  norm_num

end Sanity

end Octa

end Keevash
