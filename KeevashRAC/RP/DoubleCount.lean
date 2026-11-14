/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.Necessary

/-!
# The double counting in the proof of Theorem 1.1 (the bound `L₂`)

A *run* of length `m` is a sequence `s : Fin m → Finset (Fin n)` of pairwise distinct triples
all of which belong to one Steiner triple system (i.e. a sequence of edge-disjoint triangles
that can be completed to an STS; in the paper these are the stopped triangle removal processes
that can be completed by Theorem 2.1).

For a fixed STS `B` (which has `n(n-1)/6` blocks) the number of runs inside `B` is the falling
factorial `(n(n-1)/6)_m`; hence `#runs ≤ STS(n) · (n(n-1)/6)_m`.  This is the estimate
"each fixed STS is counted at most `e^{L₂}` times" of the paper.
-/

@[expose] public section

open Finset

namespace Keevash

/-- A run of length `m`: pairwise distinct triples, all contained in a common STS. -/
def IsRun (n m : ℕ) (s : Fin m → Finset (Fin n)) : Prop :=
  Function.Injective s ∧ ∃ B : Finset (Finset (Fin n)), STS.IsSTS B ∧ ∀ i, s i ∈ B

/-- An STS on `Fin n` has exactly `n(n-1)/6` blocks. -/
lemma card_sts {n : ℕ} {B : Finset (Finset (Fin n))} (hB : STS.IsSTS B) :
    B.card = n * (n - 1) / 6 := by
  have := card_mul_eq_six_mul hB
  rw [Fintype.card_fin] at this
  omega

open Classical in
/-- The number of injective sequences of length `m` with values in a finite set `B`. -/
lemma card_inj_seq_le {β : Type*} [Fintype β] [DecidableEq β] (B : Finset β) (m : ℕ) :
    ((univ : Finset (Fin m → β)).filter
      (fun s => Function.Injective s ∧ ∀ i, s i ∈ B)).card ≤ B.card.descFactorial m := by
  have hsub : (univ : Finset (Fin m → β)).filter (fun s => Function.Injective s ∧ ∀ i, s i ∈ B) ⊆
      (univ : Finset (Fin m ↪ B)).image (fun e i => (e i).1) := by
    intro s hs
    rw [mem_filter] at hs
    rw [mem_image]
    refine ⟨⟨fun i => ⟨s i, hs.2.2 i⟩, fun i j hij => hs.2.1 (congrArg Subtype.val hij)⟩,
      mem_univ _, rfl⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]

open Classical in
/-- **Double counting.** The number of runs of length `m` is at most
`STS(n) · (n(n-1)/6)_m`. -/
theorem card_runs_le (n m : ℕ) (R : Finset (Fin m → Finset (Fin n)))
    (hR : ∀ s ∈ R, IsRun n m s) :
    R.card ≤ STS.D n * (n * (n - 1) / 6).descFactorial m := by
  have hsub : R ⊆ (univ : Finset (STS.STSOn n)).biUnion (fun B =>
      (univ : Finset (Fin m → Finset (Fin n))).filter
        (fun s => Function.Injective s ∧ ∀ i, s i ∈ B.1)) := by
    intro s hs
    obtain ⟨hinj, B, hB, hsB⟩ := hR s hs
    rw [mem_biUnion]
    exact ⟨⟨B, hB⟩, mem_univ _, mem_filter.2 ⟨mem_univ _, hinj, hsB⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ B : STS.STSOn n, ((univ : Finset (Fin m → Finset (Fin n))).filter
        (fun s => Function.Injective s ∧ ∀ i, s i ∈ B.1)).card
      ≤ ∑ _B : STS.STSOn n, (n * (n - 1) / 6).descFactorial m := by
        refine sum_le_sum fun B _ => ?_
        have := card_inj_seq_le B.1 m
        rwa [card_sts B.2] at this
    _ = STS.D n * (n * (n - 1) / 6).descFactorial m := by
        rw [sum_const, card_univ, smul_eq_mul, STS.D, Nat.card_eq_fintype_card]

end Keevash
