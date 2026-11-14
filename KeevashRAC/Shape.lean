/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.LinCount

/-!
# Linear shapes

A *symbolic vertex* is a pair `(B, S)` of a set of base indices and a set of variables; given base
values `β` and variable values `y` it has the value `∑_{b ∈ B} β b + ∑_{i ∈ S} yᵢ` in an
`𝔽₂`-vector space `F` (`sval`). Symbolic vertices add by symmetric difference (`sadd`,
`sval_sadd`).

A *linear shape* is a finite list of symbolic vertices together with a set of pairs of them (the
edges of a configuration). We bound, uniformly in the base values, the number of variable values
`y` for which a given vertex takes a given value, or a given pair takes given values or a given
sum (`card_vx_eq`, `card_pair_le`, `card_sum_eq`): these are the inputs of the greedy lemma.
-/

@[expose] public section

namespace KeevashRAC

open Finset

variable {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]
variable {nb g : ℕ}

/-- A symbolic vertex `(B, S)`. -/
abbrev SVtx (nb g : ℕ) := Finset (Fin nb) × Finset (Fin g)

/-- The value `∑_{b ∈ B} β b + ∑_{i ∈ S} yᵢ`. -/
def sval (β : Fin nb → F) (y : Fin g → F) (s : SVtx nb g) : F :=
  ∑ b ∈ s.1, β b + ∑ i ∈ s.2, y i

/-- The sum of two symbolic vertices (symmetric differences). -/
def sadd (s t : SVtx nb g) : SVtx nb g := (symmDiff s.1 t.1, symmDiff s.2 t.2)

theorem add_self_eq_zero (v : F) : v + v = 0 := by
  have : (2 : ZMod 2) • v = 0 := by rw [show (2 : ZMod 2) = 0 from rfl, zero_smul]
  rwa [two_smul] at this

theorem sum_symmDiff {ι : Type*} [DecidableEq ι] (A B : Finset ι) (f : ι → F) :
    ∑ i ∈ symmDiff A B, f i = ∑ i ∈ A, f i + ∑ i ∈ B, f i := by
  rw [symmDiff_def, sup_eq_union, sum_union (disjoint_sdiff_sdiff)]
  rw [← sum_sdiff (inter_subset_left : A ∩ B ⊆ A), ← sum_sdiff (inter_subset_right : A ∩ B ⊆ B)]
  rw [sdiff_inter_self_left, sdiff_inter_self_right]
  have := add_self_eq_zero (∑ i ∈ A ∩ B, f i)
  rw [show ∑ i ∈ A \ B, f i + ∑ i ∈ A ∩ B, f i + (∑ i ∈ B \ A, f i + ∑ i ∈ A ∩ B, f i) =
    ∑ i ∈ A \ B, f i + ∑ i ∈ B \ A, f i + (∑ i ∈ A ∩ B, f i + ∑ i ∈ A ∩ B, f i) by abel, this,
    add_zero]

theorem sval_sadd (β : Fin nb → F) (y : Fin g → F) (s t : SVtx nb g) :
    sval β y (sadd s t) = sval β y s + sval β y t := by
  unfold sval sadd
  rw [sum_symmDiff, sum_symmDiff]
  abel

/-- The value as an affine form in `y`. -/
theorem sval_eq_aff (β : Fin nb → F) (y : Fin g → F) (s : SVtx nb g) :
    sval β y s = aff (∑ b ∈ s.1, β b) s.2 y := rfl

/-- The constant part of a symbolic vertex. -/
def scst (β : Fin nb → F) (s : SVtx nb g) : F := ∑ b ∈ s.1, β b

/-- Number of `y` giving a nonconstant symbolic vertex a prescribed value. -/
theorem card_vx_eq (β : Fin nb → F) {s : SVtx nb g} (hs : s.2.Nonempty) (v : F) :
    (univ.filter fun y : Fin g → F => sval β y s = v).card = Fintype.card F ^ (g - 1) :=
  card_sol_one hs v

/-- Number of `y` giving two nonconstant symbolic vertices with different variable sets
prescribed values. -/
theorem card_pair_le (β : Fin nb → F) {s t : SVtx nb g} (hs : s.2.Nonempty) (ht : t.2.Nonempty)
    (hst : s.2 ≠ t.2) (v w : F) :
    (univ.filter fun y : Fin g → F => sval β y s = v ∧ sval β y t = w).card ≤
      Fintype.card F ^ (g - 2) :=
  card_sol_two_le hs ht hst v w

/-- Number of `y` giving a symbolic vertex (or a sum of two) a prescribed value: at most
`|F|^(g-1)` if it is nonconstant, and `|F|^g` times the indicator of a correct constant
otherwise. -/
theorem card_val_le (β : Fin nb → F) (s : SVtx nb g) (v : F) :
    ((univ.filter fun y : Fin g → F => sval β y s = v).card : ℝ) ≤
      Fintype.card F ^ (g - 1) + (if s.2 = ∅ ∧ scst β s = v then (Fintype.card F : ℝ) ^ g
        else 0) := by
  by_cases hs : s.2 = ∅
  · by_cases hv : scst β s = v
    · rw [if_pos ⟨hs, hv⟩]
      have := card_sol_le_pow (∑ b ∈ s.1, β b) s.2 v
      have h2 : ((univ.filter fun y : Fin g → F => sval β y s = v).card : ℝ) ≤
          (Fintype.card F : ℝ) ^ g := by exact_mod_cast this
      have : (0 : ℝ) ≤ Fintype.card F ^ (g - 1) := by positivity
      linarith
    · rw [if_neg (fun h => hv h.2)]
      have : (univ.filter fun y : Fin g → F => sval β y s = v) = ∅ := by
        rw [filter_eq_empty_iff]
        intro y _ h
        apply hv
        unfold scst; unfold sval at h; rw [hs, sum_empty, add_zero] at h; exact h
      rw [this]; simp
  · rw [card_vx_eq β (nonempty_iff_ne_empty.2 hs) v]
    have : (0 : ℝ) ≤ if s.2 = ∅ ∧ scst β s = v then (Fintype.card F : ℝ) ^ g else 0 := by
      split_ifs <;> positivity
    push_cast; linarith

/-! ### Shapes, hits and exclusions -/

/-- The sum of the two labels of an unordered pair. -/
def psum (e : Sym2 F) : F := Sym2.lift ⟨fun a b => a + b, fun a b => add_comm a b⟩ e

/-- The number of pairs of `X` on the line of sum `s`. -/
def lineCnt (X : Finset (Sym2 F)) (s : F) : ℕ := (X.filter fun e => psum e = s).card

/-- The number of pairs of `X` containing `u`. -/
def degCnt (X : Finset (Sym2 F)) (u : F) : ℕ := (X.filter fun e => u ∈ e).card

/-- A linear shape: symbolic vertices and a set of (ordered) pairs of them, the *new edges*. -/
structure LShape (nb g m : ℕ) where
  vx : Fin m → SVtx nb g
  N : Finset (Fin m × Fin m)

variable {m : ℕ} (σ : LShape nb g m) (β : Fin nb → F)

/-- The label pair of the new edge `p` for the variables `y`. -/
def LShape.lab (y : Fin g → F) (p : Fin m × Fin m) : Sym2 F :=
  s(sval β y (σ.vx p.1), sval β y (σ.vx p.2))

/-- Vertex hits: new edges at the label `u`. -/
def LShape.hitV (y : Fin g → F) (u : F) : ℕ :=
  (σ.N.filter fun p => sval β y (σ.vx p.1) = u ∨ sval β y (σ.vx p.2) = u).card

/-- Line hits: new edges of label sum `s`. -/
def LShape.hitL (y : Fin g → F) (s : F) : ℕ :=
  (σ.N.filter fun p => sval β y (σ.vx p.1) + sval β y (σ.vx p.2) = s).card

theorem LShape.hitV_le (y : Fin g → F) (u : F) : σ.hitV β y u ≤ σ.N.card :=
  card_filter_le _ _

theorem LShape.hitL_le (y : Fin g → F) (s : F) : σ.hitL β y s ≤ σ.N.card :=
  card_filter_le _ _

/-- A sum over `y` of a count over `N` is a sum over `N` of a count over `y`. -/
theorem sum_card_filter_comm {ι : Type*} (A : Finset (Fin g → F)) (N : Finset ι)
    (P : (Fin g → F) → ι → Prop) [∀ y i, Decidable (P y i)] :
    ∑ y ∈ A, ((N.filter fun i => P y i).card : ℝ) =
      ∑ i ∈ N, ((A.filter fun y => P y i).card : ℝ) := by
  simp_rw [card_filter, Nat.cast_sum]
  rw [sum_comm]

/-- **Sum of vertex hits.** -/
theorem LShape.sum_hitV_le (A : Finset (Fin g → F)) (u : F) :
    ∑ y ∈ A, (σ.hitV β y u : ℝ) ≤
      ∑ p ∈ σ.N, (2 * (Fintype.card F : ℝ) ^ (g - 1) +
        ((if (σ.vx p.1).2 = ∅ ∧ scst β (σ.vx p.1) = u then (Fintype.card F : ℝ) ^ g else 0) +
         (if (σ.vx p.2).2 = ∅ ∧ scst β (σ.vx p.2) = u then (Fintype.card F : ℝ) ^ g else 0))) := by
  unfold LShape.hitV
  rw [sum_card_filter_comm]
  refine sum_le_sum fun p _ => ?_
  have h1 := card_val_le β (σ.vx p.1) u
  have h2 := card_val_le β (σ.vx p.2) u
  have hsub : ((A.filter fun y => sval β y (σ.vx p.1) = u ∨ sval β y (σ.vx p.2) = u).card : ℝ) ≤
      (univ.filter fun y : Fin g → F => sval β y (σ.vx p.1) = u).card +
        (univ.filter fun y : Fin g → F => sval β y (σ.vx p.2) = u).card := by
    have : (A.filter fun y => sval β y (σ.vx p.1) = u ∨ sval β y (σ.vx p.2) = u) ⊆
        (univ.filter fun y : Fin g → F => sval β y (σ.vx p.1) = u) ∪
          (univ.filter fun y : Fin g → F => sval β y (σ.vx p.2) = u) := by
      intro y hy
      simp only [mem_filter, mem_union, mem_univ, true_and] at hy ⊢
      exact hy.2
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  linarith

/-- **Sum of line hits.** -/
theorem LShape.sum_hitL_le (A : Finset (Fin g → F)) (s : F) :
    ∑ y ∈ A, (σ.hitL β y s : ℝ) ≤
      ∑ p ∈ σ.N, ((Fintype.card F : ℝ) ^ (g - 1) +
        (if (sadd (σ.vx p.1) (σ.vx p.2)).2 = ∅ ∧ scst β (sadd (σ.vx p.1) (σ.vx p.2)) = s then
          (Fintype.card F : ℝ) ^ g else 0)) := by
  unfold LShape.hitL
  rw [sum_card_filter_comm]
  refine sum_le_sum fun p _ => ?_
  have h := card_val_le β (sadd (σ.vx p.1) (σ.vx p.2)) s
  have hsub : (A.filter fun y => sval β y (σ.vx p.1) + sval β y (σ.vx p.2) = s) ⊆
      univ.filter fun y : Fin g → F => sval β y (sadd (σ.vx p.1) (σ.vx p.2)) = s := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    rw [sval_sadd]; exact hy.2
  have := card_le_card hsub
  have : ((A.filter fun y => sval β y (σ.vx p.1) + sval β y (σ.vx p.2) = s).card : ℝ) ≤
      (univ.filter fun y : Fin g → F => sval β y (sadd (σ.vx p.1) (σ.vx p.2)) = s).card := by
    exact_mod_cast this
  linarith

end KeevashRAC
