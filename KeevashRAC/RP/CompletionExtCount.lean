/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.CompletionLinear
public import KeevashRAC.RP.TemplatePairMean

/-!
# Keevash, §2.6 / §4.2: counting extensions in a `(c, 16)`-typical graph

Let `G` be `(c, 16)`-typical, `H` a graph on `κ` with base `B`, and `φ₀` an embedding of `H[B]`
in `G`.  If the extension is `16`-degenerate, then the number of embeddings `φ` of `H` in `G`
with `φ = φ₀` on `B` is (`card_ext_bounds`)
`(1 - e c - k' δ) d(G)^e n^{k'} ≤ #φ ≤ exp(e c) d(G)^e n^{k'}`, where `e = |H \ H[B]|`,
`k' = |V(H) \ B|` and `δ` is any number with `|V(H)| ≤ δ d(G)^{16} n` (the vertices already used
are excluded at each step).  This is the estimate behind the paper's Lemma 2.10, here for `G`
itself (the factor `d(G)^e` of Lemma 4.2).

The proof adds the vertices outside `B` one at a time in the degeneracy order: when the new vertex
`a` has `t ≤ 16` neighbours among the vertices already embedded, its image ranges over
`⋂_{u} G(φ u)` minus the used vertices, which has `(1 ± t c) d(G)^t n - O(|V(H)|)` elements.
-/

@[expose] public section

namespace Keevash.Completion

open Finset Pseudorandom.Keevash

variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

open Classical in
/-- Partial embeddings: maps `φ` defined on `A ⊇ B` (equal to the junk value `j₀` outside `A`),
injective on `A`, equal to `φ₀` on `B` and sending the edges of `H[A]` to edges of `G`. -/
noncomputable def partialExt (G : SimpleGraph (Fin n)) (H : SimpleGraph κ) (B : Finset κ)
    (φ₀ : κ → Fin n) (j₀ : Fin n) (A : Finset κ) : Finset (κ → Fin n) :=
  univ.filter fun φ => (∀ v ∉ A, φ v = j₀) ∧ (∀ v ∈ B, φ v = φ₀ v) ∧ Set.InjOn φ A ∧
    ∀ a ∈ A, ∀ b ∈ A, H.Adj a b → G.Adj (φ a) (φ b)

open Classical in
/-- The edges of `H[A]` not contained in `B`. -/
noncomputable def extEdgeSet (H : SimpleGraph κ) (B A : Finset κ) : Finset (Sym2 κ) :=
  H.edgeFinset.filter fun s => (∀ v ∈ s, v ∈ A) ∧ ¬ ∀ v ∈ s, v ∈ B

/-- The number of edges of `H[A]` not contained in `B`. -/
noncomputable def extEdges (H : SimpleGraph κ) (B A : Finset κ) : ℕ := (extEdgeSet H B A).card

lemma mem_extEdgeSet {H : SimpleGraph κ} {B A : Finset κ} {s : Sym2 κ} :
    s ∈ extEdgeSet H B A ↔ s ∈ H.edgeSet ∧ (∀ v ∈ s, v ∈ A) ∧ ¬ ∀ v ∈ s, v ∈ B := by
  classical
  simp [extEdgeSet]

lemma extEdges_univ (H : SimpleGraph κ) (B : Finset κ) : extEdges H B univ = newEdges H B := by
  classical
  unfold extEdges newEdges
  congr 1
  ext s
  rw [mem_extEdgeSet]
  simp

lemma extEdges_base (H : SimpleGraph κ) (B : Finset κ) : extEdges H B B = 0 := by
  unfold extEdges
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro s h
  rw [mem_extEdgeSet] at h
  exact h.2.2 h.2.1

/-- Adding a vertex `a ∉ A ∪ B` adds its neighbours in `A` to the edge count. -/
lemma extEdges_insert (H : SimpleGraph κ) [DecidableRel H.Adj] (B A : Finset κ) {a : κ}
    (ha : a ∉ A) (haB : a ∉ B) :
    extEdges H B (insert a A) = extEdges H B A + (A.filter (fun u => H.Adj u a)).card := by
  unfold extEdges
  have hinj : Function.Injective (fun u => s(u, a)) := fun u v h => Sym2.congr_left.1 h
  have hdisj : Disjoint (extEdgeSet H B A)
      ((A.filter (fun u => H.Adj u a)).image (fun u => s(u, a))) := by
    rw [disjoint_left]
    intro s hs hs'
    rw [mem_extEdgeSet] at hs
    simp only [mem_image] at hs'
    obtain ⟨u, -, rfl⟩ := hs'
    exact ha (hs.2.1 a (Sym2.mem_mk_right u a))
  rw [← card_image_of_injective _ hinj, ← card_union_of_disjoint hdisj]
  congr 1
  ext s
  simp only [mem_union, mem_extEdgeSet, mem_image, mem_filter, mem_insert]
  constructor
  · rintro ⟨hs, hA, hB⟩
    by_cases has : a ∈ s
    · right
      obtain ⟨u, rfl⟩ := (Sym2.mem_iff_exists.1 has)
      have hu : u ∈ A := by
        rcases hA u (Sym2.mem_mk_right a u) with h | h
        · subst h; exact absurd hs (by simp)
        · exact h
      exact ⟨u, ⟨hu, (SimpleGraph.mem_edgeSet H).1 hs |>.symm⟩, Sym2.eq_swap⟩
    · left
      refine ⟨hs, fun v hv => ?_, hB⟩
      rcases hA v hv with h | h
      · exact absurd (h ▸ hv) has
      · exact h
  · rintro (⟨hs, hA, hB⟩ | ⟨u, ⟨hu, hadj⟩, rfl⟩)
    · exact ⟨hs, fun v hv => Or.inr (hA v hv), hB⟩
    · refine ⟨by simpa using hadj, fun v hv => ?_, fun h => haB (h a (Sym2.mem_mk_right u a))⟩
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact Or.inr hu
      · exact Or.inl rfl

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : SimpleGraph κ) [DecidableRel H.Adj]
  (B : Finset κ)
  (φ₀ : κ → Fin n) (j₀ : Fin n)

/-- The base case: there is exactly one partial embedding defined on `B`. -/
lemma card_partialExt_base (hinj : Set.InjOn φ₀ B)
    (hadj : ∀ a ∈ B, ∀ b ∈ B, H.Adj a b → G.Adj (φ₀ a) (φ₀ b)) :
    (partialExt G H B φ₀ j₀ B).card = 1 := by
  classical
  rw [card_eq_one]
  refine ⟨fun v => if v ∈ B then φ₀ v else j₀, ?_⟩
  ext φ
  simp only [partialExt, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨h1, h2, -, -⟩
    funext v
    by_cases hv : v ∈ B
    · rw [if_pos hv, h2 v hv]
    · rw [if_neg hv, h1 v hv]
  · rintro rfl
    refine ⟨fun v hv => by simp [hv], fun v hv => by simp [hv], ?_, ?_⟩
    · intro u hu v hv huv
      simp only [mem_coe] at hu hv
      simp only [hu, hv, if_true] at huv
      exact hinj hu hv huv
    · intro a ha b hb hab
      simp only [ha, hb, if_true]
      exact hadj a ha b hb hab

/-- **One step**: extending partial embeddings from `A` to `insert a A`. -/
lemma card_partialExt_insert {A : Finset κ} {a : κ} (ha : a ∉ A) (haB : a ∉ B) (hBA : B ⊆ A) :
    (partialExt G H B φ₀ j₀ (insert a A)).card =
      ∑ φ ∈ partialExt G H B φ₀ j₀ A,
        (commonNbhd G ((A.filter (fun u => H.Adj u a)).image φ) \ A.image φ).card := by
  classical
  have hmaps : ∀ φ ∈ partialExt G H B φ₀ j₀ (insert a A),
      Function.update φ a j₀ ∈ partialExt G H B φ₀ j₀ A := by
    intro φ hφ
    simp only [partialExt, mem_filter, mem_univ, true_and] at hφ ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hφ
    refine ⟨fun v hv => ?_, fun v hv => ?_, ?_, ?_⟩
    · by_cases hva : v = a
      · subst hva; simp
      · rw [Function.update_of_ne hva]; exact h1 v (by simp [hva, hv])
    · have hva : v ≠ a := fun h => haB (h ▸ hv)
      rw [Function.update_of_ne hva]; exact h2 v hv
    · intro u hu v hv huv
      have hua : u ≠ a := fun h => ha (h ▸ hu)
      have hva : v ≠ a := fun h => ha (h ▸ hv)
      rw [Function.update_of_ne hua, Function.update_of_ne hva] at huv
      exact h3 (by simp [mem_coe.1 hu]) (by simp [mem_coe.1 hv]) huv
    · intro u hu v hv huv
      have hua : u ≠ a := fun h => ha (h ▸ hu)
      have hva : v ≠ a := fun h => ha (h ▸ hv)
      rw [Function.update_of_ne hua, Function.update_of_ne hva]
      exact h4 u (mem_insert_of_mem hu) v (mem_insert_of_mem hv) huv
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun ψ hψ => ?_
  simp only [partialExt, mem_filter, mem_univ, true_and] at hψ
  obtain ⟨g1, g2, g3, g4⟩ := hψ
  symm
  refine card_nbij' (fun x => Function.update ψ a x) (fun φ => φ a) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_sdiff, Set.mem_sdiff, mem_coe, commonNbhd, mem_filter, mem_univ, true_and,
      mem_image] at hx
    obtain ⟨hx1, hx2⟩ := hx
    simp only [coe_filter, partialExt, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨⟨fun v hv => ?_, fun v hv => ?_, ?_, ?_⟩, ?_⟩
    · have hva : v ≠ a := fun h => hv (h ▸ mem_insert_self a A)
      rw [Function.update_of_ne hva]; exact g1 v (fun h => hv (mem_insert_of_mem h))
    · have hva : v ≠ a := fun h => haB (h ▸ hv)
      rw [Function.update_of_ne hva]; exact g2 v hv
    · intro u hu v hv huv
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · rfl
      · have hva : v ≠ u := fun h => ha (h ▸ hv)
        rw [Function.update_self, Function.update_of_ne hva] at huv
        exact absurd ⟨v, hv, huv.symm⟩ hx2
      · have hua : u ≠ v := fun h => ha (h ▸ hu)
        rw [Function.update_self, Function.update_of_ne hua] at huv
        exact absurd ⟨u, hu, huv⟩ hx2
      · have hua : u ≠ a := fun h => ha (h ▸ hu)
        have hva : v ≠ a := fun h => ha (h ▸ hv)
        rw [Function.update_of_ne hua, Function.update_of_ne hva] at huv
        exact g3 hu hv huv
    · intro u hu v hv huv
      rw [mem_insert] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact absurd huv (H.loopless.irrefl _)
      · have hva : v ≠ u := fun h => ha (h ▸ hv)
        rw [Function.update_self, Function.update_of_ne hva]
        exact (hx1 _ ⟨v, ⟨hv, huv.symm⟩, rfl⟩).symm
      · have hua : u ≠ v := fun h => ha (h ▸ hu)
        rw [Function.update_self, Function.update_of_ne hua]
        exact hx1 _ ⟨u, ⟨hu, huv⟩, rfl⟩
      · have hua : u ≠ a := fun h => ha (h ▸ hu)
        have hva : v ≠ a := fun h => ha (h ▸ hv)
        rw [Function.update_of_ne hua, Function.update_of_ne hva]
        exact g4 u hu v hv huv
    · rw [Function.update_idem]
      funext v
      by_cases hva : v = a
      · subst hva; rw [Function.update_self, g1 v ha]
      · rw [Function.update_of_ne hva]
  · intro φ hφ
    simp only [coe_filter, partialExt, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hφ
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hφ
    have hagree : ∀ v ∈ A, φ v = ψ v := by
      intro v hv
      have hva : v ≠ a := fun h => ha (h ▸ hv)
      rw [← h5, Function.update_of_ne hva]
    simp only [coe_sdiff, Set.mem_sdiff, mem_coe, commonNbhd, mem_filter, mem_univ, true_and,
      mem_image]
    refine ⟨?_, ?_⟩
    · rintro y ⟨u, ⟨hu, hua⟩, rfl⟩
      rw [← hagree u hu]
      exact h4 u (mem_insert_of_mem hu) a (mem_insert_self a A) hua
    · rintro ⟨u, hu, hua⟩
      rw [← hagree u hu] at hua
      have := h3 (by simp [hu]) (by simp) hua
      exact ha (this ▸ hu)
  · intro x _
    simp
  · intro φ hφ
    simp only [coe_filter, partialExt, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hφ
    rw [← hφ.2]
    funext v
    by_cases hva : v = a
    · subst hva; simp
    · simp [Function.update_of_ne hva]

/-- Bounds on the number of choices for the new vertex. -/
lemma card_choices_bounds {c δ : ℝ} (htyp : IsCHTypical G c 16) (hδ : 0 ≤ δ)
    (hd0 : 0 < density G) {A : Finset κ} {a : κ} {φ : κ → Fin n} (hinj : Set.InjOn φ A)
    (ht : (A.filter (fun u => H.Adj u a)).card ≤ 16)
    (hk : (Fintype.card κ : ℝ) ≤ δ * density G ^ 16 * n) :
    (1 - (A.filter (fun u => H.Adj u a)).card * c - δ) *
        (density G ^ (A.filter (fun u => H.Adj u a)).card * n) ≤
      ((commonNbhd G ((A.filter (fun u => H.Adj u a)).image φ) \ A.image φ).card : ℝ) ∧
    ((commonNbhd G ((A.filter (fun u => H.Adj u a)).image φ) \ A.image φ).card : ℝ) ≤
      Real.exp ((A.filter (fun u => H.Adj u a)).card * c) *
        (density G ^ (A.filter (fun u => H.Adj u a)).card * n) := by
  set T := (A.filter (fun u => H.Adj u a)).image φ
  set t := (A.filter (fun u => H.Adj u a)).card
  have hT : T.card = t :=
    card_image_of_injOn (hinj.mono fun x hx => (mem_filter.1 (mem_coe.1 hx)).1)
  have hb := Keevash.commonNbhd_bounds G (S := T) (htyp T (by rw [hT]; exact ht))
  rw [hT] at hb
  have hd1 : density G ≤ 1 := Keevash.density_le_one G
  have hdt : density G ^ 16 ≤ density G ^ t := pow_le_pow_of_le_one hd0.le hd1 ht
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsd : ((commonNbhd G T \ A.image φ).card : ℝ) ≥ (commonNbhd G T).card - A.card := by
    have h1 := le_card_sdiff (A.image φ) (commonNbhd G T)
    have h2 : (A.image φ).card ≤ A.card := card_image_le
    have : (commonNbhd G T).card ≤ (commonNbhd G T \ A.image φ).card + A.card := by omega
    have : ((commonNbhd G T).card : ℝ) ≤ (commonNbhd G T \ A.image φ).card + A.card := by
      exact_mod_cast this
    linarith
  have hA : (A.card : ℝ) ≤ Fintype.card κ := by exact_mod_cast card_le_univ A
  constructor
  · have : δ * (density G ^ t * n) ≥ δ * density G ^ 16 * n := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdt hδ) hn0
    nlinarith [hb.1]
  · have hsub : ((commonNbhd G T \ A.image φ).card : ℝ) ≤ (commonNbhd G T).card := by
      exact_mod_cast card_le_card sdiff_subset
    have hexp : 1 + t * c ≤ Real.exp (t * c) := by
      have := Real.add_one_le_exp (t * c); linarith
    have : (1 + t * c) * (density G ^ t * n) ≤ Real.exp (t * c) * (density G ^ t * n) :=
      mul_le_mul_of_nonneg_right hexp (by positivity)
    linarith [hb.2]

/-- **Extension counting, inductive form**: for `Q` disjoint from `B`, the partial embeddings
defined on `B ∪ Q` number `(1 ± …) d^{e(B ∪ Q)} n^{|Q|}`. -/
theorem card_partialExt_bounds {c δ : ℝ} (htyp : IsCHTypical G c 16) (hc0 : 0 ≤ c) (hδ : 0 ≤ δ)
    (hd0 : 0 < density G) (hk : (Fintype.card κ : ℝ) ≤ δ * density G ^ 16 * n)
    (hcδ : 16 * c + δ ≤ 1) (hinj : Set.InjOn φ₀ B)
    (hadj : ∀ a ∈ B, ∀ b ∈ B, H.Adj a b → G.Adj (φ₀ a) (φ₀ b))
    {r : κ → ℕ} (hr : Function.Injective r)
    (hdeg : ∀ v ∉ B, (univ.filter (fun u => H.Adj u v ∧ (u ∈ B ∨ r u < r v))).card ≤ 16)
    (Q : Finset κ) (hQ : Disjoint Q B) :
    (1 - extEdges H B (B ∪ Q) * c - Q.card * δ) *
        (density G ^ extEdges H B (B ∪ Q) * (n : ℝ) ^ Q.card) ≤
      (partialExt G H B φ₀ j₀ (B ∪ Q)).card ∧
    ((partialExt G H B φ₀ j₀ (B ∪ Q)).card : ℝ) ≤
      Real.exp (extEdges H B (B ∪ Q) * c) *
        (density G ^ extEdges H B (B ∪ Q) * (n : ℝ) ^ Q.card) := by
  revert hQ
  refine Finset.induction_on_max_value r Q ?_ ?_
  · intro _
    rw [union_empty, card_partialExt_base G H B φ₀ j₀ hinj hadj, extEdges_base]
    simp
  · intro a s has hmax ih hQ
    have haB : a ∉ B := fun h => disjoint_left.1 hQ (mem_insert_self a s) h
    have hsB : Disjoint s B := disjoint_of_subset_left (subset_insert a s) hQ
    obtain ⟨ih1, ih2⟩ := ih hsB
    set A := B ∪ s with hA
    have haA : a ∉ A := by simp [hA, haB, has]
    have hunion : B ∪ insert a s = insert a A := by
      ext x; simp only [hA, mem_union, mem_insert]; tauto
    rw [hunion, card_partialExt_insert G H B φ₀ j₀ haA haB subset_union_left,
      extEdges_insert H B A haA haB, card_insert_of_notMem has]
    set t := (A.filter (fun u => H.Adj u a)).card with ht_def
    set E := extEdges H B A
    set N := (partialExt G H B φ₀ j₀ A).card
    have ht : t ≤ 16 := by
      refine le_trans (card_le_card fun u hu => ?_) (hdeg a haB)
      simp only [mem_filter, mem_univ, true_and, hA, mem_union] at hu ⊢
      refine ⟨hu.2, ?_⟩
      rcases hu.1 with hu' | hu'
      · exact Or.inl hu'
      · right
        refine lt_of_le_of_ne (hmax u hu') fun h => ?_
        rw [hr h] at hu'
        exact has hu'
    have hbounds : ∀ φ ∈ partialExt G H B φ₀ j₀ A,
        (1 - t * c - δ) * (density G ^ t * n) ≤
          ((commonNbhd G ((A.filter (fun u => H.Adj u a)).image φ) \ A.image φ).card : ℝ) ∧
        ((commonNbhd G ((A.filter (fun u => H.Adj u a)).image φ) \ A.image φ).card : ℝ) ≤
          Real.exp (t * c) * (density G ^ t * n) := by
      intro φ hφ
      simp only [partialExt, mem_filter, mem_univ, true_and] at hφ
      exact card_choices_bounds G H htyp hδ hd0 hφ.2.2.1 ht hk
    have hsum_lo : (N : ℝ) * ((1 - t * c - δ) * (density G ^ t * n)) ≤
        ∑ φ ∈ partialExt G H B φ₀ j₀ A,
          ((commonNbhd G ((A.filter (fun u => H.Adj u a)).image φ) \ A.image φ).card : ℝ) := by
      have := sum_le_sum fun φ hφ => (hbounds φ hφ).1
      rw [sum_const, nsmul_eq_mul] at this
      exact this
    have hsum_hi : ∑ φ ∈ partialExt G H B φ₀ j₀ A,
          ((commonNbhd G ((A.filter (fun u => H.Adj u a)).image φ) \ A.image φ).card : ℝ) ≤
        (N : ℝ) * (Real.exp (t * c) * (density G ^ t * n)) := by
      have := sum_le_sum fun φ hφ => (hbounds φ hφ).2
      rw [sum_const, nsmul_eq_mul] at this
      exact this
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hdt : 0 ≤ density G ^ t * n := by positivity
    have ht' : (t : ℝ) ≤ 16 := by exact_mod_cast ht
    have hlow0 : 0 ≤ 1 - t * c - δ := by nlinarith
    push_cast
    have hpow : density G ^ (E + t) * (n : ℝ) ^ (s.card + 1) =
        (density G ^ E * (n : ℝ) ^ s.card) * (density G ^ t * n) := by
      rw [pow_add, pow_succ]; ring
    rw [hpow]
    have hD : 0 ≤ density G ^ E * (n : ℝ) ^ s.card := by positivity
    constructor
    · refine le_trans ?_ hsum_lo
      have h1 : (1 - E * c - s.card * δ) * (density G ^ E * (n : ℝ) ^ s.card) *
          ((1 - t * c - δ) * (density G ^ t * n)) ≤
          (N : ℝ) * ((1 - t * c - δ) * (density G ^ t * n)) :=
        mul_le_mul_of_nonneg_right ih1 (mul_nonneg hlow0 hdt)
      have h2 : (1 - (E + t) * c - (s.card + 1) * δ) ≤
          (1 - E * c - s.card * δ) * (1 - t * c - δ) := by
        have : 0 ≤ (E * c + s.card * δ) * (t * c + δ) := by positivity
        nlinarith
      calc (1 - ((E : ℝ) + t) * c - (s.card + 1) * δ) *
            ((density G ^ E * (n : ℝ) ^ s.card) * (density G ^ t * n))
          ≤ ((1 - E * c - s.card * δ) * (1 - t * c - δ)) *
            ((density G ^ E * (n : ℝ) ^ s.card) * (density G ^ t * n)) :=
            mul_le_mul_of_nonneg_right h2 (mul_nonneg hD hdt)
        _ = (1 - E * c - s.card * δ) * (density G ^ E * (n : ℝ) ^ s.card) *
            ((1 - t * c - δ) * (density G ^ t * n)) := by ring
        _ ≤ _ := h1
    · refine hsum_hi.trans ?_
      have h1 : (N : ℝ) * (Real.exp (t * c) * (density G ^ t * n)) ≤
          Real.exp (E * c) * (density G ^ E * (n : ℝ) ^ s.card) *
            (Real.exp (t * c) * (density G ^ t * n)) :=
        mul_le_mul_of_nonneg_right ih2 (by positivity)
      refine h1.trans (le_of_eq ?_)
      rw [show ((E : ℝ) + t) * c = E * c + t * c by ring, Real.exp_add]
      ring

/-- **Extension counting** (Lemma 2.10 for `G`): if `G` is `(c, 16)`-typical, the extension is
`16`-degenerate (rank `r`), `φ₀` embeds `H[B]` in `G`, and `|V(H)| ≤ δ d(G)^{16} n`, then the number
`N` of embeddings of `H` in `G` extending `φ₀` satisfies
`(1 - e c - k' δ) d(G)^e n^{k'} ≤ N ≤ exp(e c) d(G)^e n^{k'}`, `e = |H \ H[B]|`,
`k' = |V(H) \ B|`. -/
theorem card_ext_bounds {c δ : ℝ} (htyp : IsCHTypical G c 16) (hc0 : 0 ≤ c) (hδ : 0 ≤ δ)
    (hd0 : 0 < density G) (hk : (Fintype.card κ : ℝ) ≤ δ * density G ^ 16 * n)
    (hcδ : 16 * c + δ ≤ 1) (hinj : Set.InjOn φ₀ B)
    (hadj : ∀ a ∈ B, ∀ b ∈ B, H.Adj a b → G.Adj (φ₀ a) (φ₀ b))
    (hdeg : IsDegenerateExt H B 16) (hn : 0 < n) :
    (1 - newEdges H B * c - (Fintype.card κ - B.card : ℕ) * δ) *
        (density G ^ newEdges H B * (n : ℝ) ^ (Fintype.card κ - B.card)) ≤
      ((univ.filter (fun φ : κ → Fin n => (∀ v ∈ B, φ v = φ₀ v) ∧ Function.Injective φ ∧
        ∀ a b, H.Adj a b → G.Adj (φ a) (φ b))).card : ℝ) ∧
    ((univ.filter (fun φ : κ → Fin n => (∀ v ∈ B, φ v = φ₀ v) ∧ Function.Injective φ ∧
        ∀ a b, H.Adj a b → G.Adj (φ a) (φ b))).card : ℝ) ≤
      Real.exp (newEdges H B * c) *
        (density G ^ newEdges H B * (n : ℝ) ^ (Fintype.card κ - B.card)) := by
  classical
  obtain ⟨r, hr, hdeg'⟩ := hdeg
  have hdeg'' : ∀ v ∉ B, (univ.filter (fun u => H.Adj u v ∧ (u ∈ B ∨ r u < r v))).card ≤ 16 := by
    intro v hv
    convert hdeg' v hv using 2
    ext u
    simp only [mem_filter]
  have h := card_partialExt_bounds G H B φ₀ ⟨0, hn⟩ htyp hc0 hδ hd0 hk hcδ hinj hadj hr hdeg''
    (univ \ B) sdiff_disjoint
  have hU : B ∪ (univ \ B) = univ := by simp
  have hc : (univ \ B).card = Fintype.card κ - B.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
  rw [hU, extEdges_univ, hc] at h
  have heq : partialExt G H B φ₀ ⟨0, hn⟩ univ = univ.filter (fun φ : κ → Fin n =>
      (∀ v ∈ B, φ v = φ₀ v) ∧ Function.Injective φ ∧ ∀ a b, H.Adj a b → G.Adj (φ a) (φ b)) := by
    ext φ
    simp [partialExt, Set.injOn_univ]
  rw [heq] at h
  exact h

end Keevash.Completion
