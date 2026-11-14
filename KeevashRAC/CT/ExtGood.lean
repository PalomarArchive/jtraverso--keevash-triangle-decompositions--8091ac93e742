/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.CompletionExtCount
public import KeevashRAC.CT.BadExt

/-!
# Counting good extensions (Lemma 2.10 without `(c, 16)`-typicality)

`HG16 G c X`: every subset of `X` with at most `16` elements is `c`-good. We count the embeddings
`φ` of `H` extending `φ₀` whose image is `HG16`, assuming only that the image of the base is
`HG16` and that every good set `T` with `|T| ≤ 15` has at most `η` bad one-vertex extensions
(`card_bad_insert_le`):

* `card_extGood_bounds`: `(1 - e c - k' δ) d^e n^{k'} ≤ #φ ≤ exp(e c) d^e n^{k'}`, provided
  `|V(H)| + 16 (|V(H)| + 1)^15 η ≤ δ d^{16} n`.

This is `card_ext_bounds` with the counted embeddings restricted to `HG16` images: the upper bound
only uses the goodness of the neighbourhood sets (which are subsets of the image), and in the lower
bound every step loses at most `16 (|V(H)| + 1)^15 η` vertices (bad extensions of the subsets of the
image).
-/

@[expose] public section

namespace KeevashRAC.CT

open Finset Pseudorandom.Keevash Keevash.Completion

variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Every subset of `X` with at most `16` elements is `c`-good. -/
def HG16 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ) (X : Finset (Fin n)) : Prop :=
  ∀ T ⊆ X, T.card ≤ 16 → GoodSet G c T

noncomputable instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ)
    (X : Finset (Fin n)) : Decidable (HG16 G c X) := Classical.propDecidable _

theorem HG16.mono {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c : ℝ} {X Y : Finset (Fin n)}
    (h : HG16 G c X) (hYX : Y ⊆ X) : HG16 G c Y := fun T hT => h T (hT.trans hYX)

open Classical in
/-- The partial embeddings of `partialExt` whose image is `HG16`. -/
noncomputable def partialExtG (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ)
    (H : SimpleGraph κ) (B : Finset κ) (φ₀ : κ → Fin n) (j₀ : Fin n) (A : Finset κ) :
    Finset (κ → Fin n) :=
  (partialExt G H B φ₀ j₀ A).filter fun φ => HG16 G c (A.image φ)

omit [Fintype κ] in
theorem image_update_insert (ψ : κ → Fin n) {a : κ} {A : Finset κ} (ha : a ∉ A) (x : Fin n) :
    (insert a A).image (Function.update ψ a x) = insert x (A.image ψ) := by
  rw [image_insert, Function.update_self]
  congr 1
  refine image_congr fun v hv => ?_
  have hva : v ≠ a := fun h => ha (h ▸ hv)
  simp [Function.update_of_ne hva]

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ) (H : SimpleGraph κ)
  [DecidableRel H.Adj] (B : Finset κ) (φ₀ : κ → Fin n) (j₀ : Fin n)

/-- **One step**, good version. -/
lemma card_partialExtG_insert {A : Finset κ} {a : κ} (ha : a ∉ A) (haB : a ∉ B) :
    (partialExtG G c H B φ₀ j₀ (insert a A)).card =
      ∑ φ ∈ partialExtG G c H B φ₀ j₀ A,
        ((commonNbhd G ((A.filter (fun u => H.Adj u a)).image φ) \ A.image φ).filter
          (fun x => HG16 G c (insert x (A.image φ)))).card := by
  classical
  have hmaps : ∀ φ ∈ partialExtG G c H B φ₀ j₀ (insert a A),
      Function.update φ a j₀ ∈ partialExtG G c H B φ₀ j₀ A := by
    intro φ hφ
    simp only [partialExtG, partialExt, mem_filter, mem_univ, true_and] at hφ ⊢
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hφ
    refine ⟨⟨fun v hv => ?_, fun v hv => ?_, ?_, ?_⟩, ?_⟩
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
    · refine h5.mono fun y hy => ?_
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hy
      have hva : v ≠ a := fun h => ha (h ▸ hv)
      rw [Function.update_of_ne hva]
      exact mem_image_of_mem _ (mem_insert_of_mem hv)
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun ψ hψ => ?_
  simp only [partialExtG, partialExt, mem_filter, mem_univ, true_and] at hψ
  obtain ⟨⟨g1, g2, g3, g4⟩, g5⟩ := hψ
  symm
  refine card_nbij' (fun x => Function.update ψ a x) (fun φ => φ a) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_coe, mem_filter, mem_sdiff] at hx
    obtain ⟨⟨hx1, hx2⟩, hx3⟩ := hx
    simp only [commonNbhd, mem_filter, mem_univ, true_and, mem_image] at hx1 hx2
    rw [mem_coe, mem_filter]
    simp only [partialExtG, partialExt, mem_filter, mem_univ, true_and]
    refine ⟨⟨⟨fun v hv => ?_, fun v hv => ?_, ?_, ?_⟩, ?_⟩, ?_⟩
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
    · rw [image_update_insert ψ ha x]; exact hx3
    · rw [Function.update_idem]
      funext v
      by_cases hva : v = a
      · subst hva; rw [Function.update_self, g1 v ha]
      · rw [Function.update_of_ne hva]
  · intro φ hφ
    rw [mem_coe, mem_filter] at hφ
    simp only [partialExtG, partialExt, mem_filter, mem_univ, true_and] at hφ
    obtain ⟨⟨⟨h1, h2, h3, h4⟩, h6⟩, h5⟩ := hφ
    have hagree : ∀ v ∈ A, φ v = ψ v := by
      intro v hv
      have hva : v ≠ a := fun h => ha (h ▸ hv)
      rw [← h5, Function.update_of_ne hva]
    have hφeq : φ = Function.update ψ a (φ a) := by
      funext v
      by_cases hva : v = a
      · subst hva; simp
      · rw [Function.update_of_ne hva, ← h5, Function.update_of_ne hva]
    rw [mem_coe, mem_filter, mem_sdiff]
    simp only [commonNbhd, mem_filter, mem_univ, true_and, mem_image]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro y ⟨u, ⟨hu, hua⟩, rfl⟩
      rw [← hagree u hu]
      exact h4 u (mem_insert_of_mem hu) a (mem_insert_self a A) hua
    · rintro ⟨u, hu, hua⟩
      rw [← hagree u hu] at hua
      have := h3 (by simp [hu]) (by simp) hua
      exact ha (this ▸ hu)
    · rw [hφeq, image_update_insert ψ ha] at h6
      simpa using h6
  · intro x _
    simp
  · intro φ hφ
    rw [mem_coe, mem_filter] at hφ
    rw [← hφ.2]
    funext v
    by_cases hva : v = a
    · subst hva; simp
    · simp [Function.update_of_ne hva]

/-- The vertices `x` with `X ∪ {x}` not `HG16`, for `X` `HG16`, are bad extensions of the subsets
of `X` with at most `15` elements: there are at most `16 (|X| + 1)^15 η` of them. -/
lemma card_not_HG16_le {η : ℝ} (hbad : ∀ T : Finset (Fin n), GoodSet G c T → T.card ≤ 15 →
      ((univ.filter fun x => ¬ GoodSet G c (insert x T)).card : ℝ) ≤ η)
    (hη : 0 ≤ η) {X : Finset (Fin n)} (hX : HG16 G c X) :
    ((univ.filter fun x => ¬ HG16 G c (insert x X)).card : ℝ) ≤ 16 * (X.card + 1) ^ 15 * η := by
  classical
  have hsub : univ.filter (fun x => ¬ HG16 G c (insert x X)) ⊆
      (X.powerset.filter fun T => T.card ≤ 15).biUnion
        (fun T => univ.filter fun x => ¬ GoodSet G c (insert x T)) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, HG16, not_forall] at hx
    obtain ⟨T, hT, hT16, hbadT⟩ := hx
    have hxT : x ∈ T := by
      by_contra hxT
      exact hbadT (hX T (fun y hy => (mem_insert.1 (hT hy)).resolve_left
        (fun h => hxT (h ▸ hy))) hT16)
    have hT' : T.erase x ⊆ X := fun y hy =>
      (mem_insert.1 (hT (mem_of_mem_erase hy))).resolve_left (ne_of_mem_erase hy)
    have hcard : (T.erase x).card ≤ 15 := by
      rw [card_erase_of_mem hxT]; omega
    simp only [mem_biUnion, mem_filter, mem_powerset, mem_univ, true_and]
    exact ⟨T.erase x, ⟨hT', hcard⟩, by rwa [insert_erase hxT]⟩
  calc ((univ.filter fun x => ¬ HG16 G c (insert x X)).card : ℝ)
      ≤ ((X.powerset.filter fun T => T.card ≤ 15).biUnion
          (fun T => univ.filter fun x => ¬ GoodSet G c (insert x T))).card := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ T ∈ X.powerset.filter (fun T => T.card ≤ 15),
          ((univ.filter fun x => ¬ GoodSet G c (insert x T)).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _T ∈ X.powerset.filter (fun T => T.card ≤ 15), η := by
        refine sum_le_sum fun T hT => ?_
        simp only [mem_filter, mem_powerset] at hT
        exact hbad T (hX T hT.1 (by omega)) hT.2
    _ = (X.powerset.filter (fun T => T.card ≤ 15)).card * η := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ 16 * (X.card + 1) ^ 15 * η := by
        refine mul_le_mul_of_nonneg_right ?_ hη
        have hfc : (X.powerset.filter fun T => T.card ≤ 15).card ≤ 16 * (X.card + 1) ^ 15 := by
          calc (X.powerset.filter fun T => T.card ≤ 15).card
              ≤ ((range 16).biUnion fun j => X.powersetCard j).card := card_le_card (by
                intro T hT
                simp only [mem_filter, mem_powerset] at hT
                simp only [mem_biUnion, mem_range, mem_powersetCard]
                exact ⟨T.card, by omega, hT.1, rfl⟩)
            _ ≤ ∑ j ∈ range 16, (X.powersetCard j).card := card_biUnion_le
            _ ≤ ∑ _j ∈ range 16, (X.card + 1) ^ 15 := sum_le_sum fun j hj => by
                rw [card_powersetCard]
                have hj' : j ≤ 15 := by simp only [mem_range] at hj; omega
                calc X.card.choose j ≤ X.card ^ j := Nat.choose_le_pow _ _
                  _ ≤ (X.card + 1) ^ j := Nat.pow_le_pow_left (by omega) _
                  _ ≤ (X.card + 1) ^ 15 := Nat.pow_le_pow_right (by omega) hj'
            _ = 16 * (X.card + 1) ^ 15 := by simp
        exact_mod_cast hfc

/-- Bounds on the number of good choices for the new vertex. -/
lemma card_choicesG_bounds {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hbad : ∀ T : Finset (Fin n), GoodSet G c T → T.card ≤ 15 →
      ((univ.filter fun x => ¬ GoodSet G c (insert x T)).card : ℝ) ≤ η)
    (hd0 : 0 < density G) {A : Finset κ} {a : κ} {φ : κ → Fin n} (hinj : Set.InjOn φ A)
    (hgood : HG16 G c (A.image φ))
    (ht : (A.filter (fun u => H.Adj u a)).card ≤ 16)
    (hk : (Fintype.card κ : ℝ) + 16 * (Fintype.card κ + 1) ^ 15 * η ≤ δ * density G ^ 16 * n) :
    (1 - (A.filter (fun u => H.Adj u a)).card * c - δ) *
        (density G ^ (A.filter (fun u => H.Adj u a)).card * n) ≤
      (((commonNbhd G ((A.filter (fun u => H.Adj u a)).image φ) \ A.image φ).filter
        (fun x => HG16 G c (insert x (A.image φ)))).card : ℝ) ∧
    (((commonNbhd G ((A.filter (fun u => H.Adj u a)).image φ) \ A.image φ).filter
        (fun x => HG16 G c (insert x (A.image φ)))).card : ℝ) ≤
      Real.exp ((A.filter (fun u => H.Adj u a)).card * c) *
        (density G ^ (A.filter (fun u => H.Adj u a)).card * n) := by
  classical
  set T := (A.filter (fun u => H.Adj u a)).image φ
  set t := (A.filter (fun u => H.Adj u a)).card
  set X := A.image φ
  have hT : T.card = t :=
    card_image_of_injOn (hinj.mono fun x hx => (mem_filter.1 (mem_coe.1 hx)).1)
  have hTX : T ⊆ X := image_subset_image (filter_subset _ _)
  have hb := Keevash.commonNbhd_bounds G (hgood T hTX (by rw [hT]; exact ht))
  rw [hT] at hb
  have hd1 : density G ≤ 1 := Keevash.density_le_one G
  have hdt : density G ^ 16 ≤ density G ^ t := pow_le_pow_of_le_one hd0.le hd1 ht
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hXA : (X.card : ℝ) ≤ Fintype.card κ := by
    have : X.card ≤ A.card := card_image_le
    exact_mod_cast this.trans (card_le_univ A)
  -- the bad vertices
  have hbadX := card_not_HG16_le G c hbad hη hgood
  have h2X : 16 * ((X.card : ℝ) + 1) ^ 15 * η ≤ 16 * (Fintype.card κ + 1) ^ 15 * η := by
    gcongr
  have hsd : ((commonNbhd G T \ X).filter (fun x => HG16 G c (insert x X))).card + X.card +
      (univ.filter fun x => ¬ HG16 G c (insert x X)).card ≥ (commonNbhd G T).card := by
    have h1 : commonNbhd G T ⊆ ((commonNbhd G T \ X).filter (fun x => HG16 G c (insert x X))) ∪
        X ∪ (univ.filter fun x => ¬ HG16 G c (insert x X)) := by
      intro x hx
      by_cases hxX : x ∈ X
      · simp [hxX]
      · by_cases hg : HG16 G c (insert x X)
        · simp [hx, hxX, hg]
        · simp [hg]
    exact (card_le_card h1).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hsd' : ((((commonNbhd G T \ X).filter (fun x => HG16 G c (insert x X))).card : ℕ) : ℝ) ≥
      (commonNbhd G T).card - Fintype.card κ - 16 * (Fintype.card κ + 1) ^ 15 * η := by
    have : ((commonNbhd G T).card : ℝ) ≤
        ((commonNbhd G T \ X).filter (fun x => HG16 G c (insert x X))).card + X.card +
          (univ.filter fun x => ¬ HG16 G c (insert x X)).card := by exact_mod_cast hsd
    linarith
  constructor
  · have : δ * (density G ^ t * n) ≥ δ * density G ^ 16 * n := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdt hδ) hn0
    nlinarith [hb.1]
  · have hsub : (((commonNbhd G T \ X).filter (fun x => HG16 G c (insert x X))).card : ℝ) ≤
        (commonNbhd G T).card := by
      exact_mod_cast card_le_card ((filter_subset _ _).trans sdiff_subset)
    have hexp : 1 + t * c ≤ Real.exp (t * c) := by
      have := Real.add_one_le_exp (t * c); linarith
    have : (1 + t * c) * (density G ^ t * n) ≤ Real.exp (t * c) * (density G ^ t * n) :=
      mul_le_mul_of_nonneg_right hexp (by positivity)
    linarith [hb.2]

/-- **Good extension counting, inductive form.** -/
theorem card_partialExtG_bounds {δ η : ℝ} (hc0 : 0 ≤ c) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hbad : ∀ T : Finset (Fin n), GoodSet G c T → T.card ≤ 15 →
      ((univ.filter fun x => ¬ GoodSet G c (insert x T)).card : ℝ) ≤ η)
    (hd0 : 0 < density G)
    (hk : (Fintype.card κ : ℝ) + 16 * (Fintype.card κ + 1) ^ 15 * η ≤ δ * density G ^ 16 * n)
    (hcδ : 16 * c + δ ≤ 1) (hinj : Set.InjOn φ₀ B)
    (hadj : ∀ a ∈ B, ∀ b ∈ B, H.Adj a b → G.Adj (φ₀ a) (φ₀ b)) (hB : HG16 G c (B.image φ₀))
    {r : κ → ℕ} (hr : Function.Injective r)
    (hdeg : ∀ v ∉ B, (univ.filter (fun u => H.Adj u v ∧ (u ∈ B ∨ r u < r v))).card ≤ 16)
    (Q : Finset κ) (hQ : Disjoint Q B) :
    (1 - extEdges H B (B ∪ Q) * c - Q.card * δ) *
        (density G ^ extEdges H B (B ∪ Q) * (n : ℝ) ^ Q.card) ≤
      (partialExtG G c H B φ₀ j₀ (B ∪ Q)).card ∧
    ((partialExtG G c H B φ₀ j₀ (B ∪ Q)).card : ℝ) ≤
      Real.exp (extEdges H B (B ∪ Q) * c) *
        (density G ^ extEdges H B (B ∪ Q) * (n : ℝ) ^ Q.card) := by
  classical
  revert hQ
  refine Finset.induction_on_max_value r Q ?_ ?_
  · intro _
    have hbase : partialExtG G c H B φ₀ j₀ B = partialExt G H B φ₀ j₀ B := by
      refine filter_true_of_mem fun φ hφ => ?_
      simp only [partialExt, mem_filter, mem_univ, true_and] at hφ
      have : B.image φ = B.image φ₀ := image_congr fun v hv => hφ.2.1 v hv
      rw [this]; exact hB
    rw [union_empty, hbase, card_partialExt_base G H B φ₀ j₀ hinj hadj, extEdges_base]
    simp
  · intro a s has hmax ih hQ
    have haB : a ∉ B := fun h => disjoint_left.1 hQ (mem_insert_self a s) h
    have hsB : Disjoint s B := disjoint_of_subset_left (subset_insert a s) hQ
    obtain ⟨ih1, ih2⟩ := ih hsB
    set A := B ∪ s with hA
    have haA : a ∉ A := by simp [hA, haB, has]
    have hunion : B ∪ insert a s = insert a A := by
      ext x; simp only [hA, mem_union, mem_insert]; tauto
    rw [hunion, card_partialExtG_insert G c H B φ₀ j₀ haA haB,
      extEdges_insert H B A haA haB, card_insert_of_notMem has]
    set t := (A.filter (fun u => H.Adj u a)).card with ht_def
    set E := extEdges H B A
    set N := (partialExtG G c H B φ₀ j₀ A).card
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
    have hbounds : ∀ φ ∈ partialExtG G c H B φ₀ j₀ A,
        (1 - t * c - δ) * (density G ^ t * n) ≤
          (((commonNbhd G ((A.filter (fun u => H.Adj u a)).image φ) \ A.image φ).filter
            (fun x => HG16 G c (insert x (A.image φ)))).card : ℝ) ∧
        (((commonNbhd G ((A.filter (fun u => H.Adj u a)).image φ) \ A.image φ).filter
            (fun x => HG16 G c (insert x (A.image φ)))).card : ℝ) ≤
          Real.exp (t * c) * (density G ^ t * n) := by
      intro φ hφ
      simp only [partialExtG, partialExt, mem_filter, mem_univ, true_and] at hφ
      exact card_choicesG_bounds G c H hδ hη hbad hd0 hφ.1.2.2.1 hφ.2 ht hk
    have hsum_lo : (N : ℝ) * ((1 - t * c - δ) * (density G ^ t * n)) ≤
        ∑ φ ∈ partialExtG G c H B φ₀ j₀ A,
          (((commonNbhd G ((A.filter (fun u => H.Adj u a)).image φ) \ A.image φ).filter
            (fun x => HG16 G c (insert x (A.image φ)))).card : ℝ) := by
      have := sum_le_sum fun φ hφ => (hbounds φ hφ).1
      rw [sum_const, nsmul_eq_mul] at this
      exact this
    have hsum_hi : ∑ φ ∈ partialExtG G c H B φ₀ j₀ A,
          (((commonNbhd G ((A.filter (fun u => H.Adj u a)).image φ) \ A.image φ).filter
            (fun x => HG16 G c (insert x (A.image φ)))).card : ℝ) ≤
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

/-- **Good extension counting** (Lemma 2.10 restricted to `HG16` images). -/
theorem card_extGood_bounds {δ η : ℝ} (hc0 : 0 ≤ c) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hbad : ∀ T : Finset (Fin n), GoodSet G c T → T.card ≤ 15 →
      ((univ.filter fun x => ¬ GoodSet G c (insert x T)).card : ℝ) ≤ η)
    (hd0 : 0 < density G)
    (hk : (Fintype.card κ : ℝ) + 16 * (Fintype.card κ + 1) ^ 15 * η ≤ δ * density G ^ 16 * n)
    (hcδ : 16 * c + δ ≤ 1) (hinj : Set.InjOn φ₀ B)
    (hadj : ∀ a ∈ B, ∀ b ∈ B, H.Adj a b → G.Adj (φ₀ a) (φ₀ b)) (hB : HG16 G c (B.image φ₀))
    (hdeg : IsDegenerateExt H B 16) (hn : 0 < n) :
    (1 - newEdges H B * c - (Fintype.card κ - B.card : ℕ) * δ) *
        (density G ^ newEdges H B * (n : ℝ) ^ (Fintype.card κ - B.card)) ≤
      ((univ.filter (fun φ : κ → Fin n => (∀ v ∈ B, φ v = φ₀ v) ∧ Function.Injective φ ∧
        (∀ a b, H.Adj a b → G.Adj (φ a) (φ b)) ∧ HG16 G c (univ.image φ))).card : ℝ) ∧
    ((univ.filter (fun φ : κ → Fin n => (∀ v ∈ B, φ v = φ₀ v) ∧ Function.Injective φ ∧
        (∀ a b, H.Adj a b → G.Adj (φ a) (φ b)) ∧ HG16 G c (univ.image φ))).card : ℝ) ≤
      Real.exp (newEdges H B * c) *
        (density G ^ newEdges H B * (n : ℝ) ^ (Fintype.card κ - B.card)) := by
  classical
  obtain ⟨r, hr, hdeg'⟩ := hdeg
  have hdeg'' : ∀ v ∉ B, (univ.filter (fun u => H.Adj u v ∧ (u ∈ B ∨ r u < r v))).card ≤ 16 := by
    intro v hv
    convert hdeg' v hv using 2
    ext u
    simp only [mem_filter]
  have h := card_partialExtG_bounds G c H B φ₀ ⟨0, hn⟩ hc0 hδ hη hbad hd0 hk hcδ hinj hadj hB hr
    hdeg'' (univ \ B) sdiff_disjoint
  have hU : B ∪ (univ \ B) = univ := by simp
  have hc : (univ \ B).card = Fintype.card κ - B.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
  rw [hU, extEdges_univ, hc] at h
  have heq : partialExtG G c H B φ₀ ⟨0, hn⟩ univ = univ.filter (fun φ : κ → Fin n =>
      (∀ v ∈ B, φ v = φ₀ v) ∧ Function.Injective φ ∧ (∀ a b, H.Adj a b → G.Adj (φ a) (φ b)) ∧
        HG16 G c (univ.image φ)) := by
    ext φ
    simp [partialExtG, partialExt, Set.injOn_univ, and_assoc]
  rw [heq] at h
  exact h

end KeevashRAC.CT
