/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.OctahedralAvail

/-! # The input of the Octahedral Elimination Algorithm

* `bd2_eq_pos_sub_neg`, `bd2_posPart_eq`: for a signed listing of `Φ`, `∂₂ Φ⁺ (e)` is the number
  of positive listed triangles containing `e` and `∂₂ Φ (e)` is (positive) − (negative).
* `listDeg_lt`: if `∂₂ Φ⁺` is `c'`-bounded (as a multigraph) and `∂₂ Φ = S ≥ 0`, every vertex is
  in fewer than `c' n` listed triangles (positive or negative).
* `three_mul_card_eq`: `3 t = ∑_v listDeg v`.
* `exists_listing`: every `Φ` supported on `3`-sets has a signed listing.
* `exists_pairing`: every signed listing of `Φ` with `∂₂ Φ = S` has a pairing (the sequence of
  pairs of Phase II).
-/

@[expose] public section

namespace Keevash

namespace Octa

open Finset Pseudorandom Pseudorandom.Keevash

variable {n : ℕ}

theorem card_triSet {a : Fin 3 → Fin n} (h : Function.Injective a) : (triSet a).card = 3 := by
  rw [triSet, card_eq_three]
  exact ⟨_, _, _, h.ne (by decide), h.ne (by decide), h.ne (by decide), rfl⟩

variable {t : ℕ} {tri : Fin t → Fin 3 → Fin n}

/-- Summing a count of listed triangles over the triangles containing `e`. -/
theorem sum_count_eq (htri : ∀ k, Function.Injective (tri k)) (P : Fin t → Prop)
    [DecidablePred P] (g : Finset (Fin n) → ℤ)
    (hg : ∀ f, ((univ.filter fun k => triSet (tri k) = f ∧ P k).card : ℤ) = g f)
    (e : Finset (Fin n)) :
    ∑ f ∈ (univ.powersetCard 3).filter (fun f => e ⊆ f), g f =
      ((univ.filter fun k => P k ∧ e ⊆ triSet (tri k)).card : ℤ) := by
  rw [card_eq_sum_card_fiberwise (f := fun k => triSet (tri k))
    (t := (univ.powersetCard 3).filter (fun f => e ⊆ f))]
  · push_cast
    refine sum_congr rfl fun f hf => ?_
    have he : e ⊆ f := (mem_filter.1 hf).2
    rw [← hg f, filter_filter]
    norm_cast
    congr 1
    refine filter_congr fun k _ => ⟨fun h => ?_, fun h => ?_⟩
    all_goals first | exact ⟨h.2, h.1.1⟩ | exact ⟨⟨h.2, h.1 ▸ he⟩, h.1⟩
  · intro k hk
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, mem_powersetCard,
      subset_univ] at hk ⊢
    exact ⟨card_triSet (htri k), hk.2⟩

variable {Φ : Finset (Fin n) → ℤ} {sg : Fin t → ℤ}

/-- The number of positive listed triangles containing `e`. -/
def posCntE (tri : Fin t → Fin 3 → Fin n) (sg : Fin t → ℤ) (e : Finset (Fin n)) : ℕ :=
  (univ.filter fun k => sg k = 1 ∧ e ⊆ triSet (tri k)).card

/-- The number of negative listed triangles containing `e`. -/
def negCntE (tri : Fin t → Fin 3 → Fin n) (sg : Fin t → ℤ) (e : Finset (Fin n)) : ℕ :=
  (univ.filter fun k => sg k = -1 ∧ e ⊆ triSet (tri k)).card

theorem bd2_posPart_eq (hL : IsSignedListing Φ tri sg) (e : Finset (Fin n)) :
    bd2 (posPart Φ) e = posCntE tri sg e := by
  unfold bd2 posCntE
  exact sum_count_eq hL.inj (fun k => sg k = 1) (posPart Φ) hL.count_pos e

theorem bd2_eq_pos_sub_neg (hL : IsSignedListing Φ tri sg) (e : Finset (Fin n)) :
    bd2 Φ e = posCntE tri sg e - negCntE tri sg e := by
  have h1 := sum_count_eq hL.inj (fun k => sg k = 1) (posPart Φ) hL.count_pos e
  have h2 := sum_count_eq hL.inj (fun k => sg k = -1) (fun f => max (-Φ f) 0) hL.count_neg e
  unfold bd2 posCntE negCntE
  rw [← h1, ← h2, ← sum_sub_distrib]
  refine sum_congr rfl fun f _ => ?_
  simp only [posPart]
  rcases le_total (Φ f) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

theorem sum_pairs_count (htri : ∀ k, Function.Injective (tri k)) (P : Fin t → Prop)
    [DecidablePred P] (v : Fin n) :
    ∑ u ∈ univ.erase v, (univ.filter fun k => P k ∧ {u, v} ⊆ triSet (tri k)).card =
      2 * (univ.filter fun k => P k ∧ v ∈ triSet (tri k)).card := by
  simp only [card_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : P k ∧ v ∈ triSet (tri k)
  · rw [if_pos h]
    have : ∀ u ∈ univ.erase v, (if P k ∧ {u, v} ⊆ triSet (tri k) then 1 else 0) =
        if u ∈ triSet (tri k) then 1 else 0 := fun u _ => by
      simp only [insert_subset_iff, singleton_subset_iff, h.1, h.2, true_and, and_true]
    rw [sum_congr rfl this, ← card_filter]
    have hf : (univ.erase v).filter (fun u => u ∈ triSet (tri k)) = (triSet (tri k)).erase v := by
      ext u; simp only [mem_filter, mem_erase, mem_univ, and_true]
    rw [hf, card_erase_of_mem h.2, card_triSet (htri k)]
    all_goals norm_num
  · rw [if_neg h]
    refine sum_eq_zero fun u _ => if_neg fun h' => h ⟨h'.1, ?_⟩
    exact h'.2 (by simp)

/-- **Listing degrees from Lemma 3.1.**  If `∂₂ Φ = S` (with `S ≥ 0`) and `∂₂ Φ⁺` is
`c'`-bounded, then every vertex lies in fewer than `c' n` signed elements of `Φ`. -/
theorem listDeg_lt {S : SimpleGraph (Fin n)} [DecidableRel S.Adj] (hL : IsSignedListing Φ tri sg)
    (hbd : ∀ u v : Fin n, u ≠ v → bd2 Φ {u, v} = if S.Adj u v then 1 else 0) {c' : ℝ}
    (hpos : IsMultiBounded (bd2 (posPart Φ)) c') (v : Fin n) :
    (listDeg tri v : ℝ) < c' * n := by
  have hp := hpos v
  have hP := sum_pairs_count hL.inj (fun k => sg k = 1) v
  have hN := sum_pairs_count hL.inj (fun k => sg k = -1) v
  have hsum : ∑ u ∈ univ.erase v, bd2 (posPart Φ) {u, v} =
      ((∑ u ∈ univ.erase v, posCntE tri sg {u, v} : ℕ) : ℤ) := by
    push_cast
    exact sum_congr rfl fun u _ => bd2_posPart_eq hL _
  have hle : ∑ u ∈ univ.erase v, negCntE tri sg {u, v} ≤
      ∑ u ∈ univ.erase v, posCntE tri sg {u, v} := by
    refine sum_le_sum fun u hu => ?_
    have huv : u ≠ v := ne_of_mem_erase hu
    have h := bd2_eq_pos_sub_neg hL {u, v}
    rw [hbd u v huv] at h
    have : (0 : ℤ) ≤ (posCntE tri sg {u, v} : ℤ) - negCntE tri sg {u, v} := by
      rw [← h]; split_ifs <;> norm_num
    omega
  have hsplit : listDeg tri v = (univ.filter fun k => sg k = 1 ∧ v ∈ triSet (tri k)).card +
      (univ.filter fun k => sg k = -1 ∧ v ∈ triSet (tri k)).card := by
    rw [listDeg, ← card_filter_add_card_filter_not (fun k => sg k = 1), filter_filter,
      filter_filter]
    congr 2
    · ext k; simp only [mem_filter, mem_univ, true_and]; tauto
    · ext k
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hv, hs⟩
        exact ⟨(hL.sign k).resolve_left hs, hv⟩
      · rintro ⟨hs, hv⟩
        exact ⟨hv, by rw [hs]; norm_num⟩
  simp only [posCntE, negCntE] at hle hsum
  rw [hsum] at hp
  have h1 : listDeg tri v ≤ ∑ u ∈ univ.erase v,
      (univ.filter fun k => sg k = 1 ∧ {u, v} ⊆ triSet (tri k)).card := by
    rw [hsplit]; omega
  have h1' : (listDeg tri v : ℝ) ≤ ((∑ u ∈ univ.erase v,
      (univ.filter fun k => sg k = 1 ∧ {u, v} ⊆ triSet (tri k)).card : ℕ) : ℝ) := by
    exact_mod_cast h1
  push_cast at hp h1'
  have hl0 : (0 : ℝ) ≤ listDeg tri v := Nat.cast_nonneg _
  linarith

theorem three_mul_card_eq (htri : ∀ k, Function.Injective (tri k)) :
    3 * t = ∑ v, listDeg tri v := by
  simp only [listDeg, card_filter]
  rw [sum_comm]
  have : ∀ k : Fin t, ∑ v, (if v ∈ triSet (tri k) then 1 else 0) = 3 := fun k => by
    rw [← card_filter, filter_mem_eq_inter, univ_inter, card_triSet (htri k)]
  rw [sum_congr rfl fun k _ => this k]
  simp [mul_comm]

/-! ### Existence of a signed listing -/

/-- **Signed listing**: every `Φ` supported on `3`-sets lists its signed elements. -/
theorem exists_listing (Φ : Finset (Fin n) → ℤ) (hΦ3 : ∀ f, f.card ≠ 3 → Φ f = 0) :
    ∃ t, ∃ tri : Fin t → Fin 3 → Fin n, ∃ sg : Fin t → ℤ, IsSignedListing Φ tri sg := by
  classical
  let ι := Σ f : {f : Finset (Fin n) // f.card = 3}, Fin (Φ f.1).natAbs
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let tri : Fin (Fintype.card ι) → Fin 3 → Fin n := fun k i =>
    ((e k).1.1.orderIsoOfFin (e k).1.2 i : Fin n)
  let sg : Fin (Fintype.card ι) → ℤ := fun k => if 0 < Φ (e k).1.1 then 1 else -1
  have htri_inj : ∀ k, Function.Injective (tri k) := fun k i j h =>
    ((e k).1.1.orderIsoOfFin (e k).1.2).injective (Subtype.ext h)
  have htriSet : ∀ k, triSet (tri k) = (e k).1.1 := by
    intro k
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [triSet, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact Subtype.mem _
    · rw [card_triSet (htri_inj k), (e k).1.2]
  have hfst : ∀ a₀ : {f : Finset (Fin n) // f.card = 3},
      (univ.filter fun x : ι => x.1 = a₀).card = (Φ a₀.1).natAbs := by
    intro a₀
    rw [card_filter, Fintype.sum_sigma]
    simp
  have key : ∀ (f : Finset (Fin n)) (Q : ℤ → Prop) [DecidablePred Q],
      (univ.filter fun k => triSet (tri k) = f ∧ Q (Φ (e k).1.1)).card =
        if f.card = 3 ∧ Q (Φ f) then (Φ f).natAbs else 0 := by
    intro f Q _
    rw [card_equiv e (t := univ.filter fun x : ι => x.1.1 = f ∧ Q (Φ x.1.1))
      (fun k => by simp only [mem_filter, mem_univ, true_and, htriSet])]
    by_cases hf : f.card = 3
    · by_cases hQ : Q (Φ f)
      · rw [if_pos ⟨hf, hQ⟩, ← hfst ⟨f, hf⟩]
        congr 1
        refine filter_congr fun x _ => ⟨fun h => Subtype.ext h.1, fun h => ?_⟩
        rw [h]
        exact ⟨rfl, hQ⟩
      · rw [if_neg (fun h => hQ h.2), card_eq_zero, filter_eq_empty_iff]
        rintro x - ⟨hx, hq⟩
        rw [hx] at hq
        exact hQ hq
    · rw [if_neg (fun h => hf h.1), card_eq_zero, filter_eq_empty_iff]
      rintro x - ⟨hx, -⟩
      exact hf (hx ▸ x.1.2)
  refine ⟨_, tri, sg, htri_inj, fun k => by simp only [sg]; split_ifs <;> simp, fun f => ?_,
    fun f => ?_⟩
  · have h := key f (fun z => 0 < z)
    have hc : (univ.filter fun k => triSet (tri k) = f ∧ sg k = 1) =
        univ.filter fun k => triSet (tri k) = f ∧ 0 < Φ (e k).1.1 := by
      refine filter_congr fun k _ => and_congr_right fun _ => ?_
      simp only [sg]
      split_ifs with h' <;> simp [h']
    rw [hc, h]
    split_ifs with h'
    · rw [max_eq_left h'.2.le]; omega
    · by_cases hf : f.card = 3
      · have : ¬ 0 < Φ f := fun h'' => h' ⟨hf, h''⟩
        rw [max_eq_right (by linarith)]; simp
      · rw [hΦ3 f hf]; simp
  · have h := key f (fun z => ¬ 0 < z)
    have hc : (univ.filter fun k => triSet (tri k) = f ∧ sg k = -1) =
        univ.filter fun k => triSet (tri k) = f ∧ ¬ 0 < Φ (e k).1.1 := by
      refine filter_congr fun k _ => and_congr_right fun _ => ?_
      simp only [sg]
      split_ifs with h' <;> simp [h']
    rw [hc, h]
    split_ifs with h'
    · rw [max_eq_left (by linarith [not_lt.1 h'.2])]; omega
    · by_cases hf : f.card = 3
      · have : 0 < Φ f := by_contra fun h'' => h' ⟨hf, h''⟩
        rw [max_eq_right (by linarith)]; simp
      · rw [hΦ3 f hf]; simp

/-! ### Existence of a pairing -/

theorem exists_injOn_of_card_le {X : Type*} [DecidableEq X] (A B : Finset X)
    (h : A.card ≤ B.card) : ∃ g : X → X, (∀ x ∈ A, g x ∈ B) ∧ Set.InjOn g A := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := A) (β := B) (by simpa using h)
  refine ⟨fun x => if hx : x ∈ A then (f ⟨x, hx⟩).1 else x, fun x hx => by simp [hx], ?_⟩
  intro x hx x' hx' hxx
  simp only [mem_coe] at hx hx'
  simp only [hx, hx', dif_pos] at hxx
  have := f.injective (Subtype.ext hxx)
  simpa using congrArg Subtype.val this

theorem oppEdge_eq_image (a : Fin 3 → Fin n) (j : Fin 3) :
    oppEdge a j = ({j + 1, j + 2} : Finset (Fin 3)).image a := by
  simp [oppEdge, image_insert, image_singleton]

theorem card_pairs_fin3 : ∀ E : Finset (Fin 3), E.card = 2 →
    (univ.filter fun j : Fin 3 => ({j + 1, j + 2} : Finset (Fin 3)) = E).card = 1 := by
  decide

theorem oppEdge_subset (a : Fin 3 → Fin n) (j : Fin 3) : oppEdge a j ⊆ triSet a := by
  intro x hx
  rw [mem_oppEdge] at hx
  simp only [triSet, mem_insert, mem_singleton]
  rcases hx with rfl | rfl <;> generalize j + _ = i <;> fin_cases i <;> simp

theorem card_oppEdge_eq {a : Fin 3 → Fin n} (ha : Function.Injective a) {e : Finset (Fin n)}
    (he : e.card = 2) :
    (univ.filter fun j => oppEdge a j = e).card = if e ⊆ triSet a then 1 else 0 := by
  classical
  split_ifs with hsub
  · set E := univ.filter fun i => a i ∈ e with hEdef
    have hE : E.image a = e := by
      ext x
      simp only [hEdef, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        have := hsub hx
        simp only [triSet, mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · exact ⟨0, hx, rfl⟩
        · exact ⟨1, hx, rfl⟩
        · exact ⟨2, hx, rfl⟩
    have hEc : E.card = 2 := by rw [← card_image_of_injective E ha, hE, he]
    have hc : (univ.filter fun j => oppEdge a j = e) =
        univ.filter fun j : Fin 3 => ({j + 1, j + 2} : Finset (Fin 3)) = E := by
      refine filter_congr fun j _ => ?_
      rw [oppEdge_eq_image, ← hE]
      exact (image_injective ha).eq_iff
    rw [hc]
    exact card_pairs_fin3 E hEc
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro j _ hj
    exact hsub (hj ▸ oppEdge_subset a j)

theorem card_shallow_eq (htri : ∀ k, Function.Injective (tri k)) (P : Fin t → Prop)
    [DecidablePred P] {e : Finset (Fin n)} (he : e.card = 2) :
    (univ.filter fun x : Fin t × Fin 3 => P x.1 ∧ oppEdge (tri x.1) x.2 = e).card =
      (univ.filter fun k => P k ∧ e ⊆ triSet (tri k)).card := by
  rw [card_filter, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  by_cases hP : P k
  · simp only [hP, true_and]
    rw [← card_filter, card_oppEdge_eq (htri k) he]
  · simp [hP]

/-- **Pairing**: the sequence of pairs of Phase II exists. -/
theorem exists_pairing {S : SimpleGraph (Fin n)} [DecidableRel S.Adj]
    (hL : IsSignedListing Φ tri sg)
    (hbd : ∀ u v : Fin n, u ≠ v → bd2 Φ {u, v} = if S.Adj u v then 1 else 0) :
    ∃ r, ∃ pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3), IsPairing tri sg S pr := by
  classical
  set edgeOf : Fin t × Fin 3 → Finset (Fin n) := fun x => oppEdge (tri x.1) x.2 with hedgeOf
  set Pe : Finset (Fin n) → Finset (Fin t × Fin 3) :=
    fun e => univ.filter fun x => sg x.1 = 1 ∧ edgeOf x = e with hPe
  set Ne : Finset (Fin n) → Finset (Fin t × Fin 3) :=
    fun e => univ.filter fun x => sg x.1 = -1 ∧ edgeOf x = e with hNe
  have hedge2 : ∀ x, (edgeOf x).card = 2 := fun x =>
    card_pair ((hL.inj x.1).ne (fin3_add12 x.2))
  have hcardP : ∀ e : Finset (Fin n), e.card = 2 → (Pe e).card = posCntE tri sg e :=
    fun e he => card_shallow_eq hL.inj (fun k => sg k = 1) he
  have hcardN : ∀ e : Finset (Fin n), e.card = 2 → (Ne e).card = negCntE tri sg e :=
    fun e he => card_shallow_eq hL.inj (fun k => sg k = -1) he
  have hdiff : ∀ x : Fin t × Fin 3, ((Pe (edgeOf x)).card : ℤ) - (Ne (edgeOf x)).card =
      if S.Adj (tri x.1 (x.2 + 1)) (tri x.1 (x.2 + 2)) then 1 else 0 := by
    intro x
    rw [hcardP _ (hedge2 x), hcardN _ (hedge2 x), ← bd2_eq_pos_sub_neg hL]
    exact hbd _ _ ((hL.inj x.1).ne (fin3_add12 x.2))
  have hle : ∀ e, (Ne e).card ≤ (Pe e).card := by
    intro e
    by_cases he : ∃ x, edgeOf x = e
    · obtain ⟨x, rfl⟩ := he
      have := hdiff x
      have : (0 : ℤ) ≤ ((Pe (edgeOf x)).card : ℤ) - (Ne (edgeOf x)).card := by
        rw [this]; split_ifs <;> norm_num
      omega
    · have : Ne e = ∅ := by
        rw [hNe, filter_eq_empty_iff]
        rintro x - ⟨-, hx⟩
        exact he ⟨x, hx⟩
      rw [this]; exact Nat.zero_le _
  choose g hgmap hginj using fun e => exists_injOn_of_card_le (Ne e) (Pe e) (hle e)
  set N := univ.filter fun x : Fin t × Fin 3 => sg x.1 = -1 with hN
  set en : Fin N.card ≃ {x // x ∈ N} := N.equivFin.symm with hen
  have hmemN : ∀ x ∈ N, x ∈ Ne (edgeOf x) := fun x hx =>
    mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2, rfl⟩
  have hφ : ∀ x ∈ N, g (edgeOf x) x ∈ Pe (edgeOf x) := fun x hx => hgmap _ x (hmemN x hx)
  refine ⟨N.card, fun i => (g (edgeOf (en i).1) (en i).1, (en i).1), ⟨fun i => ?_, fun i => ?_,
    fun i => ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (mem_filter.1 (hφ _ (en i).2)).2.1
  · exact (mem_filter.1 (en i).2).2
  · exact (mem_filter.1 (hφ _ (en i).2)).2.2
  · intro i i' h
    simp only at h
    have h1 := (mem_filter.1 (hφ _ (en i).2)).2.2
    have h2 := (mem_filter.1 (hφ _ (en i').2)).2.2
    have hee : edgeOf (en i).1 = edgeOf (en i').1 := by rw [← h1, ← h2, h]
    have hx' : (en i').1 ∈ Ne (edgeOf (en i).1) := by rw [hee]; exact hmemN _ (en i').2
    rw [hee] at h
    rw [← hee] at h
    have := hginj (edgeOf (en i).1) (hmemN _ (en i).2) hx' h
    exact en.injective (Subtype.ext this)
  · intro i i' h
    exact en.injective (Subtype.ext h)
  · intro k j hk
    have hx : (k, j) ∈ N := mem_filter.2 ⟨mem_univ _, hk⟩
    exact ⟨en.symm ⟨(k, j), hx⟩, by simp⟩
  · intro k j hk hnot
    by_contra hS
    set e := edgeOf (k, j) with he
    have hkj : (k, j) ∈ Pe e := mem_filter.2 ⟨mem_univ _, hk, rfl⟩
    have heq : (Ne e).card = (Pe e).card := by
      have h := hdiff (k, j)
      rw [if_neg hS, ← he] at h
      omega
    have hsurj := surjOn_of_injOn_of_card_le (g e) (fun x hx => hgmap e x hx) (hginj e)
      heq.ge
    obtain ⟨x, hx, hgx⟩ := hsurj hkj
    have hxN : x ∈ N := mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.1⟩
    have hxe : edgeOf x = e := (mem_filter.1 hx).2.2
    apply hnot (en.symm ⟨x, hxN⟩)
    simp only [Equiv.apply_symm_apply]
    rw [hxe]
    exact hgx

end Octa

end Keevash
