/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.TemplateDefs
public import KeevashRAC.RP.TemplatePerm

/-!
# Keevash, Lemma 2.4: the random template and its Lipschitz property

The random injection of Construction 2.3 is modelled as `π_σ = e ∘ σ ∘ ι` (`piOf e ι σ`), where
`e : Fin m ≃ F \ {0}` enumerates the nonzero vectors, `ι : Fin n ↪ Fin m` is a fixed embedding
and `σ` is a uniformly random permutation of `Fin m`.

* `mem_pairNbhd_template`: for `S* ⊆ S`, a vertex `y` lies in
  `⋂_{x ∈ S*} G*(x) ∩ ⋂_{x ∈ S \ S*} G(x)` iff `y ∈ ⋂_{x ∈ S} G(x)` and for every `x ∈ S*` there is
  `z ∈ G(x) ∩ G(y)` with `π z = π y + π x` (characteristic `2`).
* `card_pairNbhd_lipschitz`: composing `σ` on the right with a transposition of two positions
  not used by `S` changes `|⋂_{x ∈ S*} G*(x) ∩ ⋂_{x ∈ S \ S*} G(x)|` by at most `2 + 2 |S*|`
  (the paper's "any transposition of `σ` fixing every element of `S` affects `|Y|` by `O(1)`").
-/

@[expose] public section

namespace Keevash

open Finset Equiv Pseudorandom.Keevash

variable {n m : ℕ} {F : Type*} [AddCommGroup F]

/-- In characteristic `2`, `a + b + c = 0 ↔ c = b + a`. -/
lemma sum3_eq_zero_iff [Module (ZMod 2) F] (a b c : F) : a + b + c = 0 ↔ c = b + a := by
  constructor
  · intro h
    exact char2_eq (by rw [← h]; abel)
  · rintro rfl
    rw [show a + b + (b + a) = (a + b) + (a + b) by abel, add_self_eq_zero']

/-- The random injection `π_σ = e ∘ σ ∘ ι`. -/
def piOf (e : Fin m ≃ {v : F // v ≠ 0}) (ι : Fin n ↪ Fin m) (σ : Perm (Fin m)) (v : Fin n) : F :=
  (e (σ (ι v)) : F)

lemma piOf_injective (e : Fin m ≃ {v : F // v ≠ 0}) (ι : Fin n ↪ Fin m) (σ : Perm (Fin m)) :
    Function.Injective (piOf e ι σ) := fun _ _ h =>
  ι.injective (σ.injective (e.injective (Subtype.ext h)))

lemma piOf_ne_zero (e : Fin m ≃ {v : F // v ≠ 0}) (ι : Fin n ↪ Fin m) (σ : Perm (Fin m))
    (v : Fin n) : piOf e ι σ v ≠ 0 := (e _).2

lemma piOf_mul_swap (e : Fin m ≃ {v : F // v ≠ 0}) (ι : Fin n ↪ Fin m) (σ : Perm (Fin m))
    {i j : Fin m} {v : Fin n} (hi : ι v ≠ i) (hj : ι v ≠ j) :
    piOf e ι (σ * swap i j) v = piOf e ι σ v := by
  simp [piOf, swap_apply_of_ne_of_ne hi hj]

variable [Module (ZMod 2) F] [DecidableEq F] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Membership in `⋂_{x ∈ S*} G*(x) ∩ ⋂_{x ∈ S \ S*} G(x)`. -/
lemma mem_pairNbhd_template (π : Fin n → F) {S Ss : Finset (Fin n)} (hSs : Ss ⊆ S) (w : Fin n) :
    w ∈ pairNbhd G (templateGraph G π) S Ss ↔
      w ∈ commonNbhd G S ∧ ∀ x ∈ Ss, ∃ z, G.Adj x z ∧ G.Adj w z ∧ π z = π w + π x := by
  simp only [pairNbhd, commonNbhd, mem_filter, mem_univ, true_and, mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · by_cases hxs : x ∈ Ss
      · exact (h1 x hxs).1
      · exact h2 x ⟨hx, hxs⟩
    · obtain ⟨z, hxz, hwz, hs⟩ := (h1 x hx).2
      exact ⟨z, hxz, hwz, (sum3_eq_zero_iff _ _ _).1 hs⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ⟨h1 x (hSs hx), ?_⟩, fun x hx => h1 x hx.1⟩
    obtain ⟨z, hxz, hwz, hs⟩ := h2 x hx
    exact ⟨z, hxz, hwz, (sum3_eq_zero_iff _ _ _).2 hs⟩

/-- Changing an injection `π` only on a set `U` disjoint from `S` removes at most
`|U| + |S*| |U|` vertices from `⋂_{x ∈ S*} G*(x) ∩ ⋂_{x ∈ S \ S*} G(x)`. -/
lemma card_pairNbhd_sdiff_le {π π' : Fin n → F} (hπ : Function.Injective π)
    {S Ss U : Finset (Fin n)} (hSs : Ss ⊆ S) (hU : ∀ v ∈ U, v ∉ S)
    (hππ' : ∀ v, v ∉ U → π' v = π v) :
    (pairNbhd G (templateGraph G π) S Ss \ pairNbhd G (templateGraph G π') S Ss).card ≤
      U.card + Ss.card * U.card := by
  set B := (Ss ×ˢ U).biUnion (fun p => univ.filter (fun y => π y = π p.2 + π p.1))
  have hsub : pairNbhd G (templateGraph G π) S Ss \ pairNbhd G (templateGraph G π') S Ss ⊆
      U ∪ B := by
    intro y hy
    rw [mem_sdiff, mem_pairNbhd_template G π hSs, mem_pairNbhd_template G π' hSs] at hy
    obtain ⟨⟨hyN, hyW⟩, hy'⟩ := hy
    by_contra hcon
    rw [mem_union, not_or] at hcon
    obtain ⟨hyU, hyB⟩ := hcon
    apply hy'
    refine ⟨hyN, fun x hx => ?_⟩
    obtain ⟨z, hxz, hyz, hz⟩ := hyW x hx
    have hzU : z ∉ U := by
      intro hzU
      apply hyB
      simp only [B, mem_biUnion, mem_product, mem_filter, mem_univ, true_and]
      refine ⟨(x, z), ⟨hx, hzU⟩, ?_⟩
      rw [hz]
      rw [add_assoc, add_self_eq_zero', add_zero]
    refine ⟨z, hxz, hyz, ?_⟩
    rw [hππ' z hzU, hππ' y hyU, hππ' x (fun hxU => hU x hxU (hSs hx)), hz]
  calc _ ≤ (U ∪ B).card := card_le_card hsub
    _ ≤ U.card + B.card := card_union_le _ _
    _ ≤ U.card + Ss.card * U.card := by
      gcongr
      calc B.card ≤ ∑ p ∈ Ss ×ˢ U, (univ.filter (fun y => π y = π p.2 + π p.1)).card :=
            card_biUnion_le
        _ ≤ ∑ _p ∈ Ss ×ˢ U, 1 := by
            refine sum_le_sum fun p _ => ?_
            rw [card_le_one]
            intro a ha b hb
            simp only [mem_filter, mem_univ, true_and] at ha hb
            exact hπ (ha.trans hb.symm)
        _ = Ss.card * U.card := by simp [card_product]

/-- `|a - b| ≤ max (#(A \ B)) (#(B \ A))` for `a = #A`, `b = #B`. -/
lemma abs_card_sub_le {α : Type*} [DecidableEq α] (A B : Finset α) {k : ℕ}
    (h1 : (A \ B).card ≤ k) (h2 : (B \ A).card ≤ k) : |(A.card : ℝ) - B.card| ≤ k := by
  have e1 := card_le_card_sdiff_add_card (s := A) (t := B)
  have e2 := card_le_card_sdiff_add_card (s := B) (t := A)
  rw [abs_le]
  constructor
  · have : (B.card : ℝ) ≤ (B \ A).card + A.card := by exact_mod_cast e2
    have : ((B \ A).card : ℝ) ≤ k := by exact_mod_cast h2
    linarith
  · have : (A.card : ℝ) ≤ (A \ B).card + B.card := by exact_mod_cast e1
    have : ((A \ B).card : ℝ) ≤ k := by exact_mod_cast h1
    linarith

/-- The vertices whose position is `i` or `j`. -/
def swapAffected (ι : Fin n ↪ Fin m) (i j : Fin m) : Finset (Fin n) :=
  univ.filter (fun v => ι v = i ∨ ι v = j)

lemma card_swapAffected_le (ι : Fin n ↪ Fin m) (i j : Fin m) :
    (swapAffected ι i j).card ≤ 2 := by
  have : (swapAffected ι i j).map ι ⊆ {i, j} := by
    intro p hp
    simp only [swapAffected, mem_map, mem_filter, mem_univ, true_and] at hp
    obtain ⟨v, hv, rfl⟩ := hp
    rcases hv with h | h <;> simp [h]
  calc (swapAffected ι i j).card = ((swapAffected ι i j).map ι).card := (card_map _).symm
    _ ≤ ({i, j} : Finset (Fin m)).card := card_le_card this
    _ ≤ 2 := card_le_two

/-- **Lipschitz property.** Right composition of `σ` with a transposition of two positions not
used by `S` changes `|⋂_{x ∈ S*} G*(x) ∩ ⋂_{x ∈ S \ S*} G(x)|` by at most `2 + 2 |S*|`. -/
theorem card_pairNbhd_lipschitz (e : Fin m ≃ {v : F // v ≠ 0}) (ι : Fin n ↪ Fin m)
    {S Ss : Finset (Fin n)} (hSs : Ss ⊆ S) (σ : Perm (Fin m)) {i j : Fin m}
    (hi : i ∉ S.map ι) (hj : j ∉ S.map ι) :
    |((pairNbhd G (templateGraph G (piOf e ι (σ * swap i j))) S Ss).card : ℝ) -
        (pairNbhd G (templateGraph G (piOf e ι σ)) S Ss).card| ≤ 2 + 2 * Ss.card := by
  set U := swapAffected ι i j
  have hU : ∀ v ∈ U, v ∉ S := by
    intro v hv hvS
    simp only [U, swapAffected, mem_filter, mem_univ, true_and] at hv
    rcases hv with h | h
    · exact hi (h ▸ mem_map_of_mem ι hvS)
    · exact hj (h ▸ mem_map_of_mem ι hvS)
  have hππ' : ∀ v, v ∉ U → piOf e ι (σ * swap i j) v = piOf e ι σ v := by
    intro v hv
    simp only [U, swapAffected, mem_filter, mem_univ, true_and, not_or] at hv
    exact piOf_mul_swap e ι σ hv.1 hv.2
  have hUc := card_swapAffected_le ι i j
  have h1 := card_pairNbhd_sdiff_le G (piOf_injective e ι (σ * swap i j)) hSs hU
    (fun v hv => (hππ' v hv).symm)
  have h2 := card_pairNbhd_sdiff_le G (piOf_injective e ι σ) hSs hU hππ'
  have hk : U.card + Ss.card * U.card ≤ 2 + 2 * Ss.card := by
    have := Nat.mul_le_mul_left Ss.card hUc
    linarith
  have := abs_card_sub_le _ _ (h1.trans hk) (h2.trans hk)
  push_cast at this
  exact this

end Keevash
