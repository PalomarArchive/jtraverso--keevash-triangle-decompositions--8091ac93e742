/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.PhaseICount

/-!
# Phase I: the lower bound on the candidates (`card_candI_ge`)
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset Keevash Keevash.Completion

namespace Comp

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]

theorem add_ne_zero_of_ne {a b : F} (h : a ≠ b) : a + b ≠ 0 := by
  intro hab
  apply h
  calc a = a + (b + b) := by rw [add_self_eq_zero, add_zero]
    _ = (a + b) + b := by abel
    _ = b := by rw [hab, zero_add]

theorem eq_of_add_eq_zero {a b : F} (h : a + b = 0) : a = b := by
  by_contra hne; exact add_ne_zero_of_ne hne h

/-- The number of `y` with a prescribed coordinate. -/
theorem card_coord_eq {g : ℕ} (j : Fin g) (v : F) :
    (univ.filter fun y : Fin g → F => y j = v).card = Fintype.card F ^ (g - 1) := by
  have := card_sol_one (c := (0 : F)) (S := {j}) (singleton_nonempty j) v
  simpa [aff] using this

variable [NeZero n] {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {π : Fin n → F} {t r : ℕ}
  (tri : Fin t → Fin 3 → Fin n) (sg : Fin t → ℤ) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3))

open Classical in
/-- **Good values of Phase I** from Lemma 4.2. -/
theorem card_goodY_I (hπ : Function.Injective π) (hπ0 : ∀ x, π x ≠ 0) {a : ℕ} {c : ℝ}
    (hOK : LinExtOK G π a c) (hF : Fintype.card F = 2 ^ a) (k : Fin t)
    (htri : Function.Injective (tri k)) (hc : 0 ≤ c) (hd0 : 0 ≤ Pseudorandom.Keevash.density G)
    (hd1 : Pseudorandom.Keevash.density G ≤ 1) :
    (1 - 40 * c) * (Pseudorandom.Keevash.density G ^ 36 * ((n : ℝ) / 2 ^ a) ^ 12 *
        (Fintype.card F : ℝ) ^ 3) ≤
      (univ.filter fun y : Fin 3 → F =>
        (shI (sg k)).GoodY (betaI π tri k) π (templateGraph G π) y).card := by
  set σ := shI (sg k)
  set β := betaI π tri k
  have hck := shI_checks (sg k)
  have hmo := shI_more (sg k)
  have hnd : ∀ D ∈ σ.ndSets, ∑ b ∈ D, β b ≠ 0 := by
    intro D hD
    rcases shI_nd (sg k) D hD with h1 | h2
    · obtain ⟨j, rfl⟩ := card_eq_one.1 h1
      rw [sum_singleton]; exact hπ0 _
    · obtain ⟨j, l, hjl, rfl⟩ := card_eq_two.1 h2
      rw [sum_pair hjl]
      exact add_ne_zero_of_ne fun h => hjl (htri (hπ h))
  have hbase : BaseEmbedded G π σ.H (σ.cst β) (baseSet σ.vs) := by
    refine ⟨fun v => if hv : (v : ℕ) < 3 then tri k ⟨v, hv⟩ else tri k 0, fun v hv => ?_,
      fun u hu v hv huv => ?_⟩
    · rw [shI_base] at hv
      simp only [mem_insert, mem_singleton] at hv
      have hlow := fun j : Fin 3 => (shI_low (sg k) j).1
      rcases hv with rfl | rfl | rfl
      · have := hlow 0; simp [CShape.cst, scst, β, betaI] at this ⊢; rw [this]; simp
      · have := hlow 1; simp [CShape.cst, scst, β, betaI] at this ⊢; rw [this]; simp
      · have := hlow 2; simp [CShape.cst, scst, β, betaI] at this ⊢; rw [this]; simp
    · rw [shI_base] at hu hv
      exfalso
      rcases huv.2 with h | h
      · exact shI_noBaseEdge (sg k) _ h ⟨hu, hv⟩
      · exact shI_noBaseEdge (sg k) _ h ⟨hv, hu⟩
  have hE1 : 1 ≤ σ.hE.card := by rcases hmo.2.2.2.2 with h | h <;> rw [h] <;> norm_num
  have hE500 : σ.hE.card ≤ 500 := by rcases hmo.2.2.2.2 with h | h <;> rw [h] <;> norm_num
  have hcount := σ.card_good_ge β hπ hOK (by norm_num) hnd hck.2.1 hck.2.2.1 hck.2.2.2.2.2.2
    hmo.2.2.1 (fun i => hmo.2.2.2.1 i) (by norm_num) hE1 hE500 hbase
  rw [σ.newEdges_eq hmo.2.2.1, shI_base] at hcount
  have hcardB : ({0, 1, 2} : Finset (Fin 15)).card = 3 := by decide
  rw [hcardB] at hcount
  unfold mainTerm at hcount
  have hFa : ((2 : ℝ) ^ a) = Fintype.card F := by rw [hF]; push_cast; ring
  rw [show ((2 : ℝ) ^ a) ^ 3 = (Fintype.card F : ℝ) ^ 3 by rw [hFa]] at hcount
  -- compare exponents
  set d := Pseudorandom.Keevash.density G
  set γ := (n : ℝ) / 2 ^ a
  have hγ : 0 ≤ γ := by positivity
  have hFp : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
  have he : (σ.hE.filter fun p => ¬ (p.1 ∈ ({0, 1, 2} : Finset (Fin 15)) ∧
      p.2 ∈ ({0, 1, 2} : Finset (Fin 15)))).card ≤ 36 := by
    unfold σ shI; split_ifs
    · rw [shapeIP_newEdges]
    · rw [shapeIN_newEdges]; norm_num
  have hdpow : d ^ 36 ≤ d ^ (σ.hE.filter fun p => ¬ (p.1 ∈ ({0, 1, 2} : Finset (Fin 15)) ∧
      p.2 ∈ ({0, 1, 2} : Finset (Fin 15)))).card := pow_le_pow_of_le_one hd0 hd1 he
  have hcoef : 1 - 11 / 10 * (σ.hE.card : ℝ) * c ≥ 1 - 40 * c := by
    have : (σ.hE.card : ℝ) ≤ 36 := by
      rcases hmo.2.2.2.2 with h | h <;> rw [h] <;> norm_num
    nlinarith
  by_cases hneg : 1 - 40 * c ≤ 0
  · have : (0 : ℝ) ≤ d ^ 36 * γ ^ 12 * (Fintype.card F : ℝ) ^ 3 := by positivity
    have : (1 - 40 * c) * (d ^ 36 * γ ^ 12 * (Fintype.card F : ℝ) ^ 3) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg this
    exact this.trans (Nat.cast_nonneg _)
  push Not at hneg
  refine le_trans ?_ hcount
  have h15 : (15 : ℕ) - 3 = 12 := rfl
  rw [h15]
  have hX : d ^ 36 * γ ^ 12 * (Fintype.card F : ℝ) ^ 3 ≤
      d ^ (σ.hE.filter fun p => ¬ (p.1 ∈ ({0, 1, 2} : Finset (Fin 15)) ∧
        p.2 ∈ ({0, 1, 2} : Finset (Fin 15)))).card * γ ^ 12 * (Fintype.card F : ℝ) ^ 3 := by
    gcongr
  have hX0 : 0 ≤ d ^ 36 * γ ^ 12 * (Fintype.card F : ℝ) ^ 3 := by positivity
  calc (1 - 40 * c) * (d ^ 36 * γ ^ 12 * (Fintype.card F : ℝ) ^ 3)
      ≤ (1 - 40 * c) * (d ^ (σ.hE.filter fun p => ¬ (p.1 ∈ ({0, 1, 2} : Finset (Fin 15)) ∧
          p.2 ∈ ({0, 1, 2} : Finset (Fin 15)))).card * γ ^ 12 * (Fintype.card F : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hX hneg.le
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right hcoef.le
        exact hX0.trans hX

/-- At most one pair has a given positive shallow triangle. -/
theorem card_forbVals_le (k : Fin t) (h : ℕ → Fin 3 → F)
    (hinj1 : Function.Injective fun i => (pr i).1) (hinj2 : Function.Injective fun i => (pr i).2)
    (j : Fin 3) : (forbVals π tri pr k h j).card ≤ 4 := by
  unfold forbVals
  refine (card_union_le _ _).trans ?_
  have h1 : (univ.filter fun i : Fin r => (pr i).1 = (k, j) ∧ ((pr i).2.1 : ℕ) < k).card ≤ 1 := by
    rw [card_le_one]
    intro i hi i' hi'
    exact hinj1 ((mem_filter.1 hi).2.1.trans (mem_filter.1 hi').2.1.symm)
  have h2 : (univ.filter fun i : Fin r => (pr i).2 = (k, j) ∧ ((pr i).1.1 : ℕ) < k).card ≤ 1 := by
    rw [card_le_one]
    intro i hi i' hi'
    exact hinj2 ((mem_filter.1 hi).2.1.trans (mem_filter.1 hi').2.1.symm)
  have hb : ∀ (A : Finset (Fin r)) (f : Fin r → Finset F), A.card ≤ 1 → (∀ i, (f i).card ≤ 2) →
      (A.biUnion f).card ≤ 2 := by
    intro A f hA hf
    rcases A.eq_empty_or_nonempty with hA0 | ⟨i, hi⟩
    · rw [hA0, biUnion_empty, card_empty]; norm_num
    · have hsub : A ⊆ {i} := fun i' hi' => mem_singleton.2 (card_le_one.1 hA i' hi' i hi)
      calc (A.biUnion f).card ≤ (({i} : Finset (Fin r)).biUnion f).card :=
            card_le_card (biUnion_subset_biUnion_of_subset_left _ hsub)
        _ = (f i).card := by rw [singleton_biUnion]
        _ ≤ 2 := hf i
  have e1 := hb _ (fun i => ({π (tri k (j + 1)) + h (pr i).2.1 (pr i).2.2,
    π (tri k (j + 2)) + h (pr i).2.1 (pr i).2.2} : Finset F)) h1 (fun _ => card_le_two)
  have e2 := hb _ (fun i => ({π (tri k (j + 1)) + h (pr i).1.1 (pr i).1.2,
    π (tri k (j + 2)) + h (pr i).1.1 (pr i).1.2} : Finset F)) h2 (fun _ => card_le_two)
  omega

/-- **The candidates of Phase I.** -/
theorem card_candI_ge (hπ : Function.Injective π) (hπ0 : ∀ x, π x ≠ 0) {a : ℕ} {c : ℝ}
    (hOK : LinExtOK G π a c) (hF : Fintype.card F = 2 ^ a) (htri : ∀ k, Function.Injective (tri k))
    (hinj1 : Function.Injective fun i => (pr i).1) (hinj2 : Function.Injective fun i => (pr i).2)
    (hc : 0 ≤ c) (hd0 : 0 ≤ Pseudorandom.Keevash.density G)
    (hd1 : Pseudorandom.Keevash.density G ≤ 1) (k : ℕ) (hk : k < t) (h : ℕ → Fin 3 → F) :
    (1 - 40 * c) * (Pseudorandom.Keevash.density G ^ 36 * ((n : ℝ) / 2 ^ a) ^ 12 *
        (Fintype.card F : ℝ) ^ 3) - 19 * (Fintype.card F : ℝ) ^ 2 ≤
      (candI π (templateGraph G π) tri sg pr (fun _ _ _ => True) k h).card := by
  classical
  obtain ⟨kk, hkk⟩ : ∃ kk : Fin t, kk = ⟨k, hk⟩ := ⟨_, rfl⟩
  have hgood := card_goodY_I tri sg hπ hπ0 hOK hF kk (htri kk) hc hd0 hd1
  set σ := shI (sg kk)
  set β := betaI π tri kk
  set A := univ.filter fun y : Fin 3 → F => σ.GoodY β π (templateGraph G π) y
  set X := (univ : Finset (Fin 3 → Fin 2)).erase 0
  set B4 := X.biUnion fun x => univ.filter fun y : Fin 3 → F =>
    sval β y (sadd (sadd (σ.vx (memI x 0)) (σ.vx (memI x 1))) (σ.vx (memI x 2))) = 0
  set B5 := (univ : Finset (Fin 3)).biUnion fun j => (forbVals π tri pr kk h j).biUnion fun v =>
    univ.filter fun y : Fin 3 → F => y j = v
  have hsub : A ⊆ candI π (templateGraph G π) tri sg pr (fun _ _ _ => True) k h ∪ (B4 ∪ B5) := by
    intro y hy
    have hy' := (mem_filter.1 hy).2
    by_cases h4 : ∀ x : Fin 3 → Fin 2, x ≠ 0 → ∑ i, labI π tri sg kk y (memI x i) ≠ 0
    · by_cases h5 : CrossOK π tri pr kk h y
      · refine mem_union_left _ ?_
        unfold candI; rw [dif_pos hk]
        refine (@mem_filter _ _ _ _ _).2 ⟨mem_univ _, ?_⟩
        subst hkk
        exact ⟨⟨hy', h4, h5⟩, trivial⟩
      · refine mem_union_right _ (mem_union_right _ ?_)
        unfold CrossOK at h5
        push Not at h5
        obtain ⟨j, hj⟩ := h5
        exact mem_biUnion.2 ⟨j, mem_univ _, mem_biUnion.2 ⟨y j, hj, mem_filter.2 ⟨mem_univ _, rfl⟩⟩⟩
    · push Not at h4
      obtain ⟨x, hx, hsum⟩ := h4
      refine mem_union_right _ (mem_union_left _ (mem_biUnion.2 ⟨x, mem_erase.2 ⟨hx, mem_univ _⟩,
        mem_filter.2 ⟨mem_univ _, ?_⟩⟩))
      rw [sval_sadd, sval_sadd, ← hsum, Fin.sum_univ_three]
      rfl
  have hB4 : (B4.card : ℝ) ≤ 7 * (Fintype.card F : ℝ) ^ 2 := by
    have : B4.card ≤ 7 * Fintype.card F ^ 2 := by
      refine card_biUnion_le.trans (le_of_eq ?_)
      calc ∑ x ∈ X, (univ.filter fun y : Fin 3 → F =>
            sval β y (sadd (sadd (σ.vx (memI x 0)) (σ.vx (memI x 1))) (σ.vx (memI x 2))) = 0).card
          = ∑ _x ∈ X, Fintype.card F ^ 2 := sum_congr rfl fun x hx =>
            card_vx_eq β (shI_memSum (sg kk) x (mem_erase.1 hx).1) 0
        _ = 7 * Fintype.card F ^ 2 := by
            rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _)]
            simp
    exact_mod_cast this
  have hB5 : (B5.card : ℝ) ≤ 12 * (Fintype.card F : ℝ) ^ 2 := by
    have : B5.card ≤ 12 * Fintype.card F ^ 2 := by
      refine card_biUnion_le.trans ?_
      calc ∑ j : Fin 3, ((forbVals π tri pr kk h j).biUnion fun v =>
            univ.filter fun y : Fin 3 → F => y j = v).card
          ≤ ∑ _j : Fin 3, 4 * Fintype.card F ^ 2 := by
            refine sum_le_sum fun j _ => card_biUnion_le.trans ?_
            calc ∑ v ∈ forbVals π tri pr kk h j, (univ.filter fun y : Fin 3 → F => y j = v).card
                = ∑ _v ∈ forbVals π tri pr kk h j, Fintype.card F ^ 2 :=
                  sum_congr rfl fun v _ => card_coord_eq j v
              _ ≤ 4 * Fintype.card F ^ 2 := by
                  rw [sum_const, smul_eq_mul]
                  exact Nat.mul_le_mul_right _ (card_forbVals_le tri pr kk h hinj1 hinj2 j)
        _ = 12 * Fintype.card F ^ 2 := by simp; ring
    exact_mod_cast this
  have hc' : (A.card : ℝ) ≤ (candI π (templateGraph G π) tri sg pr (fun _ _ _ => True) k h).card + (B4.card + B5.card) := by
    have := (card_le_card hsub).trans ((card_union_le _ _).trans
      (add_le_add le_rfl (card_union_le _ _)))
    exact_mod_cast this
  linarith

end Comp

end KeevashRAC
