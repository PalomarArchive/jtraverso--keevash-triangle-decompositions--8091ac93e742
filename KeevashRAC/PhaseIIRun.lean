/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.PhaseII

/-!
# Phase II of the Completion step: the greedy run

As in Phase I (`phaseI_run`), with the new edges `pre` of Phase I forbidden as well
(`phaseII_run`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset

namespace Comp

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]

section Run

variable [NeZero n] (π : Fin n → F) (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] {t r : ℕ}
  (tri : Fin t → Fin 3 → Fin n) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3))
  (QII : Fin r → (Fin 2 → F) → Prop)
  (h₁ : ℕ → Fin 3 → F) (old pre : Finset (Sym2 F))

theorem hitII_nonneg (i : ℕ) (h : ℕ → Fin 2 → F) (w : TestW F) (y : Fin 2 → F) :
    0 ≤ hitII π tri pr h₁ i h w y := by
  unfold hitII; split_ifs
  · rcases w with u | s | v <;> positivity
  · exact le_rfl

theorem hitII_le (i : ℕ) (h : ℕ → Fin 2 → F) (w : TestW F) (y : Fin 2 → F) :
    hitII π tri pr h₁ i h w y ≤ 36 := by
  unfold hitII; split_ifs with hi
  · rcases w with u | s | v <;> dsimp only
    · have := (shapeII.toL.hitV_le (betaII π tri pr h₁ ⟨i, hi⟩) y u).trans_eq shapeII_card_newE
      have : ((shapeII.toL.hitV (betaII π tri pr h₁ ⟨i, hi⟩) y u : ℕ) : ℝ) ≤ 30 := by
        exact_mod_cast this
      linarith
    · have := (shapeII.toL.hitL_le (betaII π tri pr h₁ ⟨i, hi⟩) y s).trans_eq shapeII_card_newE
      have : ((shapeII.toL.hitL (betaII π tri pr h₁ ⟨i, hi⟩) y s : ℕ) : ℝ) ≤ 30 := by
        exact_mod_cast this
      linarith
    · have : shapeII.hitT (betaII π tri pr h₁ ⟨i, hi⟩) y v ≤ 4 :=
        (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin]; rfl)
      have : ((shapeII.hitT (betaII π tri pr h₁ ⟨i, hi⟩) y v : ℕ) : ℝ) ≤ 4 := by exact_mod_cast this
      linarith
  · norm_num

theorem availII_sub (i : ℕ) (h : ℕ → Fin 2 → F) :
    availII π Gs tri pr QII h₁ old pre i h ⊆ candII π Gs tri pr QII h₁ i h := by
  unfold availII; split_ifs
  · exact filter_subset _ _
  · exact empty_subset _

theorem prevII_congr (i : ℕ) (h h' : ℕ → Fin 2 → F) (hh : ∀ j < i, h j = h' j) :
    prevII π tri pr h₁ pre i h = prevII π tri pr h₁ pre i h' := by
  unfold prevII
  refine congrArg (pre ∪ ·) (biUnion_congr rfl fun i' hi' => ?_)
  rw [hh i' (mem_range.1 hi')]

theorem availII_congr (i : ℕ) (h h' : ℕ → Fin 2 → F) (hh : ∀ j < i, h j = h' j) :
    availII π Gs tri pr QII h₁ old pre i h = availII π Gs tri pr QII h₁ old pre i h' := by
  unfold availII; split_ifs
  · rw [prevII_congr π tri pr h₁ pre i h h' hh]; rfl
  · rfl

theorem newLabII_eq (i : Fin r) (y : Fin 2 → F) :
    newLabII π tri pr h₁ i y = shapeII.toL.labs (betaII π tri pr h₁ i) y := rfl

theorem degCnt_newLabII_le (i : Fin r) (y : Fin 2 → F) (u : F) :
    (degCnt (newLabII π tri pr h₁ i y) u : ℝ) ≤ (shapeII.toL.hitV (betaII π tri pr h₁ i) y u : ℝ) := by
  unfold newLabII
  exact_mod_cast degCnt_labs_le shapeII.toL (betaII π tri pr h₁ i) y u

theorem lineCnt_newLabII_le (i : Fin r) (y : Fin 2 → F) (s : F) :
    (lineCnt (newLabII π tri pr h₁ i y) s : ℝ) ≤ (shapeII.toL.hitL (betaII π tri pr h₁ i) y s : ℝ) := by
  unfold newLabII
  exact_mod_cast lineCnt_labs_le shapeII.toL (betaII π tri pr h₁ i) y s

theorem degCnt_prevII_le (i : ℕ) (h : ℕ → Fin 2 → F) (u : F) :
    (degCnt (prevII π tri pr h₁ pre i h) u : ℝ) ≤
      degCnt pre u + load (hitII π tri pr h₁) i h (Sum.inl u) := by
  unfold load prevII
  refine (Nat.cast_le.2 (degCnt_union_le _ _ u)).trans ?_
  push_cast
  refine add_le_add le_rfl ?_
  have := degCnt_biUnion_le (range i) (fun i' => if hi' : i' < r then
    newLabII π tri pr h₁ ⟨i', hi'⟩ (h i') else ∅) u
  refine (Nat.cast_le.2 this).trans ?_
  push_cast
  refine sum_le_sum fun i' _ => ?_
  unfold hitII
  split_ifs with hi'
  · exact degCnt_newLabII_le π tri pr h₁ ⟨i', hi'⟩ (h i') u
  · simp [degCnt]

theorem lineCnt_prevII_le (i : ℕ) (h : ℕ → Fin 2 → F) (s : F) :
    (lineCnt (prevII π tri pr h₁ pre i h) s : ℝ) ≤
      lineCnt pre s + load (hitII π tri pr h₁) i h (Sum.inr (Sum.inl s)) := by
  unfold load prevII
  refine (Nat.cast_le.2 (lineCnt_union_le _ _ s)).trans ?_
  push_cast
  refine add_le_add le_rfl ?_
  have := lineCnt_biUnion_le (range i) (fun i' => if hi' : i' < r then
    newLabII π tri pr h₁ ⟨i', hi'⟩ (h i') else ∅) s
  refine (Nat.cast_le.2 this).trans ?_
  push_cast
  refine sum_le_sum fun i' _ => ?_
  unfold hitII
  split_ifs with hi'
  · exact lineCnt_newLabII_le π tri pr h₁ ⟨i', hi'⟩ (h i') s
  · simp [lineCnt]

theorem card_prevII_le (i : ℕ) (h : ℕ → Fin 2 → F) :
    (prevII π tri pr h₁ pre i h).card ≤ pre.card + 30 * i := by
  unfold prevII
  refine (card_union_le _ _).trans (add_le_add le_rfl (card_biUnion_le.trans ?_))
  calc ∑ i' ∈ range i, (if hi' : i' < r then newLabII π tri pr h₁ ⟨i', hi'⟩ (h i') else ∅).card
      ≤ ∑ i' ∈ range i, 30 := sum_le_sum fun i' _ => by
        split_ifs
        · exact card_image_le.trans_eq shapeII_card_newE
        · simp
    _ = 30 * i := by rw [sum_const, card_range, smul_eq_mul, mul_comm]

/-- **Exclusions in Phase II.** -/
theorem card_candII_le (i : ℕ) (hi : i < r) (h : ℕ → Fin 2 → F) {Lm Dm Dold : ℕ}
    (hL : ∀ s, lineCnt (prevII π tri pr h₁ pre i h) s ≤ Lm)
    (hD : ∀ u, degCnt (prevII π tri pr h₁ pre i h) u ≤ Dm)
    (hDo : ∀ u, degCnt old u ≤ Dold) :
    ((candII π Gs tri pr QII h₁ i h).card : ℝ) ≤ (availII π Gs tri pr QII h₁ old pre i h).card +
      (30 * (2 * (prevII π tri pr h₁ pre i h).card + (2 * Lm + 2 * Dm) * Fintype.card F) +
        7 * (2 * old.card + (2 * 0 + 2 * Dold) * Fintype.card F)) := by
  classical
  set A := candII π Gs tri pr QII h₁ i h
  set σ := shapeII.toL
  set σo : LShape 4 2 15 := oLII
  set β := betaII π tri pr h₁ ⟨i, hi⟩
  have hsplit : A ⊆ availII π Gs tri pr QII h₁ old pre i h ∪
      ((A.filter fun y => ∃ p ∈ σ.N, σ.lab β y p ∈ prevII π tri pr h₁ pre i h) ∪
        (A.filter fun y => ∃ p ∈ σo.N, σo.lab β y p ∈ old)) := by
    intro y hy
    by_cases h1 : Disjoint (newLabII π tri pr h₁ ⟨i, hi⟩ y) (prevII π tri pr h₁ pre i h)
    · by_cases h2 : Disjoint (oLabII π tri pr h₁ ⟨i, hi⟩ y) old
      · refine mem_union_left _ ?_
        unfold availII; rw [dif_pos hi]
        exact mem_filter.2 ⟨hy, h1, h2⟩
      · refine mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hy, ?_⟩))
        obtain ⟨e, he1, he2⟩ := not_disjoint_iff.1 h2
        obtain ⟨p, hp, rfl⟩ := (mem_labs_iff σo β y e).1 he1
        exact ⟨p, hp, he2⟩
    · refine mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hy, ?_⟩))
      obtain ⟨e, he1, he2⟩ := not_disjoint_iff.1 h1
      obtain ⟨p, hp, rfl⟩ := (mem_labs_iff σ β y e).1 he1
      exact ⟨p, hp, he2⟩
  have h1 := σ.card_excl_le β A (prevII π tri pr h₁ pre i h) (Lm := Lm) (Dm := Dm)
    (fun _ _ _ s => hL s) hD shapeII_checks.2.2.2.2.2.1
  have h2 := σo.card_excl_le β A old (Lm := 0) (Dm := Dold)
    (fun p hp heq => absurd heq (shapeII_oDistinct p (mem_filter.1 hp).1 (mem_filter.1 hp).2.1
      (mem_filter.1 hp).2.2))
    hDo (fun p hp => shapeII_checks.2.2.2.2.2.1 p (mem_filter.1 hp).1)
  have hN : (σ.N.card : ℝ) = 30 := by exact_mod_cast shapeII_card_newE
  have hNo : (σo.N.card : ℝ) = 7 := by exact_mod_cast shapeII_oCard
  rw [hNo] at h2
  rw [hN] at h1
  simp only [show (2 : ℕ) - 2 = 0 from rfl, show (2 : ℕ) - 1 = 1 from rfl, pow_one, pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_add] at h1 h2
  have hc := (card_le_card hsplit).trans ((card_union_le _ _).trans
    (add_le_add le_rfl (card_union_le _ _)))
  have hc' : (A.card : ℝ) ≤ (availII π Gs tri pr QII h₁ old pre i h).card +
      ((A.filter fun y => ∃ p ∈ σ.N, σ.lab β y p ∈ prevII π tri pr h₁ pre i h).card +
        (A.filter fun y => ∃ p ∈ σo.N, σo.lab β y p ∈ old).card) := by exact_mod_cast hc
  norm_num
  linarith

/-- **Phase II.** -/
theorem phaseII_run {Nc Bv Bl : ℝ} (hNc : 0 < Nc) (B : TestW F → ℝ) {Dold Dpre Lpre : ℕ}
    (hcount : ∀ i < r, Nc ≤ (candII π Gs tri pr QII h₁ i (fun _ _ => 0)).card)
    (hDo : ∀ u, degCnt old u ≤ Dold) (hDp : ∀ u, degCnt pre u ≤ Dpre)
    (hLp : ∀ s, lineCnt pre s ≤ Lpre)
    (hBv : ∀ u, B (Sum.inl u) ≤ Bv) (hBl : ∀ s, B (Sum.inr (Sum.inl s)) ≤ Bl)
    (hexcl : 30 * (2 * (pre.card + 30 * r) + (2 * (Lpre + Bl) + 2 * (Dpre + Bv)) *
        Fintype.card F) + 7 * (2 * old.card + (2 * 0 + 2 * Dold) * Fintype.card F) ≤ Nc / 2)
    (hB : ∀ h w, 36 * Real.log (Fintype.card (TestW F)) +
      (Real.exp 1 - 1) * muTot (candII π Gs tri pr QII h₁) (hitII π tri pr h₁) r h w ≤ B w) :
    ∃ h : ℕ → Fin 2 → F, (∀ i < r, h i ∈ availII π Gs tri pr QII h₁ old pre i h) ∧
      ∀ w, load (hitII π tri pr h₁) r h w ≤ 36 * Real.log (Fintype.card (TestW F)) +
        (Real.exp 1 - 1) * muTot (candII π Gs tri pr QII h₁) (hitII π tri pr h₁) r h w := by
  classical
  haveI : Nonempty F := ⟨0⟩
  refine exists_greedy_run (candII π Gs tri pr QII h₁) (availII π Gs tri pr QII h₁ old pre)
    (hitII π tri pr h₁) (by norm_num : (0 : ℝ) < 36) (hitII_nonneg π tri pr h₁)
    (hitII_le π tri pr h₁) r B (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (availII_congr π Gs tri pr QII h₁ old pre) (availII_sub π Gs tri pr QII h₁ old pre) ?_ hB
    (fun _ _ => 0)
  intro i hi h hload
  obtain ⟨s0, hs0⟩ := exists_sup_eq (fun s => lineCnt (prevII π tri pr h₁ pre i h) s)
  obtain ⟨u0, hu0⟩ := exists_sup_eq (fun u => degCnt (prevII π tri pr h₁ pre i h) u)
  set Lm := (univ : Finset F).sup fun s => lineCnt (prevII π tri pr h₁ pre i h) s
  set Dm := (univ : Finset F).sup fun u => degCnt (prevII π tri pr h₁ pre i h) u
  have hLm : (Lm : ℝ) ≤ Lpre + Bl := by
    rw [hs0]
    have := lineCnt_prevII_le π tri pr h₁ pre i h s0
    have h2 := (hload _).trans (hBl s0)
    have h3 : (lineCnt pre s0 : ℝ) ≤ Lpre := by exact_mod_cast hLp s0
    linarith
  have hDm : (Dm : ℝ) ≤ Dpre + Bv := by
    rw [hu0]
    have := degCnt_prevII_le π tri pr h₁ pre i h u0
    have h2 := (hload _).trans (hBv u0)
    have h3 : (degCnt pre u0 : ℝ) ≤ Dpre := by exact_mod_cast hDp u0
    linarith
  have hc := card_candII_le π Gs tri pr QII h₁ old pre i hi h (Lm := Lm) (Dm := Dm)
    (fun s => le_sup (f := fun s => lineCnt (prevII π tri pr h₁ pre i h) s) (mem_univ s))
    (fun u => le_sup (f := fun u => degCnt (prevII π tri pr h₁ pre i h) u) (mem_univ u)) hDo
  have hprev : ((prevII π tri pr h₁ pre i h).card : ℝ) ≤ pre.card + 30 * r := by
    have := card_prevII_le π tri pr h₁ pre i h
    have : ((prevII π tri pr h₁ pre i h).card : ℝ) ≤ pre.card + 30 * i := by exact_mod_cast this
    have : (i : ℝ) ≤ r := by exact_mod_cast hi.le
    linarith
  have hF : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
  have hE : 30 * (2 * (prevII π tri pr h₁ pre i h).card + (2 * Lm + 2 * Dm) *
        (Fintype.card F : ℝ)) ≤
      30 * (2 * (pre.card + 30 * r) + (2 * (Lpre + Bl) + 2 * (Dpre + Bv)) *
        Fintype.card F) := by gcongr
  have hcn : Nc ≤ (candII π Gs tri pr QII h₁ i h).card := by
    have := hcount i hi; unfold candII at this ⊢; exact this
  constructor
  · have : ((candII π Gs tri pr QII h₁ i h).card : ℝ) ≤
        2 * (availII π Gs tri pr QII h₁ old pre i h).card := by linarith
    exact_mod_cast this
  · rw [nonempty_iff_ne_empty]
    intro he
    rw [he, card_empty, Nat.cast_zero] at hc
    linarith

end Run

end Comp

end KeevashRAC
