/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.PhaseI

/-!
# Phase I of the Completion step: the greedy run

We apply the greedy lemma (`exists_greedy_run`) to Phase I. The test sets are the labels `u`
(new edges at `u`), the line sums `s` (new edges with label sum `s`) and the triangle sums `v`
(negative triangles with label sum `v`). Assuming a lower bound `Nc` on the number of candidates
of every step and numerical bounds that make the exclusions at most `Nc / 2`, there is a run in
which every step chooses a candidate whose new edges are new (not chosen before, and for `O_f`
not old), with bounded loads (`phaseI_run`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset

namespace Comp

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]

/-- Negative-triangle hits: the associated octahedra whose triangle has label sum `v`. -/
def _root_.KeevashRAC.CShape.hitT {nb g m : ℕ} (σ : CShape nb g m) (β : Fin nb → F)
    (y : Fin g → F) (v : F) : ℕ :=
  ((univ : Finset (Fin σ.nOct)).filter fun o : Fin σ.nOct =>
    (o : ℕ) ≠ 0 ∧ ∑ i : Fin 3, sval β y (σ.vx (σ.oct o (i, 0))) = v).card

/-- The test sets: labels, line sums, triangle sums. -/
abbrev TestW (F : Type*) := F ⊕ F ⊕ F

section Run

variable [NeZero n] (π : Fin n → F) (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] {t r : ℕ}
  (tri : Fin t → Fin 3 → Fin n) (sg : Fin t → ℤ) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3))
  (QI : Fin t → (ℕ → Fin 3 → F) → (Fin 3 → F) → Prop)
  (old : Finset (Sym2 F))

/-- The choices before step `k` (later ones replaced by `0`). -/
def truncH {C : Type*} [Zero C] (k : ℕ) (h : ℕ → C) : ℕ → C := fun i => if i < k then h i else 0

theorem truncH_congr {C : Type*} [Zero C] {k : ℕ} {h h' : ℕ → C} (hh : ∀ i < k, h i = h' i) :
    truncH k h = truncH k h' := by
  funext i; unfold truncH; split_ifs with hi
  · exact hh i hi
  · rfl

/-- A candidate of step `k`: a good value satisfying the extra filter `QI` (which only sees the
choices before step `k`). -/
def CandIP (k : ℕ) (hk : k < t) (h : ℕ → Fin 3 → F) (y : Fin 3 → F) : Prop :=
  GoodI π Gs tri sg pr ⟨k, hk⟩ h y ∧ QI ⟨k, hk⟩ (truncH k h) y

open Classical in
/-- The candidates of step `k`. -/
noncomputable def candI (k : ℕ) (h : ℕ → Fin 3 → F) : Finset (Fin 3 → F) :=
  if hk : k < t then univ.filter (CandIP π Gs tri sg pr QI k hk h) else ∅

/-- The new edges chosen before step `k`. -/
def prevI (k : ℕ) (h : ℕ → Fin 3 → F) : Finset (Sym2 F) :=
  (range k).biUnion fun k' => if hk' : k' < t then newLabI π tri sg ⟨k', hk'⟩ (h k') else ∅

open Classical in
/-- The available candidates of step `k`: new edges not chosen before, edges of `O_f` not old. -/
noncomputable def availI (k : ℕ) (h : ℕ → Fin 3 → F) : Finset (Fin 3 → F) :=
  if hk : k < t then (candI π Gs tri sg pr QI k h).filter fun y =>
      Disjoint (newLabI π tri sg ⟨k, hk⟩ y) (prevI π tri sg k h) ∧
        Disjoint (oLabI π tri sg ⟨k, hk⟩ y) old
  else ∅

/-- The hits of step `k`. -/
def hitI (k : ℕ) (_h : ℕ → Fin 3 → F) (w : TestW F) (y : Fin 3 → F) : ℝ :=
  if hk : k < t then
    match w with
    | Sum.inl u => ((shI (sg ⟨k, hk⟩)).toL.hitV (betaI π tri ⟨k, hk⟩) y u : ℝ)
    | Sum.inr (Sum.inl s) => ((shI (sg ⟨k, hk⟩)).toL.hitL (betaI π tri ⟨k, hk⟩) y s : ℝ)
    | Sum.inr (Sum.inr v) => ((shI (sg ⟨k, hk⟩)).hitT (betaI π tri ⟨k, hk⟩) y v : ℝ)
  else 0

theorem shI_newE_card_le (s : ℤ) : (shI s).newE.card ≤ 36 := by
  unfold shI; split_ifs
  · rw [shapeIP_card_newE]
  · rw [shapeIN_card_newE]; norm_num

theorem shI_nOct_le (s : ℤ) : (shI s).nOct ≤ 4 := by
  unfold shI; split_ifs <;> decide

theorem hitI_nonneg (k : ℕ) (h : ℕ → Fin 3 → F) (w : TestW F) (y : Fin 3 → F) :
    0 ≤ hitI π tri sg k h w y := by
  unfold hitI; split_ifs
  · rcases w with u | s | v <;> positivity
  · exact le_rfl

theorem hitI_le (k : ℕ) (h : ℕ → Fin 3 → F) (w : TestW F) (y : Fin 3 → F) :
    hitI π tri sg k h w y ≤ 36 := by
  unfold hitI; split_ifs with hk
  · rcases w with u | s | v <;> dsimp only
    · exact_mod_cast ((shI _).toL.hitV_le _ y u).trans (shI_newE_card_le _)
    · exact_mod_cast ((shI _).toL.hitL_le _ y s).trans (shI_newE_card_le _)
    · have : (shI (sg ⟨k, hk⟩)).hitT (betaI π tri ⟨k, hk⟩) y v ≤ 4 :=
        (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin]; exact shI_nOct_le _)
      have : ((shI (sg ⟨k, hk⟩)).hitT (betaI π tri ⟨k, hk⟩) y v : ℝ) ≤ 4 := by exact_mod_cast this
      linarith
  · norm_num

theorem availI_sub (k : ℕ) (h : ℕ → Fin 3 → F) :
    availI π Gs tri sg pr QI old k h ⊆ candI π Gs tri sg pr QI k h := by
  unfold availI; split_ifs
  · exact filter_subset _ _
  · exact empty_subset _

/-- `forbVals` only depends on the choices before step `k`. -/
theorem forbVals_congr (k : Fin t) {h h' : ℕ → Fin 3 → F} (hh : ∀ i < (k : ℕ), h i = h' i)
    (j : Fin 3) : forbVals π tri pr k h j = forbVals π tri pr k h' j := by
  unfold forbVals
  congr 1
  · refine biUnion_congr rfl fun i hi => ?_
    rw [hh _ (mem_filter.1 hi).2.2]
  · refine biUnion_congr rfl fun i hi => ?_
    rw [hh _ (mem_filter.1 hi).2.2]

theorem crossOK_congr (k : Fin t) {h h' : ℕ → Fin 3 → F} (hh : ∀ i < (k : ℕ), h i = h' i)
    (y : Fin 3 → F) : CrossOK π tri pr k h y ↔ CrossOK π tri pr k h' y := by
  unfold CrossOK
  simp_rw [forbVals_congr π tri pr k hh]

theorem candI_congr (k : ℕ) (h h' : ℕ → Fin 3 → F) (hh : ∀ i < k, h i = h' i) :
    candI π Gs tri sg pr QI k h = candI π Gs tri sg pr QI k h' := by
  classical
  unfold candI; split_ifs with hk
  · ext y
    simp only [mem_filter, mem_univ, true_and]
    unfold CandIP GoodI
    rw [crossOK_congr π tri pr ⟨k, hk⟩ hh y, truncH_congr hh]
  · rfl

theorem prevI_congr (k : ℕ) (h h' : ℕ → Fin 3 → F) (hh : ∀ i < k, h i = h' i) :
    prevI π tri sg k h = prevI π tri sg k h' := by
  unfold prevI
  refine biUnion_congr rfl fun k' hk' => ?_
  rw [hh k' (mem_range.1 hk')]

theorem availI_congr (k : ℕ) (h h' : ℕ → Fin 3 → F) (hh : ∀ i < k, h i = h' i) :
    availI π Gs tri sg pr QI old k h = availI π Gs tri sg pr QI old k h' := by
  classical
  unfold availI; split_ifs with hk
  · rw [candI_congr π Gs tri sg pr QI k h h' hh, prevI_congr π tri sg k h h' hh]
  · rfl

end Run

section Bounds

variable {nb g m : ℕ}

theorem degCnt_union_le (X Y : Finset (Sym2 F)) (u : F) :
    degCnt (X ∪ Y) u ≤ degCnt X u + degCnt Y u := by
  unfold degCnt; rw [filter_union]; exact card_union_le _ _

theorem lineCnt_union_le (X Y : Finset (Sym2 F)) (s : F) :
    lineCnt (X ∪ Y) s ≤ lineCnt X s + lineCnt Y s := by
  unfold lineCnt; rw [filter_union]; exact card_union_le _ _

theorem degCnt_biUnion_le {ι : Type*} [DecidableEq ι] (A : Finset ι) (X : ι → Finset (Sym2 F))
    (u : F) : degCnt (A.biUnion X) u ≤ ∑ i ∈ A, degCnt (X i) u := by
  unfold degCnt; rw [filter_biUnion]; exact card_biUnion_le

theorem lineCnt_biUnion_le {ι : Type*} [DecidableEq ι] (A : Finset ι) (X : ι → Finset (Sym2 F))
    (s : F) : lineCnt (A.biUnion X) s ≤ ∑ i ∈ A, lineCnt (X i) s := by
  unfold lineCnt; rw [filter_biUnion]; exact card_biUnion_le

/-- The new-edge labels of a shape. -/
def _root_.KeevashRAC.LShape.labs (σ : LShape nb g m) (β : Fin nb → F) (y : Fin g → F) :
    Finset (Sym2 F) :=
  σ.N.image fun p => s(sval β y (σ.vx p.1), sval β y (σ.vx p.2))

theorem degCnt_labs_le (σ : LShape nb g m) (β : Fin nb → F) (y : Fin g → F) (u : F) :
    degCnt (σ.labs β y) u ≤ σ.hitV β y u := by
  unfold degCnt LShape.labs LShape.hitV
  rw [filter_image]
  refine card_image_le.trans (card_le_card fun p hp => ?_)
  simp only [mem_filter, Sym2.mem_iff] at hp ⊢
  exact ⟨hp.1, hp.2.elim (fun h => Or.inl h.symm) fun h => Or.inr h.symm⟩

theorem lineCnt_labs_le (σ : LShape nb g m) (β : Fin nb → F) (y : Fin g → F) (s : F) :
    lineCnt (σ.labs β y) s ≤ σ.hitL β y s := by
  unfold lineCnt LShape.labs LShape.hitL
  rw [filter_image]
  refine card_image_le.trans (card_le_card fun p hp => ?_)
  simp only [mem_filter] at hp ⊢
  refine ⟨hp.1, ?_⟩
  have := hp.2
  unfold psum at this
  simpa only [Sym2.lift_mk] using this

end Bounds

section RunBounds

variable [NeZero n] (π : Fin n → F) (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] {t r : ℕ}
  (tri : Fin t → Fin 3 → Fin n) (sg : Fin t → ℤ) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3))
  (QI : Fin t → (ℕ → Fin 3 → F) → (Fin 3 → F) → Prop)
  (old : Finset (Sym2 F))

theorem newLabI_eq (k : Fin t) (y : Fin 3 → F) :
    newLabI π tri sg k y = (shI (sg k)).toL.labs (betaI π tri k) y := rfl

theorem degCnt_prevI_le (k : ℕ) (h : ℕ → Fin 3 → F) (u : F) :
    (degCnt (prevI π tri sg k h) u : ℝ) ≤ load (hitI π tri sg) k h (Sum.inl u) := by
  unfold load
  have := degCnt_biUnion_le (range k) (fun k' => if hk' : k' < t then
    newLabI π tri sg ⟨k', hk'⟩ (h k') else ∅) u
  refine (Nat.cast_le.2 this).trans ?_
  push_cast
  refine sum_le_sum fun k' _ => ?_
  unfold hitI
  split_ifs with hk'
  · dsimp only; rw [newLabI_eq]; exact_mod_cast degCnt_labs_le _ _ _ u
  · simp [degCnt]

theorem lineCnt_prevI_le (k : ℕ) (h : ℕ → Fin 3 → F) (s : F) :
    (lineCnt (prevI π tri sg k h) s : ℝ) ≤ load (hitI π tri sg) k h (Sum.inr (Sum.inl s)) := by
  unfold load
  have := lineCnt_biUnion_le (range k) (fun k' => if hk' : k' < t then
    newLabI π tri sg ⟨k', hk'⟩ (h k') else ∅) s
  refine (Nat.cast_le.2 this).trans ?_
  push_cast
  refine sum_le_sum fun k' _ => ?_
  unfold hitI
  split_ifs with hk'
  · dsimp only; rw [newLabI_eq]; exact_mod_cast lineCnt_labs_le _ _ _ s
  · simp [lineCnt]

theorem card_prevI_le (k : ℕ) (h : ℕ → Fin 3 → F) : (prevI π tri sg k h).card ≤ 36 * k := by
  unfold prevI
  refine card_biUnion_le.trans ?_
  calc ∑ k' ∈ range k, (if hk' : k' < t then newLabI π tri sg ⟨k', hk'⟩ (h k') else ∅).card
      ≤ ∑ k' ∈ range k, 36 := sum_le_sum fun k' _ => by
        split_ifs
        · exact card_image_le.trans (shI_newE_card_le _)
        · simp
    _ = 36 * k := by rw [sum_const, card_range, smul_eq_mul, mul_comm]

end RunBounds

section Main

/-- The `O_f` part of a Phase I shape. -/
def oL (s : ℤ) : LShape 3 3 15 := ⟨(shI s).vx, (shI s).newE.filter fun p => p.1 < 6 ∧ p.2 < 6⟩

theorem shI_oDistinct (s : ℤ) : ∀ p ∈ (shI s).newE, p.1 < 6 → p.2 < 6 →
    ((shI s).vx p.1).2 ≠ ((shI s).vx p.2).2 := by
  unfold shI; split_ifs
  · exact shapeIP_oDistinct
  · exact shapeIN_oDistinct

theorem shI_newNonconst (s : ℤ) : (shI s).NewNonconst := by
  unfold shI; split_ifs
  · exact shapeIP_checks.2.2.2.2.2.1
  · exact shapeIN_checks.2.2.2.2.2.1

theorem shI_oCard (s : ℤ) : ((shI s).newE.filter fun p => p.1 < 6 ∧ p.2 < 6).card = 9 := by
  unfold shI; split_ifs
  · exact shapeIP_oCard
  · exact shapeIN_oCard

theorem mem_labs_iff {nb g m : ℕ} (σ : LShape nb g m) (β : Fin nb → F) (y : Fin g → F)
    (e : Sym2 F) : e ∈ σ.labs β y ↔ ∃ p ∈ σ.N, σ.lab β y p = e := by
  unfold LShape.labs LShape.lab; simp

variable [NeZero n] (π : Fin n → F) (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] {t r : ℕ}
  (tri : Fin t → Fin 3 → Fin n) (sg : Fin t → ℤ) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3))
  (QI : Fin t → (ℕ → Fin 3 → F) → (Fin 3 → F) → Prop)
  (old : Finset (Sym2 F))

/-- **Exclusions in Phase I.** -/
theorem card_candI_le (k : ℕ) (hk : k < t) (h : ℕ → Fin 3 → F) {Lm Dm Dold : ℕ}
    (hL : ∀ s, lineCnt (prevI π tri sg k h) s ≤ Lm) (hD : ∀ u, degCnt (prevI π tri sg k h) u ≤ Dm)
    (hDo : ∀ u, degCnt old u ≤ Dold) :
    ((candI π Gs tri sg pr QI k h).card : ℝ) ≤ (availI π Gs tri sg pr QI old k h).card +
      (36 * (2 * (prevI π tri sg k h).card * Fintype.card F + (2 * Lm + 2 * Dm) *
          (Fintype.card F : ℝ) ^ 2) +
        9 * (2 * old.card * Fintype.card F + (2 * 0 + 2 * Dold) * (Fintype.card F : ℝ) ^ 2)) := by
  classical
  set A := candI π Gs tri sg pr QI k h
  set σ := (shI (sg ⟨k, hk⟩)).toL
  set σo := oL (sg ⟨k, hk⟩)
  set β := betaI π tri ⟨k, hk⟩
  have hsplit : A ⊆ availI π Gs tri sg pr QI old k h ∪
      ((A.filter fun y => ∃ p ∈ σ.N, σ.lab β y p ∈ prevI π tri sg k h) ∪
        (A.filter fun y => ∃ p ∈ σo.N, σo.lab β y p ∈ old)) := by
    intro y hy
    by_cases h1 : Disjoint (newLabI π tri sg ⟨k, hk⟩ y) (prevI π tri sg k h)
    · by_cases h2 : Disjoint (oLabI π tri sg ⟨k, hk⟩ y) old
      · refine mem_union_left _ ?_
        unfold availI; rw [dif_pos hk]
        exact mem_filter.2 ⟨hy, h1, h2⟩
      · refine mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hy, ?_⟩))
        obtain ⟨e, he1, he2⟩ := not_disjoint_iff.1 h2
        have : e ∈ σo.labs β y := he1
        obtain ⟨p, hp, rfl⟩ := (mem_labs_iff σo β y e).1 this
        exact ⟨p, hp, he2⟩
    · refine mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hy, ?_⟩))
      obtain ⟨e, he1, he2⟩ := not_disjoint_iff.1 h1
      have : e ∈ σ.labs β y := he1
      obtain ⟨p, hp, rfl⟩ := (mem_labs_iff σ β y e).1 this
      exact ⟨p, hp, he2⟩
  have h1 := σ.card_excl_le β A (prevI π tri sg k h) (Lm := Lm) (Dm := Dm)
    (fun _ _ _ s => hL s) hD (shI_newNonconst _)
  have h2 := σo.card_excl_le β A old (Lm := 0) (Dm := Dold)
    (fun p hp heq => absurd heq (shI_oDistinct _ p (mem_filter.1 hp).1 (mem_filter.1 hp).2.1
      (mem_filter.1 hp).2.2)) hDo
    (fun p hp => shI_newNonconst _ p (mem_filter.1 hp).1)
  have hN : (σ.N.card : ℝ) ≤ 36 := by exact_mod_cast shI_newE_card_le _
  have hNo : (σo.N.card : ℝ) = 9 := by exact_mod_cast shI_oCard _
  rw [hNo] at h2
  simp only [show (3 : ℕ) - 2 = 1 from rfl, show (3 : ℕ) - 1 = 2 from rfl, pow_one, Nat.cast_zero, mul_zero, zero_add] at h1 h2
  have hc := (card_le_card hsplit).trans ((card_union_le _ _).trans
    (add_le_add le_rfl (card_union_le _ _)))
  have hc' : (A.card : ℝ) ≤ (availI π Gs tri sg pr QI old k h).card +
      ((A.filter fun y => ∃ p ∈ σ.N, σ.lab β y p ∈ prevI π tri sg k h).card +
        (A.filter fun y => ∃ p ∈ σo.N, σo.lab β y p ∈ old).card) := by exact_mod_cast hc
  have hpos : (0 : ℝ) ≤ 2 * (prevI π tri sg k h).card * Fintype.card F +
      (2 * Lm + 2 * Dm) * (Fintype.card F : ℝ) ^ 2 := by positivity
  have h1' := h1.trans (mul_le_mul_of_nonneg_right hN hpos)
  norm_num
  nlinarith

end Main

section Greedy

variable [NeZero n] (π : Fin n → F) (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] {t r : ℕ}
  (tri : Fin t → Fin 3 → Fin n) (sg : Fin t → ℤ) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3))
  (QI : Fin t → (ℕ → Fin 3 → F) → (Fin 3 → F) → Prop)
  (old : Finset (Sym2 F))

theorem exists_sup_eq {α : Type*} [Fintype α] [Nonempty α] (f : α → ℕ) :
    ∃ a, (univ : Finset α).sup f = f a := by
  obtain ⟨a, _, ha⟩ := exists_mem_eq_sup (univ : Finset α) univ_nonempty f
  exact ⟨a, ha⟩

/-- **Phase I.** -/
theorem phaseI_run {Nc Bv Bl : ℝ} (hNc : 0 < Nc) (B : TestW F → ℝ) {Dold : ℕ}
    (hcount : ∀ k < t, ∀ h, Nc ≤ (candI π Gs tri sg pr QI k h).card)
    (hDo : ∀ u, degCnt old u ≤ Dold)
    (hBv : ∀ u, B (Sum.inl u) ≤ Bv) (hBl : ∀ s, B (Sum.inr (Sum.inl s)) ≤ Bl)
    (hexcl : 36 * (2 * (36 * t) * Fintype.card F + (2 * Bl + 2 * Bv) * (Fintype.card F : ℝ) ^ 2) +
      9 * (2 * old.card * Fintype.card F + (2 * 0 + 2 * Dold) * (Fintype.card F : ℝ) ^ 2) ≤ Nc / 2)
    (hB : ∀ h w, 36 * Real.log (Fintype.card (TestW F)) +
      (Real.exp 1 - 1) * muTot (candI π Gs tri sg pr QI) (hitI π tri sg) t h w ≤ B w) :
    ∃ h : ℕ → Fin 3 → F, (∀ k < t, h k ∈ availI π Gs tri sg pr QI old k h) ∧
      ∀ w, load (hitI π tri sg) t h w ≤ 36 * Real.log (Fintype.card (TestW F)) +
        (Real.exp 1 - 1) * muTot (candI π Gs tri sg pr QI) (hitI π tri sg) t h w := by
  classical
  haveI : Nonempty F := ⟨0⟩
  refine exists_greedy_run (candI π Gs tri sg pr QI) (availI π Gs tri sg pr QI old) (hitI π tri sg)
    (by norm_num : (0 : ℝ) < 36) (hitI_nonneg π tri sg) (hitI_le π tri sg) t B
    (candI_congr π Gs tri sg pr QI) (fun _ _ _ _ => rfl) (availI_congr π Gs tri sg pr QI old)
    (availI_sub π Gs tri sg pr QI old) ?_ hB (fun _ _ => 0)
  intro k hk h hload
  obtain ⟨s0, hs0⟩ := exists_sup_eq (fun s => lineCnt (prevI π tri sg k h) s)
  obtain ⟨u0, hu0⟩ := exists_sup_eq (fun u => degCnt (prevI π tri sg k h) u)
  set Lm := (univ : Finset F).sup fun s => lineCnt (prevI π tri sg k h) s
  set Dm := (univ : Finset F).sup fun u => degCnt (prevI π tri sg k h) u
  have hLm : (Lm : ℝ) ≤ Bl := by
    rw [hs0]
    exact (lineCnt_prevI_le π tri sg k h s0).trans ((hload _).trans (hBl s0))
  have hDm : (Dm : ℝ) ≤ Bv := by
    rw [hu0]
    exact (degCnt_prevI_le π tri sg k h u0).trans ((hload _).trans (hBv u0))
  have hc := card_candI_le π Gs tri sg pr QI old k hk h (Lm := Lm) (Dm := Dm)
    (fun s => le_sup (f := fun s => lineCnt (prevI π tri sg k h) s) (mem_univ s))
    (fun u => le_sup (f := fun u => degCnt (prevI π tri sg k h) u) (mem_univ u)) hDo
  have hprev : ((prevI π tri sg k h).card : ℝ) ≤ 36 * t := by
    have := card_prevI_le π tri sg k h
    have : ((prevI π tri sg k h).card : ℝ) ≤ 36 * k := by exact_mod_cast this
    have : (k : ℝ) ≤ t := by exact_mod_cast hk.le
    linarith
  have hF : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
  have hE : 36 * (2 * (prevI π tri sg k h).card * Fintype.card F + (2 * Lm + 2 * Dm) *
        (Fintype.card F : ℝ) ^ 2) ≤
      36 * (2 * (36 * t) * Fintype.card F + (2 * Bl + 2 * Bv) * (Fintype.card F : ℝ) ^ 2) := by
    gcongr
  have hcn := hcount k hk h
  constructor
  · have : ((candI π Gs tri sg pr QI k h).card : ℝ) ≤ 2 * (availI π Gs tri sg pr QI old k h).card := by
      linarith
    exact_mod_cast this
  · rw [nonempty_iff_ne_empty]
    intro he
    rw [he, card_empty, Nat.cast_zero] at hc
    linarith

end Greedy

section Mu

theorem _root_.KeevashRAC.CShape.sum_hitT_le {nb g m : ℕ} (σ : CShape nb g m) (β : Fin nb → F)
    (hT : σ.TriNonconst) (A : Finset (Fin g → F)) (v : F) :
    ∑ y ∈ A, (σ.hitT β y v : ℝ) ≤ σ.nOct * (Fintype.card F : ℝ) ^ (g - 1) := by
  classical
  unfold CShape.hitT
  rw [sum_card_filter_comm]
  calc ∑ o ∈ (univ : Finset (Fin σ.nOct)),
        ((A.filter fun y => (o : ℕ) ≠ 0 ∧ ∑ i : Fin 3, sval β y (σ.vx (σ.oct o (i, 0))) = v).card : ℝ)
      ≤ ∑ _o ∈ (univ : Finset (Fin σ.nOct)), (Fintype.card F : ℝ) ^ (g - 1) := by
        refine sum_le_sum fun o _ => ?_
        by_cases ho : (o : ℕ) = 0
        · simp [ho]
        · have hsub : (A.filter fun y => (o : ℕ) ≠ 0 ∧
              ∑ i : Fin 3, sval β y (σ.vx (σ.oct o (i, 0))) = v) ⊆
              univ.filter fun y : Fin g → F => sval β y (sadd (sadd (σ.vx (σ.oct o (0, 0)))
                (σ.vx (σ.oct o (1, 0)))) (σ.vx (σ.oct o (2, 0)))) = v := by
            intro y hy
            simp only [mem_filter, mem_univ, true_and] at hy ⊢
            rw [sval_sadd, sval_sadd, ← hy.2.2, Fin.sum_univ_three]
          have := (card_le_card hsub).trans_eq (card_vx_eq β (hT o ho) v)
          exact_mod_cast this
    _ = σ.nOct * (Fintype.card F : ℝ) ^ (g - 1) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

variable [NeZero n] (π : Fin n → F) (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] {t r : ℕ}
  (tri : Fin t → Fin 3 → Fin n) (sg : Fin t → ℤ) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3))
  (QI : Fin t → (ℕ → Fin 3 → F) → (Fin 3 → F) → Prop)

/-- Whether the test set `w` is attached to the base of step `k`. -/
def indI (k : Fin t) (w : TestW F) : ℝ :=
  match w with
  | Sum.inl u => if ∃ j, π (tri k j) = u then 1 else 0
  | Sum.inr (Sum.inl s) => if ∃ j, π (tri k j) = s then 1 else 0
  | Sum.inr (Sum.inr _) => 0

theorem shI_mu (s : ℤ) : (shI s).ConstSingle ∧ (shI s).SumSingle ∧ (shI s).TriNonconst := by
  unfold shI; split_ifs
  · exact shapeIP_mu
  · exact shapeIN_mu

theorem indI_nonneg (k : Fin t) (w : TestW F) : 0 ≤ indI π tri k w := by
  unfold indI; rcases w with u | s | v <;> dsimp only <;> (try split_ifs) <;> norm_num

/-- The base indicator terms. -/
theorem ite_base_le (k : Fin t) (σ : CShape 3 3 15) (hσ : σ.ConstSingle) (v : Fin 15) (u : F) :
    (if (σ.vx v).2 = ∅ ∧ scst (betaI π tri k) (σ.vx v) = u then (Fintype.card F : ℝ) ^ 3 else 0)
      ≤ (Fintype.card F : ℝ) ^ 3 * (if ∃ j, π (tri k j) = u then 1 else 0) := by
  split_ifs with h1 h2
  · simp
  · exfalso
    obtain ⟨j, hj⟩ := hσ v h1.1
    apply h2
    refine ⟨j, ?_⟩
    have := h1.2
    unfold scst at this
    rw [hj, sum_singleton] at this
    exact this
  · positivity
  · simp

/-- **The expected hits of a Phase I step.** -/
theorem qStepI_le {Nc : ℝ} (hNc : 0 < Nc) (k : ℕ) (hk : k < t) (h : ℕ → Fin 3 → F)
    (hcount : Nc ≤ (candI π Gs tri sg pr QI k h).card) (w : TestW F) :
    qStep (candI π Gs tri sg pr QI) (hitI π tri sg) k h w ≤
      144 / Nc * ((Fintype.card F : ℝ) ^ 2 +
        (Fintype.card F : ℝ) ^ 3 * indI π tri ⟨k, hk⟩ w) := by
  classical
  set A := candI π Gs tri sg pr QI k h
  set σ := shI (sg ⟨k, hk⟩)
  set β := betaI π tri ⟨k, hk⟩
  have hA : (0 : ℝ) < A.card := lt_of_lt_of_le hNc hcount
  have hN : (σ.toL.N.card : ℝ) ≤ 36 := by exact_mod_cast shI_newE_card_le _
  have hF : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
  have hind := indI_nonneg π tri ⟨k, hk⟩ w
  -- the sum of the hits over the candidates
  have hsum : ∑ y ∈ A, hitI π tri sg k h w y ≤
      72 * ((Fintype.card F : ℝ) ^ 2 + (Fintype.card F : ℝ) ^ 3 * indI π tri ⟨k, hk⟩ w) := by
    have hN' : (σ.newE.card : ℝ) ≤ 36 := hN
    rcases w with u | s | v
    · simp_rw [show ∀ y, hitI π tri sg k h (Sum.inl u) y = (σ.toL.hitV β y u : ℝ) from
        fun y => by unfold hitI; rw [dif_pos hk]]
      have := σ.toL.sum_hitV_le β A u
      simp only [CShape.toL] at this
      refine this.trans ?_
      have hp : ∀ p ∈ σ.newE, 2 * (Fintype.card F : ℝ) ^ (3 - 1) +
          ((if (σ.vx p.1).2 = ∅ ∧ scst β (σ.vx p.1) = u then (Fintype.card F : ℝ) ^ 3
            else 0) +
           (if (σ.vx p.2).2 = ∅ ∧ scst β (σ.vx p.2) = u then (Fintype.card F : ℝ) ^ 3
            else 0)) ≤ 2 * ((Fintype.card F : ℝ) ^ 2 +
              (Fintype.card F : ℝ) ^ 3 * indI π tri ⟨k, hk⟩ (Sum.inl u)) := by
        intro p _
        have h1 := ite_base_le π tri ⟨k, hk⟩ σ (shI_mu _).1 p.1 u
        have h2 := ite_base_le π tri ⟨k, hk⟩ σ (shI_mu _).1 p.2 u
        show _ ≤ 2 * (_ + _ * (if ∃ j, π (tri ⟨k, hk⟩ j) = u then 1 else 0))
        rw [show (3 : ℕ) - 1 = 2 from rfl]
        linarith
      refine (sum_le_sum hp).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have : (0 : ℝ) ≤ 2 * ((Fintype.card F : ℝ) ^ 2 +
          (Fintype.card F : ℝ) ^ 3 * indI π tri ⟨k, hk⟩ (Sum.inl u)) := by
        have := indI_nonneg π tri ⟨k, hk⟩ (Sum.inl u); positivity
      nlinarith
    · simp_rw [show ∀ y, hitI π tri sg k h (Sum.inr (Sum.inl s)) y = (σ.toL.hitL β y s : ℝ) from
        fun y => by unfold hitI; rw [dif_pos hk]]
      have := σ.toL.sum_hitL_le β A s
      simp only [CShape.toL] at this
      refine this.trans ?_
      have hp : ∀ p ∈ σ.newE, (Fintype.card F : ℝ) ^ (3 - 1) +
          (if (sadd (σ.vx p.1) (σ.vx p.2)).2 = ∅ ∧
              scst β (sadd (σ.vx p.1) (σ.vx p.2)) = s then (Fintype.card F : ℝ) ^ 3
            else 0) ≤ 2 * ((Fintype.card F : ℝ) ^ 2 +
              (Fintype.card F : ℝ) ^ 3 * indI π tri ⟨k, hk⟩ (Sum.inr (Sum.inl s))) := by
        intro p hp
        have h1 : (if (sadd (σ.vx p.1) (σ.vx p.2)).2 = ∅ ∧
              scst β (sadd (σ.vx p.1) (σ.vx p.2)) = s then (Fintype.card F : ℝ) ^ 3
            else 0) ≤ (Fintype.card F : ℝ) ^ 3 * (if ∃ j, π (tri ⟨k, hk⟩ j) = s then 1 else 0) := by
          split_ifs with h1 h2
          · simp
          · exfalso
            obtain ⟨j, hj⟩ := (shI_mu (sg ⟨k, hk⟩)).2.1 p hp h1.1
            apply h2
            refine ⟨j, ?_⟩
            have := h1.2
            unfold scst at this
            rw [hj, sum_singleton] at this
            exact this
          · positivity
          · simp
        have hc0 : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ 3 * (if ∃ j, π (tri ⟨k, hk⟩ j) = s then 1 else 0) := by
          split_ifs <;> positivity
        show _ ≤ 2 * (_ + _ * (if ∃ j, π (tri ⟨k, hk⟩ j) = s then 1 else 0))
        rw [show (3 : ℕ) - 1 = 2 from rfl]
        have : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := by positivity
        linarith
      refine (sum_le_sum hp).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have : (0 : ℝ) ≤ 2 * ((Fintype.card F : ℝ) ^ 2 +
          (Fintype.card F : ℝ) ^ 3 * indI π tri ⟨k, hk⟩ (Sum.inr (Sum.inl s))) := by
        have := indI_nonneg π tri ⟨k, hk⟩ (Sum.inr (Sum.inl s)); positivity
      nlinarith
    · simp_rw [show ∀ y, hitI π tri sg k h (Sum.inr (Sum.inr v)) y = (σ.hitT β y v : ℝ) from
        fun y => by unfold hitI; rw [dif_pos hk]]
      have := σ.sum_hitT_le β (shI_mu _).2.2 A v
      have hO : (σ.nOct : ℝ) ≤ 4 := by exact_mod_cast shI_nOct_le _
      show _ ≤ 72 * (_ + _ * 0)
      rw [show (3 : ℕ) - 1 = 2 from rfl] at this
      have : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := by positivity
      nlinarith
  unfold qStep
  rw [div_le_iff₀ hA]
  have hrhs : 0 ≤ 144 / Nc * ((Fintype.card F : ℝ) ^ 2 +
      (Fintype.card F : ℝ) ^ 3 * indI π tri ⟨k, hk⟩ w) := by positivity
  calc 2 * ∑ y ∈ A, hitI π tri sg k h w y
      ≤ 2 * (72 * ((Fintype.card F : ℝ) ^ 2 +
          (Fintype.card F : ℝ) ^ 3 * indI π tri ⟨k, hk⟩ w)) := by linarith
    _ = 144 / Nc * ((Fintype.card F : ℝ) ^ 2 +
          (Fintype.card F : ℝ) ^ 3 * indI π tri ⟨k, hk⟩ w) * Nc := by
        field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcount hrhs

end Mu

end Comp

end KeevashRAC
