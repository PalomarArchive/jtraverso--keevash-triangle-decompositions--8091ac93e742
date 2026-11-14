/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.CompletionCore

/-!
# Keevash, Lemma 4.2: concentration for a single linear extension

* `cover_of_decomp`: the first bullet of Lemma 4.2 (a triangle decomposition `M` of `H` with
  `L_x + L_y = L_z` on every `xyz ∈ M`) implies that every edge `ab` of `H` lies in a triangle
  `abc` of `H` with `L_a + L_b + L_c = 0`;
* `extCount_eq_card`: then, under full column rank, `X_E(G*)` is the number of `y ∈ F^g` such that
  the values `L_v(y)` are the images of the vertices of a copy of `H` in `G`;
* `perm_tail_le` / `inj_tail_le`: for a uniformly random injection, the probability that the base
  is embedded and `|X_E(G*) - T| > (e + 1/10) c T` is at most
  `2 exp(-(c T / 20)² / (2 m (2 k |F|^{g-1})²))`.
-/

@[expose] public section

namespace Keevash.Completion

open Finset Equiv Pseudorandom.Keevash

variable {n m g a : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- From a triangle decomposition with `L_x + L_y = L_z` to zero-sum triangles on every edge. -/
theorem cover_of_decomp {H : SimpleGraph κ} {L : κ → (Fin g → F) → F} {M : Finset (Finset κ)}
    (hM : IsLinTriangleDecomp H L M) :
    ∀ a b, H.Adj a b → ∃ c, H.Adj a c ∧ H.Adj b c ∧ ∀ w, L a w + L b w + L c w = 0 := by
  intro a b hab
  obtain ⟨t, ⟨htM, hat, hbt⟩, -⟩ := hM.2 a b hab
  obtain ⟨x, y, z, rfl, hxy, hxz, hyz, hL⟩ := hM.1 t htM
  have hsum : ∀ w, L x w + L y w + L z w = 0 := fun w => by
    rw [← hL w]; exact add_self_eq_zero' _
  simp only [mem_insert, mem_singleton] at hat hbt
  rcases hat with rfl | rfl | rfl <;> rcases hbt with rfl | rfl | rfl
  · exact absurd hab (H.loopless.irrefl _)
  · exact ⟨z, hxz, hyz, hsum⟩
  · exact ⟨y, hxy, hyz.symm, fun w => by rw [← hsum w]; abel⟩
  · exact ⟨z, hyz, hxz, fun w => by rw [← hsum w]; abel⟩
  · exact absurd hab (H.loopless.irrefl _)
  · exact ⟨x, hxy.symm, hxz.symm, fun w => by rw [← hsum w]; abel⟩
  · exact ⟨y, hyz.symm, hxy, fun w => by rw [← hsum w]; abel⟩
  · exact ⟨x, hxz.symm, hxy.symm, fun w => by rw [← hsum w]; abel⟩
  · exact absurd hab (H.loopless.irrefl _)

variable [Fintype F] [DecidableEq F]

open Classical in
/-- **`X_E(G*)` as a count of vectors `y`.** -/
theorem extCount_eq_card (G : SimpleGraph (Fin n)) (H : SimpleGraph κ) (cst : κ → F)
    (S : κ → Finset (Fin g)) {π : Fin n → F} (hπ : Function.Injective π)
    (hS : HasFullColumnRank S)
    (htri : ∀ a b, H.Adj a b → ∃ c, H.Adj a c ∧ H.Adj b c ∧
      ∀ w, linForm cst S a w + linForm cst S b w + linForm cst S c w = 0) :
    extCount (templateGraph G π) π H (linForm cst S) =
      (univ.filter fun y : Fin g → F => ∃ φ : κ → Fin n, Function.Injective φ ∧
        (∀ a b, H.Adj a b → G.Adj (φ a) (φ b)) ∧ ∀ v, π (φ v) = linForm cst S v y).card := by
  have hG : ∀ φ : κ → Fin n, (∀ a b, H.Adj a b → G.Adj (φ a) (φ b)) →
      (∃ y, ∀ v, π (φ v) = linForm cst S v y) →
      ∀ a b, H.Adj a b → (templateGraph G π).Adj (φ a) (φ b) := by
    rintro φ hφ ⟨y, hy⟩ a b hab
    obtain ⟨c, hac, hbc, hsum⟩ := htri a b hab
    exact ⟨hφ a b hab, φ c, hφ a c hac, hφ b c hbc, by rw [hy a, hy b, hy c]; exact hsum y⟩
  unfold extCount
  refine card_bij (fun φ hφ => Classical.choose (mem_filter.1 hφ).2.2.2) ?_ ?_ ?_
  · intro φ hφ
    have h := (mem_filter.1 hφ).2
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨φ, h.1, fun a b hab => templateGraph_le G π (h.2.1 a b hab),
      Classical.choose_spec h.2.2⟩
  · intro φ hφ φ' hφ' hyy
    have h1 := Classical.choose_spec (mem_filter.1 hφ).2.2.2
    have h2 := Classical.choose_spec (mem_filter.1 hφ').2.2.2
    funext v
    apply hπ
    rw [h1 v, h2 v, hyy]
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    obtain ⟨φ, hinj, hadj, hval⟩ := hy
    have hmem : φ ∈ univ.filter (IsLEmbedding (templateGraph G π) π H (linForm cst S)) := by
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hinj, hG φ hadj ⟨y, hval⟩, y, hval⟩
    refine ⟨φ, hmem, ?_⟩
    have h1 := Classical.choose_spec (mem_filter.1 hmem).2.2.2
    exact linForm_injective hS fun v => by rw [← h1 v, hval v]

variable (e : Fin m ≃ {v : F // v ≠ 0}) (ι : Fin n ↪ Fin m)
  (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : SimpleGraph κ) [DecidableRel H.Adj]
  (cst : κ → F) (S : κ → Finset (Fin g))

lemma extCount_eq_Ycount (hS : HasFullColumnRank S)
    (htri : ∀ a b, H.Adj a b → ∃ c, H.Adj a c ∧ H.Adj b c ∧
      ∀ w, linForm cst S a w + linForm cst S b w + linForm cst S c w = 0) (ρ : Perm (Fin m)) :
    extCount (templateGraph G (piOf e ι ρ⁻¹)) (piOf e ι ρ⁻¹) H (linForm cst S) =
      Ycount e ι G H cst S ρ := by
  classical
  rw [extCount_eq_card G H cst S (piOf_injective e ι ρ⁻¹) hS htri, Ycount]
  congr 1
  ext y
  simp only [mem_filter, mem_univ, true_and]
  rfl

/-- `permProb` is invariant under `σ ↦ σ⁻¹`. -/
lemma permProb_inv (Q : Perm (Fin m) → Prop) : permProb (fun σ => Q σ⁻¹) = permProb Q := by
  classical
  unfold permProb
  congr 2
  refine card_bij (fun σ _ => σ⁻¹) (fun σ hσ => by simpa using hσ)
    (fun _ _ _ _ h => inv_injective h)
    (fun ρ hρ => ⟨ρ⁻¹, by simpa using hρ, inv_inv ρ⟩)

/-- **Concentration for one linear extension**, generic form: `Y_R` (the `y` realised by an
injective `φ` with `R φ`) on a class-invariant event `Bok` on which the extensions of the base
satisfy the bounds of `classMean_YcountR_near`. -/
theorem perm_tailR_le (R : (κ → Fin n) → Prop) (Bok : Perm (Fin m) → Prop)
    (hBcl : ∀ ρ ρ', ρ' ∈ permClass (basePos e cst (baseSet S)) ρ → (Bok ρ' ↔ Bok ρ))
    (hm : m + 1 = Fintype.card F) (hFa : Fintype.card F = 2 ^ a) (hn : 0 < n)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 100)
    (hd0 : 0 < density G) (hdist : DistinctForms cst S)
    (hg : 1 ≤ g) (hS : HasFullColumnRank S)
    (hEc : (newEdges H (baseSet S) : ℝ) ^ 2 * c ≤ 1 / 100)
    (hkP : 1000 * ((Fintype.card κ : ℝ) + 1) ^ 2 ≤ c * 2 ^ a)
    (hext : ∀ ρ, Bok ρ → ∃ φ₀ : κ → Fin n,
      (∀ v ∈ baseSet S, piOf e ι ρ⁻¹ (φ₀ v) = cst v) ∧
      (1 - newEdges H (baseSet S) * c - c / 100) * (density G ^ newEdges H (baseSet S) *
        (n : ℝ) ^ (Fintype.card κ - (baseSet S).card)) ≤ (extSetR R S φ₀).card ∧
      ((extSetR R S φ₀).card : ℝ) ≤ Real.exp (newEdges H (baseSet S) * c) *
        (density G ^ newEdges H (baseSet S) * (n : ℝ) ^ (Fintype.card κ - (baseSet S).card))) :
    permProb (fun ρ => Bok ρ ∧
      (newEdges H (baseSet S) + 1 / 10) * c *
          (density G ^ newEdges H (baseSet S) * ((n : ℝ) / 2 ^ a) ^ (Fintype.card κ -
            (baseSet S).card) * ((2 : ℝ) ^ a) ^ g) <
        |(YcountR e ι R cst S ρ : ℝ) -
          density G ^ newEdges H (baseSet S) * ((n : ℝ) / 2 ^ a) ^ (Fintype.card κ -
            (baseSet S).card) * ((2 : ℝ) ^ a) ^ g|) ≤
      2 * Real.exp (-((c * (density G ^ newEdges H (baseSet S) * ((n : ℝ) / 2 ^ a) ^
          (Fintype.card κ - (baseSet S).card) * ((2 : ℝ) ^ a) ^ g) / 20) ^ 2 /
        (2 * m * (2 * Fintype.card κ * Fintype.card F ^ (g - 1) : ℝ) ^ 2))) := by
  classical
  set B := baseSet S
  set E := newEdges H B
  set T := density G ^ E * ((n : ℝ) / 2 ^ a) ^ (Fintype.card κ - B.card) * ((2 : ℝ) ^ a) ^ g
    with hT
  set A := basePos e cst B
  set b : ℝ := 2 * Fintype.card κ * Fintype.card F ^ (g - 1) with hb
  have hk1 : 1 ≤ Fintype.card κ := le_trans hg (le_card_of_fullRank hS)
  have hF0 : 0 < Fintype.card F := Fintype.card_pos_iff.2 ⟨0⟩
  have hb0 : 0 < b := by
    rw [hb]
    have : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hk1
    positivity
  have hT0 : 0 < T := by rw [hT]; positivity
  set f : Perm (Fin m) → ℝ := fun ρ =>
    if Bok ρ then (YcountR e ι R cst S ρ : ℝ) else T with hf
  -- Lipschitz
  have hfL : ∀ (ρ : Perm (Fin m)) (i j : Fin m), i ∉ A → j ∉ A →
      |f (ρ * swap i j) - f ρ| ≤ b := by
    intro ρ i j hi hj
    have hcl : ρ * swap i j ∈ permClass A ρ := by
      rw [mem_permClass]
      intro x hx
      have hxi : x ≠ i := fun h => hi (h ▸ hx)
      have hxj : x ≠ j := fun h => hj (h ▸ hx)
      simp [swap_apply_of_ne_of_ne hxi hxj]
    have hiff := hBcl ρ _ hcl
    simp only [hf]
    by_cases hbase : Bok ρ
    · rw [if_pos (hiff.2 hbase), if_pos hbase]
      exact YcountR_lipschitz e ι R cst S ρ hi hj
    · rw [if_neg (fun h => hbase (hiff.1 h)), if_neg hbase, sub_self, abs_zero]
      exact hb0.le
  -- class means
  have hfmean : ∀ ρ, |classMean A f ρ - T| ≤ (E + 1 / 20) * c * T := by
    intro ρ
    by_cases hbase : Bok ρ
    · have heq : classMean A f ρ =
          classMean A (fun ρ' => (YcountR e ι R cst S ρ' : ℝ)) ρ := by
        unfold classMean
        congr 1
        refine sum_congr rfl fun ρ' hρ' => ?_
        simp only [hf]
        rw [if_pos ((hBcl ρ ρ' hρ').2 hbase)]
      rw [heq]
      exact classMean_YcountR_near e ι G H cst S R hm hFa hc0.le hc1 hdist hg hEc hkP ρ
        (hext ρ hbase)
    · have heq : classMean A f ρ = T := by
        unfold classMean
        have : ∑ ρ' ∈ permClass A ρ, f ρ' = ∑ _ρ' ∈ permClass A ρ, T := by
          refine sum_congr rfl fun ρ' hρ' => ?_
          simp only [hf]
          rw [if_neg (fun h => hbase ((hBcl ρ ρ' hρ').1 h))]
        rw [this, sum_const, card_permClass, nsmul_eq_mul]
        have : ((Fintype.card (Fin m) - A.card).factorial : ℝ) ≠ 0 := by positivity
        field_simp
      rw [heq, sub_self, abs_zero]
      positivity
  have ht : 0 < c * T / 20 := by positivity
  have htail := card_tail_le_of_classMean A f hb0 hfL hfmean ht
  rw [Fintype.card_fin] at htail
  unfold permProb
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [div_le_iff₀ hfac]
  refine le_trans ?_ (htail.trans_eq (by ring))
  have hsub : univ.filter (fun ρ => Bok ρ ∧
      (E + 1 / 10) * c * T < |(YcountR e ι R cst S ρ : ℝ) - T|) ⊆
      univ.filter (fun ρ => (E + 1 / 20) * c * T + c * T / 20 < |f ρ - T|) := by
    intro ρ hρ
    simp only [mem_filter, mem_univ, true_and] at hρ ⊢
    obtain ⟨hbase, hlt⟩ := hρ
    simp only [hf, if_pos hbase]
    linarith
  exact_mod_cast card_le_card hsub

/-- **Concentration for one linear extension** (permutation form). -/
theorem perm_tail_le (hm : m + 1 = Fintype.card F) (hFa : Fintype.card F = 2 ^ a)
    (hn : 0 < n) {c : ℝ} (htyp : IsCHTypical G c 16) (hc0 : 0 < c) (hc1 : c ≤ 1 / 100)
    (hd0 : 0 < density G) (hdist : DistinctForms cst S) (hdeg : IsDegenerateExt H (baseSet S) 16)
    (hg : 1 ≤ g) (hS : HasFullColumnRank S)
    (htri : ∀ a b, H.Adj a b → ∃ c, H.Adj a c ∧ H.Adj b c ∧
      ∀ w, linForm cst S a w + linForm cst S b w + linForm cst S c w = 0)
    (hEc : (newEdges H (baseSet S) : ℝ) ^ 2 * c ≤ 1 / 100)
    (hkn : 100 * ((Fintype.card κ : ℝ) + 1) ^ 2 ≤ c * density G ^ 16 * n)
    (hkP : 1000 * ((Fintype.card κ : ℝ) + 1) ^ 2 ≤ c * 2 ^ a) :
    permProb (fun ρ => BaseEmbedded G (piOf e ι ρ⁻¹) H cst (baseSet S) ∧
      (newEdges H (baseSet S) + 1 / 10) * c *
          (density G ^ newEdges H (baseSet S) * ((n : ℝ) / 2 ^ a) ^ (Fintype.card κ -
            (baseSet S).card) * ((2 : ℝ) ^ a) ^ g) <
        |(extCount (templateGraph G (piOf e ι ρ⁻¹)) (piOf e ι ρ⁻¹) H (linForm cst S) : ℝ) -
          density G ^ newEdges H (baseSet S) * ((n : ℝ) / 2 ^ a) ^ (Fintype.card κ -
            (baseSet S).card) * ((2 : ℝ) ^ a) ^ g|) ≤
      2 * Real.exp (-((c * (density G ^ newEdges H (baseSet S) * ((n : ℝ) / 2 ^ a) ^
          (Fintype.card κ - (baseSet S).card) * ((2 : ℝ) ^ a) ^ g) / 20) ^ 2 /
        (2 * m * (2 * Fintype.card κ * Fintype.card F ^ (g - 1) : ℝ) ^ 2))) := by
  classical
  refine le_trans (permProb_mono fun ρ hρ => ⟨hρ.1, ?_⟩)
    (perm_tailR_le e ι G H cst S (adjR G H) (fun ρ => BaseEmbedded G (piOf e ι ρ⁻¹) H cst (baseSet S))
      (fun ρ ρ' h => baseEmbedded_class e ι G H cst S h) hm hFa hn hc0 hc1 hd0 hdist hg hS hEc hkP
      (fun ρ hb => extBounds_of_baseEmbedded e ι G H cst S hn htyp hc0.le hc1 hd0 hdist hdeg hkn ρ
        hb))
  have h2 := hρ.2
  rw [extCount_eq_Ycount e ι G H cst S hS htri ρ] at h2
  exact h2

end Keevash.Completion
