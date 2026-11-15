/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.CompletionAsymp
public import KeevashRAC.CT.ExtGood

/-!
# Lemma 4.2 for good configurations: the tail bound for one linear extension

Without `(c, 16)`-typicality we only count the `L`-embeddings of `H` in `G*` whose vertex set is
good relative to the image of the base (`GoodRel`), and we condition on the base vertices spanning
a copy of `H[B]` such that the base neighbours of every new vertex form a good set (`BaseGood`).

* `extCountG`: the number of such embeddings; `extCountG_eq_YcountR` identifies it with `Y_R` for
  `R = goodR` (`φ` maps `H` into `G` and its image is good relative to the base).
* `extBoundsG_of_baseGood`: the extensions of a good base number `(1 ± e c ± c/100) d^e n^{k'}`
  (`card_extGood_bounds`), given the bad-extension bound `η`.
* `perm_tailG_le`: the concentration bound of `perm_tail_le` for `extCountG` on `BaseGood`.
-/

@[expose] public section

namespace KeevashRAC.CT

open Finset Equiv Pseudorandom.Keevash Keevash Keevash.Completion

variable {n m g a : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F]
  [DecidableEq F]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `φ` maps `H` into `G` and its image is good relative to the image of the base `B`. -/
abbrev goodR (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ) (H : SimpleGraph κ)
    (B : Finset κ) (φ : κ → Fin n) : Prop :=
  adjR G H φ ∧ GoodRel G c (B.image φ) (univ.image φ)

/-- The base is embedded, and for every new vertex `v` the image of its base neighbours is
`c`-good. -/
def BaseGood (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ) (π : Fin n → F)
    (H : SimpleGraph κ) [DecidableRel H.Adj] (cst : κ → F) (B : Finset κ) : Prop :=
  ∃ φ₀ : κ → Fin n, (∀ v ∈ B, π (φ₀ v) = cst v) ∧
    (∀ a ∈ B, ∀ b ∈ B, H.Adj a b → G.Adj (φ₀ a) (φ₀ b)) ∧
    ∀ v ∉ B, GoodSet G c ((B.filter (fun u => H.Adj u v)).image φ₀)

open Classical in
/-- The number of `L`-embeddings of `H` in `Gs` whose image is good in `G` relative to the image
of `B`. -/
noncomputable def extCountG (G Gs : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ)
    (π : Fin n → F) (H : SimpleGraph κ) (L : κ → (Fin g → F) → F) (B : Finset κ) : ℕ :=
  (univ.filter fun φ => IsLEmbedding Gs π H L φ ∧ GoodRel G c (B.image φ) (univ.image φ)).card

theorem extCountG_le_extCount (G Gs : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ)
    (π : Fin n → F) (H : SimpleGraph κ) (L : κ → (Fin g → F) → F) (B : Finset κ) :
    extCountG G Gs c π H L B ≤ extCount Gs π H L := by
  classical
  unfold extCountG extCount
  exact card_le_card fun φ hφ => by simp only [mem_filter, mem_univ, true_and] at hφ ⊢; exact hφ.1

open Classical in
theorem extCountG_eq_card (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ)
    (H : SimpleGraph κ) (cst : κ → F)
    (S : κ → Finset (Fin g)) {π : Fin n → F} (hπ : Function.Injective π)
    (hS : HasFullColumnRank S)
    (htri : ∀ a b, H.Adj a b → ∃ c, H.Adj a c ∧ H.Adj b c ∧
      ∀ w, linForm cst S a w + linForm cst S b w + linForm cst S c w = 0) :
    extCountG G (templateGraph G π) c π H (linForm cst S) (baseSet S) =
      (univ.filter fun y : Fin g → F => ∃ φ : κ → Fin n, Function.Injective φ ∧
        goodR G c H (baseSet S) φ ∧ ∀ v, π (φ v) = linForm cst S v y).card := by
  classical
  have hG : ∀ φ : κ → Fin n, (∀ a b, H.Adj a b → G.Adj (φ a) (φ b)) →
      (∃ y, ∀ v, π (φ v) = linForm cst S v y) →
      ∀ a b, H.Adj a b → (templateGraph G π).Adj (φ a) (φ b) := by
    rintro φ hφ ⟨y, hy⟩ a b hab
    obtain ⟨c, hac, hbc, hsum⟩ := htri a b hab
    exact ⟨hφ a b hab, φ c, hφ a c hac, hφ b c hbc, by rw [hy a, hy b, hy c]; exact hsum y⟩
  unfold extCountG
  refine card_bij (fun φ hφ => Classical.choose (mem_filter.1 hφ).2.1.2.2) ?_ ?_ ?_
  · intro φ hφ
    have h := (mem_filter.1 hφ).2
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨φ, h.1.1, ⟨fun a b hab => templateGraph_le G π (h.1.2.1 a b hab), h.2⟩,
      Classical.choose_spec h.1.2.2⟩
  · intro φ hφ φ' hφ' hyy
    have h1 := Classical.choose_spec (mem_filter.1 hφ).2.1.2.2
    have h2 := Classical.choose_spec (mem_filter.1 hφ').2.1.2.2
    funext v
    apply hπ
    rw [h1 v, h2 v, hyy]
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    obtain ⟨φ, hinj, ⟨hadj, hgood⟩, hval⟩ := hy
    have hmem : φ ∈ univ.filter (fun φ => IsLEmbedding (templateGraph G π) π H (linForm cst S) φ ∧
        GoodRel G c ((baseSet S).image φ) (univ.image φ)) := by
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨⟨hinj, hG φ hadj ⟨y, hval⟩, y, hval⟩, hgood⟩
    refine ⟨φ, hmem, ?_⟩
    have h1 := Classical.choose_spec (mem_filter.1 hmem).2.1.2.2
    exact linForm_injective hS fun v => by rw [← h1 v, hval v]

variable (e : Fin m ≃ {v : F // v ≠ 0}) (ι : Fin n ↪ Fin m)
  (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : SimpleGraph κ) [DecidableRel H.Adj]
  (cst : κ → F) (S : κ → Finset (Fin g))

theorem extCountG_eq_YcountR (c : ℝ) (hS : HasFullColumnRank S)
    (htri : ∀ a b, H.Adj a b → ∃ c, H.Adj a c ∧ H.Adj b c ∧
      ∀ w, linForm cst S a w + linForm cst S b w + linForm cst S c w = 0) (ρ : Perm (Fin m)) :
    extCountG G (templateGraph G (piOf e ι ρ⁻¹)) c (piOf e ι ρ⁻¹) H (linForm cst S) (baseSet S) =
      YcountR e ι (goodR G c H (baseSet S)) cst S ρ := by
  classical
  rw [extCountG_eq_card G c H cst S (piOf_injective e ι ρ⁻¹) hS htri, YcountR]
  congr 1
  ext y
  simp only [mem_filter, mem_univ, true_and]
  rfl

/-- `BaseGood` only depends on the base positions. -/
lemma baseGood_class (c : ℝ) {ρ ρ' : Perm (Fin m)}
    (h : ρ' ∈ permClass (basePos e cst (baseSet S)) ρ) :
    BaseGood G c (piOf e ι ρ'⁻¹) H cst (baseSet S) ↔
      BaseGood G c (piOf e ι ρ⁻¹) H cst (baseSet S) := by
  rw [mem_permClass] at h
  have key : ∀ (σ τ : Perm (Fin m)), (∀ j ∈ basePos e cst (baseSet S), σ j = τ j) →
      BaseGood G c (piOf e ι τ⁻¹) H cst (baseSet S) →
        BaseGood G c (piOf e ι σ⁻¹) H cst (baseSet S) := by
    rintro σ τ hστ ⟨φ₀, h1, h2, h3⟩
    refine ⟨φ₀, fun v hv => ?_, h2, h3⟩
    obtain ⟨j, hj, hτ⟩ := (piOf_inv_eq_iff e ι τ (φ₀ v) (cst v)).1 (h1 v hv)
    refine (piOf_inv_eq_iff e ι σ (φ₀ v) (cst v)).2 ⟨j, hj, ?_⟩
    rw [hστ j (by simp [basePos, hj]; exact ⟨v, hv, rfl⟩), hτ]
  exact ⟨key ρ ρ' fun j hj => (h j hj).symm, key ρ' ρ h⟩

/-- The extensions of a good base number `(1 ± e c ± c/100) d^e n^{k'}`. -/
theorem extBoundsG_of_baseGood (hn : 0 < n) {c η : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 100)
    (hd0 : 0 < density G) (hdist : DistinctForms cst S)
    (hdeg : IsDegenerateExt H (baseSet S) 16) (hη : 0 ≤ η)
    (hbad : ∀ T : Finset (Fin n), GoodSet G c T → T.card ≤ 15 →
      ((univ.filter fun x => ¬ GoodSet G c (insert x T)).card : ℝ) ≤ η)
    (hkn : 100 * ((Fintype.card κ : ℝ) + 1) *
      ((Fintype.card κ : ℝ) + 16 * ((Fintype.card κ : ℝ) + 1) ^ 15 * η) ≤
        c * density G ^ 16 * n)
    (ρ : Perm (Fin m)) (hbase : BaseGood G c (piOf e ι ρ⁻¹) H cst (baseSet S)) :
    ∃ φ₀ : κ → Fin n, (∀ v ∈ baseSet S, piOf e ι ρ⁻¹ (φ₀ v) = cst v) ∧
      (1 - newEdges H (baseSet S) * c - c / 100) * (density G ^ newEdges H (baseSet S) *
        (n : ℝ) ^ (Fintype.card κ - (baseSet S).card)) ≤ (extSetR (goodR G c H (baseSet S)) S φ₀).card ∧
      ((extSetR (goodR G c H (baseSet S)) S φ₀).card : ℝ) ≤ Real.exp (newEdges H (baseSet S) * c) *
        (density G ^ newEdges H (baseSet S) * (n : ℝ) ^ (Fintype.card κ - (baseSet S).card)) := by
  classical
  obtain ⟨φ₀, hφ₀, hadj, hbn⟩ := hbase
  set B := baseSet S with hBdef
  set k := Fintype.card κ with hk
  set k' := k - B.card with hk'
  set E := newEdges H B with hE
  set d := density G with hd
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hinj : Set.InjOn φ₀ B := by
    intro u hu v hv huv
    have hu' : S u = ∅ := by simpa [hBdef, baseSet] using hu
    have hv' : S v = ∅ := by simpa [hBdef, baseSet] using hv
    have : cst u = cst v := by rw [← hφ₀ u hu, ← hφ₀ v hv, huv]
    exact hdist (Prod.ext this (show S u = S v by rw [hu', hv']))
  set δ : ℝ := c / (100 * ((k : ℝ) + 1)) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hkδ : (k : ℝ) + 16 * ((k : ℝ) + 1) ^ 15 * η ≤ δ * d ^ 16 * n := by
    rw [hδ, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hcδ : 16 * c + δ ≤ 1 := by
    have : δ ≤ c := by
      rw [hδ, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hN := card_extGood_bounds G c H B φ₀ hc0 hδ0 hη hbad hd0 hkδ hcδ hinj hadj hbn hdeg hn
  have hext : extSetR (goodR G c H B) S φ₀ = univ.filter (fun φ : κ → Fin n =>
      (∀ v ∈ B, φ v = φ₀ v) ∧ Function.Injective φ ∧ (∀ a b, H.Adj a b → G.Adj (φ a) (φ b)) ∧
        GoodRel G c (B.image φ₀) (univ.image φ)) := by
    ext φ
    simp only [extSetR, goodR, adjR, mem_filter, mem_univ, true_and, hBdef]
    constructor
    · rintro ⟨hB', hi, ha, hg⟩
      refine ⟨hB', hi, ha, ?_⟩
      rwa [image_congr (fun v hv => hB' v hv)] at hg
    · rintro ⟨hB', hi, ha, hg⟩
      refine ⟨hB', hi, ha, ?_⟩
      rwa [image_congr (fun v hv => hB' v hv)]
  rw [← hext] at hN
  obtain ⟨hNlo, hNhi⟩ := hN
  have hk'δ : (k' : ℝ) * δ ≤ c / 100 := by
    have : (k' : ℝ) ≤ k + 1 := by
      have : k' ≤ k := Nat.sub_le _ _
      have : (k' : ℝ) ≤ k := by exact_mod_cast this
      linarith
    have hδk : ((k : ℝ) + 1) * δ = c / 100 := by
      rw [hδ]; field_simp
    calc (k' : ℝ) * δ ≤ ((k : ℝ) + 1) * δ := mul_le_mul_of_nonneg_right this hδ0
      _ = c / 100 := hδk
  have hX0 : 0 ≤ d ^ E * (n : ℝ) ^ k' := by positivity
  refine ⟨φ₀, hφ₀, ?_, hNhi⟩
  refine le_trans ?_ hNlo
  exact mul_le_mul_of_nonneg_right (by linarith) hX0

/-- **Concentration for one linear extension, good configurations** (permutation form). -/
theorem perm_tailG_le (hm : m + 1 = Fintype.card F) (hFa : Fintype.card F = 2 ^ a)
    (hn : 0 < n) {c η : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 100)
    (hd0 : 0 < density G) (hdist : DistinctForms cst S) (hdeg : IsDegenerateExt H (baseSet S) 16)
    (hg : 1 ≤ g) (hS : HasFullColumnRank S)
    (htri : ∀ a b, H.Adj a b → ∃ c, H.Adj a c ∧ H.Adj b c ∧
      ∀ w, linForm cst S a w + linForm cst S b w + linForm cst S c w = 0)
    (hEc : (newEdges H (baseSet S) : ℝ) ^ 2 * c ≤ 1 / 100) (hη : 0 ≤ η)
    (hbad : ∀ T : Finset (Fin n), GoodSet G c T → T.card ≤ 15 →
      ((univ.filter fun x => ¬ GoodSet G c (insert x T)).card : ℝ) ≤ η)
    (hkn : 100 * ((Fintype.card κ : ℝ) + 1) *
      ((Fintype.card κ : ℝ) + 16 * ((Fintype.card κ : ℝ) + 1) ^ 15 * η) ≤
        c * density G ^ 16 * n)
    (hkP : 1000 * ((Fintype.card κ : ℝ) + 1) ^ 2 ≤ c * 2 ^ a) :
    permProb (fun ρ => BaseGood G c (piOf e ι ρ⁻¹) H cst (baseSet S) ∧
      (newEdges H (baseSet S) + 1 / 10) * c *
          (density G ^ newEdges H (baseSet S) * ((n : ℝ) / 2 ^ a) ^ (Fintype.card κ -
            (baseSet S).card) * ((2 : ℝ) ^ a) ^ g) <
        |(extCountG G (templateGraph G (piOf e ι ρ⁻¹)) c (piOf e ι ρ⁻¹) H (linForm cst S) (baseSet S) :
          ℝ) -
          density G ^ newEdges H (baseSet S) * ((n : ℝ) / 2 ^ a) ^ (Fintype.card κ -
            (baseSet S).card) * ((2 : ℝ) ^ a) ^ g|) ≤
      2 * Real.exp (-((c * (density G ^ newEdges H (baseSet S) * ((n : ℝ) / 2 ^ a) ^
          (Fintype.card κ - (baseSet S).card) * ((2 : ℝ) ^ a) ^ g) / 20) ^ 2 /
        (2 * m * (2 * Fintype.card κ * Fintype.card F ^ (g - 1) : ℝ) ^ 2))) := by
  classical
  refine le_trans (permProb_mono fun ρ hρ => ⟨hρ.1, ?_⟩)
    (perm_tailR_le e ι G H cst S (goodR G c H (baseSet S))
      (fun ρ => BaseGood G c (piOf e ι ρ⁻¹) H cst (baseSet S))
      (fun ρ ρ' h => baseGood_class e ι G H cst S c h) hm hFa hn hc0 hc1 hd0 hdist hg hS hEc hkP
      (fun ρ hb => extBoundsG_of_baseGood e ι G H cst S hn hc0.le hc1 hd0 hdist hdeg hη hbad hkn ρ
        hb))
  have h2 := hρ.2
  rw [extCountG_eq_YcountR e ι G H cst S c hS htri ρ] at h2
  exact h2

/-- `perm_tailG_le` for the injection `π_σ = piOf e ι σ`. -/
theorem perm_tailG_le' (hm : m + 1 = Fintype.card F) (hFa : Fintype.card F = 2 ^ a)
    (hn : 0 < n) {c η : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 100)
    (hd0 : 0 < density G) (hdist : DistinctForms cst S) (hdeg : IsDegenerateExt H (baseSet S) 16)
    (hg : 1 ≤ g) (hS : HasFullColumnRank S)
    (htri : ∀ a b, H.Adj a b → ∃ c, H.Adj a c ∧ H.Adj b c ∧
      ∀ w, linForm cst S a w + linForm cst S b w + linForm cst S c w = 0)
    (hEc : (newEdges H (baseSet S) : ℝ) ^ 2 * c ≤ 1 / 100) (hη : 0 ≤ η)
    (hbad : ∀ T : Finset (Fin n), GoodSet G c T → T.card ≤ 15 →
      ((univ.filter fun x => ¬ GoodSet G c (insert x T)).card : ℝ) ≤ η)
    (hkn : 100 * ((Fintype.card κ : ℝ) + 1) *
      ((Fintype.card κ : ℝ) + 16 * ((Fintype.card κ : ℝ) + 1) ^ 15 * η) ≤
        c * density G ^ 16 * n)
    (hkP : 1000 * ((Fintype.card κ : ℝ) + 1) ^ 2 ≤ c * 2 ^ a) :
    permProb (fun σ => BaseGood G c (piOf e ι σ) H cst (baseSet S) ∧
      (newEdges H (baseSet S) + 1 / 10) * c *
          (density G ^ newEdges H (baseSet S) * ((n : ℝ) / 2 ^ a) ^ (Fintype.card κ -
            (baseSet S).card) * ((2 : ℝ) ^ a) ^ g) <
        |(extCountG G (templateGraph G (piOf e ι σ)) c (piOf e ι σ) H (linForm cst S) (baseSet S) :
          ℝ) -
          density G ^ newEdges H (baseSet S) * ((n : ℝ) / 2 ^ a) ^ (Fintype.card κ -
            (baseSet S).card) * ((2 : ℝ) ^ a) ^ g|) ≤
      2 * Real.exp (-((c * (density G ^ newEdges H (baseSet S) * ((n : ℝ) / 2 ^ a) ^
          (Fintype.card κ - (baseSet S).card) * ((2 : ℝ) ^ a) ^ g) / 20) ^ 2 /
        (2 * m * (2 * Fintype.card κ * Fintype.card F ^ (g - 1) : ℝ) ^ 2))) := by
  have h := perm_tailG_le e ι G H cst S hm hFa hn hc0 hc1 hd0 hdist hdeg hg hS htri hEc hη hbad
    hkn hkP
  rw [← permProb_inv] at h
  simpa only [inv_inv] using h

end KeevashRAC.CT
