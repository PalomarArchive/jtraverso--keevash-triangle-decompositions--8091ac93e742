/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.CompletionLinear

/-!
# Keevash, §4.1: the shuffle as a linear extension

The shuffles `S_{xt}` with `tᵢ + xᵢ = zᵢ` are the `L`-embeddings of a fixed linear extension
`E_z = (L, K_{8,8,8})` with `g = 2` variables `y = (t₁, t₂)`:

* the vertex set is `shufκ = Fin 3 × 𝔽₂³`: the vertex `(i, b)` is the vertex of the `i`-th part
  of `K_{8,8,8}` labelled `b` (the labelling `ℓ` of the paper);
* `shufH` is the complete tripartite graph `K_{8,8,8}` with parts `{i} × 𝔽₂³`;
* the form of `(i, b)` is `tᵢ + b · x` with `xⱼ = zⱼ + tⱼ`, `t₃ = t₁ + t₂`, i.e.
  `L_{(i,b)}(y) = ∑ⱼ bⱼ zⱼ + α_{i,b} y₁ + β_{i,b} y₂` (`linForm_shuf`, `linForm_shuf_eq_shufVal`)
  with constant `shufCst z (i, b) = ∑ⱼ bⱼ zⱼ` and `shufS (i, b) = {l : coefficient of y_l is 1}`.

Its base (`S_v = ∅`) consists of the `6` vertices `(i, eᵢ)`, `(i, e_{i+1} + e_{i+2})`, with
constants `zᵢ`, `z_{i+1} + z_{i+2}`: the associated octahedron.  It has `|H| = 192` edges,
`|H \ H[F]| = 180` new edges and `24 - 6 = 18` new vertices; it is `16`-degenerate, its incidence
matrix has full column rank `2`, and every edge lies in a triangle `(i, b), (j, b'), (k, b + b')`
whose forms sum to zero.  Its forms are distinct as soon as `z₁, z₂, z₃` are linearly independent
(`ZIndep`), which holds for octahedral triangles.
-/

@[expose] public section

namespace Keevash.Completion

open Finset

/-- The vertex set `[3] × 𝔽₂³` of `K_{8,8,8}` (part, label). -/
abbrev shufκ := Fin 3 × (Fin 3 → ZMod 2)

/-- The complete tripartite graph `K_{8,8,8}` with parts `{i} × 𝔽₂³`. -/
def shufH : SimpleGraph shufκ where
  Adj p q := p.1 ≠ q.1
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

instance : DecidableRel shufH.Adj := fun p q => inferInstanceAs (Decidable (p.1 ≠ q.1))

/-- The coefficient of `y_l` (`y₀ = t₁`, `y₁ = t₂`) in `tᵢ + b · (z + t)`. -/
def shufCoef (l : Fin 2) (v : shufκ) : ZMod 2 :=
  if l = 0 then (if v.1 = 1 then 0 else 1) + v.2 0 + v.2 2
  else (if v.1 = 0 then 0 else 1) + v.2 1 + v.2 2

/-- `S_{(i,b)}`: the variables occurring in the form of `(i, b)`. -/
def shufS (v : shufκ) : Finset (Fin 2) := univ.filter (fun l => shufCoef l v = 1)

variable {F : Type*} [AddCommGroup F] [Module (ZMod 2) F]

/-- The constant `∑ⱼ bⱼ zⱼ` of the form of `(i, b)`. -/
def shufCst (z : Fin 3 → F) (v : shufκ) : F := ∑ j, v.2 j • z j

/-- `z₁, z₂, z₃` are linearly independent over `𝔽₂`. -/
def ZIndep (z : Fin 3 → F) : Prop := ∀ c : Fin 3 → ZMod 2, ∑ j, c j • z j = 0 → c = 0

lemma ite_eq_one_smul (c : ZMod 2) (y : F) : (if c = 1 then y else 0) = c • y := by
  obtain rfl | rfl : c = 0 ∨ c = 1 := by revert c; decide
  · rw [ite_eq_right_iff.2 (fun h => absurd h (by decide)), zero_smul]
  · rw [ite_eq_left_iff.2 (fun h => absurd rfl h), one_smul]

lemma sum_shufS (v : shufκ) (y : Fin 2 → F) :
    ∑ l ∈ shufS v, y l = shufCoef 0 v • y 0 + shufCoef 1 v • y 1 := by
  rw [shufS, sum_filter, Fin.sum_univ_two, ite_eq_one_smul, ite_eq_one_smul]

lemma linForm_shuf (z : Fin 3 → F) (v : shufκ) (y : Fin 2 → F) :
    linForm (shufCst z) shufS v y = shufCst z v + (shufCoef 0 v • y 0 + shufCoef 1 v • y 1) := by
  rw [linForm, sum_shufS]

/-! ### Finite facts about the extension -/

lemma mem_baseSet_shufS (v : shufκ) :
    v ∈ baseSet shufS ↔ shufCoef 0 v = 0 ∧ shufCoef 1 v = 0 := by
  have h01 : ∀ c : ZMod 2, c ≠ 1 ↔ c = 0 := by decide
  simp only [baseSet, shufS, mem_filter, mem_univ, true_and, filter_eq_empty_iff,
    Fin.forall_fin_two, h01, forall_const]

lemma baseSet_shufS_eq : baseSet shufS = univ.filter
    (fun v : shufκ => shufCoef 0 v = 0 ∧ shufCoef 1 v = 0) := by
  ext v; rw [mem_baseSet_shufS]; simp

set_option maxRecDepth 100000 in
lemma card_baseSet_shufS : (baseSet shufS).card = 6 := by
  rw [baseSet_shufS_eq]; decide

lemma card_shufκ : Fintype.card shufκ = 24 := by
  simp [Fintype.card_prod, ZMod.card]

set_option maxRecDepth 100000 in
lemma numEdges_shufH : numEdges shufH = 192 := by
  classical
  unfold numEdges
  convert (by decide : shufH.edgeFinset.card = 192)

set_option maxRecDepth 100000 in
lemma newEdges_shufH : newEdges shufH (baseSet shufS) = 180 := by
  classical
  unfold newEdges
  rw [baseSet_shufS_eq]
  convert (by decide : (shufH.edgeFinset.filter (fun s => ¬ ∀ v ∈ s,
    v ∈ univ.filter (fun v : shufκ => shufCoef 0 v = 0 ∧ shufCoef 1 v = 0))).card = 180)

set_option maxRecDepth 100000 in
lemma card_other_parts (v : shufκ) : (univ.filter (fun u : shufκ => u.1 ≠ v.1)).card = 16 := by
  revert v; decide

lemma shufH_degenerate : IsDegenerateExt shufH (baseSet shufS) 16 := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : shufκ → ℕ, Function.Injective r :=
    ⟨fun v => (Fintype.equivFin shufκ v : ℕ), Fin.val_injective.comp (Fintype.equivFin _).injective⟩
  refine ⟨r, hr, fun v _ => ?_⟩
  refine le_trans (card_le_card fun u hu => ?_) (card_other_parts v).le
  simp only [mem_filter, mem_univ, true_and] at hu ⊢
  exact hu.1

set_option maxRecDepth 100000 in
lemma shufS_fullRank : HasFullColumnRank shufS := by
  intro lam h
  have h0 := congrFun h (0, 0)
  have h1 := congrFun h (1, 0)
  rw [incidence_mulVec, show shufS (0, 0) = {0} by decide, sum_singleton] at h0
  rw [incidence_mulVec, show shufS (1, 0) = {1} by decide, sum_singleton] at h1
  funext l; fin_cases l
  · exact h0
  · exact h1

/-- The third part: `shufThird i j ∉ {i, j}` for `i ≠ j`. -/
def shufThird (i j : Fin 3) : Fin 3 := -(i + j)

set_option maxRecDepth 100000 in
lemma shufCoef_triangle : ∀ (l : Fin 2) (a b : shufκ), a.1 ≠ b.1 →
    shufThird a.1 b.1 ≠ a.1 ∧ shufThird a.1 b.1 ≠ b.1 ∧
      shufCoef l a + shufCoef l b + shufCoef l (shufThird a.1 b.1, a.2 + b.2) = 0 := by
  decide

lemma shufCst_add (z : Fin 3 → F) (i : Fin 3) (a b : Fin 3 → ZMod 2) :
    shufCst z (i, a + b) = shufCst z (i, a) + shufCst z (i, b) := by
  simp only [shufCst, Pi.add_apply, add_smul, sum_add_distrib]

/-- Every edge of `K_{8,8,8}` lies in a triangle `(i, b), (j, b'), (k, b + b')` whose forms sum to
zero. -/
lemma shuf_tri (z : Fin 3 → F) : ∀ a b, shufH.Adj a b → ∃ c, shufH.Adj a c ∧ shufH.Adj b c ∧
    ∀ w, linForm (shufCst z) shufS a w + linForm (shufCst z) shufS b w +
      linForm (shufCst z) shufS c w = 0 := by
  intro a b hab
  have hab' : a.1 ≠ b.1 := hab
  obtain ⟨h1, h2, h0⟩ := shufCoef_triangle 0 a b hab'
  obtain ⟨-, -, h1'⟩ := shufCoef_triangle 1 a b hab'
  refine ⟨(shufThird a.1 b.1, a.2 + b.2), Ne.symm h1, Ne.symm h2, fun w => ?_⟩
  have hc : shufCst z (shufThird a.1 b.1, a.2 + b.2) = shufCst z a + shufCst z b := by
    simp only [shufCst, Pi.add_apply, add_smul, sum_add_distrib]
  rw [linForm_shuf, linForm_shuf, linForm_shuf, hc]
  have e : ∀ (A B : F) (p q r p' q' r' : ZMod 2) (y0 y1 : F),
      A + (p • y0 + p' • y1) + (B + (q • y0 + q' • y1)) + (A + B + (r • y0 + r' • y1)) =
        (A + B + (A + B)) + ((p + q + r) • y0 + (p' + q' + r') • y1) := by
    intros; simp only [add_smul]; abel
  rw [e, h0, h1', zero_smul, zero_smul, add_zero, add_self_eq_zero']
  exact add_zero 0

set_option maxRecDepth 100000 in
lemma shuf_eq_of : ∀ v w : shufκ, shufS v = shufS w → v.2 = w.2 → v = w := by decide

/-- The forms of `E_z` are distinct when `z₁, z₂, z₃` are linearly independent. -/
lemma shuf_distinct {z : Fin 3 → F} (hz : ZIndep z) : DistinctForms (shufCst z) shufS := by
  intro v w h
  simp only [Prod.mk.injEq] at h
  refine shuf_eq_of v w h.2 ?_
  have h0 : ∑ j, (v.2 - w.2) j • z j = 0 := by
    simp only [Pi.sub_apply, sub_smul, sum_sub_distrib]
    exact sub_eq_zero.2 h.1
  exact sub_eq_zero.1 (hz _ h0)

/-! ### The shuffle values -/

/-- The value `tᵢ + b · x` of the vertex `(i, b)` of the shuffle `S_{xt}`. -/
def shufVal (x : Fin 3 → F) (t₁ t₂ : F) (v : shufκ) : F := shuffleT t₁ t₂ v.1 + ∑ j, v.2 j • x j

lemma linForm_shuf_eq_shufVal (z : Fin 3 → F) (v : shufκ) (y : Fin 2 → F) :
    linForm (shufCst z) shufS v y =
      shufVal (fun j => z j + shuffleT (y 0) (y 1) j) (y 0) (y 1) v := by
  obtain ⟨i, b⟩ := v
  rw [linForm_shuf]
  fin_cases i <;>
    simp [shufCst, shufVal, shufCoef, shuffleT, Fin.sum_univ_three, smul_add, add_smul] <;> abel

/-- The coordinates of `tᵢ + b · x` in terms of `(x₁, x₂, x₃, t₁, t₂)`. -/
def shufWt (v : shufκ) : Fin 5 → ZMod 2 :=
  ![v.2 0, v.2 1, v.2 2, if v.1 = 1 then 0 else 1, if v.1 = 0 then 0 else 1]

lemma shufVal_eq_comb (x : Fin 3 → F) (t₁ t₂ : F) (v : shufκ) :
    shufVal x t₁ t₂ v = ∑ m, shufWt v m • ![x 0, x 1, x 2, t₁, t₂] m := by
  obtain ⟨i, b⟩ := v
  fin_cases i <;> simp [shufVal, shufWt, shuffleT, Fin.sum_univ_five, Fin.sum_univ_three] <;> abel

set_option maxRecDepth 100000 in
lemma shufWt_injective : Function.Injective shufWt := by
  unfold Function.Injective; decide

set_option maxRecDepth 100000 in
lemma shufWt_cover : ∀ c : Fin 5 → ZMod 2, c ≠ 0 → ∃ v w, shufWt v - shufWt w = c := by
  decide

lemma comb_injective_of_linIndep {ι : Type*} {V : Fin 5 → F}
    (hli : LinearIndependent (ZMod 2) V) {W : ι → Fin 5 → ZMod 2} (hW : Function.Injective W) :
    Function.Injective (fun v => ∑ m, W v m • V m) := by
  intro v w h
  have h0 : ∑ m, (W v - W w) m • V m = 0 := by
    simp only [Pi.sub_apply, sub_smul, sum_sub_distrib]
    exact sub_eq_zero.2 h
  have := Fintype.linearIndependent_iff.1 hli _ h0
  exact hW (funext fun m => sub_eq_zero.1 (this m))

lemma linIndep_of_comb_injective {ι : Type*} {V : Fin 5 → F} {W : ι → Fin 5 → ZMod 2}
    (hf : Function.Injective (fun v => ∑ m, W v m • V m))
    (hW : ∀ c : Fin 5 → ZMod 2, c ≠ 0 → ∃ v w, W v - W w = c) :
    LinearIndependent (ZMod 2) V := by
  refine Fintype.linearIndependent_iff.2 fun c hc => ?_
  by_contra hne
  push Not at hne
  have hc0 : c ≠ 0 := fun h => by obtain ⟨m, hm⟩ := hne; exact hm (by rw [h]; rfl)
  obtain ⟨v, w, hvw⟩ := hW c hc0
  have heq : v = w := hf (by
    simp only
    rw [← sub_eq_zero, ← sum_sub_distrib]
    simp only [← sub_smul]
    rw [← hc]; congr 1; ext m; rw [← hvw]; rfl)
  subst heq
  exact hc0 (by rw [← hvw, sub_self])

lemma mem_shufflePart_iff (x : Fin 3 → F) (t₁ t₂ u : F) (i : Fin 3) :
    u ∈ shufflePart x t₁ t₂ i ↔ ∃ b : Fin 3 → ZMod 2, u = shufVal x t₁ t₂ (i, b) := by
  simp only [shufflePart, Set.mem_ofPred_eq, Submodule.mem_span_range_iff_exists_fun, shufVal]
  constructor
  · rintro ⟨b, hb⟩; exact ⟨b, by rw [hb]; abel⟩
  · rintro ⟨b, hb⟩; exact ⟨b, by rw [hb]; abel⟩

end Keevash.Completion
