/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# The template and the shuffles (Keevash, Construction 2.3 and §4.1)

We work in an `𝔽₂`-vector space `F` (in the paper `F = 𝔽_{2^a}`).

* **Template.** For an injection `π : V → F \ {0}`, the template consists of the triples
  `xyz` with `π x + π y + π z = 0`.  Three nonzero elements with zero sum are pairwise
  distinct (`pairwise_ne_of_sum_eq_zero`) and two template triangles sharing two vertices
  coincide (`template_edge_disjoint`): the template is a set of edge-disjoint triangles.
  Also `1/4 < γ = 2^{-a} n ≤ 1/2` when `2^{a-2} < n ≤ 2^{a-1}` (`gamma_bounds`).
* **Shuffles.** For `x = (x₁,x₂,x₃)` and `t = (t₁,t₂)` linearly independent, the `xt`-shuffle is
  the complete tripartite graph with parts `tᵢ + ⟨x⟩` (`t₃ = t₁ + t₂`).  It has the two
  triangle decompositions `M₃ = {y₁y₂y₃ : y₁ + y₂ + y₃ = 0}` (template triangles) and
  `M₄ = {y₁y₂y₃ : x₁ + x₂ + x₃ + y₁ + y₂ + y₃ = 0}`; they are disjoint, and `M₄` contains the
  triangle `z = (tᵢ + xᵢ)ᵢ`.  Triangles are recorded as labelled triples `y : Fin 3 → F` with
  `y i` in the `i`-th part (the parts are pairwise disjoint, `shufflePart_disjoint`, so a
  triangle of the tripartite graph determines its labelling).
-/

@[expose] public section

open Finset

namespace Keevash

variable {F : Type*} [AddCommGroup F] [Module (ZMod 2) F]

lemma add_self_eq_zero' (v : F) : v + v = 0 := by
  rw [← two_smul (ZMod 2) v]
  have : (2 : ZMod 2) = 0 := rfl
  rw [this, zero_smul]

lemma neg_eq_self' (v : F) : -v = v := by
  rw [neg_eq_iff_add_eq_zero, add_self_eq_zero']

lemma sub_eq_add' (v w : F) : v - w = v + w := by
  rw [sub_eq_add_neg, neg_eq_self']

lemma zsmul_two_eq_zero' (v : F) : (2 : ℤ) • v = 0 := by rw [two_zsmul, add_self_eq_zero']

lemma char2_eq {a b : F} (h : a + b = 0) : a = b := by
  rw [← sub_eq_zero, sub_eq_add', h]

/-- Close an equation in an `𝔽₂`-vector space by normalising `a + b` to `0`. -/
macro "char2" : tactic => `(tactic| (apply char2_eq; abel_nf <;> simp [zsmul_two_eq_zero']))

/-! ### The template -/

/-- Three nonzero elements of an `𝔽₂`-vector space with zero sum are pairwise distinct. -/
theorem pairwise_ne_of_sum_eq_zero {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : x + y + z = 0) : x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; rw [add_self_eq_zero', zero_add] at h; exact hz h
  · rintro rfl; rw [add_assoc, add_self_eq_zero', add_zero] at h; exact hx h
  · rintro rfl; rw [add_comm x y, add_assoc, add_self_eq_zero', add_zero] at h; exact hy h

/-- The template of Construction 2.3: the triples `t` with `∑_{v ∈ t} π v = 0`. -/
def template {V : Type*} [DecidableEq V] (π : V → F) : Set (Finset V) :=
  {t | t.card = 3 ∧ ∑ v ∈ t, π v = 0}

/-- In a triple containing `a ≠ b`, the third point is determined. -/
lemma triple_eq_insert {V : Type*} [DecidableEq V] {t : Finset V} (ht : t.card = 3) {a b : V}
    (ha : a ∈ t) (hb : b ∈ t) (hab : a ≠ b) : ∃ c, c ≠ a ∧ c ≠ b ∧ t = {a, b, c} := by
  have h1 : ((t.erase a).erase b).card = 1 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hab, hb⟩), card_erase_of_mem ha, ht]
  obtain ⟨c, hc⟩ := card_eq_one.1 h1
  have hcm : c ∈ (t.erase a).erase b := hc ▸ mem_singleton_self c
  simp only [mem_erase] at hcm
  refine ⟨c, hcm.2.1, hcm.1, ?_⟩
  ext v
  simp only [mem_insert, mem_singleton]
  constructor
  · intro hv
    by_cases hva : v = a
    · exact Or.inl hva
    by_cases hvb : v = b
    · exact Or.inr (Or.inl hvb)
    have : v ∈ (t.erase a).erase b := by simp [hva, hvb, hv]
    rw [hc, mem_singleton] at this
    exact Or.inr (Or.inr this)
  · rintro (rfl | rfl | rfl)
    · exact ha
    · exact hb
    · exact hcm.2.2

omit [Module (ZMod 2) F] in
/-- **The template is a set of edge-disjoint triangles**: two template triangles sharing two
distinct vertices coincide (here `π` is injective). -/
theorem template_edge_disjoint {V : Type*} [DecidableEq V] {π : V → F}
    (hπ : Function.Injective π) {t t' : Finset V} (ht : t ∈ template π) (ht' : t' ∈ template π)
    {a b : V} (hab : a ≠ b) (ha : a ∈ t ∩ t') (hb : b ∈ t ∩ t') : t = t' := by
  rw [mem_inter] at ha hb
  obtain ⟨c, hca, hcb, rfl⟩ := triple_eq_insert ht.1 ha.1 hb.1 hab
  obtain ⟨c', hca', hcb', rfl⟩ := triple_eq_insert ht'.1 ha.2 hb.2 hab
  have hs := ht.2
  have hs' := ht'.2
  rw [sum_insert (by simp [hab, Ne.symm hca]), sum_pair (Ne.symm hcb)] at hs
  rw [sum_insert (by simp [hab, Ne.symm hca']), sum_pair (Ne.symm hcb')] at hs'
  have : π c = π c' := by
    have h1 : π c = -(π a + π b) := eq_neg_iff_add_eq_zero.2 (by rw [← hs]; abel)
    have h2 : π c' = -(π a + π b) := eq_neg_iff_add_eq_zero.2 (by rw [← hs']; abel)
    rw [h1, h2]
  rw [hπ this]

/-- `γ = 2^{-a} n` satisfies `1/4 < γ ≤ 1/2` when `2^{a-2} < n ≤ 2^{a-1}`. -/
theorem gamma_bounds {a n : ℕ} (ha : 2 ≤ a) (h1 : 2 ^ (a - 2) < n) (h2 : n ≤ 2 ^ (a - 1)) :
    (1 : ℝ) / 4 < n / 2 ^ a ∧ (n : ℝ) / 2 ^ a ≤ 1 / 2 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  simp only [Nat.add_sub_cancel, show b + 2 - 1 = b + 1 by omega] at h1 h2
  have h1' : (2 : ℝ) ^ b < n := by exact_mod_cast h1
  have h2' : (n : ℝ) ≤ 2 ^ (b + 1) := by exact_mod_cast h2
  have hp : (0 : ℝ) < 2 ^ (b + 2) := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; rw [pow_add] at *; nlinarith
  · rw [div_le_iff₀ hp]; rw [pow_add] at *; nlinarith

/-! ### Shuffles -/

variable (x : Fin 3 → F) (t₁ t₂ : F)

/-- `tᵢ`, with `t₃ = t₁ + t₂`. -/
def shuffleT : Fin 3 → F := ![t₁, t₂, t₁ + t₂]

/-- The `i`-th part `tᵢ + ⟨x⟩` of the `xt`-shuffle. -/
def shufflePart (i : Fin 3) : Set F :=
  {y | y - shuffleT t₁ t₂ i ∈ Submodule.span (ZMod 2) (Set.range x)}

/-- The decomposition `M₃^{xt}` of the shuffle into template triangles `y₁ + y₂ + y₃ = 0`. -/
def shuffleM3 : Set (Fin 3 → F) :=
  {y | (∀ i, y i ∈ shufflePart x t₁ t₂ i) ∧ y 0 + y 1 + y 2 = 0}

/-- The translated decomposition `M₄^{xt}`: `x₁ + x₂ + x₃ + y₁ + y₂ + y₃ = 0`. -/
def shuffleM4 : Set (Fin 3 → F) :=
  {y | (∀ i, y i ∈ shufflePart x t₁ t₂ i) ∧ x 0 + x 1 + x 2 + (y 0 + y 1 + y 2) = 0}

variable {x t₁ t₂}

section Indep

variable (hli : LinearIndependent (ZMod 2) ![x 0, x 1, x 2, t₁, t₂])
include hli

omit hli in
private lemma span_x_eq :
    Submodule.span (ZMod 2) (Set.range x) =
      Submodule.span (ZMod 2) (![x 0, x 1, x 2, t₁, t₂] '' ({0, 1, 2} : Set (Fin 5))) := by
  congr 1
  ext v
  simp only [Set.mem_range, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, Or.inl rfl, rfl⟩
    · exact ⟨1, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨2, Or.inr (Or.inr rfl), rfl⟩
  · rintro ⟨j, hj | hj | hj, rfl⟩ <;> subst hj
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

lemma t₁_notMem : t₁ ∉ Submodule.span (ZMod 2) (Set.range x) := by
  rw [span_x_eq (x := x) (t₁ := t₁) (t₂ := t₂)]
  exact hli.notMem_span_image (s := {0, 1, 2}) (x := 3) (by decide)

lemma t₂_notMem : t₂ ∉ Submodule.span (ZMod 2) (Set.range x) := by
  rw [span_x_eq (x := x) (t₁ := t₁) (t₂ := t₂)]
  exact hli.notMem_span_image (s := {0, 1, 2}) (x := 4) (by decide)

lemma t₁_add_t₂_notMem : t₁ + t₂ ∉ Submodule.span (ZMod 2) (Set.range x) := by
  intro h
  have h' : t₁ ∈ Submodule.span (ZMod 2) (![x 0, x 1, x 2, t₁, t₂] '' ({0, 1, 2, 4} : Set (Fin 5))) := by
    have hmono : Submodule.span (ZMod 2) (Set.range x) ≤
        Submodule.span (ZMod 2) (![x 0, x 1, x 2, t₁, t₂] '' ({0, 1, 2, 4} : Set (Fin 5))) := by
      have hsub : ({0, 1, 2} : Set (Fin 5)) ⊆ {0, 1, 2, 4} := by
        intro i hi
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢
        tauto
      rw [span_x_eq (x := x) (t₁ := t₁) (t₂ := t₂)]
      exact Submodule.span_mono (Set.image_mono hsub)
    have h4 : t₂ ∈ Submodule.span (ZMod 2) (![x 0, x 1, x 2, t₁, t₂] '' ({0, 1, 2, 4} : Set (Fin 5))) :=
      Submodule.subset_span ⟨4, by simp, rfl⟩
    have := Submodule.sub_mem _ (hmono h) h4
    rwa [add_sub_cancel_right] at this
  exact hli.notMem_span_image (s := {0, 1, 2, 4}) (x := 3) (by decide) h'

lemma x_sum_ne_zero : x 0 + x 1 + x 2 ≠ 0 := by
  intro h
  have h2 : x 2 = x 0 + x 1 := by
    rw [← neg_eq_self' (x 0 + x 1)]; exact eq_neg_of_add_eq_zero_right h
  have : x 2 ∈ Submodule.span (ZMod 2) (![x 0, x 1, x 2, t₁, t₂] '' ({0, 1} : Set (Fin 5))) := by
    rw [h2]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨0, by simp, rfl⟩)
      (Submodule.subset_span ⟨1, by simp, rfl⟩)
  exact hli.notMem_span_image (s := {0, 1}) (x := 2) (by decide) this

/-- The three parts of a shuffle are pairwise disjoint. -/
theorem shufflePart_disjoint {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (shufflePart x t₁ t₂ i) (shufflePart x t₁ t₂ j) := by
  rw [Set.disjoint_left]
  intro y hi hj
  simp only [shufflePart, Set.mem_ofPred_eq] at hi hj
  have hd := Submodule.sub_mem _ hj hi
  rw [sub_sub_sub_cancel_left] at hd
  set X := Submodule.span (ZMod 2) (Set.range x)
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  all_goals obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  all_goals first | exact absurd rfl hij | skip
  · change t₁ - t₂ ∈ X at hd
    rw [sub_eq_add'] at hd; exact t₁_add_t₂_notMem hli hd
  · change t₁ - (t₁ + t₂) ∈ X at hd
    rw [show t₁ - (t₁ + t₂) = -t₂ by abel, X.neg_mem_iff] at hd; exact t₂_notMem hli hd
  · change t₂ - t₁ ∈ X at hd
    rw [sub_eq_add', add_comm] at hd; exact t₁_add_t₂_notMem hli hd
  · change t₂ - (t₁ + t₂) ∈ X at hd
    rw [show t₂ - (t₁ + t₂) = -t₁ by abel, X.neg_mem_iff] at hd; exact t₁_notMem hli hd
  · change (t₁ + t₂) - t₁ ∈ X at hd
    rw [show (t₁ + t₂) - t₁ = t₂ by abel] at hd; exact t₂_notMem hli hd
  · change (t₁ + t₂) - t₂ ∈ X at hd
    rw [show (t₁ + t₂) - t₂ = t₁ by abel] at hd; exact t₁_notMem hli hd

end Indep

/-- `x₁ + x₂ + x₃ ∈ ⟨x⟩`. -/
lemma x_sum_mem : x 0 + x 1 + x 2 ∈ Submodule.span (ZMod 2) (Set.range x) :=
  Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
    (Submodule.subset_span ⟨1, rfl⟩)) (Submodule.subset_span ⟨2, rfl⟩)

lemma third_index {i j : Fin 3} (hij : i ≠ j) : ∃ k : Fin 3, (∀ l, l = i ∨ l = j ∨ l = k) ∧
    k ≠ i ∧ k ≠ j ∧ (∀ y : Fin 3 → F, y 0 + y 1 + y 2 = y i + y j + y k) ∧
    shuffleT t₁ t₂ i + shuffleT t₁ t₂ j = shuffleT t₁ t₂ k := by
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  all_goals obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  all_goals first
    | exact absurd rfl hij
    | exact ⟨0, by decide, by decide, by decide, fun y => by abel, by simp [shuffleT]; char2⟩
    | exact ⟨1, by decide, by decide, by decide, fun y => by abel, by simp [shuffleT]; char2⟩
    | exact ⟨2, by decide, by decide, by decide, fun y => by abel, by simp [shuffleT] <;> char2⟩

/-- Generic decomposition statement: given `c ∈ ⟨x⟩`, the triples `y` (with `yᵢ` in the
`i`-th part) satisfying `c + y₁ + y₂ + y₃ = 0` cover every edge of the shuffle exactly once. -/
lemma shuffle_decomp_aux (c : F) (hc : c ∈ Submodule.span (ZMod 2) (Set.range x))
    {i j : Fin 3} (hij : i ≠ j) {a b : F} (ha : a ∈ shufflePart x t₁ t₂ i)
    (hb : b ∈ shufflePart x t₁ t₂ j) :
    ∃! y : Fin 3 → F, ((∀ l, y l ∈ shufflePart x t₁ t₂ l) ∧ c + (y 0 + y 1 + y 2) = 0) ∧
      y i = a ∧ y j = b := by
  obtain ⟨k, hall, hki, hkj, hsum, htt⟩ := third_index (t₁ := t₁) (t₂ := t₂) hij
  set X := Submodule.span (ZMod 2) (Set.range x)
  simp only [shufflePart, Set.mem_ofPred_eq] at ha hb
  set y : Fin 3 → F := Function.update (Function.update (fun _ => a + b + c) i a) j b with hy
  have hyi : y i = a := by rw [hy, Function.update_of_ne hij, Function.update_self]
  have hyj : y j = b := by rw [hy, Function.update_self]
  have hyk : y k = a + b + c := by
    rw [hy, Function.update_of_ne hkj, Function.update_of_ne hki]
  refine ⟨y, ⟨⟨fun l => ?_, ?_⟩, hyi, hyj⟩, ?_⟩
  · simp only [shufflePart, Set.mem_ofPred_eq]
    rcases hall l with rfl | rfl | rfl
    · rwa [hyi]
    · rwa [hyj]
    · rw [hyk, ← htt]
      have := X.add_mem (X.add_mem ha hb) hc
      convert this using 1; abel
  · rw [hsum, hyi, hyj, hyk]; char2
  · rintro z ⟨⟨-, hz⟩, hzi, hzj⟩
    funext l
    rcases hall l with rfl | rfl | rfl
    · rw [hzi, hyi]
    · rw [hzj, hyj]
    · rw [hyk]
      rw [hsum, hzi, hzj] at hz
      have : z l = -(c + (a + b)) := eq_neg_iff_add_eq_zero.2 (by rw [← hz]; abel)
      rw [this, neg_eq_self']; abel

/-- **`M₃^{xt}` is a triangle decomposition of the shuffle**: every edge `ab` of the complete
tripartite graph (with `a` in part `i`, `b` in part `j ≠ i`) lies in exactly one triangle of
`M₃^{xt}`. -/
theorem shuffleM3_decomp {i j : Fin 3} (hij : i ≠ j) {a b : F}
    (ha : a ∈ shufflePart x t₁ t₂ i) (hb : b ∈ shufflePart x t₁ t₂ j) :
    ∃! y : Fin 3 → F, y ∈ shuffleM3 x t₁ t₂ ∧ y i = a ∧ y j = b := by
  obtain ⟨y, hy, huniq⟩ := shuffle_decomp_aux 0 (Submodule.zero_mem _) hij ha hb
  refine ⟨y, ⟨⟨hy.1.1, by simpa using hy.1.2⟩, hy.2⟩, fun z hz => huniq z ⟨⟨hz.1.1, ?_⟩, hz.2⟩⟩
  simpa using hz.1.2

/-- **`M₄^{xt}` is a triangle decomposition of the shuffle.** -/
theorem shuffleM4_decomp {i j : Fin 3} (hij : i ≠ j) {a b : F}
    (ha : a ∈ shufflePart x t₁ t₂ i) (hb : b ∈ shufflePart x t₁ t₂ j) :
    ∃! y : Fin 3 → F, y ∈ shuffleM4 x t₁ t₂ ∧ y i = a ∧ y j = b :=
  shuffle_decomp_aux _ x_sum_mem hij ha hb

/-- Every triangle of `M₃^{xt}` is a template triangle (its labels sum to `0`). -/
theorem shuffleM3_sum_zero {y : Fin 3 → F} (hy : y ∈ shuffleM3 x t₁ t₂) : y 0 + y 1 + y 2 = 0 :=
  hy.2

/-- The triangle `z = (tᵢ + xᵢ)ᵢ` (to be absorbed) belongs to `M₄^{xt}`. -/
theorem z_mem_shuffleM4 :
    (fun i => shuffleT t₁ t₂ i + x i) ∈ shuffleM4 x t₁ t₂ := by
  refine ⟨fun i => ?_, ?_⟩
  · simp only [shufflePart, Set.mem_ofPred_eq, add_sub_cancel_left]
    exact Submodule.subset_span ⟨i, rfl⟩
  · simp only [shuffleT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    char2

/-- Under linear independence, the two decompositions `M₃^{xt}` and `M₄^{xt}` share no triangle
(so the shuffle has two genuinely different triangle decompositions). -/
theorem shuffleM3_disjoint_M4 (hli : LinearIndependent (ZMod 2) ![x 0, x 1, x 2, t₁, t₂]) :
    Disjoint (shuffleM3 x t₁ t₂) (shuffleM4 x t₁ t₂) := by
  rw [Set.disjoint_left]
  rintro y ⟨-, h3⟩ ⟨-, h4⟩
  rw [h3, add_zero] at h4
  exact x_sum_ne_zero hli h4

end Keevash
