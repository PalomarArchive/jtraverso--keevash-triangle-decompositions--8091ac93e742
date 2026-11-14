/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.CompletionExtCount
public import KeevashRAC.RP.Template

/-!
# Keevash, Lemma 4.2: conditional expectation and Lipschitz property

We model the random injection as `π_ρ = piOf e ι ρ⁻¹`, i.e. `π_ρ(w) = e(ρ⁻¹(ι w))`, with `ρ` a
uniformly random permutation of the `m = |F| - 1` positions of the nonzero vectors.  Thus `ρ`
records, for each nonzero value, which vertex (if any) is mapped to it.

For a linear extension `(L, H)` let `Y(ρ)` (`Ycount`) be the number of `y ∈ F^g` such that the
values `L_v(y)` are the images of the vertices of a copy of `H` in `G` (`EvG`).

* `Ycount_lipschitz`: transposing two positions which are not positions of base values changes
  `Y` by at most `2 |V(H)| |F|^{g-1}` (only the `y` with some `L_v(y)` equal to one of the two
  swapped values can be affected, and each such equation is an affine hyperplane);
* `sum_class_Ycount`: conditionally on the positions of the base values (`permClass` of
  `basePos`), the sum of `Y` over the class is *exactly*
  `#{nondegenerate y} · #{extensions of φ₀ in G} · (m - |V(H)|)!`, by counting permutations with
  prescribed values (`card_perm_prescribed`).
-/

@[expose] public section

namespace Keevash.Completion

open Finset Equiv Pseudorandom.Keevash

variable {n m g : ℕ} {F : Type*} [AddCommGroup F]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

section Model

variable (e : Fin m ≃ {v : F // v ≠ 0}) (ι : Fin n ↪ Fin m)

lemma piOf_inv_eq_iff (ρ : Perm (Fin m)) (w : Fin n) (x : F) :
    piOf e ι ρ⁻¹ w = x ↔ ∃ j, (e j : F) = x ∧ ρ j = ι w := by
  constructor
  · rintro rfl
    exact ⟨ρ⁻¹ (ι w), rfl, by simp⟩
  · rintro ⟨j, rfl, hj⟩
    simp only [piOf]
    rw [← hj]
    simp

variable (R : (κ → Fin n) → Prop)

/-- The values `u v` are the images under `π_ρ` of an injective `φ` with `R φ` (for `EvG`,
`R φ` says that `φ` maps `H` into `G`). -/
def EvGR (ρ : Perm (Fin m)) (u : κ → F) : Prop :=
  ∃ φ : κ → Fin n, Function.Injective φ ∧ R φ ∧ ∀ v, piOf e ι ρ⁻¹ (φ v) = u v

/-- `EvG` only depends on `ρ` at the positions of the values `u v`. -/
lemma EvGR_congr {ρ ρ' : Perm (Fin m)} {u : κ → F}
    (h : ∀ j, (∃ v, (e j : F) = u v) → ρ' j = ρ j) : EvGR e ι R ρ' u ↔ EvGR e ι R ρ u := by
  have key : ∀ φ : κ → Fin n, (∀ v, piOf e ι ρ'⁻¹ (φ v) = u v) ↔
      ∀ v, piOf e ι ρ⁻¹ (φ v) = u v := by
    intro φ
    refine forall_congr' fun v => ?_
    rw [piOf_inv_eq_iff, piOf_inv_eq_iff]
    constructor
    · rintro ⟨j, hj, hρ⟩; exact ⟨j, hj, by rw [← h j ⟨v, hj⟩]; exact hρ⟩
    · rintro ⟨j, hj, hρ⟩; exact ⟨j, hj, by rw [h j ⟨v, hj⟩]; exact hρ⟩
  unfold EvGR
  simp only [key]

variable [Module (ZMod 2) F] [Fintype F] [DecidableEq F]
variable (cst : κ → F) (S : κ → Finset (Fin g))

/-- A degenerate `y` never yields a copy. -/
lemma not_EvGR_of_degenerate (ρ : Perm (Fin m)) {y : Fin g → F} (hy : IsDegenerate cst S y) :
    ¬ EvGR e ι R ρ (fun v => linForm cst S v y) := by
  rintro ⟨φ, hφ, -, hval⟩
  rcases hy with ⟨v, hv⟩ | ⟨u, v, huv, he⟩
  · exact piOf_ne_zero e ι ρ⁻¹ (φ v) (by rw [hval v]; exact hv)
  · refine huv (hφ (piOf_injective e ι ρ⁻¹ ?_))
    rw [hval u, hval v]; exact he

open Classical in
/-- `Y(ρ)`: the number of `y ∈ F^g` whose values `L_v(y)` span a `π_ρ`-image of a copy of `H`
in `G`. -/
noncomputable def YcountR (ρ : Perm (Fin m)) : ℕ :=
  (univ.filter fun y : Fin g → F => EvGR e ι R ρ (fun v => linForm cst S v y)).card

/-- The positions of the base values `c_v`, `v ∈ B`. -/
def basePos (B : Finset κ) : Finset (Fin m) :=
  univ.filter (fun j => (e j : F) ∈ B.image cst)

/-- **Lipschitz property.** Swapping two positions outside `basePos` changes `Y` by at most
`2 |V(H)| |F|^{g-1}`. -/
theorem YcountR_lipschitz (ρ : Perm (Fin m)) {i j : Fin m}
    (hi : i ∉ basePos e cst (baseSet S)) (hj : j ∉ basePos e cst (baseSet S)) :
    |(YcountR e ι R cst S (ρ * swap i j) : ℝ) - YcountR e ι R cst S ρ| ≤
      2 * Fintype.card κ * Fintype.card F ^ (g - 1) := by
  classical
  set Bad : Finset (Fin g → F) := (univ.filter (fun v => v ∉ baseSet S)).biUnion
    (fun v => univ.filter (fun y => linForm cst S v y = e i) ∪
      univ.filter (fun y => linForm cst S v y = e j))
  have hBad : Bad.card ≤ 2 * Fintype.card κ * Fintype.card F ^ (g - 1) := by
    refine card_biUnion_le.trans ?_
    calc ∑ v ∈ univ.filter (fun v => v ∉ baseSet S),
          (univ.filter (fun y => linForm cst S v y = e i) ∪
            univ.filter (fun y => linForm cst S v y = e j)).card
        ≤ ∑ _v ∈ univ.filter (fun v => v ∉ baseSet S), 2 * Fintype.card F ^ (g - 1) := by
          refine sum_le_sum fun v hv => (card_union_le _ _).trans ?_
          have hv' : (S v).Nonempty := by
            rw [nonempty_iff_ne_empty]; simpa [baseSet] using hv
          rw [card_linForm_eq cst S hv', card_linForm_eq cst S hv']
          omega
      _ ≤ ∑ _v : κ, 2 * Fintype.card F ^ (g - 1) := sum_le_sum_of_subset (subset_univ _)
      _ = 2 * Fintype.card κ * Fintype.card F ^ (g - 1) := by
          simp only [sum_const, card_univ, smul_eq_mul]; ring
  have hsame : ∀ y, y ∉ Bad → (EvGR e ι R (ρ * swap i j) (fun v => linForm cst S v y) ↔
      EvGR e ι R ρ (fun v => linForm cst S v y)) := by
    intro y hy
    apply EvGR_congr
    rintro j' ⟨v, hv⟩
    have hj'i : j' ≠ i := by
      rintro rfl
      by_cases hvB : v ∈ baseSet S
      · apply hi
        have : S v = ∅ := by simpa [baseSet] using hvB
        simp only [basePos, mem_filter, mem_univ, true_and, mem_image]
        exact ⟨v, hvB, by rw [hv]; simp [linForm, this]⟩
      · exact hy (mem_biUnion.2 ⟨v, by simpa using hvB, by simp [hv]⟩)
    have hj'j : j' ≠ j := by
      rintro rfl
      by_cases hvB : v ∈ baseSet S
      · apply hj
        have : S v = ∅ := by simpa [baseSet] using hvB
        simp only [basePos, mem_filter, mem_univ, true_and, mem_image]
        exact ⟨v, hvB, by rw [hv]; simp [linForm, this]⟩
      · exact hy (mem_biUnion.2 ⟨v, by simpa using hvB, by simp [hv]⟩)
    simp [swap_apply_of_ne_of_ne hj'i hj'j]
  unfold YcountR
  have hk : (2 * Fintype.card κ * Fintype.card F ^ (g - 1) : ℝ) =
      ((2 * Fintype.card κ * Fintype.card F ^ (g - 1) : ℕ) : ℝ) := by push_cast; ring
  rw [hk]
  apply Keevash.abs_card_sub_le
  · refine le_trans (card_le_card fun y hy => ?_) hBad
    simp only [mem_sdiff, mem_filter, mem_univ, true_and] at hy
    by_contra hyB
    exact hy.2 ((hsame y hyB).1 hy.1)
  · refine le_trans (card_le_card fun y hy => ?_) hBad
    simp only [mem_sdiff, mem_filter, mem_univ, true_and] at hy
    by_contra hyB
    exact hy.2 ((hsame y hyB).2 hy.1)

open Classical in
/-- The injective extensions `φ` of `φ₀` with `R φ`. -/
noncomputable def extSetR (φ₀ : κ → Fin n) : Finset (κ → Fin n) :=
  univ.filter (fun φ : κ → Fin n => (∀ v ∈ baseSet S, φ v = φ₀ v) ∧ Function.Injective φ ∧
    R φ)

open Classical in
/-- The nondegenerate `y`. -/
noncomputable def nondegSet : Finset (Fin g → F) := univ.filter (fun y => ¬ IsDegenerate cst S y)

open Classical in
/-- For a nondegenerate `y` and `ρ` whose base positions are given by `φ₀`, exactly
`#ext · (m - |V(H)|)!` permutations of the class of `ρ` realise `y`. -/
theorem card_class_EvGR (ρ : Perm (Fin m)) (φ₀ : κ → Fin n)
    (hφ₀ : ∀ v ∈ baseSet S, piOf e ι ρ⁻¹ (φ₀ v) = cst v) {y : Fin g → F}
    (hy : ¬ IsDegenerate cst S y) :
    ((permClass (basePos e cst (baseSet S)) ρ).filter
        (fun ρ' => EvGR e ι R ρ' (fun v => linForm cst S v y))).card =
      (extSetR R S φ₀).card * (m - Fintype.card κ).factorial := by
  classical
  set u : κ → F := fun v => linForm cst S v y with hu
  have hu0 : ∀ v, u v ≠ 0 := fun v h => hy (Or.inl ⟨v, h⟩)
  have huinj : Function.Injective u := fun a b h => by
    by_contra hab; exact hy (Or.inr ⟨a, b, hab, h⟩)
  set p : κ → Fin m := fun v => e.symm ⟨u v, hu0 v⟩ with hp
  have hpinj : Function.Injective p := fun a b h => by
    have := congrArg (fun j => (e j : F)) h
    simp only [hp, apply_symm_apply] at this
    exact huinj this
  have hep : ∀ v, (e (p v) : F) = u v := fun v => by simp [hp]
  have hpe : ∀ v j, (e j : F) = u v → j = p v := fun v j h => by
    apply e.injective; apply Subtype.ext; rw [h, hep]
  -- the base positions
  have hbase : ∀ v ∈ baseSet S, u v = cst v := fun v hv => by
    have : S v = ∅ := by simpa [baseSet] using hv
    simp [hu, linForm, this]
  have hρbase : ∀ v ∈ baseSet S, ρ (p v) = ι (φ₀ v) := by
    intro v hv
    obtain ⟨j, hj, hρ⟩ := (piOf_inv_eq_iff e ι ρ (φ₀ v) (cst v)).1 (hφ₀ v hv)
    rw [← hpe v j (by rw [hj, hbase v hv])]
    exact hρ
  have hposA : ∀ j ∈ basePos e cst (baseSet S), ∃ v ∈ baseSet S, j = p v := by
    intro j hj
    simp only [basePos, mem_filter, mem_univ, true_and, mem_image] at hj
    obtain ⟨v, hv, hjv⟩ := hj
    exact ⟨v, hv, hpe v j (by rw [← hjv, hbase v hv])⟩
  -- decomposition according to the realising copy `φ`
  have hdecomp : (permClass (basePos e cst (baseSet S)) ρ).filter
      (fun ρ' => EvGR e ι R ρ' u) =
      (extSetR R S φ₀).biUnion (fun φ => univ.filter (fun ρ' : Perm (Fin m) =>
        ∀ v, ρ' (p v) = ι (φ v))) := by
    ext ρ'
    simp only [mem_filter, mem_biUnion, mem_univ, true_and, extSetR, mem_permClass]
    constructor
    · rintro ⟨hcl, φ, hφinj, hφadj, hφval⟩
      have hval : ∀ v, ρ' (p v) = ι (φ v) := by
        intro v
        obtain ⟨j, hj, hρ⟩ := (piOf_inv_eq_iff e ι ρ' (φ v) (u v)).1 (hφval v)
        rw [← hpe v j hj]; exact hρ
      refine ⟨φ, ⟨fun v hv => ?_, hφinj, hφadj⟩, hval⟩
      have hpA : p v ∈ basePos e cst (baseSet S) := by
        simp only [basePos, mem_filter, mem_univ, true_and, mem_image]
        exact ⟨v, hv, by rw [hep, hbase v hv]⟩
      apply ι.injective
      rw [← hval v, hcl _ hpA, hρbase v hv]
    · rintro ⟨φ, ⟨hφB, hφinj, hφadj⟩, hval⟩
      refine ⟨fun j hj => ?_, φ, hφinj, hφadj, fun v => ?_⟩
      · obtain ⟨v, hv, rfl⟩ := hposA j hj
        rw [hval v, hφB v hv, hρbase v hv]
      · exact (piOf_inv_eq_iff e ι ρ' (φ v) (u v)).2 ⟨p v, hep v, hval v⟩
  rw [hdecomp, card_biUnion]
  · rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun φ hφ => ?_
    simp only [extSetR, mem_filter, mem_univ, true_and] at hφ
    have := card_perm_prescribed ⟨p, hpinj⟩ ⟨fun v => ι (φ v), ι.injective.comp hφ.2.1⟩
    rw [Fintype.card_fin] at this
    exact this
  · intro φ _ φ' _ hne
    rw [Function.onFun, disjoint_left]
    intro ρ' h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact hne (funext fun v => ι.injective (by rw [← h1 v, ← h2 v]))

/-- **Conditional expectation of `Y`.** Summing `Y` over the class of `ρ` (permutations agreeing
with `ρ` on the base positions) gives `#nondeg · #ext · (m - |V(H)|)!`. -/
theorem sum_class_YcountR (ρ : Perm (Fin m)) (φ₀ : κ → Fin n)
    (hφ₀ : ∀ v ∈ baseSet S, piOf e ι ρ⁻¹ (φ₀ v) = cst v) :
    ∑ ρ' ∈ permClass (basePos e cst (baseSet S)) ρ, YcountR e ι R cst S ρ' =
      (nondegSet cst S).card * (extSetR R S φ₀).card * (m - Fintype.card κ).factorial := by
  classical
  unfold YcountR
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  rw [← sum_filter_add_sum_filter_not univ (fun y => ¬ IsDegenerate cst S y)]
  have h0 : ∑ y ∈ univ.filter (fun y => ¬ ¬ IsDegenerate cst S y),
      ∑ ρ' ∈ permClass (basePos e cst (baseSet S)) ρ,
        (if EvGR e ι R ρ' (fun v => linForm cst S v y) then 1 else 0) = 0 := by
    refine sum_eq_zero fun y hy => sum_eq_zero fun ρ' _ => ?_
    simp only [mem_filter, not_not, mem_univ, true_and] at hy
    rw [if_neg (not_EvGR_of_degenerate e ι R cst S ρ' hy)]
  rw [h0, add_zero]
  have h1 : ∀ y ∈ univ.filter (fun y => ¬ IsDegenerate cst S y),
      ∑ ρ' ∈ permClass (basePos e cst (baseSet S)) ρ,
        (if EvGR e ι R ρ' (fun v => linForm cst S v y) then 1 else 0) =
      (extSetR R S φ₀).card * (m - Fintype.card κ).factorial := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    rw [← sum_filter, ← card_eq_sum_ones]
    exact card_class_EvGR e ι R cst S ρ φ₀ hφ₀ hy
  rw [sum_congr rfl h1, sum_const, smul_eq_mul, nondegSet]
  simp only [← card_eq_sum_ones, mul_assoc]


/-! ### The case `R φ = (φ maps H into G)` -/

section Adj

/-- `φ` maps the edges of `H` to edges of `G`. -/
abbrev adjR (G : SimpleGraph (Fin n)) (H : SimpleGraph κ) (φ : κ → Fin n) : Prop :=
  ∀ a b, H.Adj a b → G.Adj (φ a) (φ b)

/-- The values `u v` are the images under `π_ρ` of the vertices of a copy of `H` in `G`. -/
abbrev EvG (G : SimpleGraph (Fin n)) (H : SimpleGraph κ) (ρ : Perm (Fin m)) (u : κ → F) : Prop :=
  EvGR e ι (adjR G H) ρ u

/-- `Y(ρ)`: the number of `y ∈ F^g` whose values `L_v(y)` span a `π_ρ`-image of a copy of `H`
in `G`. -/
noncomputable abbrev Ycount (G : SimpleGraph (Fin n)) (H : SimpleGraph κ) (cst : κ → F)
    (S : κ → Finset (Fin g)) (ρ : Perm (Fin m)) : ℕ :=
  YcountR e ι (adjR G H) cst S ρ

/-- The extensions of `φ₀` to embeddings of `H` in `G`. -/
noncomputable abbrev extSet (G : SimpleGraph (Fin n)) (H : SimpleGraph κ)
    (S : κ → Finset (Fin g)) (φ₀ : κ → Fin n) : Finset (κ → Fin n) :=
  extSetR (adjR G H) S φ₀

theorem Ycount_lipschitz (G : SimpleGraph (Fin n)) (H : SimpleGraph κ) (cst : κ → F)
    (S : κ → Finset (Fin g)) (ρ : Perm (Fin m)) {i j : Fin m}
    (hi : i ∉ basePos e cst (baseSet S)) (hj : j ∉ basePos e cst (baseSet S)) :
    |(Ycount e ι G H cst S (ρ * swap i j) : ℝ) - Ycount e ι G H cst S ρ| ≤
      2 * Fintype.card κ * Fintype.card F ^ (g - 1) :=
  YcountR_lipschitz e ι (adjR G H) cst S ρ hi hj

theorem sum_class_Ycount (G : SimpleGraph (Fin n)) (H : SimpleGraph κ) (cst : κ → F)
    (S : κ → Finset (Fin g)) (ρ : Perm (Fin m)) (φ₀ : κ → Fin n)
    (hφ₀ : ∀ v ∈ baseSet S, piOf e ι ρ⁻¹ (φ₀ v) = cst v) :
    ∑ ρ' ∈ permClass (basePos e cst (baseSet S)) ρ, Ycount e ι G H cst S ρ' =
      (nondegSet cst S).card * (extSet G H S φ₀).card * (m - Fintype.card κ).factorial :=
  sum_class_YcountR e ι (adjR G H) cst S ρ φ₀ hφ₀

end Adj

end Model

end Keevash.Completion
