/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.OctahedralSigned

/-! # The output of the Octahedral Elimination Algorithm as a signed family

The output `Ψ = Φ - ∑_k sg_k Ω(E1 k) - ∑_i Ω(E2 i)` is a sum of signed triangles in which many
cancel: each signed element `k` of `Φ` cancels against the triangle `f₀₀₀ = tri k` of its
octahedron, and in Phase II the triangles `f₀₀₀`, `f₀₀₁` of the octahedron of a pair cancel the two
paired shallow triangles.  `psiAbs_eq_signedSum` writes `Ψ` as the signed family of the remaining
(*alive*) triangles:

* `(inl k, x)` with `x ≠ 000`, except the shallow triangles `x = unitV j` that are paired;
* `(inr i, x)` with `x ∉ {000, 001}`.

The member `(s, x)` is the triangle `f_x` of the octahedron of step `s`, with sign `ε_s s(f_x)`.
-/

@[expose] public section

namespace Keevash

namespace Octa

open Finset

variable {n : ℕ}

/-! ### Positions -/

theorem mem_octTri {x : Fin 3 → Fin 2} {p : Pos} : p ∈ octTri x ↔ x p.1 = p.2 := by
  obtain ⟨j, i⟩ := p
  fin_cases j <;> simp [octTri, Prod.ext_iff, eq_comm]

@[simp] theorem emb_bot (a w : Fin 3 → Fin n) (j : Fin 3) : emb a w (j, 0) = a j := by simp [emb]

@[simp] theorem emb_top (a w : Fin 3 → Fin n) (j : Fin 3) : emb a w (j, 1) = w j := by simp [emb]

theorem card_image_octTri {φ : Pos → Fin n} (hφ : Function.Injective φ) (x : Fin 3 → Fin 2) :
    ((octTri x).image φ).card = 3 := by
  rw [card_image_of_injective _ hφ, octTri_card]

theorem pair_subset_image_iff {φ : Pos → Fin n} (hφ : Function.Injective φ) {x : Fin 3 → Fin 2}
    {u v : Fin n} (huv : u ≠ v) :
    ({u, v} : Finset (Fin n)) ⊆ (octTri x).image φ ↔
      ∃ p q : Pos, p.1 ≠ q.1 ∧ φ p = u ∧ φ q = v ∧ x p.1 = p.2 ∧ x q.1 = q.2 := by
  constructor
  · intro h
    have hu := h (mem_insert_self u {v})
    have hv := h (mem_insert_of_mem (mem_singleton_self v))
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hu
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hv
    rw [mem_octTri] at hp hq
    refine ⟨p, q, fun h1 => huv ?_, rfl, rfl, hp, hq⟩
    have : p = q := Prod.ext h1 (by rw [← hp, ← hq, h1])
    rw [this]
  · rintro ⟨p, q, -, rfl, rfl, hp, hq⟩
    rw [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_image_of_mem _ (mem_octTri.2 hp), mem_image_of_mem _ (mem_octTri.2 hq)⟩

theorem mem_newEdges_iff {φ : Pos → Fin n} {F : Finset Pos} {e : Sym2 (Fin n)} :
    e ∈ newEdges φ F ↔ ∃ p q : Pos, p.1 ≠ q.1 ∧ ¬ (p ∈ F ∧ q ∈ F) ∧ s(φ p, φ q) = e := by
  unfold newEdges
  rw [mem_image]
  constructor
  · rintro ⟨⟨p, q⟩, hpq, rfl⟩
    rw [mem_filter] at hpq
    exact ⟨p, q, hpq.2.1, hpq.2.2, rfl⟩
  · rintro ⟨p, q, h1, h2, rfl⟩
    exact ⟨(p, q), mem_filter.2 ⟨mem_univ _, h1, h2⟩, rfl⟩

theorem mem_newEdges_of {φ : Pos → Fin n} {F : Finset Pos} {p q : Pos} (h : p.1 ≠ q.1)
    (hF : ¬ (p ∈ F ∧ q ∈ F)) : s(φ p, φ q) ∈ newEdges φ F :=
  mem_newEdges_iff.2 ⟨p, q, h, hF, rfl⟩

set_option synthInstance.maxSize 1000 in
theorem octSign_inj_aux : ∀ i j : Fin 3, ∀ x x' : Fin 3 → Fin 2, i ≠ j → x i = x' i →
    x j = x' j → octSign x = octSign x' → x = x' := by
  decide

/-- Two triangles of the same sign of an injective octahedron sharing an edge are equal. -/
theorem eq_of_pair_subset {φ : Pos → Fin n} (hφ : Function.Injective φ) {x x' : Fin 3 → Fin 2}
    {u v : Fin n} (huv : u ≠ v) (h : ({u, v} : Finset (Fin n)) ⊆ (octTri x).image φ)
    (h' : ({u, v} : Finset (Fin n)) ⊆ (octTri x').image φ) (hs : octSign x = octSign x') :
    x = x' := by
  obtain ⟨p, q, hpq, rfl, rfl, hp, hq⟩ := (pair_subset_image_iff hφ huv).1 h
  obtain ⟨p', q', -, hp', hq', hp'', hq''⟩ := (pair_subset_image_iff hφ huv).1 h'
  rw [hφ hp'] at hp''
  rw [hφ hq'] at hq''
  exact octSign_inj_aux _ _ x x' hpq (hp.trans hp''.symm) (hq.trans hq''.symm) hs

theorem octSign_zero : octSign 0 = 1 := by decide

theorem octSign_unitV (j : Fin 3) : octSign (unitV j) = -1 := by
  revert j; decide

theorem unitV_ne_zero (j : Fin 3) : unitV j ≠ 0 := by
  revert j; decide

theorem unitV_injective : Function.Injective unitV := by
  intro i j h; revert i j; decide

theorem img_zero (a w : Fin 3 → Fin n) : (octTri 0).image (emb a w) = triSet a := by
  ext v; simp [octTri, triSet]

theorem img_unitV (a w : Fin 3 → Fin n) (j : Fin 3) :
    (octTri (unitV j)).image (emb a w) = insert (w j) (oppEdge a j) := by
  fin_cases j <;> ext v <;> simp [octTri, unitV, emb, oppEdge] <;> try tauto

@[simp] theorem base2_zero (a : Fin 3 → Fin n) (j : Fin 3) (x : Fin n) :
    base2 a j x 0 = a (j + 1) := rfl

@[simp] theorem base2_one (a : Fin 3 → Fin n) (j : Fin 3) (x : Fin n) :
    base2 a j x 1 = a (j + 2) := rfl

@[simp] theorem base2_two (a : Fin 3 → Fin n) (j : Fin 3) (x : Fin n) : base2 a j x 2 = x := rfl

@[simp] theorem top2_zero (y : Cfg n) (x : Fin n) : top2 y x 0 = y 0 := by simp [top2]

@[simp] theorem top2_one (y : Cfg n) (x : Fin n) : top2 y x 1 = y 1 := by simp [top2]

@[simp] theorem top2_two (y : Cfg n) (x : Fin n) : top2 y x 2 = x := by simp [top2]

theorem img_zero_base2 (a : Fin 3 → Fin n) (j : Fin 3) (x : Fin n) (w : Fin 3 → Fin n) :
    (octTri 0).image (emb (base2 a j x) w) = insert x (oppEdge a j) := by
  rw [img_zero]
  ext v; simp [triSet, oppEdge]; tauto

theorem img_unitV_two_base2 (a : Fin 3 → Fin n) (j : Fin 3) (x : Fin n) (y : Cfg n)
    (x' : Fin n) : (octTri (unitV 2)).image (emb (base2 a j x) (top2 y x')) =
      insert x' (oppEdge a j) := by
  rw [img_unitV]
  simp only [top2_two]
  congr 1

/-! ### The alive signed family -/

section Family

variable {t r : ℕ} (tri : Fin t → Fin 3 → Fin n)
  (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)) (Y₁ : Fin t → Cfg n) (Y₂ : Fin r → Cfg n)

/-- The shallow triangle `(k, j)` after Phase I. -/
def shallow (kj : Fin t × Fin 3) : Finset (Fin n) := insert (Y₁ kj.1 kj.2) (oppEdge (tri kj.1) kj.2)

/-- The shallow triangle `(k, j)` is paired in Phase II. -/
def Paired (k : Fin t) (j : Fin 3) : Prop := ∃ i, (pr i).1 = (k, j) ∨ (pr i).2 = (k, j)

/-- The octahedron of step `s`. -/
def embOf (s : Fin t ⊕ Fin r) : Pos → Fin n := Sum.elim (E1 tri Y₁) (E2 tri pr Y₁ Y₂) s

/-- The triangle of member `a = (s, x)`: `f_x` of the octahedron of step `s`. -/
def triOf (a : (Fin t ⊕ Fin r) × (Fin 3 → Fin 2)) : Finset (Fin n) :=
  (octTri a.2).image (embOf tri pr Y₁ Y₂ a.1)

/-- The sign of member `(s, x)`: `ε_s s(f_x)`. -/
def sgnOf (sg : Fin t → ℤ) (a : (Fin t ⊕ Fin r) × (Fin 3 → Fin 2)) : ℤ :=
  Sum.elim (fun k => -sg k) (fun _ => -1) a.1 * octSign a.2

/-- The member is alive (not cancelled). -/
def AliveP (a : (Fin t ⊕ Fin r) × (Fin 3 → Fin 2)) : Prop :=
  a.2 ≠ 0 ∧ Sum.elim (fun k => ∀ j, a.2 = unitV j → ¬ Paired pr k j) (fun _ => a.2 ≠ unitV 2) a.1

open Classical in
/-- The alive members. -/
noncomputable def alive : Finset ((Fin t ⊕ Fin r) × (Fin 3 → Fin 2)) := univ.filter (AliveP pr)

variable {tri pr Y₁ Y₂}

theorem listing_eq {Φ : Finset (Fin n) → ℤ} {sg : Fin t → ℤ} (hL : IsSignedListing Φ tri sg) :
    Φ = ∑ k, sg k • Pi.single (triSet (tri k)) 1 := by
  funext f
  have h := sum_sign_eq (A := univ) (sgn := sg) (P := fun k => triSet (tri k) = f)
    (fun k _ => hL.sign k)
  have h1 := hL.count_pos f
  have h2 := hL.count_neg f
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  simp_rw [eq_comm (a := f)]
  rw [h]
  simp_rw [and_comm (a := sg _ = 1), and_comm (a := sg _ = -1)]
  rw [h1, h2]
  omega

/-- Splitting the eight triangles of a Phase I octahedron. -/
theorem split_one {M : Type*} [AddCommMonoid M] (P : Fin 3 → Prop) [DecidablePred P]
    (g : (Fin 3 → Fin 2) → M) :
    ∑ x, g x = ∑ x, (if x ≠ 0 ∧ ∀ j, x = unitV j → ¬ P j then g x else 0) + g 0 +
      ∑ j, (if P j then g (unitV j) else 0) := by
  have hpt : ∀ x, g x = (if x ≠ 0 ∧ ∀ j, x = unitV j → ¬ P j then g x else 0) +
      (if x = 0 then g x else 0) + ∑ j, (if x = unitV j ∧ P j then g x else 0) := by
    intro x
    by_cases h0 : x = 0
    · subst h0
      simp [unitV_ne_zero, eq_comm (a := (0 : Fin 3 → Fin 2))]
    · by_cases hu : ∃ j, x = unitV j ∧ P j
      · obtain ⟨j, rfl, hj⟩ := hu
        have hA : ¬ (unitV j ≠ 0 ∧ ∀ j', unitV j = unitV j' → ¬ P j') := fun h => h.2 j rfl hj
        rw [sum_eq_single j]
        · rw [if_neg hA, if_neg h0]; simp [hj]
        · intro b _ hb
          rw [if_neg]
          exact fun h => hb (unitV_injective h.1).symm
        · simp
      · push Not at hu
        rw [if_pos ⟨h0, fun j hj => hu j hj⟩, sum_eq_zero fun j _ => if_neg fun h => hu j h.1 h.2]
        simp [h0]
  conv_lhs => rw [sum_congr rfl fun x _ => hpt x]
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' univ (0 : Fin 3 → Fin 2), sum_comm]
  simp only [mem_univ, if_true]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : P j
  · simp [hj]
  · simp [hj]

/-- Splitting the eight triangles of a Phase II octahedron. -/
theorem split_two {M : Type*} [AddCommMonoid M] (g : (Fin 3 → Fin 2) → M) :
    ∑ x, g x = ∑ x, (if x ≠ 0 ∧ x ≠ unitV 2 then g x else 0) + g 0 + g (unitV 2) := by
  have hpt : ∀ x, g x = (if x ≠ 0 ∧ x ≠ unitV 2 then g x else 0) +
      (if x = 0 then g x else 0) + (if x = unitV 2 then g x else 0) := by
    intro x
    by_cases h0 : x = 0
    · subst h0; simp [unitV_ne_zero 2, (unitV_ne_zero 2).symm]
    · by_cases h2 : x = unitV 2
      · subst h2; simp [unitV_ne_zero 2]
      · simp [h0, h2]
  conv_lhs => rw [sum_congr rfl fun x _ => hpt x]
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' univ (0 : Fin 3 → Fin 2),
    sum_ite_eq' univ (unitV 2)]
  simp

theorem sum_paired {sg : Fin t → ℤ} {S : SimpleGraph (Fin n)} (hP : IsPairing tri sg S pr)
    {M : Type*} [AddCommGroup M] (F : Fin t × Fin 3 → M) [∀ k j, Decidable (Paired pr k j)] :
    ∑ k, ∑ j, (if Paired pr k j then sg k • F (k, j) else 0) =
      ∑ i, F (pr i).1 - ∑ i, F (pr i).2 := by
  classical
  rw [← Fintype.sum_prod_type' (f := fun k j => if Paired pr k j then sg k • F (k, j) else 0),
    ← sum_filter]
  have hset : (univ.filter fun kj : Fin t × Fin 3 => Paired pr kj.1 kj.2) =
      (univ.image fun i => (pr i).1) ∪ (univ.image fun i => (pr i).2) := by
    ext x
    simp only [Paired, mem_filter, mem_univ, true_and, mem_union, mem_image, Prod.mk.eta]
    constructor
    · rintro ⟨i, h | h⟩
      · exact Or.inl ⟨i, h⟩
      · exact Or.inr ⟨i, h⟩
    · rintro (⟨i, h⟩ | ⟨i, h⟩)
      · exact ⟨i, Or.inl h⟩
      · exact ⟨i, Or.inr h⟩
  rw [hset, sum_union]
  · rw [sum_image (fun i _ i' _ h => hP.injp h), sum_image (fun i _ i' _ h => hP.injn h)]
    simp only [hP.pos, hP.neg, one_smul, neg_smul, sum_neg_distrib, sub_eq_add_neg]
  · rw [disjoint_left]
    intro kj h1 h2
    obtain ⟨i, -, rfl⟩ := mem_image.1 h1
    obtain ⟨i', -, h⟩ := mem_image.1 h2
    have := hP.neg i'
    rw [h, hP.pos i] at this
    norm_num at this

/-- **The output as a signed family.** -/
theorem psiAbs_eq_signedSum {Φ : Finset (Fin n) → ℤ} {sg : Fin t → ℤ} {S : SimpleGraph (Fin n)}
    (hL : IsSignedListing Φ tri sg) (hP : IsPairing tri sg S pr) :
    psiAbs tri pr Y₁ Y₂ Φ sg = signedSum (alive pr) (sgnOf sg) (triOf tri pr Y₁ Y₂) := by
  classical
  set g : (Fin t ⊕ Fin r) × (Fin 3 → Fin 2) → Finset (Fin n) → ℤ :=
    fun a => sgnOf sg a • Pi.single (triOf tri pr Y₁ Y₂ a) 1 with hg
  have hR : signedSum (alive pr) (sgnOf sg) (triOf tri pr Y₁ Y₂) =
      ∑ k, ∑ x, (if AliveP pr (Sum.inl k, x) then g (Sum.inl k, x) else 0) +
        ∑ i, ∑ x, (if AliveP pr (Sum.inr i, x) then g (Sum.inr i, x) else 0) := by
    rw [signedSum, alive, sum_filter, Fintype.sum_prod_type, Fintype.sum_sum_type]
  have h1 : ∀ k, (-sg k) • octahedron (E1 tri Y₁ k) =
      ∑ x, (if AliveP pr (Sum.inl k, x) then g (Sum.inl k, x) else 0) +
        (-sg k) • Pi.single (triSet (tri k)) 1 +
        ∑ j, (if Paired pr k j then sg k • Pi.single (shallow tri Y₁ (k, j)) 1 else 0) := by
    intro k
    rw [octahedron, smul_sum, split_one (Paired pr k)]
    congr 1
    · congr 1
      · refine sum_congr rfl fun x _ => ?_
        simp only [AliveP, Sum.elim_inl, hg, sgnOf, triOf, embOf, smul_smul]
      · rw [octSign_zero, one_smul, E1, img_zero]
    · refine sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [octSign_unitV, smul_smul, E1, img_unitV, shallow]
        simp
      · rfl
  have h2 : ∀ i, (-1 : ℤ) • octahedron (E2 tri pr Y₁ Y₂ i) =
      ∑ x, (if AliveP pr (Sum.inr i, x) then g (Sum.inr i, x) else 0) -
        Pi.single (shallow tri Y₁ (pr i).1) 1 + Pi.single (shallow tri Y₁ (pr i).2) 1 := by
    intro i
    rw [octahedron, smul_sum, split_two, sub_eq_add_neg]
    congr 1
    · congr 1
      · refine sum_congr rfl fun x _ => ?_
        simp only [AliveP, Sum.elim_inr, hg, sgnOf, triOf, embOf, smul_smul]
      · rw [octSign_zero, smul_smul, E2, img_zero_base2, shallow]
        simp
    · rw [octSign_unitV, smul_smul, E2, img_unitV_two_base2, shallow, hP.edge i]
      simp
  rw [hR, psiAbs, sum_congr rfl fun k _ => h1 k, sum_congr rfl fun i _ => h2 i,
    sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_sub_distrib,
    sum_paired hP (fun kj : Fin t × Fin 3 =>
      (Pi.single (shallow tri Y₁ kj) (1 : ℤ) : Finset (Fin n) → ℤ)), listing_eq hL]
  simp only [neg_smul, sum_neg_distrib]
  abel

end Family

end Octa

end Keevash
