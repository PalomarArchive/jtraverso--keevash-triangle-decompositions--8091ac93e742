/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.CompOut
public import KeevashRAC.OctaDisj
public import KeevashRAC.ShuffleMu

/-!
# From the output of the two phases to the shuffle stage

Every alive member of sign `-1` has an admissible key (`keyOK_of_neg`): in a negative Phase I step
the unit-vector members are all paired, hence cancelled. For an admissible key `κ` with bottom
labels `zOf κ`, the labels of its associated octahedron are `octE (zOf κ)` (`memLab_eq`), its
triangle is `vtri π (zOf κ)` (`triOf_eq_vtri`), and `zOf κ` is octahedral in `G`
(`isOctahedral_zOf`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset Keevash Keevash.Octa Keevash.Completion

namespace Comp

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]
variable [NeZero n] {π : Fin n → F} {t r : ℕ} (tri : Fin t → Fin 3 → Fin n) (sg : Fin t → ℤ)
  (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)) (h₁ : ℕ → Fin 3 → F) (h₂ : ℕ → Fin 2 → F)

/-- The key of a member. -/
def keyOf : (Fin t ⊕ Fin r) × (Fin 3 → Fin 2) → Key t r
  | (Sum.inl k, x) => Sum.inl (k, x)
  | (Sum.inr i, x) => Sum.inr (i, x)

theorem keyOf_injective : Function.Injective (keyOf (t := t) (r := r)) := by
  rintro ⟨s | s, x⟩ ⟨s' | s', x'⟩ h <;> simp_all [keyOf]

omit [NeZero n] in
/-- **The alive members of sign `-1` have admissible keys.** -/
theorem keyOK_of_neg {Φ : Finset (Fin n) → ℤ} {L : SimpleGraph (Fin n)}
    (hL : IsSignedListing Φ tri sg) (hP : IsPairing tri sg L pr)
    {a : (Fin t ⊕ Fin r) × (Fin 3 → Fin 2)} (ha : a ∈ alive pr) (hs : sgnOf sg a = -1) :
    KeyOK sg (keyOf a) ∧ a.2 ≠ 0 := by
  classical
  obtain ⟨s, x⟩ := a
  have hal : AliveP pr (s, x) := (mem_filter.1 ha).2
  obtain ⟨hx0, hal2⟩ := hal
  refine ⟨?_, hx0⟩
  have hcases := neg_member_cases x hx0
  rcases s with k | i
  · simp only [sgnOf, Sum.elim_inl] at hs
    simp only [Sum.elim_inl] at hal2
    simp only [keyOf, KeyOK]
    rcases hL.sign k with h1 | h1
    · have ho : octSign x = 1 := by rw [h1] at hs; linarith
      exact Or.inl ⟨h1, hcases.1 ho⟩
    · have ho : octSign x = -1 := by rw [h1] at hs; linarith
      rcases hcases.2 ho with h | ⟨j, rfl⟩
      · exact Or.inr ⟨by rw [h1]; decide, h⟩
      · exfalso
        obtain ⟨i, hi⟩ := hP.neg_paired k j h1
        exact hal2 j rfl ⟨i, Or.inr hi⟩
  · simp only [sgnOf, Sum.elim_inr] at hs
    simp only [keyOf, KeyOK]
    exact hcases.1 (by linarith)

/-- The bottom labels of the associated octahedron of a key. -/
def zOf (π : Fin n → F) : Key t r → Fin 3 → F
  | Sum.inl (k, x) => fun j => labI π tri sg k (h₁ k) (octPos1 (sg k) x (j, 0))
  | Sum.inr (i, x) => fun j => labII π tri pr h₁ i (h₂ i) (octPII x (j, 0))

theorem labI_oct {k : Fin t} {x : Fin 3 → Fin 2} (hx : AdmI (sg k) x) (q : Pos) :
    labI π tri sg k (h₁ k) (octPos1 (sg k) x q) = octL (zOf tri sg pr h₁ h₂ π (Sum.inl (k, x))) q := by
  obtain ⟨j, b⟩ := q
  fin_cases b
  · simp [octL, zOf]
  · simp only [octL, zOf, Fin.mk_one, one_ne_zero, ↓reduceIte]
    unfold labI
    rw [octPos1_labels hx j, sval_sadd]

theorem labII_oct {i : Fin r} {x : Fin 3 → Fin 2} (hx : W2 x) (q : Pos) :
    labII π tri pr h₁ i (h₂ i) (octPII x q) = octL (zOf tri sg pr h₁ h₂ π (Sum.inr (i, x))) q := by
  obtain ⟨j, b⟩ := q
  fin_cases b
  · simp [octL, zOf]
  · simp only [octL, zOf, Fin.mk_one, one_ne_zero, ↓reduceIte]
    unfold labII
    rw [show shapeII.vx (octPII x (j, 1)) = sadd (shapeII.vx (octPII x (j + 1, 0)))
      (shapeII.vx (octPII x (j + 2, 0))) from octPII_labels x hx j, sval_sadd]

/-- **The labels of the associated octahedron of an admissible key.** -/
theorem memLab_eq {κ : Key t r} (hκ : KeyOK sg κ) :
    memLab tri sg pr h₁ h₂ π κ = octE (zOf tri sg pr h₁ h₂ π κ) := by
  rcases κ with ⟨k, x⟩ | ⟨i, x⟩
  · simp only [memLab, octE, octPairs, image_image]
    refine image_congr fun pq _ => ?_
    simp only [Function.comp, Sym2.map_mk, labI_oct tri sg pr h₁ h₂ hκ]
  · simp only [memLab, octE, octPairs, image_image]
    refine image_congr fun pq _ => ?_
    simp only [Function.comp, Sym2.map_mk, labII_oct tri sg pr h₁ h₂ hκ]

theorem vtri_eq_triple {K : Fin 3 → Fin n} {z : Fin 3 → F} (hπ : Function.Injective π)
    (hK : ∀ j, π (K j) = z j) : vtri π z = {K 0, K 1, K 2} := by
  ext w
  rw [mem_vtri, mem_insert, mem_insert, mem_singleton]
  constructor
  · rintro ⟨j, hj⟩
    have hw : w = K j := hπ (hj.trans (hK j).symm)
    fin_cases j
    · exact Or.inl hw
    · exact Or.inr (Or.inl hw)
    · exact Or.inr (Or.inr hw)
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, hK 0⟩, ⟨1, hK 1⟩, ⟨2, hK 2⟩]

variable {Gs L : SimpleGraph (Fin n)} [DecidableRel Gs.Adj]

/-- **The triangle and the octahedron of an admissible key.** -/
theorem key_spec (hπ : Function.Injective π) (hR : RunsOK Gs tri sg pr h₁ h₂ π)
    {a : (Fin t ⊕ Fin r) × (Fin 3 → Fin 2)} (hκ : KeyOK sg (keyOf a)) (ha0 : a.2 ≠ 0) :
    ∃ K : Fin 3 × Fin 2 → Fin n, Function.Injective K ∧
      (∀ p q : Fin 3 × Fin 2, p.1 ≠ q.1 → Gs.Adj (K p) (K q)) ∧
      (∀ q, π (K q) = octL (zOf tri sg pr h₁ h₂ π (keyOf a)) q) ∧
      triOf tri pr (topI π h₁) (topII π h₂) a = vtri π (zOf tri sg pr h₁ h₂ π (keyOf a)) ∧
      zOf tri sg pr h₁ h₂ π (keyOf a) 0 + zOf tri sg pr h₁ h₂ π (keyOf a) 1 +
        zOf tri sg pr h₁ h₂ π (keyOf a) 2 ≠ 0 := by
  obtain ⟨s, x⟩ := a
  rcases s with k | i
  · simp only [keyOf, KeyOK] at hκ ⊢
    obtain ⟨hinj, hadj, -, htri, hsum⟩ := memOct1_spec tri sg pr h₁ h₂ hπ hR k hκ ha0
    have hpi : ∀ q, π (octK1 tri sg h₁ π k x q) = octL (zOf tri sg pr h₁ h₂ π (Sum.inl (k, x))) q := by
      intro q
      obtain ⟨y, hy⟩ := (hR.good1 k).1.1 (octPos1 (sg k) x q)
      unfold octK1
      rw [← labI_oct tri sg pr h₁ h₂ hκ q,
        show labI π tri sg k (h₁ k) (octPos1 (sg k) x q) = π y from hy.symm, vOf_apply hπ]
    have hb : ∀ j, π (octK1 tri sg h₁ π k x (j, 0)) = zOf tri sg pr h₁ h₂ π (Sum.inl (k, x)) j := by
      intro j; rw [hpi]; simp [octL]
    refine ⟨octK1 tri sg h₁ π k x, hinj, hadj, hpi, ?_, ?_⟩
    · rw [htri, vtri_eq_triple (K := fun j => octK1 tri sg h₁ π k x (j, 0)) hπ hb]
    · rw [← hb 0, ← hb 1, ← hb 2]; exact hsum
  · simp only [keyOf, KeyOK] at hκ ⊢
    obtain ⟨hinj, hadj, -, htri, hsum⟩ := memOct2_spec tri sg pr h₁ h₂ hπ hR i hκ
    have hpi : ∀ q, π (octK2 tri pr h₁ h₂ π i x q) =
        octL (zOf tri sg pr h₁ h₂ π (Sum.inr (i, x))) q := by
      intro q
      obtain ⟨y, hy⟩ := (hR.good2 i).1.1 (octPII x q)
      unfold octK2
      rw [← labII_oct tri sg pr h₁ h₂ hκ q,
        show labII π tri pr h₁ i (h₂ i) (octPII x q) = π y from hy.symm, vOf_apply hπ]
    have hb : ∀ j, π (octK2 tri pr h₁ h₂ π i x (j, 0)) =
        zOf tri sg pr h₁ h₂ π (Sum.inr (i, x)) j := by
      intro j; rw [hpi]; simp [octL]
    refine ⟨octK2 tri pr h₁ h₂ π i x, hinj, hadj, hpi, ?_, ?_⟩
    · rw [htri, vtri_eq_triple (K := fun j => octK2 tri pr h₁ h₂ π i x (j, 0)) hπ hb]
    · rw [← hb 0, ← hb 1, ← hb 2]; exact hsum

/-- **The bottom labels of an admissible key are octahedral in `G`.** -/
theorem isOctahedral_zOf {G : SimpleGraph (Fin n)} (hGs : Gs ≤ G) (hπ : Function.Injective π)
    (hR : RunsOK Gs tri sg pr h₁ h₂ π)
    {a : (Fin t ⊕ Fin r) × (Fin 3 → Fin 2)} (hκ : KeyOK sg (keyOf a)) (ha0 : a.2 ≠ 0) :
    IsOctahedral G π (zOf tri sg pr h₁ h₂ π (keyOf a)) := by
  obtain ⟨K, hinj, hadj, hpi, -, hsum⟩ := key_spec tri sg pr h₁ h₂ hπ hR hκ ha0
  refine ⟨hsum, K, hinj, fun j => ⟨?_, ?_⟩, fun p q hpq => hGs (hadj p q hpq)⟩
  · rw [hpi]; simp [octL]
  · rw [hpi]; simp [octL]

/-- All the octahedron labels of admissible keys. -/
noncomputable def Dall (π : Fin n → F) : Finset (Sym2 F) := by
  classical
  exact (univ.filter (KeyOK (t := t) (r := r) sg)).biUnion (memLab tri sg pr h₁ h₂ π)

/-- **Completion, part 1, applied to the output of the two phases.** For a family `M₂` of
triangles of alive members of sign `-1` (the output `negTri` of `comp_out`), if the bottom
triangles of the keys have at least `Nc` shuffles and the octahedra are suitably bounded, there are `M₃`,
`M₄` as required by Strategy 2.2 with `M₂ ⊆ M₄`. -/
theorem completion_shuffles (hπ : Function.Injective π) (hR : RunsOK Gs tri sg pr h₁ h₂ π)
    {Φ : Finset (Fin n) → ℤ} (hL : IsSignedListing Φ tri sg) (hP : IsPairing tri sg L pr)
    {G : SimpleGraph (Fin n)} (hGs : Gs ≤ G) (M₂ : Finset (Finset (Fin n)))
    (hneg : ∀ T' ∈ M₂, ∃ a ∈ alive pr, sgnOf sg a = -1 ∧
      triOf tri pr (topI π h₁) (topII π h₂) a = T')
    {Nc : ℝ} (hNc : 0 < Nc)
    (hkey : ∀ {a : (Fin t ⊕ Fin r) × (Fin 3 → Fin 2)}, KeyOK sg (keyOf a) → a.2 ≠ 0 →
      Nc ≤ shuffleCount Gs π (zOf tri sg pr h₁ h₂ π (keyOf a)))
    {DD LD : ℕ} (hDD : ∀ u, degCnt (Dall tri sg pr h₁ h₂ π) u ≤ DD)
    (hLD : ∀ l, lineCnt (Dall tri sg pr h₁ h₂ π) l ≤ LD)
    (hexcl : 180 * (2 * ((Dall tri sg pr h₁ h₂ π).card + 180 * M₂.card) +
        (2 * (LD + blS F M₂.card Nc LD) + 2 * (DD + bvS F M₂.card Nc DD)) * Fintype.card F) ≤
      Nc / 2) :
    ∃ M₃ M₄ : Finset (Finset (Fin n)),
      (∀ u v : Fin n, u ≠ v → cover M₃ {u, v} = cover M₄ {u, v}) ∧
      (∀ u v : Fin n, u ≠ v → cover M₃ {u, v} ≤ 1) ∧
      (∀ T' ∈ M₃, T' ∈ Gs.cliqueFinset 3 ∧ ∑ v ∈ T', π v = 0) ∧
      (∀ T' ∈ M₄, T' ∈ Gs.cliqueFinset 3) ∧ M₂ ⊆ M₄ := by
  classical
  choose A hAal hAs hAt using hneg
  set T := M₂.card with hT
  let a : ∀ s, s < T → (Fin t ⊕ Fin r) × (Fin 3 → Fin 2) := fun s hs =>
    A (M₂.equivFin.symm ⟨s, hs⟩).1 (M₂.equivFin.symm ⟨s, hs⟩).2
  let z : ℕ → Fin 3 → F := fun s =>
    if hs : s < T then zOf tri sg pr h₁ h₂ π (keyOf (a s hs)) else 0
  have hz : ∀ s (hs : s < T), z s = zOf tri sg pr h₁ h₂ π (keyOf (a s hs)) :=
    fun s hs => dif_pos hs
  have hok : ∀ s (hs : s < T), KeyOK sg (keyOf (a s hs)) ∧ (a s hs).2 ≠ 0 := fun s hs =>
    keyOK_of_neg tri sg pr hL hP (hAal _ _) (hAs _ _)
  have htri : ∀ s (hs : s < T), triOf tri pr (topI π h₁) (topII π h₂) (a s hs) =
      (M₂.equivFin.symm ⟨s, hs⟩).1 := fun s hs => hAt _ _
  have hD : ∀ s < T, octE (z s) ⊆ Dall tri sg pr h₁ h₂ π := by
    intro s hs e he
    rw [hz s hs, ← memLab_eq tri sg pr h₁ h₂ (hok s hs).1] at he
    unfold Dall
    exact mem_biUnion.2 ⟨_, mem_filter.2 ⟨mem_univ _, (hok s hs).1⟩, he⟩
  have hO : ∀ s < T, ∀ s' < T, s ≠ s' → Disjoint (octE (z s)) (octE (z s')) := by
    intro s hs s' hs' hne
    rw [hz s hs, hz s' hs', ← memLab_eq tri sg pr h₁ h₂ (hok s hs).1,
      ← memLab_eq tri sg pr h₁ h₂ (hok s' hs').1]
    refine memLab_disjoint tri sg pr h₁ h₂ hR hP (hok s hs).1 (hok s' hs').1 fun heq => hne ?_
    have e1 : (M₂.equivFin.symm ⟨s, hs⟩).1 = (M₂.equivFin.symm ⟨s', hs'⟩).1 := by
      rw [← htri s hs, ← htri s' hs', keyOf_injective heq]
    have e2 := M₂.equivFin.symm.injective (Subtype.ext e1)
    exact congrArg Fin.val e2
  have hcount : ∀ s < T, Nc ≤ shuffleCount Gs π (z s) := by
    intro s hs
    rw [hz s hs]
    exact hkey (hok s hs).1 (hok s hs).2
  obtain ⟨h, h1, h2, h3, h4, h5⟩ :=
    shuffle_stage π Gs z (Dall tri sg pr h₁ h₂ π) hπ hD hO hNc hcount hDD hLD hexcl
  refine ⟨M3out π T z h, M4out π T z h, h1, h2, h3, h4, fun T' hT' => ?_⟩
  set s := M₂.equivFin ⟨T', hT'⟩ with hsdef
  have hs : (s : ℕ) < T := s.2
  have hmem := h5 s hs
  rw [hz s hs] at hmem
  obtain ⟨-, -, -, -, hvt, -⟩ := key_spec tri sg pr h₁ h₂ hπ hR (hok s hs).1 (hok s hs).2
  rw [← hvt, htri s hs] at hmem
  have e3 : M₂.equivFin.symm ⟨(s : ℕ), hs⟩ = ⟨T', hT'⟩ := by
    rw [show (⟨(s : ℕ), hs⟩ : Fin T) = s from rfl, hsdef, Equiv.symm_apply_apply]
  rw [e3] at hmem
  exact hmem

end Comp

end KeevashRAC
