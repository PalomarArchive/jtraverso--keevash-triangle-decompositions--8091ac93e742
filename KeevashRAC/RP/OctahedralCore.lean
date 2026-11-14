/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.OctahedralIdentity

/-! # Deterministic correctness of the Octahedral Elimination Algorithm

Assume the validity conditions `Valid` (injective octahedra; new edges in `G*`, not old, and
distinct for distinct steps), a signed listing of `Φ` and a pairing.  Then the output
`Ψ = psiAbs …` satisfies the conclusion of Hole (`core_output`):
`∂₂ Ψ = ∂₂ Φ = S`, `Ψ ∈ {-1, 0, 1}`, `Ψ = 0` outside `K₃(G*)`, `M^o, M^i` edge-disjoint with
`cover M^o = S + cover M^i`, and every edge of `⋃ M^o` is an edge of `S`, of `Γ` or of `Γ'`.

By `psiAbs_eq_signedSum` and `signed_hole`, it suffices that every edge `e` lies in at most one
positive alive member (`posCnt_le_one`):
* if `e` is an old edge, no negative alive member contains `e` (the negative shallow triangles are
  all paired), so the number of positive ones is `∂₂ Ψ (e) = S(e) ≤ 1`;
* otherwise any two positive alive members containing `e` coincide (`pos_unique`): `e` is a new
  edge of a unique step, and the only interaction between steps is that a positive shallow
  triangle of Phase I containing `e` is replaced, when it is paired, by the unique positive
  triangle of the Phase II octahedron containing `e`.
-/

@[expose] public section

namespace Keevash

namespace Octa

open Finset

variable {n : ℕ}

/-! ### Finite facts about `{0,1}³` and positions -/

theorem octSign_cases : ∀ x : Fin 3 → Fin 2, octSign x = 1 ∨ octSign x = -1 := by decide

set_option synthInstance.maxSize 1000 in
theorem exists_unitV_of_two_zero : ∀ i j : Fin 3, ∀ x : Fin 3 → Fin 2, i ≠ j → x i = 0 →
    x j = 0 → x ≠ 0 → ∃ r, r ≠ i ∧ r ≠ j ∧ x = unitV r := by
  decide

theorem eq_zero_or_unitV_two : ∀ x : Fin 3 → Fin 2, x 0 = 0 → x 1 = 0 → x = 0 ∨ x = unitV 2 := by
  decide

set_option synthInstance.maxSize 1000 in
theorem eq_unitV_two_of_sign : ∀ c : Fin 3, ∀ x : Fin 3 → Fin 2, c ≠ 2 → x 2 = 1 → x c = 0 →
    octSign x = -1 → x = unitV 2 := by
  decide

theorem fin3_pair : ∀ a b : Fin 3, a ≠ 2 → b ≠ 2 → a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  decide

set_option synthInstance.maxSize 1000 in
theorem fixed2_cases : ∀ p q : Pos, p ∈ fixed2 → q ∈ fixed2 → p.1 ≠ q.1 →
    (p.1 ≠ 2 ∧ q.1 ≠ 2 ∧ p.2 = 0 ∧ q.2 = 0) ∨ (p.1 ≠ 2 ∧ p.2 = 0 ∧ q = (2, 0)) ∨
      (q.1 ≠ 2 ∧ q.2 = 0 ∧ p = (2, 0)) ∨ (p.1 ≠ 2 ∧ p.2 = 0 ∧ q = (2, 1)) ∨
      (q.1 ≠ 2 ∧ q.2 = 0 ∧ p = (2, 1)) := by
  decide

theorem add_one_add_ne : ∀ j c : Fin 3, c ≠ 2 → j + 1 + c ≠ j := by decide

theorem add_one_ne' : ∀ j : Fin 3, j + 1 ≠ j := by decide

theorem add_two_ne' : ∀ j : Fin 3, j + 2 ≠ j := by decide

theorem add_one_add_cases : ∀ j c : Fin 3, c ≠ 2 → j + 1 + c = j + 1 ∨ j + 1 + c = j + 2 := by
  decide

theorem eq_add_one_add : ∀ j m : Fin 3, m ≠ j → ∃ c, c ≠ 2 ∧ m = j + 1 + c := by decide

theorem base2_of_ne_two (a : Fin 3 → Fin n) (j : Fin 3) (x : Fin n) {c : Fin 3} (hc : c ≠ 2) :
    base2 a j x c = a (j + 1 + c) := by
  fin_cases c
  · simp
  · simp only [Fin.mk_one, base2_one]; congr 1; revert j; decide
  · exact absurd rfl hc

theorem mem_oppEdge {a : Fin 3 → Fin n} {j : Fin 3} {v : Fin n} :
    v ∈ oppEdge a j ↔ v = a (j + 1) ∨ v = a (j + 2) := by
  simp [oppEdge]

theorem oppEdge_subset_triSet (a : Fin 3 → Fin n) (j : Fin 3) : oppEdge a j ⊆ triSet a := by
  intro v hv
  rw [mem_oppEdge] at hv
  have : ∀ m : Fin 3, a m ∈ triSet a := fun m => by fin_cases m <;> simp [triSet]
  rcases hv with rfl | rfl <;> exact this _

theorem mem_triSet_self (a : Fin 3 → Fin n) (m : Fin 3) : a m ∈ triSet a := by
  fin_cases m <;> simp [triSet]

theorem mem_oldEdges {t : ℕ} {tri : Fin t → Fin 3 → Fin n} {u v : Fin n} :
    s(u, v) ∈ oldEdges tri ↔ u ≠ v ∧ ∃ k, u ∈ triSet (tri k) ∧ v ∈ triSet (tri k) := by
  simp [oldEdges]

/-! ### Classification of the edges of the members -/

section Members

variable {t r : ℕ} {tri : Fin t → Fin 3 → Fin n}
  {pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)} {Y₁ : Fin t → Cfg n} {Y₂ : Fin r → Cfg n}

theorem new1_mem (k : Fin t) {p q : Pos} (h : p.1 ≠ q.1) (hq : q.2 = 1) :
    s(E1 tri Y₁ k p, E1 tri Y₁ k q) ∈ newEdges (E1 tri Y₁ k) fixed1 :=
  mem_newEdges_of h (by simp [fixed1, hq])

/-- An edge of a Phase I member is an old edge or a new edge of its step. -/
theorem inl_edge {k : Fin t} (hinj : Function.Injective (E1 tri Y₁ k)) {x : Fin 3 → Fin 2}
    {u v : Fin n} (huv : u ≠ v) (h : ({u, v} : Finset (Fin n)) ⊆ triOf tri pr Y₁ Y₂ (Sum.inl k, x)) :
    s(u, v) ∈ oldEdges tri ∨ s(u, v) ∈ newEdges (E1 tri Y₁ k) fixed1 := by
  obtain ⟨p, q, hpq, rfl, rfl, hp, hq⟩ := (pair_subset_image_iff hinj huv).1 h
  by_cases hF : p ∈ fixed1 ∧ q ∈ fixed1
  · left
    simp only [fixed1, mem_filter, mem_univ, true_and] at hF
    rw [mem_oldEdges]
    have hu : E1 tri Y₁ k p = tri k p.1 := by simp [E1, emb, hF.1]
    have hv : E1 tri Y₁ k q = tri k q.1 := by simp [E1, emb, hF.2]
    rw [hu, hv] at huv ⊢
    exact ⟨huv, k, mem_triSet_self _ _, mem_triSet_self _ _⟩
  · exact Or.inr (mem_newEdges_of hpq hF)

/-- A Phase I member containing a non-new old edge is a shallow triangle `unitV r` and the
edge is its old edge. -/
theorem inl_old {k : Fin t} (hinj : Function.Injective (E1 tri Y₁ k)) {x : Fin 3 → Fin 2}
    (hx : x ≠ 0) {u v : Fin n} (huv : u ≠ v)
    (h : ({u, v} : Finset (Fin n)) ⊆ triOf tri pr Y₁ Y₂ (Sum.inl k, x))
    (hnew : s(u, v) ∉ newEdges (E1 tri Y₁ k) fixed1) :
    ∃ m, x = unitV m ∧ ({u, v} : Finset (Fin n)) = oppEdge (tri k) m := by
  obtain ⟨p, q, hpq, rfl, rfl, hp, hq⟩ := (pair_subset_image_iff hinj huv).1 h
  have hF : p ∈ fixed1 ∧ q ∈ fixed1 := by
    by_contra hF; exact hnew (mem_newEdges_of hpq hF)
  simp only [fixed1, mem_filter, mem_univ, true_and] at hF
  rw [hF.1] at hp
  rw [hF.2] at hq
  obtain ⟨m, hm1, hm2, rfl⟩ := exists_unitV_of_two_zero _ _ x hpq hp hq hx
  refine ⟨m, rfl, ?_⟩
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only at hF hm1 hm2 hpq
  rw [hF.1, hF.2]
  simp only [E1, emb_bot, oppEdge]
  obtain ⟨c, hc, rfl⟩ := eq_add_one_add m p1 hm1.symm
  obtain ⟨c', hc', rfl⟩ := eq_add_one_add m q1 hm2.symm
  rcases add_one_add_cases m c hc with h1 | h1 <;> rcases add_one_add_cases m c' hc' with h2 | h2
  · exact absurd (h1.trans h2.symm) hpq
  · rw [h1, h2]
  · rw [h1, h2, pair_comm]
  · exact absurd (h1.trans h2.symm) hpq

theorem triOf_inl_unitV (k : Fin t) (j : Fin 3) :
    triOf tri pr Y₁ Y₂ (Sum.inl k, unitV j) = shallow tri Y₁ (k, j) := by
  simp [triOf, embOf, E1, img_unitV, shallow]

theorem sgnOf_inl_unitV (sg : Fin t → ℤ) (k : Fin t) (j : Fin 3) :
    sgnOf (r := r) sg (Sum.inl k, unitV j) = sg k := by
  simp [sgnOf, octSign_unitV]

/-- The edges of a Phase II member. -/
theorem inr_edge {i : Fin r} (hinj : Function.Injective (E2 tri pr Y₁ Y₂ i))
    (hedge : oppEdge (tri (pr i).1.1) (pr i).1.2 = oppEdge (tri (pr i).2.1) (pr i).2.2)
    {x : Fin 3 → Fin 2} {u v : Fin n} (huv : u ≠ v)
    (h : ({u, v} : Finset (Fin n)) ⊆ triOf tri pr Y₁ Y₂ (Sum.inr i, x)) :
    (x 0 = 0 ∧ x 1 = 0 ∧ s(u, v) ∈ oldEdges tri) ∨
    ((∃ c, c ≠ 2 ∧ x c = 0) ∧ x 2 = 0 ∧ s(u, v) ∈ newEdges (E1 tri Y₁ (pr i).1.1) fixed1 ∧
      ({u, v} : Finset (Fin n)) ⊆ shallow tri Y₁ (pr i).1) ∨
    ((∃ c, c ≠ 2 ∧ x c = 0) ∧ x 2 = 1 ∧ s(u, v) ∈ newEdges (E1 tri Y₁ (pr i).2.1) fixed1) ∨
    s(u, v) ∈ newEdges (E2 tri pr Y₁ Y₂ i) fixed2 := by
  obtain ⟨p, q, hpq, rfl, rfl, hp, hq⟩ := (pair_subset_image_iff hinj huv).1 h
  -- the three kinds of fixed-fixed edges
  have hxp : ∀ c : Fin 3, c ≠ 2 →
      s(E2 tri pr Y₁ Y₂ i (c, 0), E2 tri pr Y₁ Y₂ i (2, 0)) ∈
        newEdges (E1 tri Y₁ (pr i).1.1) fixed1 ∧
      ({E2 tri pr Y₁ Y₂ i (c, 0), E2 tri pr Y₁ Y₂ i (2, 0)} : Finset (Fin n)) ⊆
        shallow tri Y₁ (pr i).1 := by
    intro c hc
    have e1 : E2 tri pr Y₁ Y₂ i (c, 0) = E1 tri Y₁ (pr i).1.1 ((pr i).1.2 + 1 + c, 0) := by
      simp [E2, E1, base2_of_ne_two _ _ _ hc]
    have e2 : E2 tri pr Y₁ Y₂ i (2, 0) = E1 tri Y₁ (pr i).1.1 ((pr i).1.2, 1) := by
      simp [E2, E1]
    rw [e1, e2]
    refine ⟨new1_mem _ (add_one_add_ne _ c hc) rfl, ?_⟩
    rw [insert_subset_iff, singleton_subset_iff]
    simp only [E1, emb_bot, emb_top, shallow]
    refine ⟨mem_insert_of_mem ?_, mem_insert_self _ _⟩
    rw [mem_oppEdge]
    rcases add_one_add_cases (pr i).1.2 c hc with h1 | h1 <;> rw [h1] <;> simp
  have hxn : ∀ c : Fin 3, c ≠ 2 →
      s(E2 tri pr Y₁ Y₂ i (c, 0), E2 tri pr Y₁ Y₂ i (2, 1)) ∈
        newEdges (E1 tri Y₁ (pr i).2.1) fixed1 := by
    intro c hc
    have hmem : E2 tri pr Y₁ Y₂ i (c, 0) ∈ oppEdge (tri (pr i).2.1) (pr i).2.2 := by
      rw [← hedge]
      simp only [E2, emb_bot, base2_of_ne_two _ _ _ hc, mem_oppEdge]
      rcases add_one_add_cases (pr i).1.2 c hc with h1 | h1 <;> rw [h1] <;> simp
    rw [mem_oppEdge] at hmem
    have e2 : E2 tri pr Y₁ Y₂ i (2, 1) = E1 tri Y₁ (pr i).2.1 ((pr i).2.2, 1) := by
      simp [E2, E1]
    rw [e2]
    rcases hmem with h1 | h1
    · rw [h1, show tri (pr i).2.1 ((pr i).2.2 + 1) = E1 tri Y₁ (pr i).2.1 ((pr i).2.2 + 1, 0) by
        simp [E1]]
      exact new1_mem _ (add_one_ne' _) rfl
    · rw [h1, show tri (pr i).2.1 ((pr i).2.2 + 2) = E1 tri Y₁ (pr i).2.1 ((pr i).2.2 + 2, 0) by
        simp [E1]]
      exact new1_mem _ (add_two_ne' _) rfl
  by_cases hF : p ∈ fixed2 ∧ q ∈ fixed2
  · rcases fixed2_cases p q hF.1 hF.2 hpq with h1 | h1 | h1 | h1 | h1
    · left
      obtain ⟨p1, p2⟩ := p
      obtain ⟨q1, q2⟩ := q
      simp only at h1 hp hq hpq
      obtain ⟨hp1, hq1, rfl, rfl⟩ := h1
      rcases fin3_pair p1 q1 hp1 hq1 hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨hp, hq, mem_oldEdges.2 ⟨huv, (pr i).1.1, ?_, ?_⟩⟩ <;>
        · simp only [E2, emb_bot, base2_zero, base2_one]
          exact mem_triSet_self _ _
      · refine ⟨hq, hp, mem_oldEdges.2 ⟨huv, (pr i).1.1, ?_, ?_⟩⟩ <;>
        · simp only [E2, emb_bot, base2_zero, base2_one]
          exact mem_triSet_self _ _
    · right; left
      obtain ⟨p1, p2⟩ := p
      simp only at h1 hp
      obtain ⟨hp1, rfl, rfl⟩ := h1
      simp only at hq
      exact ⟨⟨p1, hp1, hp⟩, hq, hxp p1 hp1⟩
    · right; left
      obtain ⟨q1, q2⟩ := q
      simp only at h1 hq
      obtain ⟨hq1, rfl, rfl⟩ := h1
      simp only at hp
      rw [Sym2.eq_swap, pair_comm]
      exact ⟨⟨q1, hq1, hq⟩, hp, hxp q1 hq1⟩
    · right; right; left
      obtain ⟨p1, p2⟩ := p
      simp only at h1 hp
      obtain ⟨hp1, rfl, rfl⟩ := h1
      simp only at hq
      exact ⟨⟨p1, hp1, hp⟩, hq, hxn p1 hp1⟩
    · right; right; left
      obtain ⟨q1, q2⟩ := q
      simp only at h1 hq
      obtain ⟨hq1, rfl, rfl⟩ := h1
      simp only at hp
      rw [Sym2.eq_swap]
      exact ⟨⟨q1, hq1, hq⟩, hp, hxn q1 hq1⟩
  · exact Or.inr (Or.inr (Or.inr (mem_newEdges_of hpq hF)))

end Members

/-! ### Uniqueness of positive members on a non-old edge -/

section Main

variable {t r : ℕ} {tri : Fin t → Fin 3 → Fin n}
  {pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)} {Y₁ : Fin t → Cfg n} {Y₂ : Fin r → Cfg n}
  {Φ : Finset (Fin n) → ℤ} {sg : Fin t → ℤ} {S Gs : SimpleGraph (Fin n)}

theorem mem_alive_inl {k : Fin t} {x : Fin 3 → Fin 2} :
    (Sum.inl k, x) ∈ alive (r := r) pr ↔ x ≠ 0 ∧ ∀ j, x = unitV j → ¬ Paired pr k j := by
  simp [alive, AliveP]

theorem mem_alive_inr {i : Fin r} {x : Fin 3 → Fin 2} :
    (Sum.inr i, x) ∈ alive (t := t) pr ↔ x ≠ 0 ∧ x ≠ unitV 2 := by
  simp [alive, AliveP]

theorem sgnOf_inl (k : Fin t) (x : Fin 3 → Fin 2) :
    sgnOf (r := r) sg (Sum.inl k, x) = -sg k * octSign x := rfl

theorem sgnOf_inr (i : Fin r) (x : Fin 3 → Fin 2) :
    sgnOf (t := t) sg (Sum.inr i, x) = -octSign x := by simp [sgnOf]

theorem triOf_inl (k : Fin t) (x : Fin 3 → Fin 2) :
    triOf tri pr Y₁ Y₂ (Sum.inl k, x) = (octTri x).image (E1 tri Y₁ k) := rfl

theorem triOf_inr (i : Fin r) (x : Fin 3 → Fin 2) :
    triOf tri pr Y₁ Y₂ (Sum.inr i, x) = (octTri x).image (E2 tri pr Y₁ Y₂ i) := rfl

/-- A positive alive Phase II member containing `uv`: `uv` is a new edge of its step, or a new
edge of the Phase I step of the positive paired shallow triangle, contained in that triangle. -/
theorem inr_pos (hP : IsPairing tri sg S pr) (hV : Valid tri pr Y₁ Y₂ Gs) {i : Fin r}
    {x : Fin 3 → Fin 2} {u v : Fin n} (huv : u ≠ v) (ha : (Sum.inr i, x) ∈ alive (t := t) pr)
    (hs : sgnOf sg (Sum.inr i, x) = 1)
    (h : ({u, v} : Finset (Fin n)) ⊆ triOf tri pr Y₁ Y₂ (Sum.inr i, x)) :
    s(u, v) ∈ newEdges (E2 tri pr Y₁ Y₂ i) fixed2 ∨
      (s(u, v) ∈ newEdges (E1 tri Y₁ (pr i).1.1) fixed1 ∧
        ({u, v} : Finset (Fin n)) ⊆ shallow tri Y₁ (pr i).1) := by
  rw [mem_alive_inr] at ha
  rw [sgnOf_inr (t := t)] at hs
  rcases inr_edge (hV.inj2 i) (hP.edge i) huv h with ⟨h0, h1, -⟩ | ⟨-, -, hn, hsh⟩ |
      ⟨⟨c, hc, hxc⟩, hx2, -⟩ | hn
  · rcases eq_zero_or_unitV_two x h0 h1 with h | h
    · exact absurd h ha.1
    · exact absurd h ha.2
  · exact Or.inr ⟨hn, hsh⟩
  · exact absurd (eq_unitV_two_of_sign c x hc hx2 hxc (by linarith)) ha.2
  · exact Or.inl hn

theorem eq_of_new1 (hV : Valid tri pr Y₁ Y₂ Gs) {k k' : Fin t} {e : Sym2 (Fin n)}
    (h : e ∈ newEdges (E1 tri Y₁ k) fixed1) (h' : e ∈ newEdges (E1 tri Y₁ k') fixed1) : k = k' := by
  by_contra hne
  exact hV.disj11 k k' hne e h h'

theorem eq_of_new2 (hV : Valid tri pr Y₁ Y₂ Gs) {i i' : Fin r} {e : Sym2 (Fin n)}
    (h : e ∈ newEdges (E2 tri pr Y₁ Y₂ i) fixed2) (h' : e ∈ newEdges (E2 tri pr Y₁ Y₂ i') fixed2) :
    i = i' := by
  by_contra hne
  exact hV.disj22 i i' hne e h h'

theorem sign_eq_of_inl {k : Fin t} {x x' : Fin 3 → Fin 2} (hsg : sg k = 1 ∨ sg k = -1)
    (h : -sg k * octSign x = 1) (h' : -sg k * octSign x' = 1) : octSign x = octSign x' := by
  rcases hsg with hs | hs <;> rw [hs] at h h' <;> linarith

theorem inl_inr_false (hL : IsSignedListing Φ tri sg) (hP : IsPairing tri sg S pr)
    (hV : Valid tri pr Y₁ Y₂ Gs) {u v : Fin n} (huv : u ≠ v) (hnold : s(u, v) ∉ oldEdges tri)
    {k : Fin t} {x : Fin 3 → Fin 2} {i : Fin r} {x' : Fin 3 → Fin 2}
    (ha : (Sum.inl k, x) ∈ alive pr) (hb : (Sum.inr i, x') ∈ alive pr)
    (hsa : sgnOf (r := r) sg (Sum.inl k, x) = 1) (hsb : sgnOf (t := t) sg (Sum.inr i, x') = 1)
    (hea : ({u, v} : Finset (Fin n)) ⊆ triOf tri pr Y₁ Y₂ (Sum.inl k, x))
    (heb : ({u, v} : Finset (Fin n)) ⊆ triOf tri pr Y₁ Y₂ (Sum.inr i, x')) : False := by
  have hnk := (inl_edge (hV.inj1 k) huv hea).resolve_left hnold
  rcases inr_pos hP hV huv hb hsb heb with hn | ⟨hn, hsh⟩
  · exact hV.disj12 k i _ hnk hn
  · have hk : (pr i).1.1 = k := eq_of_new1 hV hn hnk
    have hsgk : sg k = 1 := hk ▸ hP.pos i
    rw [sgnOf_inl (r := r), hsgk] at hsa
    rw [triOf_inl] at hea
    have hsh' : ({u, v} : Finset (Fin n)) ⊆ (octTri (unitV (pr i).1.2)).image (E1 tri Y₁ k) := by
      rw [← triOf_inl (r := r) (pr := pr) (Y₂ := Y₂), triOf_inl_unitV, ← hk]
      exact hsh
    have hx : x = unitV (pr i).1.2 :=
      eq_of_pair_subset (hV.inj1 k) huv hea hsh' (by rw [octSign_unitV]; linarith)
    exact (mem_alive_inl.1 ha).2 _ hx ⟨i, Or.inl (Prod.ext hk rfl)⟩

theorem inr_inr_eq (hP : IsPairing tri sg S pr) (hV : Valid tri pr Y₁ Y₂ Gs) {u v : Fin n}
    (huv : u ≠ v) {i i' : Fin r} {x x' : Fin 3 → Fin 2}
    (ha : (Sum.inr i, x) ∈ alive (t := t) pr) (hb : (Sum.inr i', x') ∈ alive (t := t) pr)
    (hsa : sgnOf sg (Sum.inr i, x) = 1) (hsb : sgnOf sg (Sum.inr i', x') = 1)
    (hea : ({u, v} : Finset (Fin n)) ⊆ triOf tri pr Y₁ Y₂ (Sum.inr i, x))
    (heb : ({u, v} : Finset (Fin n)) ⊆ triOf tri pr Y₁ Y₂ (Sum.inr i', x')) :
    (Sum.inr i, x) = ((Sum.inr i', x') : (Fin t ⊕ Fin r) × (Fin 3 → Fin 2)) := by
  have hii : i = i' := by
    rcases inr_pos hP hV huv ha hsa hea with hn | ⟨hn, hsh⟩ <;>
      rcases inr_pos hP hV huv hb hsb heb with hn' | ⟨hn', hsh'⟩
    · exact eq_of_new2 hV hn hn'
    · exact absurd hn (hV.disj12 _ i _ hn')
    · exact absurd hn' (hV.disj12 _ i' _ hn)
    · have hk : (pr i).1.1 = (pr i').1.1 := eq_of_new1 hV hn hn'
      have h1 : ({u, v} : Finset (Fin n)) ⊆
          (octTri (unitV (pr i).1.2)).image (E1 tri Y₁ (pr i).1.1) := by
        rw [← triOf_inl (r := r) (pr := pr) (Y₂ := Y₂), triOf_inl_unitV]; exact hsh
      have h2 : ({u, v} : Finset (Fin n)) ⊆
          (octTri (unitV (pr i').1.2)).image (E1 tri Y₁ (pr i).1.1) := by
        rw [hk, ← triOf_inl (r := r) (pr := pr) (Y₂ := Y₂), triOf_inl_unitV]; exact hsh'
      have hj := unitV_injective (eq_of_pair_subset (hV.inj1 _) huv h1 h2
        (by rw [octSign_unitV, octSign_unitV]))
      exact hP.injp (Prod.ext hk hj)
  subst hii
  rw [sgnOf_inr (t := t)] at hsa hsb
  rw [triOf_inr] at hea heb
  rw [eq_of_pair_subset (hV.inj2 i) huv hea heb (by linarith)]

/-- **Uniqueness**: on a non-old edge there is at most one positive alive member. -/
theorem pos_unique (hL : IsSignedListing Φ tri sg) (hP : IsPairing tri sg S pr)
    (hV : Valid tri pr Y₁ Y₂ Gs) {u v : Fin n} (huv : u ≠ v) (hnold : s(u, v) ∉ oldEdges tri)
    {a b : (Fin t ⊕ Fin r) × (Fin 3 → Fin 2)} (ha : a ∈ alive pr) (hb : b ∈ alive pr)
    (hsa : sgnOf sg a = 1) (hsb : sgnOf sg b = 1)
    (hea : ({u, v} : Finset (Fin n)) ⊆ triOf tri pr Y₁ Y₂ a)
    (heb : ({u, v} : Finset (Fin n)) ⊆ triOf tri pr Y₁ Y₂ b) : a = b := by
  obtain ⟨s₁ | s₁, x⟩ := a <;> obtain ⟨s₂ | s₂, x'⟩ := b
  · have hk := eq_of_new1 hV ((inl_edge (hV.inj1 s₁) huv hea).resolve_left hnold)
      ((inl_edge (hV.inj1 s₂) huv heb).resolve_left hnold)
    subst hk
    rw [sgnOf_inl (r := r)] at hsa hsb
    rw [triOf_inl] at hea heb
    rw [eq_of_pair_subset (hV.inj1 s₁) huv hea heb (sign_eq_of_inl (hL.sign s₁) hsa hsb)]
  · exact (inl_inr_false hL hP hV huv hnold ha hb hsa hsb hea heb).elim
  · exact (inl_inr_false hL hP hV huv hnold hb ha hsb hsa heb hea).elim
  · exact inr_inr_eq hP hV huv ha hb hsa hsb hea heb

/-- On an old edge there is no negative alive member. -/
theorem negCnt_old (hP : IsPairing tri sg S pr) (hV : Valid tri pr Y₁ Y₂ Gs) {u v : Fin n}
    (huv : u ≠ v) (hold : s(u, v) ∈ oldEdges tri) :
    negCnt (alive pr) (sgnOf sg) (triOf tri pr Y₁ Y₂) {u, v} = 0 := by
  rw [negCnt, card_eq_zero, filter_eq_empty_iff]
  rintro ⟨s₁ | s₁, x⟩ ha ⟨hs, he⟩
  · have hnew : s(u, v) ∉ newEdges (E1 tri Y₁ s₁) fixed1 := fun h => hV.old1 s₁ _ h hold
    obtain ⟨m, rfl, -⟩ := inl_old (hV.inj1 s₁) (mem_alive_inl.1 ha).1 huv he hnew
    rw [sgnOf_inl_unitV] at hs
    obtain ⟨i, hi⟩ := hP.neg_paired s₁ m hs
    exact (mem_alive_inl.1 ha).2 m rfl ⟨i, Or.inr hi⟩
  · rw [mem_alive_inr] at ha
    rcases inr_edge (hV.inj2 s₁) (hP.edge s₁) huv he with ⟨h0, h1, -⟩ | ⟨-, -, hn, -⟩ |
        ⟨-, -, hn⟩ | hn
    · rcases eq_zero_or_unitV_two x h0 h1 with h | h
      · exact ha.1 h
      · exact ha.2 h
    · exact hV.old1 _ _ hn hold
    · exact hV.old1 _ _ hn hold
    · exact hV.old2 _ _ hn hold

theorem bd2_psiAbs (hV : Valid tri pr Y₁ Y₂ Gs) (e : Finset (Fin n)) (he : e.card = 2) :
    bd2 (psiAbs tri pr Y₁ Y₂ Φ sg) e = bd2 Φ e := by
  rw [psiAbs, bd2_add, bd2_add, bd2_sum, bd2_sum]
  simp only [Pi.add_apply, Finset.sum_apply, bd2_smul, Pi.smul_apply,
    bd2_octahedron (hV.inj1 _) e he, bd2_octahedron (hV.inj2 _) e he, smul_zero, sum_const_zero,
    add_zero]

theorem sgnOf_cases (hL : IsSignedListing Φ tri sg) (a : (Fin t ⊕ Fin r) × (Fin 3 → Fin 2)) :
    sgnOf sg a = 1 ∨ sgnOf sg a = -1 := by
  obtain ⟨s₁ | s₁, x⟩ := a
  · rw [sgnOf_inl (r := r)]
    rcases hL.sign s₁ with h | h <;> rcases octSign_cases x with h' | h' <;> simp [h, h']
  · rw [sgnOf_inr (t := t)]
    rcases octSign_cases x with h' | h' <;> simp [h']

theorem embOf_injective (hV : Valid tri pr Y₁ Y₂ Gs) (s₁ : Fin t ⊕ Fin r) :
    Function.Injective (embOf tri pr Y₁ Y₂ s₁) := by
  cases s₁ with
  | inl k => exact hV.inj1 k
  | inr i => exact hV.inj2 i

/-- Every alive member is a triangle of `G*`. -/
theorem member_clique [DecidableRel Gs.Adj] (hL : IsSignedListing Φ tri sg)
    (hP : IsPairing tri sg S pr) (hV : Valid tri pr Y₁ Y₂ Gs) (hSG : S ≤ Gs) {a : (Fin t ⊕ Fin r) × (Fin 3 → Fin 2)}
    (ha : a ∈ alive pr) : triOf tri pr Y₁ Y₂ a ∈ Gs.cliqueFinset 3 := by
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
  refine ⟨?_, card_image_octTri (embOf_injective hV a.1) a.2⟩
  intro u hu v hv huv
  have he : ({u, v} : Finset (Fin n)) ⊆ triOf tri pr Y₁ Y₂ a := by
    rw [insert_subset_iff, singleton_subset_iff]; exact ⟨hu, hv⟩
  obtain ⟨s₁ | s₁, x⟩ := a
  · by_cases hnew : s(u, v) ∈ newEdges (E1 tri Y₁ s₁) fixed1
    · exact hV.gs1 s₁ _ hnew
    · obtain ⟨m, rfl, hm⟩ := inl_old (hV.inj1 s₁) (mem_alive_inl.1 ha).1 huv he hnew
      have hnp := (mem_alive_inl.1 ha).2 m rfl
      have hsg : sg s₁ = 1 := by
        rcases hL.sign s₁ with h | h
        · exact h
        · obtain ⟨i, hi⟩ := hP.neg_paired s₁ m h
          exact absurd ⟨i, Or.inr hi⟩ hnp
      have hS := hP.unpaired s₁ m hsg (fun i hi => hnp ⟨i, Or.inl hi⟩)
      rw [oppEdge, pair_eq_pair_iff' huv] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hSG hS
      · exact hSG hS.symm
  · rw [mem_alive_inr] at ha
    rcases inr_edge (hV.inj2 s₁) (hP.edge s₁) huv he with ⟨h0, h1, -⟩ | ⟨-, -, hn, -⟩ |
        ⟨-, -, hn⟩ | hn
    · rcases eq_zero_or_unitV_two x h0 h1 with h | h
      · exact absurd h ha.1
      · exact absurd h ha.2
    · exact hV.gs1 _ _ hn
    · exact hV.gs1 _ _ hn
    · exact hV.gs2 _ _ hn

/-- **At most one positive alive member on each edge.** -/
theorem posCnt_le_one [DecidableRel S.Adj] (hL : IsSignedListing Φ tri sg) (hP : IsPairing tri sg S pr)
    (hV : Valid tri pr Y₁ Y₂ Gs)
    (hbd : ∀ u v : Fin n, u ≠ v → bd2 Φ {u, v} = if S.Adj u v then 1 else 0) {u v : Fin n}
    (huv : u ≠ v) : posCnt (alive pr) (sgnOf sg) (triOf tri pr Y₁ Y₂) {u, v} ≤ 1 := by
  by_cases hold : s(u, v) ∈ oldEdges tri
  · have h1 := bd2_signedSum (A := alive pr) (sgn := sgnOf sg) (T := triOf tri pr Y₁ Y₂)
      (fun a _ => sgnOf_cases hL a)
      (fun a _ => card_image_octTri (embOf_injective hV a.1) a.2) {u, v}
    rw [← psiAbs_eq_signedSum hL hP, bd2_psiAbs hV _ (card_pair huv), hbd u v huv,
      negCnt_old hP hV huv hold] at h1
    split_ifs at h1 <;> omega
  · rw [posCnt, card_le_one]
    intro a ha b hb
    simp only [mem_filter] at ha hb
    exact pos_unique hL hP hV huv hold ha.1 hb.1 ha.2.1 hb.2.1 ha.2.2 hb.2.2

/-- **Deterministic correctness of the Octahedral Elimination Algorithm.** -/
theorem core_output (hL : IsSignedListing Φ tri sg) (hP : IsPairing tri sg S pr)
    (hV : Valid tri pr Y₁ Y₂ Gs) (hSG : S ≤ Gs) [DecidableRel Gs.Adj] [DecidableRel S.Adj]
    (hbd : ∀ u v : Fin n, u ≠ v → bd2 Φ {u, v} = if S.Adj u v then 1 else 0) :
    (∀ u v : Fin n, u ≠ v →
      bd2 (psiAbs tri pr Y₁ Y₂ Φ sg) {u, v} = if S.Adj u v then 1 else 0) ∧
    (∀ f, psiAbs tri pr Y₁ Y₂ Φ sg f = -1 ∨ psiAbs tri pr Y₁ Y₂ Φ sg f = 0 ∨
      psiAbs tri pr Y₁ Y₂ Φ sg f = 1) ∧
    (∀ f, f ∉ Gs.cliqueFinset 3 → psiAbs tri pr Y₁ Y₂ Φ sg f = 0) ∧
    (∀ T' ∈ posTri (psiAbs tri pr Y₁ Y₂ Φ sg), T' ∈ Gs.cliqueFinset 3) ∧
    (∀ T' ∈ negTri (psiAbs tri pr Y₁ Y₂ Φ sg), T' ∈ Gs.cliqueFinset 3) ∧
    (∀ u v : Fin n, u ≠ v → cover (posTri (psiAbs tri pr Y₁ Y₂ Φ sg)) {u, v} ≤ 1) ∧
    (∀ u v : Fin n, u ≠ v → cover (negTri (psiAbs tri pr Y₁ Y₂ Φ sg)) {u, v} ≤ 1) ∧
    (∀ u v : Fin n, u ≠ v → cover (posTri (psiAbs tri pr Y₁ Y₂ Φ sg)) {u, v} =
      (if S.Adj u v then 1 else 0) + cover (negTri (psiAbs tri pr Y₁ Y₂ Φ sg)) {u, v}) ∧
    (∀ x y, (shadow (posTri (psiAbs tri pr Y₁ Y₂ Φ sg))).Adj x y →
      S.Adj x y ∨ s(x, y) ∈ gamma1 tri Y₁ ∨ s(x, y) ∈ gamma2 tri pr Y₁ Y₂) := by
  have hbdΨ : ∀ u v : Fin n, u ≠ v →
      bd2 (psiAbs tri pr Y₁ Y₂ Φ sg) {u, v} = if S.Adj u v then 1 else 0 := fun u v huv => by
    rw [bd2_psiAbs hV _ (card_pair huv), hbd u v huv]
  have hsh := signed_hole Gs S (fun a _ => sgnOf_cases hL a)
    (fun a ha => member_clique hL hP hV hSG ha) (fun u v huv => posCnt_le_one hL hP hV hbd huv)
    (fun u v huv => by rw [← psiAbs_eq_signedSum hL hP]; exact hbdΨ u v huv)
  rw [← psiAbs_eq_signedSum hL hP] at hsh
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hsh
  refine ⟨hbdΨ, h1, h2, h3, h4, h5, h6, h7, fun x y hxy => ?_⟩
  have hxy' : x ≠ y := hxy.1
  have hp : 1 ≤ posCnt (alive pr) (sgnOf sg) (triOf tri pr Y₁ Y₂) {x, y} := h8 x y hxy
  by_cases hold : s(x, y) ∈ oldEdges tri
  · left
    have h1 := bd2_signedSum (A := alive pr) (sgn := sgnOf sg) (T := triOf tri pr Y₁ Y₂)
      (fun a _ => sgnOf_cases hL a)
      (fun a _ => card_image_octTri (embOf_injective hV a.1) a.2) {x, y}
    rw [← psiAbs_eq_signedSum hL hP, hbdΨ x y hxy', negCnt_old hP hV hxy' hold] at h1
    by_contra hS
    rw [if_neg hS] at h1
    omega
  · right
    obtain ⟨a, ha⟩ := card_pos.1 (show 0 < (posCnt (alive pr) (sgnOf sg) (triOf tri pr Y₁ Y₂)
      {x, y}) by omega)
    simp only [mem_filter] at ha
    obtain ⟨hal, hs, he⟩ := ha
    obtain ⟨s₁ | s₁, z⟩ := a
    · left
      exact mem_biUnion.2 ⟨s₁, mem_univ _,
        (inl_edge (hV.inj1 s₁) hxy' he).resolve_left hold⟩
    · rcases inr_pos hP hV hxy' hal hs he with hn | ⟨hn, -⟩
      · right; exact mem_biUnion.2 ⟨s₁, mem_univ _, hn⟩
      · left; exact mem_biUnion.2 ⟨_, mem_univ _, hn⟩

end Main

end Octa

end Keevash
