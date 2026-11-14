/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.ShuffleRun
public import KeevashRAC.RP.CompletionShuffle
public import KeevashRAC.RP.Strategy

/-!
# The output of the shuffle algorithm (Completion, part 1)

A run of the shuffle algorithm (`Comp.shuffle_run`) chooses, for the triangles `z_s` (`s < T`, label
triples) to be absorbed, shuffles `S_s = S_{xt}` with `x = z_s + t`, `t = h s`, whose new edges avoid
the associated octahedra `D` and the earlier shuffles. Every edge of `S_s` is a new edge or an edge
of the associated octahedron of `z_s` (`edgesOf_sub`), so, when the octahedra are edge-disjoint
(P1), the shuffles are pairwise edge-disjoint (`edgesOf_disjoint`). The unions `M₃`, `M₄` of the two
triangle decompositions of the shuffles (`Keevash.shuffleM3_decomp`, `Keevash.shuffleM4_decomp`) then
cover every pair the same number of times (at most once), consist of triangles of `G*`, `M₃` of
template triangles, and `M₄` contains every `z_s` (`shuffle_out`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset Keevash Keevash.Completion

namespace Shuf

/-- The vertex `v` of the shuffle as an element of `shufκ = [3] × 𝔽₂³`. -/
def toK (v : Fin 24) : shufκ := (part v, fun j => if j ∈ bits v then 1 else 0)

set_option maxRecDepth 100000 in
theorem toK_surj : ∀ p : shufκ, ∃ v : Fin 24, toK v = p := by decide

theorem compl_single (i : Fin 3) : (univ : Finset (Fin 3)) \ {i} = {i + 1, i + 2} := by
  fin_cases i <;> decide

theorem add_one_ne_add_two (i : Fin 3) : i + 1 ≠ i + 2 := by fin_cases i <;> decide

theorem mem_newE {u v : Fin 24} : (u, v) ∈ newE ↔
    u < v ∧ part u ≠ part v ∧ ¬ (isK u = true ∧ isK v = true) := by
  unfold newE
  rw [mem_filter]
  simp only [mem_univ, true_and]

end Shuf

namespace Comp

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]

/-! ### Edges of a shuffle -/

theorem sum_ind_smul (B : Finset (Fin 3)) (x : Fin 3 → F) :
    ∑ j, (if j ∈ B then (1 : ZMod 2) else 0) • x j = ∑ j ∈ B, x j := by
  simp only [ite_smul, one_smul, zero_smul]
  rw [sum_ite_mem, univ_inter]

theorem sval_eq_shufVal (z : Fin 3 → F) (y : Fin 2 → F) (v : Fin 24) :
    sval z y (Shuf.vx v) = shufVal (xOf z y) (y 0) (y 1) (Shuf.toK v) := by
  rw [sval_shuf]
  simp only [shufVal, Shuf.toK]
  rw [sum_ind_smul]

theorem shuffleT_add_add (t₁ t₂ : F) (i : Fin 3) :
    shuffleT t₁ t₂ i + (shuffleT t₁ t₂ (i + 1) + shuffleT t₁ t₂ (i + 2)) = 0 := by
  have h1 := add_self_eq_zero t₁
  have h2 := add_self_eq_zero t₂
  fin_cases i
  · show t₁ + (t₂ + (t₁ + t₂)) = 0
    rw [show t₁ + (t₂ + (t₁ + t₂)) = (t₁ + t₁) + (t₂ + t₂) by abel, h1, h2, add_zero]
  · show t₂ + ((t₁ + t₂) + t₁) = 0
    rw [show t₂ + ((t₁ + t₂) + t₁) = (t₁ + t₁) + (t₂ + t₂) by abel, h1, h2, add_zero]
  · show (t₁ + t₂) + (t₁ + t₂) = 0
    exact add_self_eq_zero _

/-- The labels of the associated octahedron: bottom `zᵢ`, top `z_{i+1} + z_{i+2}`. -/
def octL (z : Fin 3 → F) (q : Fin 3 × Fin 2) : F :=
  if q.2 = 0 then z q.1 else z (q.1 + 1) + z (q.1 + 2)

/-- The edge labels of the associated octahedron. -/
def octE (z : Fin 3 → F) : Finset (Sym2 F) :=
  ((univ : Finset ((Fin 3 × Fin 2) × (Fin 3 × Fin 2))).filter fun pq => pq.1.1 ≠ pq.2.1).image
    fun pq => s(octL z pq.1, octL z pq.2)

/-- The edge labels of the shuffle `S_{xt}`. -/
def edgesOf (x : Fin 3 → F) (t₁ t₂ : F) : Finset (Sym2 F) :=
  ((univ : Finset (shufκ × shufκ)).filter fun pq => pq.1.1 ≠ pq.2.1).image
    fun pq => s(shufVal x t₁ t₂ pq.1, shufVal x t₁ t₂ pq.2)

theorem mem_edgesOf {x : Fin 3 → F} {t₁ t₂ a b : F} :
    s(a, b) ∈ edgesOf x t₁ t₂ ↔
      ∃ i j, i ≠ j ∧ a ∈ shufflePart x t₁ t₂ i ∧ b ∈ shufflePart x t₁ t₂ j := by
  unfold edgesOf
  rw [mem_image]
  constructor
  · rintro ⟨⟨p, q⟩, hpq, he⟩
    have hpq : p.1 ≠ q.1 := (mem_filter.1 hpq).2
    have hp : shufVal x t₁ t₂ p ∈ shufflePart x t₁ t₂ p.1 :=
      (mem_shufflePart_iff _ _ _ _ _).2 ⟨p.2, rfl⟩
    have hq : shufVal x t₁ t₂ q ∈ shufflePart x t₁ t₂ q.1 :=
      (mem_shufflePart_iff _ _ _ _ _).2 ⟨q.2, rfl⟩
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨p.1, q.1, hpq, by rw [← h1]; exact hp, by rw [← h2]; exact hq⟩
    · exact ⟨q.1, p.1, Ne.symm hpq, by rw [← h2]; exact hq, by rw [← h1]; exact hp⟩
  · rintro ⟨i, j, hij, ha, hb⟩
    obtain ⟨b1, rfl⟩ := (mem_shufflePart_iff _ _ _ _ _).1 ha
    obtain ⟨b2, rfl⟩ := (mem_shufflePart_iff _ _ _ _ _).1 hb
    exact ⟨((i, b1), (j, b2)), mem_filter.2 ⟨mem_univ _, hij⟩, rfl⟩

/-- The value of an octahedron vertex of the shuffle. -/
theorem sval_isK (z : Fin 3 → F) (y : Fin 2 → F) {v : Fin 24} (hv : Shuf.isK v = true) :
    ∃ q : Fin 3 × Fin 2, q.1 = Shuf.part v ∧ sval z y (Shuf.vx v) = octL z q := by
  rw [sval_shuf]
  have hT := shuffleT_add_add (y 0) (y 1) (Shuf.part v)
  unfold Shuf.isK at hv
  rcases of_decide_eq_true hv with h | h
  · refine ⟨(Shuf.part v, 0), rfl, ?_⟩
    rw [h, sum_singleton]
    simp only [octL, xOf, ↓reduceIte]
    rw [add_left_comm, add_self_eq_zero, add_zero]
  · refine ⟨(Shuf.part v, 1), rfl, ?_⟩
    rw [h, Shuf.compl_single, sum_pair (Shuf.add_one_ne_add_two _)]
    simp only [octL, xOf, one_ne_zero, ↓reduceIte]
    rw [show ∀ a b c d e : F, a + (b + c + (d + e)) = (b + d) + (a + (c + e)) from
      fun _ _ _ _ _ => by abel, hT, add_zero]

/-- **Every edge of the shuffle is a new edge or an edge of the associated octahedron.** -/
theorem edgesOf_sub (z : Fin 3 → F) (y : Fin 2 → F) :
    edgesOf (xOf z y) (y 0) (y 1) ⊆ Shuf.shape.labs z y ∪ octE z := by
  intro e he
  unfold edgesOf at he
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 he
  have hpq : p.1 ≠ q.1 := (mem_filter.1 hpq).2
  obtain ⟨u, rfl⟩ := Shuf.toK_surj p
  obtain ⟨v, rfl⟩ := Shuf.toK_surj q
  show s(shufVal (xOf z y) (y 0) (y 1) (Shuf.toK u), shufVal (xOf z y) (y 0) (y 1) (Shuf.toK v)) ∈ _
  rw [← sval_eq_shufVal, ← sval_eq_shufVal]
  have huv : Shuf.part u ≠ Shuf.part v := hpq
  by_cases hK : Shuf.isK u = true ∧ Shuf.isK v = true
  · refine mem_union_right _ ?_
    obtain ⟨qu, hqu, hu⟩ := sval_isK z y hK.1
    obtain ⟨qv, hqv, hv⟩ := sval_isK z y hK.2
    rw [hu, hv]
    exact mem_image.2 ⟨(qu, qv), mem_filter.2 ⟨mem_univ _, by rw [hqu, hqv]; exact huv⟩, rfl⟩
  · refine mem_union_left _ ((mem_labs_iff _ _ _ _).2 ?_)
    have hne : u ≠ v := fun h => huv (by rw [h])
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨(u, v), Shuf.mem_newE.2 ⟨h, huv, hK⟩, rfl⟩
    · exact ⟨(v, u), Shuf.mem_newE.2 ⟨h, Ne.symm huv, fun h' => hK ⟨h'.2, h'.1⟩⟩,
        Sym2.eq_swap⟩

/-! ### The shuffles of a run are edge-disjoint -/

section Run

variable (π : Fin n → F) (Gs : SimpleGraph (Fin n)) {T : ℕ} (z : ℕ → Fin 3 → F)
  (D : Finset (Sym2 F)) (h : ℕ → Fin 2 → F)

theorem mem_prevS_of_D {s : ℕ} {e : Sym2 F} (he : e ∈ D) : e ∈ prevS (T := T) z D s h :=
  mem_union_left _ he

theorem mem_prevS_of_lt {s s' : ℕ} (hs' : s' < s) (hT : s' < T) {e : Sym2 F}
    (he : e ∈ newLabS z s' (h s')) : e ∈ prevS (T := T) z D s h :=
  mem_union_right _ (mem_biUnion.2 ⟨s', mem_range.2 hs', by rw [if_pos hT]; exact he⟩)

theorem good_of_run (hrun : ∀ s < T, h s ∈ availS π Gs (T := T) z D s h) {s : ℕ} (hs : s < T) :
    GoodS π Gs (z s) (h s) ∧ Disjoint (newLabS z s (h s)) (prevS (T := T) z D s h) := by
  classical
  have h1 := hrun s hs
  unfold availS candS at h1
  rw [if_pos hs] at h1
  exact ⟨(mem_filter.1 (mem_filter.1 h1).1).2, (mem_filter.1 h1).2⟩

theorem edgesOf_disj_lt (hrun : ∀ s < T, h s ∈ availS π Gs (T := T) z D s h)
    (hD : ∀ s < T, octE (z s) ⊆ D)
    (hO : ∀ s < T, ∀ s' < T, s ≠ s' → Disjoint (octE (z s)) (octE (z s')))
    {s s' : ℕ} (hlt : s' < s) (hs : s < T) :
    Disjoint (edgesOf (xOf (z s) (h s)) (h s 0) (h s 1))
      (edgesOf (xOf (z s') (h s')) (h s' 0) (h s' 1)) := by
  have hs' : s' < T := hlt.trans hs
  have av := (good_of_run π Gs z D h hrun hs).2
  have av' := (good_of_run π Gs z D h hrun hs').2
  refine Disjoint.mono (edgesOf_sub _ _) (edgesOf_sub _ _) ?_
  rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
  refine ⟨⟨?_, ?_⟩, ?_, hO s hs s' hs' (ne_of_gt hlt)⟩
  · exact av.mono_right fun e he => mem_prevS_of_lt z D h hlt hs' he
  · exact av.mono_right fun e he => mem_prevS_of_D z D h (hD s' hs' he)
  · exact (av'.mono_right fun e he => mem_prevS_of_D z D h (hD s hs he)).symm

/-- **The shuffles of a run are pairwise edge-disjoint.** -/
theorem edgesOf_disjoint (hrun : ∀ s < T, h s ∈ availS π Gs (T := T) z D s h)
    (hD : ∀ s < T, octE (z s) ⊆ D)
    (hO : ∀ s < T, ∀ s' < T, s ≠ s' → Disjoint (octE (z s)) (octE (z s')))
    {s s' : ℕ} (hs : s < T) (hs' : s' < T) (hne : s ≠ s') :
    Disjoint (edgesOf (xOf (z s) (h s)) (h s 0) (h s 1))
      (edgesOf (xOf (z s') (h s')) (h s' 0) (h s' 1)) := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (edgesOf_disj_lt π Gs z D h hrun hD hO hlt hs').symm
  · exact edgesOf_disj_lt π Gs z D h hrun hD hO hlt hs

end Run

/-! ### Triangles of a decomposition of a shuffle, as vertex sets -/

variable (π : Fin n → F)

/-- The vertex set of a label triple. -/
def vtri (y : Fin 3 → F) : Finset (Fin n) :=
  univ.filter fun v => π v = y 0 ∨ π v = y 1 ∨ π v = y 2

theorem mem_vtri {y : Fin 3 → F} {v : Fin n} : v ∈ vtri π y ↔ ∃ i, π v = y i := by
  unfold vtri
  rw [mem_filter]
  constructor
  · rintro ⟨-, h | h | h⟩
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  · rintro ⟨i, h⟩
    refine ⟨mem_univ _, ?_⟩
    fin_cases i
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]

open Classical in
/-- The family of vertex sets of the label triples in `S`. -/
noncomputable def famOf (S : Set (Fin 3 → F)) : Finset (Finset (Fin n)) :=
  ((univ : Finset (Fin 3 → F)).filter (· ∈ S)).image (vtri π)

theorem mem_famOf {S : Set (Fin 3 → F)} {t : Finset (Fin n)} :
    t ∈ famOf π S ↔ ∃ y ∈ S, vtri π y = t := by
  classical
  unfold famOf
  simp

section Gen

variable {x : Fin 3 → F} {t₁ t₂ : F} {S : Set (Fin 3 → F)}
  (hpart : ∀ y ∈ S, ∀ i, y i ∈ shufflePart x t₁ t₂ i)

include hpart in
theorem edge_of_mem_famOf (hπ : Function.Injective π) {t : Finset (Fin n)} (ht : t ∈ famOf π S)
    {u v : Fin n} (huv : u ≠ v) (hu : u ∈ t) (hv : v ∈ t) : s(π u, π v) ∈ edgesOf x t₁ t₂ := by
  obtain ⟨y, hy, rfl⟩ := (mem_famOf π).1 ht
  obtain ⟨i, hi⟩ := (mem_vtri π).1 hu
  obtain ⟨j, hj⟩ := (mem_vtri π).1 hv
  have hij : i ≠ j := fun e => huv (hπ (by rw [hi, hj, e]))
  exact mem_edgesOf.2 ⟨i, j, hij, by rw [hi]; exact hpart y hy i, by rw [hj]; exact hpart y hy j⟩

include hpart in
/-- **A triangle decomposition of a shuffle covers exactly its edges, once.** -/
theorem cover_famOf (hli : LinearIndependent (ZMod 2) ![x 0, x 1, x 2, t₁, t₂])
    (hdec : ∀ i j : Fin 3, i ≠ j → ∀ a ∈ shufflePart x t₁ t₂ i, ∀ b ∈ shufflePart x t₁ t₂ j,
      ∃! y, y ∈ S ∧ y i = a ∧ y j = b)
    (hπ : Function.Injective π) {u v : Fin n} (huv : u ≠ v) :
    cover (famOf π S) {u, v} = if s(π u, π v) ∈ edgesOf x t₁ t₂ then 1 else 0 := by
  classical
  split_ifs with he
  · obtain ⟨i, j, hij, ha, hb⟩ := mem_edgesOf.1 he
    obtain ⟨y, ⟨hyS, hyi, hyj⟩, huniq⟩ := hdec i j hij _ ha _ hb
    unfold cover
    rw [card_eq_one]
    refine ⟨vtri π y, ?_⟩
    ext t
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨ht, hsub⟩
      obtain ⟨y', hy', rfl⟩ := (mem_famOf π).1 ht
      obtain ⟨i', hi'⟩ := (mem_vtri π).1 (hsub (mem_insert_self u {v}))
      obtain ⟨j', hj'⟩ := (mem_vtri π).1 (hsub (mem_insert_of_mem (mem_singleton_self v)))
      have e1 : i' = i := by
        by_contra hne
        exact Set.disjoint_left.1 (shufflePart_disjoint hli hne)
          (by rw [hi']; exact hpart y' hy' i') ha
      have e2 : j' = j := by
        by_contra hne
        exact Set.disjoint_left.1 (shufflePart_disjoint hli hne)
          (by rw [hj']; exact hpart y' hy' j') hb
      subst e1 e2
      rw [huniq y' ⟨hy', hi'.symm, hj'.symm⟩]
    · rintro rfl
      refine ⟨(mem_famOf π).2 ⟨y, hyS, rfl⟩, fun w hw => ?_⟩
      rcases mem_insert.1 hw with rfl | hw
      · exact (mem_vtri π).2 ⟨i, hyi.symm⟩
      · rw [mem_singleton.1 hw]
        exact (mem_vtri π).2 ⟨j, hyj.symm⟩
  · unfold cover
    rw [card_eq_zero, filter_eq_empty_iff]
    intro t ht hsub
    exact he (edge_of_mem_famOf π hpart hπ ht huv (hsub (mem_insert_self u {v}))
      (hsub (mem_insert_of_mem (mem_singleton_self v))))

end Gen

/-- A triangle of a decomposition of a shuffle inside `π(Gs)` is a triangle of `Gs`. -/
theorem vtri_eq_of_shuffleIn {Gs : SimpleGraph (Fin n)} (hπ : Function.Injective π)
    {x : Fin 3 → F} {t₁ t₂ : F} (hin : ShuffleIn Gs π x t₁ t₂) {y : Fin 3 → F}
    (hy : ∀ i, y i ∈ shufflePart x t₁ t₂ i) :
    ∃ a₀ a₁ a₂, vtri π y = {a₀, a₁, a₂} ∧ π a₀ = y 0 ∧ π a₁ = y 1 ∧ π a₂ = y 2 ∧
      Gs.Adj a₀ a₁ ∧ Gs.Adj a₀ a₂ ∧ Gs.Adj a₁ a₂ := by
  obtain ⟨a₀, a₁, h0, h1, h01⟩ := hin 0 1 (by decide) _ (hy 0) _ (hy 1)
  obtain ⟨a₀', a₂, h0', h2, h02⟩ := hin 0 2 (by decide) _ (hy 0) _ (hy 2)
  obtain ⟨a₁', a₂', h1', h2', h12⟩ := hin 1 2 (by decide) _ (hy 1) _ (hy 2)
  have e0 : a₀' = a₀ := hπ (h0'.trans h0.symm)
  have e1 : a₁' = a₁ := hπ (h1'.trans h1.symm)
  have e2 : a₂' = a₂ := hπ (h2'.trans h2.symm)
  rw [e0] at h02
  rw [e1, e2] at h12
  refine ⟨a₀, a₁, a₂, ?_, h0, h1, h2, h01, h02, h12⟩
  ext w
  rw [mem_vtri, mem_insert, mem_insert, mem_singleton]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (hπ (hi.trans h0.symm))
    · exact Or.inr (Or.inl (hπ (hi.trans h1.symm)))
    · exact Or.inr (Or.inr (hπ (hi.trans h2.symm)))
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, h0⟩, ⟨1, h1⟩, ⟨2, h2⟩]

/-! ### The output -/

section Out

variable (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] (T : ℕ) (z : ℕ → Fin 3 → F)
  (D : Finset (Sym2 F)) (h : ℕ → Fin 2 → F)

/-- `M₃`: the union of the template decompositions of the shuffles. -/
noncomputable def M3out : Finset (Finset (Fin n)) :=
  (range T).biUnion fun s => famOf π (shuffleM3 (xOf (z s) (h s)) (h s 0) (h s 1))

/-- `M₄`: the union of the translated decompositions of the shuffles. -/
noncomputable def M4out : Finset (Finset (Fin n)) :=
  (range T).biUnion fun s => famOf π (shuffleM4 (xOf (z s) (h s)) (h s 0) (h s 1))

theorem cover_biUnion_eq (Fm : ℕ → Finset (Finset (Fin n))) (e : Finset (Fin n)) {s₀ : ℕ}
    (hs₀ : s₀ ∈ range T) (hoth : ∀ s ∈ range T, s ≠ s₀ → cover (Fm s) e = 0) :
    cover ((range T).biUnion Fm) e = cover (Fm s₀) e := by
  unfold cover
  congr 1
  ext t
  simp only [mem_filter, mem_biUnion]
  constructor
  · rintro ⟨⟨s, hs, ht⟩, he⟩
    by_cases hss : s = s₀
    · subst hss
      exact ⟨ht, he⟩
    · have h0 := hoth s hs hss
      unfold cover at h0
      rw [card_eq_zero, filter_eq_empty_iff] at h0
      exact absurd he (h0 ht)
  · rintro ⟨ht, he⟩
    exact ⟨⟨s₀, hs₀, ht⟩, he⟩

theorem cover_biUnion_zero (Fm : ℕ → Finset (Finset (Fin n))) (e : Finset (Fin n))
    (hall : ∀ s ∈ range T, cover (Fm s) e = 0) : cover ((range T).biUnion Fm) e = 0 := by
  unfold cover at *
  rw [card_eq_zero, filter_eq_empty_iff]
  intro t ht he
  obtain ⟨s, hs, ht⟩ := mem_biUnion.1 ht
  have h0 := hall s hs
  rw [card_eq_zero, filter_eq_empty_iff] at h0
  exact h0 ht he

variable {π Gs T z D h}

/-- The cover of the union of decompositions of the shuffles of a run. -/
theorem cover_out (hπ : Function.Injective π)
    (hrun : ∀ s < T, h s ∈ availS π Gs (T := T) z D s h) (hD : ∀ s < T, octE (z s) ⊆ D)
    (hO : ∀ s < T, ∀ s' < T, s ≠ s' → Disjoint (octE (z s)) (octE (z s')))
    (Sel : ℕ → Set (Fin 3 → F))
    (hpart : ∀ s < T, ∀ y ∈ Sel s, ∀ i, y i ∈ shufflePart (xOf (z s) (h s)) (h s 0) (h s 1) i)
    (hdec : ∀ s < T, ∀ i j : Fin 3, i ≠ j →
      ∀ a ∈ shufflePart (xOf (z s) (h s)) (h s 0) (h s 1) i,
      ∀ b ∈ shufflePart (xOf (z s) (h s)) (h s 0) (h s 1) j, ∃! y, y ∈ Sel s ∧ y i = a ∧ y j = b)
    {u v : Fin n} (huv : u ≠ v) :
    cover ((range T).biUnion fun s => famOf π (Sel s)) {u, v} =
      if ∃ s < T, s(π u, π v) ∈ edgesOf (xOf (z s) (h s)) (h s 0) (h s 1) then 1 else 0 := by
  have hcov : ∀ s < T, cover (famOf π (Sel s)) {u, v} =
      if s(π u, π v) ∈ edgesOf (xOf (z s) (h s)) (h s 0) (h s 1) then 1 else 0 := fun s hs =>
    cover_famOf π (hpart s hs) (good_of_run π Gs z D h hrun hs).1.1 (hdec s hs) hπ huv
  split_ifs with hex
  · obtain ⟨s₀, hs₀, he₀⟩ := hex
    rw [cover_biUnion_eq T _ _ (mem_range.2 hs₀), hcov s₀ hs₀, if_pos he₀]
    intro s hs hne
    rw [hcov s (mem_range.1 hs), if_neg]
    intro he
    exact Finset.disjoint_left.1 (edgesOf_disjoint π Gs z D h hrun hD hO (mem_range.1 hs) hs₀ hne)
      he he₀
  · refine cover_biUnion_zero T _ _ fun s hs => ?_
    rw [hcov s (mem_range.1 hs), if_neg]
    exact fun he => hex ⟨s, mem_range.1 hs, he⟩

/-- **The output of the shuffle algorithm.** -/
theorem shuffle_out (hπ : Function.Injective π)
    (hrun : ∀ s < T, h s ∈ availS π Gs (T := T) z D s h) (hD : ∀ s < T, octE (z s) ⊆ D)
    (hO : ∀ s < T, ∀ s' < T, s ≠ s' → Disjoint (octE (z s)) (octE (z s'))) :
    (∀ u v : Fin n, u ≠ v → cover (M3out π T z h) {u, v} = cover (M4out π T z h) {u, v}) ∧
    (∀ u v : Fin n, u ≠ v → cover (M3out π T z h) {u, v} ≤ 1) ∧
    (∀ t ∈ M3out π T z h, t ∈ Gs.cliqueFinset 3 ∧ ∑ v ∈ t, π v = 0) ∧
    (∀ t ∈ M4out π T z h, t ∈ Gs.cliqueFinset 3) ∧
    ∀ s < T, vtri π (z s) ∈ M4out π T z h := by
  have h3 := fun u v (huv : u ≠ v) => cover_out (Gs := Gs) hπ hrun hD hO
    (fun s => shuffleM3 (xOf (z s) (h s)) (h s 0) (h s 1)) (fun s _ y hy => hy.1)
    (fun s _ i j hij a ha b hb => shuffleM3_decomp hij ha hb) huv
  have h4 := fun u v (huv : u ≠ v) => cover_out (Gs := Gs) hπ hrun hD hO
    (fun s => shuffleM4 (xOf (z s) (h s)) (h s 0) (h s 1)) (fun s _ y hy => hy.1)
    (fun s _ i j hij a ha b hb => shuffleM4_decomp hij ha hb) huv
  refine ⟨fun u v huv => ?_, fun u v huv => ?_, fun t ht => ?_, fun t ht => ?_, fun s hs => ?_⟩
  · unfold M3out M4out
    rw [h3 u v huv, h4 u v huv]
  · unfold M3out
    rw [h3 u v huv]
    split_ifs <;> omega
  · unfold M3out at ht
    obtain ⟨s, hs, ht⟩ := mem_biUnion.1 ht
    obtain ⟨y, hy, rfl⟩ := (mem_famOf π).1 ht
    obtain ⟨a₀, a₁, a₂, hv, h0, h1, h2, h01, h02, h12⟩ :=
      vtri_eq_of_shuffleIn π hπ (good_of_run π Gs z D h hrun (mem_range.1 hs)).1.2 hy.1
    rw [hv, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
    refine ⟨⟨h01, h02, h12⟩, ?_⟩
    have n01 := Gs.ne_of_adj h01
    have n02 := Gs.ne_of_adj h02
    have n12 := Gs.ne_of_adj h12
    rw [sum_insert (by simp [n01, n02]), sum_pair n12, h0, h1, h2, ← add_assoc]
    exact shuffleM3_sum_zero hy
  · unfold M4out at ht
    obtain ⟨s, hs, ht⟩ := mem_biUnion.1 ht
    obtain ⟨y, hy, rfl⟩ := (mem_famOf π).1 ht
    obtain ⟨a₀, a₁, a₂, hv, -, -, -, h01, h02, h12⟩ :=
      vtri_eq_of_shuffleIn π hπ (good_of_run π Gs z D h hrun (mem_range.1 hs)).1.2 hy.1
    rw [hv, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
    exact ⟨h01, h02, h12⟩
  · have hz : (fun i => shuffleT (h s 0) (h s 1) i + xOf (z s) (h s) i) = z s := by
      funext i
      simp only [xOf]
      rw [add_left_comm, add_self_eq_zero, add_zero]
    unfold M4out
    exact mem_biUnion.2 ⟨s, mem_range.2 hs, (mem_famOf π).2
      ⟨fun i => shuffleT (h s 0) (h s 1) i + xOf (z s) (h s) i, z_mem_shuffleM4, by rw [hz]⟩⟩

end Out

end Comp

end KeevashRAC
