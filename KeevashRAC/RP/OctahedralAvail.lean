/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.OctahedralProb

/-! # Available configurations while the state is good

* `degX_forb_le`: in a good state, every vertex has degree `< (2ℓ + B₁ + B₂) n` in the forbidden
  graph `∂₂ Φ⁺ ∪ U₁ ∪ U₂` (old edges and all new edges so far).
* `card_avail1_ge`: in Phase I at least `(27/64) d(G*)⁹ n³ - 18 K n²` configurations are
  available, where `K` bounds the degrees of the forbidden graph.
* `phase2_bottom`: at a Phase II step of a run, the four fixed vertices `a, b, x, x'` of the
  octahedron are distinct (this uses that Phase I octahedra are injective and that the new edges
  of distinct Phase I steps are distinct).
* `card_avail2_ge`: in Phase II at least `(9/16) d(G*)⁷ n² - 14 K n` configurations are
  available.
-/

@[expose] public section

namespace Keevash

namespace Octa

open Finset Pseudorandom Pseudorandom.Keevash Equiv

variable {n t r : ℕ}

/-! ### Degrees in the forbidden graph -/

theorem degX_union_le (A B : Finset (Sym2 (Fin n))) (v : Fin n) :
    degX (A ∪ B) v ≤ degX A v + degX B v := by
  unfold degX CoverStep.degIn
  calc (univ.filter fun w => s(v, w) ∈ A ∪ B).card
      ≤ ((univ.filter fun w => s(v, w) ∈ A) ∪ (univ.filter fun w => s(v, w) ∈ B)).card :=
        card_le_card (by intro w; simp)
    _ ≤ _ := card_union_le _ _

theorem card_triSet_erase_le (a : Fin 3 → Fin n) (v : Fin n) (hv : v ∈ triSet a) :
    ((triSet a).erase v).card ≤ 2 := by
  have h3 : (triSet a).card ≤ 3 := card_le_three
  have := card_erase_of_mem hv
  omega

theorem degX_oldEdges_le (tri : Fin t → Fin 3 → Fin n) (v : Fin n) :
    degX (oldEdges tri) v ≤ 2 * listDeg tri v := by
  unfold degX CoverStep.degIn
  calc (univ.filter fun w => s(v, w) ∈ oldEdges tri).card
      ≤ ((univ.filter fun k => v ∈ triSet (tri k)).biUnion
          fun k => (triSet (tri k)).erase v).card := by
        apply card_le_card
        intro w hw
        simp only [mem_filter, mem_univ, true_and] at hw
        obtain ⟨hne, k, hv, hw⟩ := mem_oldEdges.1 hw
        simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_erase]
        exact ⟨k, hv, Ne.symm hne, hw⟩
    _ ≤ ∑ k ∈ univ.filter fun k => v ∈ triSet (tri k), ((triSet (tri k)).erase v).card :=
        card_biUnion_le
    _ ≤ ∑ _k ∈ univ.filter fun k => v ∈ triSet (tri k), 2 :=
        sum_le_sum fun k hk => card_triSet_erase_le _ v (mem_filter.1 hk).2
    _ = 2 * listDeg tri v := by rw [sum_const, smul_eq_mul, listDeg, mul_comm]

theorem degX_forb_le (tri : Fin t → Fin 3 → Fin n) {B₁ B₂ ℓ : ℝ} {s : St n t}
    (hg : GoodSt B₁ B₂ s) (hℓ : ∀ v, (listDeg tri v : ℝ) ≤ ℓ * n) (v : Fin n) :
    (degX (forb tri s) v : ℝ) ≤ (2 * ℓ + B₁ + B₂) * n := by
  have h1 : degX (forb tri s) v ≤ degX (oldEdges tri) v + degX s.U₁ v + degX s.U₂ v :=
    (degX_union_le (oldEdges tri ∪ s.U₁) s.U₂ v).trans
      (Nat.add_le_add_right (degX_union_le (oldEdges tri) s.U₁ v) _)
  have h2 := degX_oldEdges_le tri v
  have h3 : degX s.U₁ v ≤ potA s v := Nat.le_add_right _ (4 * topCnt s v)
  have h1' : (degX (forb tri s) v : ℝ) ≤ degX (oldEdges tri) v + degX s.U₁ v + degX s.U₂ v := by
    exact_mod_cast h1
  have h2' : (degX (oldEdges tri) v : ℝ) ≤ 2 * listDeg tri v := by exact_mod_cast h2
  have h3' : (degX s.U₁ v : ℝ) ≤ potA s v := by exact_mod_cast h3
  obtain ⟨g1, g2⟩ := hg v
  have := hℓ v
  linarith

/-! ### Phase I -/

variable {G Gs : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel Gs.Adj] {ε : ℝ}
  {Q : Fin (t + r) → St n t → Cfg n → Prop}
  (tri : Fin t → Fin 3 → Fin n) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3))

theorem floor_bound {K : ℝ} (hK0 : 0 ≤ K) {X : Finset (Sym2 (Fin n))}
    (hK : ∀ v, (degX X v : ℝ) ≤ K) : (∀ u, degX X u ≤ ⌊K⌋₊) ∧ (⌊K⌋₊ : ℝ) ≤ K :=
  ⟨fun u => Nat.le_floor (hK u), Nat.floor_le hK0⟩

/-- **Phase I availability.** -/
theorem card_avail1_ge (hT : IsPairTypical G Gs ε 16) (hε : ε ≤ 1 / 32)
    (hδ : 8 ≤ density Gs ^ 4 * n) (htri : ∀ k, Function.Injective (tri k)) {k : Fin (t + r)}
    (hk : (k : ℕ) < t) (s : St n t) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ v, (degX (forb tri s) v : ℝ) ≤ K) (hQ : ∀ y, Q k s y) :
    27 / 64 * density Gs ^ 9 * n ^ 3 - 18 * (K * n ^ 2) ≤ ((avail Gs Q tri pr k s).card : ℝ) := by
  classical
  set a := tri ⟨k, hk⟩ with ha
  set bad := univ.filter fun y : Cfg n => ∃ e ∈ newEdges (emb a y) fixed1, e ∈ forb tri s
    with hbad
  have hsub : good1 Gs a \ bad ⊆ avail Gs Q tri pr k s := by
    intro y hy
    rw [mem_sdiff] at hy
    obtain ⟨hy1, hy2⟩ := hy
    simp only [good1, mem_filter, mem_univ, true_and] at hy1
    rw [mem_avail]
    refine ⟨⟨Or.inl hk, emb a y, stepEmb_of_lt hk s y, hy1.1, fun e he => ?_⟩, hQ y⟩
    rw [fixedAt_of_lt hk] at he
    refine ⟨hy1.2 e he, fun hf => hy2 ?_⟩
    exact mem_filter.2 ⟨mem_univ _, e, he, hf⟩
  obtain ⟨hfl, hflK⟩ := floor_bound hK0 hK
  have hb : bad.card ≤ 18 * (⌊K⌋₊ * n ^ 2) := card_bad1_le a (forb tri s) hfl
  have hb' : (bad.card : ℝ) ≤ 18 * (K * n ^ 2) := by
    have : (bad.card : ℝ) ≤ 18 * ((⌊K⌋₊ : ℝ) * n ^ 2) := by exact_mod_cast hb
    have hn : (0 : ℝ) ≤ n ^ 2 := by positivity
    nlinarith
  have hg := card_good1_ge hT hε hδ a (htri _)
  have h1 : ((good1 Gs a).card : ℝ) - bad.card ≤ ((good1 Gs a \ bad).card : ℝ) := by
    have := le_card_sdiff bad (good1 Gs a)
    have h' : (good1 Gs a).card ≤ (good1 Gs a \ bad).card + bad.card := by
      have := card_le_card_sdiff_add_card (s := good1 Gs a) (t := bad)
      omega
    have : ((good1 Gs a).card : ℝ) ≤ (good1 Gs a \ bad).card + bad.card := by exact_mod_cast h'
    linarith
  have h2 : ((good1 Gs a \ bad).card : ℝ) ≤ (avail Gs Q tri pr k s).card := by
    exact_mod_cast card_le_card hsub
  linarith

/-! ### Phase II -/

variable (Gs) in
/-- New edges of distinct steps before time `K` of a run are distinct. -/
theorem newAt_disjoint_run {ω : Fin (t + r) → Perm (Cfg n)} {K : ℕ} {sK : St n t}
    (hK : run Gs Q tri pr K ω = some sK) {j k : Fin (t + r)} (hj : (j : ℕ) < K) (hk : (k : ℕ) < K)
    (hjk : j ≠ k) {e : Sym2 (Fin n)} (he1 : e ∈ newAt Gs Q tri pr j ω)
    (he2 : e ∈ newAt Gs Q tri pr k ω) : False := by
  have key : ∀ j k : Fin (t + r), (j : ℕ) < k → (k : ℕ) < K → e ∈ newAt Gs Q tri pr j ω →
      e ∈ newAt Gs Q tri pr k ω → False := by
    intro j k hlt hkK hj hk
    obtain ⟨s, hs, -⟩ := run_le Gs Q (show (k : ℕ) ≤ K by omega) hK
    obtain ⟨s₁, h₁, hle⟩ := run_le Gs Q (show (j : ℕ) + 1 ≤ k by omega) hs
    have h1 := newAt_subset Gs Q h₁ hj
    apply newAt_forb Gs Q hs hk
    simp only [forb, mem_union]
    rcases mem_union.1 h1 with h | h
    · exact Or.inl (Or.inr (hle.1 h))
    · exact Or.inr (hle.2.1 h)
  rcases lt_or_gt_of_ne (fun h : (j : ℕ) = k => hjk (Fin.ext h)) with h | h
  · exact key j k h hk he1 he2
  · exact key k j h hj he2 he1

variable (Gs) in
/-- A Phase I step recorded in the state of a run: its octahedron is injective and its new edges
are `newAt`. -/
theorem phase1_info {ω : Fin (t + r) → Perm (Cfg n)} {K : ℕ} {s : St n t}
    (hs : run Gs Q tri pr K ω = some s) (m : Fin t) (hm : (m : ℕ) < K) {w : Cfg n}
    (hw : s.top m = some w) :
    Function.Injective (emb (tri m) w) ∧
      newAt Gs Q tri pr (Fin.castAdd r m) ω = newEdges (emb (tri m) w) fixed1 := by
  obtain ⟨y, hy, hy'⟩ := top_of_run Gs Q m hm hs
  rw [hw] at hy'
  cases hy'
  obtain ⟨sm, hsm, -⟩ := run_le Gs Q (show ((Fin.castAdd r m : Fin (t + r)) : ℕ) ≤ K by
    simp only [Fin.val_castAdd]; omega) hs
  obtain ⟨⟨-, φ, hφ, hinj, -⟩, -⟩ := (mem_avail Gs Q tri pr).1 (chosen_mem_avail Gs Q tri pr hsm hy)
  rw [stepEmb_castAdd] at hφ
  cases hφ
  refine ⟨hinj, ?_⟩
  rw [newAt, embAt_eq Gs Q hsm hy, stepEmb_castAdd, fixedAt_of_lt (by simp)]
  rfl

theorem fin3_ne_add : ∀ j c : Fin 3, c ≠ 0 → j ≠ j + c := by decide

theorem fin3_add12 : ∀ j : Fin 3, j + 1 ≠ j + 2 := by decide

theorem fin3_cases_ne0 : ∀ c : Fin 3, c ≠ 0 → c = 1 ∨ c = 2 := by decide

theorem newEdge_top_bot (a w : Fin 3 → Fin n) (j c : Fin 3) (hc : c ≠ 0) :
    s(w j, a (j + c)) ∈ newEdges (emb a w) fixed1 :=
  mem_newEdges_iff.2 ⟨(j, 1), (j + c, 0), fin3_ne_add j c hc, by simp [fixed1], by simp⟩

theorem emb_top_ne_bot {a w : Fin 3 → Fin n} (h : Function.Injective (emb a w)) (j j' : Fin 3) :
    w j ≠ a j' := by
  have := h.ne (a₁ := (j, 1)) (a₂ := (j', 0)) (fun h => by simp [Prod.ext_iff] at h)
  simpa using this

variable (Gs) in
/-- **The fixed vertices of a Phase II octahedron are distinct**: `a, b, x` (the bottom row) are
distinct and differ from `x'`. -/
theorem phase2_bottom {sg : Fin t → ℤ} {S : SimpleGraph (Fin n)}
    (htri : ∀ k, Function.Injective (tri k)) (hP : IsPairing tri sg S pr)
    {ω : Fin (t + r) → Perm (Cfg n)} {K : ℕ} {s : St n t} (hs : run Gs Q tri pr K ω = some s)
    (hK : t ≤ K) (i : Fin r) {w w' : Cfg n} (hw : s.top (pr i).1.1 = some w)
    (hw' : s.top (pr i).2.1 = some w') :
    Function.Injective (base2 (tri (pr i).1.1) (pr i).1.2 (w (pr i).1.2)) ∧
      ∀ j, base2 (tri (pr i).1.1) (pr i).1.2 (w (pr i).1.2) j ≠ w' (pr i).2.2 := by
  have hpos := hP.pos i
  have hneg := hP.neg i
  have hedge := hP.edge i
  set k₁ := (pr i).1.1 with hk₁
  set j₁ := (pr i).1.2 with hj₁
  set k₂ := (pr i).2.1 with hk₂
  set j₂ := (pr i).2.2 with hj₂
  obtain ⟨hinj1, hnew1⟩ := phase1_info Gs tri pr hs k₁ (by have := k₁.2; omega) hw
  obtain ⟨hinj2, hnew2⟩ := phase1_info Gs tri pr hs k₂ (by have := k₂.2; omega) hw'
  have hk12 : k₁ ≠ k₂ := by
    intro h
    rw [h, hneg] at hpos
    norm_num at hpos
  have hin : ∀ c : Fin 3, c ≠ 0 → ∃ c' : Fin 3, c' ≠ 0 ∧ tri k₁ (j₁ + c) = tri k₂ (j₂ + c') := by
    intro c hc
    have hmem : tri k₁ (j₁ + c) ∈ oppEdge (tri k₂) j₂ := by
      rw [← hedge, mem_oppEdge]
      rcases fin3_cases_ne0 c hc with rfl | rfl
      · left; rfl
      · right; rfl
    rcases mem_oppEdge.1 hmem with h | h
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
  have hne_x' : ∀ c : Fin 3, c ≠ 0 → tri k₁ (j₁ + c) ≠ w' j₂ := by
    intro c hc
    obtain ⟨c', -, h⟩ := hin c hc
    rw [h]
    exact (emb_top_ne_bot hinj2 j₂ (j₂ + c')).symm
  have hxx' : w j₁ ≠ w' j₂ := by
    intro hx
    obtain ⟨c', hc', h⟩ := hin 1 (by decide)
    have he1 := newEdge_top_bot (tri k₁) w j₁ 1 (by decide)
    have he2 := newEdge_top_bot (tri k₂) w' j₂ c' hc'
    rw [hx, h, ← hnew1] at he1
    rw [← hnew2] at he2
    exact newAt_disjoint_run Gs tri pr hs (by simp only [Fin.val_castAdd]; omega)
      (by simp only [Fin.val_castAdd]; omega) (fun h => hk12 (Fin.castAdd_injective _ _ h)) he1 he2
  have hab : tri k₁ (j₁ + 1) ≠ tri k₁ (j₁ + 2) := (htri k₁).ne (fin3_add12 j₁)
  have hxa : ∀ c, w j₁ ≠ tri k₁ (j₁ + c) := fun c => emb_top_ne_bot hinj1 j₁ _
  constructor
  · intro p q h
    fin_cases p <;> fin_cases q <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      base2_zero, base2_one, base2_two] at h ⊢
    all_goals first | rfl | exact absurd h hab | exact absurd h.symm hab |
      exact absurd h.symm (hxa _) | exact absurd h (hxa _)
  · intro j
    fin_cases j
    · simpa using hne_x' 1 (by decide)
    · simpa using hne_x' 2 (by decide)
    · simpa using hxx'

/-- **Phase II availability.** -/
theorem card_avail2_ge {sg : Fin t → ℤ} {S : SimpleGraph (Fin n)}
    (hT : IsPairTypical G Gs ε 16) (hε : ε ≤ 1 / 32) (hδ : 8 ≤ density Gs ^ 4 * n)
    (htri : ∀ k, Function.Injective (tri k)) (hP : IsPairing tri sg S pr) {k : Fin (t + r)}
    (hk : ¬ (k : ℕ) < t) {ω : Fin (t + r) → Perm (Cfg n)} {s : St n t}
    (hs : run Gs Q tri pr k ω = some s) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ v, (degX (forb tri s) v : ℝ) ≤ K) (hQ : ∀ y, Q k s y) :
    9 / 16 * density Gs ^ 7 * n ^ 2 - 14 * (K * n) ≤ ((avail Gs Q tri pr k s).card : ℝ) := by
  classical
  have hk' : (k : ℕ) - t < r := by have := k.2; omega
  set i : Fin r := ⟨k - t, hk'⟩ with hi
  obtain ⟨w, -, hw⟩ := top_of_run Gs Q (pr i).1.1 (k := k) (by have := (pr i).1.1.2; omega) hs
  obtain ⟨w', -, hw'⟩ := top_of_run Gs Q (pr i).2.1 (k := k) (by have := (pr i).2.1.2; omega) hs
  obtain ⟨hbt, hx'⟩ := phase2_bottom Gs tri pr htri hP hs (by omega) i hw hw'
  set bt := base2 (tri (pr i).1.1) (pr i).1.2 (w (pr i).1.2) with hbtdef
  set x' := w' (pr i).2.2 with hx'def
  have hφ : ∀ y, stepEmb tri pr k s y = some (emb bt (top2 y x')) :=
    fun y => stepEmb_of_ge tri pr hk y hw hw'
  set bad := univ.filter fun y : Cfg n => y 2 = y 0 ∧
    ∃ e ∈ newEdges (emb bt (top2 y x')) fixed2, e ∈ forb tri s with hbad
  have hsub : good2 Gs bt x' \ bad ⊆ avail Gs Q tri pr k s := by
    intro y hy
    rw [mem_sdiff] at hy
    obtain ⟨hy1, hy2⟩ := hy
    simp only [good2, mem_filter, mem_univ, true_and] at hy1
    rw [mem_avail]
    refine ⟨⟨Or.inr hy1.1, emb bt (top2 y x'), hφ y, hy1.2.1, fun e he => ?_⟩, hQ y⟩
    rw [fixedAt_of_ge hk] at he
    refine ⟨hy1.2.2 e he, fun hf => hy2 ?_⟩
    exact mem_filter.2 ⟨mem_univ _, hy1.1, e, he, hf⟩
  obtain ⟨hfl, hflK⟩ := floor_bound hK0 hK
  have hb : bad.card ≤ 14 * (⌊K⌋₊ * n) := card_bad2_le bt x' (forb tri s) hfl
  have hb' : (bad.card : ℝ) ≤ 14 * (K * n) := by
    have : (bad.card : ℝ) ≤ 14 * ((⌊K⌋₊ : ℝ) * n) := by exact_mod_cast hb
    have hn : (0 : ℝ) ≤ n := by positivity
    nlinarith
  have hg := card_good2_ge hT hε hδ bt hbt x' hx'
  have h1 : ((good2 Gs bt x').card : ℝ) - bad.card ≤ ((good2 Gs bt x' \ bad).card : ℝ) := by
    have h' : (good2 Gs bt x').card ≤ (good2 Gs bt x' \ bad).card + bad.card := by
      have := card_le_card_sdiff_add_card (s := good2 Gs bt x') (t := bad)
      omega
    have : ((good2 Gs bt x').card : ℝ) ≤ (good2 Gs bt x' \ bad).card + bad.card := by
      exact_mod_cast h'
    linarith
  have h2 : ((good2 Gs bt x' \ bad).card : ℝ) ≤ (avail Gs Q tri pr k s).card := by
    exact_mod_cast card_le_card hsub
  linarith

end Octa

end Keevash
