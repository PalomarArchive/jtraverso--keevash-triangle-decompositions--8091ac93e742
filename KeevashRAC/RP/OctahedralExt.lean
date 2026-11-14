/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.OctahedralCount

/-! # Extension counts (the special cases of Lemma 2.10 used in §3.2)

Lemma 2.10 of the paper counts the extensions of a `16`-degenerate extension `E = (φ, F, H)` in a
`(c, 16)`-typical graph.  The Octahedral Elimination Algorithm only needs *lower bounds* for two
specific extensions, all of whose new edges lie in `G*`, and we prove exactly these from the
`(c, 16)`-typicality of the pair `(G, G*)` (`IsPairTypical`, which with `S* = S` is the
`(c, 16)`-typicality of `G*`):

* `card_commonGs_ge`: `|⋂_{x ∈ S} G*(x)| ≥ (1 - |S| c) d(G*)^{|S|} n` for `|S| ≤ 16` (the
  one-vertex extensions);
* `card_good1_ge` (Phase I, `H = K_{2,2,2}`, `F` = a triangle, `|H \ H[F]| = 9`,
  `|V(H) \ F| = 3`): at least `(27/64) d(G*)⁹ n³` top rows `y` give an injective octahedron
  `emb a y` whose `9` new edges lie in `G*`;
* `card_good2_ge` (Phase II, `F` = two triangles sharing an edge, `|H \ H[F]| = 7`,
  `|V(H) \ F| = 2`): at least `(9/16) d(G*)⁷ n²` configurations.

Both follow by choosing the new vertices one at a time (a degeneracy order), each in a common
`G*`-neighbourhood of at most `4` vertices; the constants hold for `c ≤ 1/32` and
`d(G*)⁴ n ≥ 8`.  (The paper's `(1 ± 60c)` / `(1 ± 50c)` two-sided estimates are not needed: only
the lower bounds enter the analysis.)
-/

@[expose] public section

namespace Keevash

namespace Octa

open Finset Pseudorandom Pseudorandom.Keevash

variable {n : ℕ}

theorem dens_nonneg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : 0 ≤ density G := by
  unfold density; positivity

theorem dens_le_one (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : density G ≤ 1 := by
  unfold density
  apply div_le_one_of_le₀ _ (by positivity)
  have := G.card_edgeFinset_le_card_choose_two
  rw [Fintype.card_fin] at this
  exact_mod_cast this

variable {G Gs : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel Gs.Adj] {ε : ℝ}

theorem mem_pairNbhd_self {S : Finset (Fin n)} {w : Fin n} :
    w ∈ pairNbhd G Gs S S ↔ ∀ x ∈ S, Gs.Adj x w := by
  simp [pairNbhd]

/-- **Lemma 2.10, one new vertex**: a common `G*`-neighbourhood of `S`, `|S| ≤ 16`, has at least
`(1 - |S| c) d(G*)^{|S|} n` vertices. -/
theorem card_commonGs_ge (hT : IsPairTypical G Gs ε 16) (S : Finset (Fin n)) (hS : S.card ≤ 16) :
    (1 - S.card * ε) * density Gs ^ S.card * n ≤ ((pairNbhd G Gs S S).card : ℝ) := by
  have h := hT S S subset_rfl hS
  rw [Nat.sub_self, pow_zero, mul_one] at h
  linarith [(abs_le.1 h).1]

/-- One level of the greedy count: at least `(3/4) d(G*)^s n` choices. -/
theorem level_ge (hT : IsPairTypical G Gs ε 16) (hε : ε ≤ 1 / 32)
    (hδ : 8 ≤ density Gs ^ 4 * n) {S : Finset (Fin n)} {s : ℕ} (hS : S.card = s) (hs : s ≤ 4)
    (z : Fin n) :
    3 / 4 * density Gs ^ s * n ≤ (((pairNbhd G Gs S S).erase z).card : ℝ) := by
  have h1 := card_commonGs_ge hT S (by omega)
  rw [hS] at h1
  have h2 : ((pairNbhd G Gs S S).card : ℝ) - 1 ≤ ((pairNbhd G Gs S S).erase z).card := by
    have := pred_card_le_card_erase (s := pairNbhd G Gs S S) (a := z)
    have h3 : ((pairNbhd G Gs S S).card : ℝ) ≤ ((pairNbhd G Gs S S).erase z).card + 1 := by
      exact_mod_cast (show (pairNbhd G Gs S S).card ≤ ((pairNbhd G Gs S S).erase z).card + 1
        by omega)
    linarith
  have hδ0 := dens_nonneg Gs
  have hδ1 := dens_le_one Gs
  have hpow : density Gs ^ 4 ≤ density Gs ^ s := pow_le_pow_of_le_one hδ0 hδ1 hs
  have hs' : (s : ℝ) ≤ 4 := by exact_mod_cast hs
  have hε' : (s : ℝ) * ε ≤ 1 / 8 := by
    rcases le_or_gt 0 ε with he | he
    · nlinarith
    · nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have hX : 8 ≤ density Gs ^ s * n := le_trans hδ (by gcongr)
  have hX0 : 0 ≤ density Gs ^ s * n := by linarith
  nlinarith

omit [DecidableRel G.Adj] [DecidableRel Gs.Adj] in
/-- An octahedron all of whose new pairs are `G*`-edges, injective on the fixed positions and on
each part, is injective. -/
theorem inj_of_adj {φ : Pos → Fin n} {F : Finset Pos}
    (hadj : ∀ p q : Pos, p.1 ≠ q.1 → ¬ (p ∈ F ∧ q ∈ F) → Gs.Adj (φ p) (φ q))
    (hfix : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → φ p ≠ φ q) (hsame : ∀ j, φ (j, 0) ≠ φ (j, 1)) :
    Function.Injective φ := by
  intro p q h
  by_contra hne
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun h2 => hne (Prod.ext h1 h2)
    obtain ⟨j, i⟩ := p
    obtain ⟨j', i'⟩ := q
    simp only at h1 h2
    subst h1
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases i' with rfl | rfl
    · exact h2 rfl
    · exact hsame j h
    · exact hsame j h.symm
    · exact h2 rfl
  · by_cases hF : p ∈ F ∧ q ∈ F
    · exact hfix p hF.1 q hF.2 hne h
    · exact (hadj p q h1 hF).ne h

omit [DecidableRel G.Adj] [DecidableRel Gs.Adj] in
theorem gs_of_adj {φ : Pos → Fin n} {F : Finset Pos}
    (hadj : ∀ p q : Pos, p.1 ≠ q.1 → ¬ (p ∈ F ∧ q ∈ F) → Gs.Adj (φ p) (φ q)) :
    ∀ e ∈ newEdges φ F, e ∈ Gs.edgeSet := by
  intro e he
  obtain ⟨p, q, h1, h2, rfl⟩ := mem_newEdges_iff.1 he
  exact hadj p q h1 h2

/-! ### Phase I -/

variable (Gs) in
open Classical in
/-- The Phase I configurations for the triangle `a` with no excluded edges: the octahedron is
injective and its new edges lie in `G*`. -/
noncomputable def good1 (a : Fin 3 → Fin n) : Finset (Cfg n) :=
  univ.filter fun y => Function.Injective (emb a y) ∧
    ∀ e ∈ newEdges (emb a y) fixed1, e ∈ Gs.edgeSet

omit [DecidableRel G.Adj] [DecidableRel Gs.Adj] in
theorem adj1 {a y : Fin 3 → Fin n} (hya : ∀ j j', j ≠ j' → Gs.Adj (y j) (a j'))
    (hyy : ∀ j j', j ≠ j' → Gs.Adj (y j) (y j')) :
    ∀ p q : Pos, p.1 ≠ q.1 → ¬ (p ∈ fixed1 ∧ q ∈ fixed1) → Gs.Adj (emb a y p) (emb a y q) := by
  rintro ⟨j, i⟩ ⟨j', i'⟩ h1 h2
  simp only [fixed1, mem_filter, mem_univ, true_and] at h1 h2
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases i' with rfl | rfl
  · exact absurd ⟨rfl, rfl⟩ h2
  · simpa using (hya j' j (Ne.symm h1)).symm
  · simpa using hya j j' h1
  · simpa using hyy j j' h1

theorem mem_good1 {a y : Fin 3 → Fin n} (ha : Function.Injective a)
    (hya : ∀ j j', j ≠ j' → Gs.Adj (y j) (a j')) (hyy : ∀ j j', j ≠ j' → Gs.Adj (y j) (y j'))
    (hne : ∀ j, a j ≠ y j) : y ∈ good1 Gs a := by
  classical
  have hadj := adj1 hya hyy
  refine mem_filter.2 ⟨mem_univ _, inj_of_adj hadj ?_ (fun j => by simpa using hne j),
    gs_of_adj hadj⟩
  rintro ⟨j, i⟩ hp ⟨j', i'⟩ hq hpq
  simp only [fixed1, mem_filter, mem_univ, true_and] at hp hq
  subst hp hq
  have : j ≠ j' := fun h => hpq (by rw [h])
  simpa using ha.ne this

/-- **Lemma 2.10, Phase I case.** -/
theorem card_good1_ge (hT : IsPairTypical G Gs ε 16) (hε : ε ≤ 1 / 32)
    (hδ : 8 ≤ density Gs ^ 4 * n) (a : Fin 3 → Fin n) (ha : Function.Injective a) :
    27 / 64 * density Gs ^ 9 * n ^ 3 ≤ ((good1 Gs a).card : ℝ) := by
  classical
  set δ := density Gs with hδdef
  have hδ0 : 0 ≤ δ := dens_nonneg Gs
  set A0 := (pairNbhd G Gs {a 1, a 2} {a 1, a 2}).erase (a 0) with hA0
  set A1 := fun y0 : Fin n => (pairNbhd G Gs {a 0, a 2, y0} {a 0, a 2, y0}).erase (a 1) with hA1
  set A2 := fun y0 y1 : Fin n =>
    (pairNbhd G Gs {a 0, a 1, y0, y1} {a 0, a 1, y0, y1}).erase (a 2) with hA2
  have m0 : ∀ y0 ∈ A0, y0 ≠ a 0 ∧ Gs.Adj (a 1) y0 ∧ Gs.Adj (a 2) y0 := by
    intro y0 h
    rw [hA0, mem_erase, mem_pairNbhd_self] at h
    exact ⟨h.1, h.2 _ (by simp), h.2 _ (by simp)⟩
  have m1 : ∀ y0 y1, y1 ∈ A1 y0 →
      y1 ≠ a 1 ∧ Gs.Adj (a 0) y1 ∧ Gs.Adj (a 2) y1 ∧ Gs.Adj y0 y1 := by
    intro y0 y1 h
    rw [hA1, mem_erase, mem_pairNbhd_self] at h
    exact ⟨h.1, h.2 _ (by simp), h.2 _ (by simp), h.2 _ (by simp)⟩
  have m2 : ∀ y0 y1 y2, y2 ∈ A2 y0 y1 → y2 ≠ a 2 ∧ Gs.Adj (a 0) y2 ∧ Gs.Adj (a 1) y2 ∧
      Gs.Adj y0 y2 ∧ Gs.Adj y1 y2 := by
    intro y0 y1 y2 h
    rw [hA2, mem_erase, mem_pairNbhd_self] at h
    exact ⟨h.1, h.2 _ (by simp), h.2 _ (by simp), h.2 _ (by simp), h.2 _ (by simp)⟩
  have a01 : a 0 ≠ a 1 := ha.ne (by decide)
  have a02 : a 0 ≠ a 2 := ha.ne (by decide)
  have a12 : a 1 ≠ a 2 := ha.ne (by decide)
  have c0 : 3 / 4 * δ ^ 2 * n ≤ (A0.card : ℝ) :=
    level_ge hT hε hδ (card_pair a12) (by norm_num) _
  have c1 : ∀ y0 ∈ A0, 3 / 4 * δ ^ 3 * n ≤ ((A1 y0).card : ℝ) := by
    intro y0 hy0
    obtain ⟨h0, h1, h2⟩ := m0 y0 hy0
    refine level_ge hT hε hδ ?_ (by norm_num) _
    rw [card_eq_three]
    exact ⟨_, _, _, a02, Ne.symm h0, (Gs.ne_of_adj h2), rfl⟩
  have c2 : ∀ y0 ∈ A0, ∀ y1 ∈ A1 y0, 3 / 4 * δ ^ 4 * n ≤ ((A2 y0 y1).card : ℝ) := by
    intro y0 hy0 y1 hy1
    obtain ⟨h0, h1, h2⟩ := m0 y0 hy0
    obtain ⟨g0, g1, g2, g3⟩ := m1 y0 y1 hy1
    refine level_ge hT hε hδ ?_ (by norm_num) _
    rw [card_insert_of_notMem, card_eq_three.2 ⟨_, _, _, Gs.ne_of_adj h1, Ne.symm g0,
      Gs.ne_of_adj g3, rfl⟩]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨a01, Ne.symm h0, Gs.ne_of_adj g1⟩
  -- the injection from the greedy choices
  have hle : ((A0.sigma fun y0 => (A1 y0).sigma fun y1 => A2 y0 y1).card : ℝ) ≤
      (good1 Gs a).card := by
    refine (Nat.cast_le.2 (card_le_card_of_injOn
      (fun z : (Σ _ : Fin n, Σ _ : Fin n, Fin n) => (![z.1, z.2.1, z.2.2] : Cfg n))
      ?_ ?_))
    · rintro ⟨y0, y1, y2⟩ hz
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at hz
      obtain ⟨h0, h1, h2⟩ := m0 y0 hz.1
      obtain ⟨g0, g1, g2, g3⟩ := m1 y0 y1 hz.2.1
      obtain ⟨k0, k1, k2, k3, k4⟩ := m2 y0 y1 y2 hz.2.2
      refine mem_good1 ha ?_ ?_ ?_
      · intro j j' hjj
        fin_cases j <;> fin_cases j' <;> simp at hjj ⊢
        · exact h1.symm
        · exact h2.symm
        · exact g1.symm
        · exact g2.symm
        · exact k1.symm
        · exact k2.symm
      · intro j j' hjj
        fin_cases j <;> fin_cases j' <;> simp at hjj ⊢
        · exact g3
        · exact k3
        · exact g3.symm
        · exact k4
        · exact k3.symm
        · exact k4.symm
      · intro j
        fin_cases j
        · exact Ne.symm h0
        · exact Ne.symm g0
        · exact Ne.symm k0
    · rintro ⟨y0, y1, y2⟩ - ⟨y0', y1', y2'⟩ - h
      have e0 := congrFun h 0
      have e1 := congrFun h 1
      have e2 := congrFun h 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2
      subst e0 e1 e2
      rfl
  refine le_trans ?_ hle
  rw [card_sigma]
  push_cast
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc 27 / 64 * δ ^ 9 * (n : ℝ) ^ 3
      = (3 / 4 * δ ^ 2 * n) * ((3 / 4 * δ ^ 3 * n) * (3 / 4 * δ ^ 4 * n)) := by ring
    _ ≤ ∑ y0 ∈ A0, ((3 / 4 * δ ^ 3 * n) * (3 / 4 * δ ^ 4 * n)) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right c0 (by positivity)
    _ ≤ ∑ y0 ∈ A0, ∑ y1 ∈ A1 y0, (3 / 4 * δ ^ 4 * n) := by
        refine sum_le_sum fun y0 hy0 => ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (c1 y0 hy0) (by positivity)
    _ ≤ ∑ y0 ∈ A0, ∑ y1 ∈ A1 y0, ((A2 y0 y1).card : ℝ) :=
        sum_le_sum fun y0 hy0 => sum_le_sum fun y1 hy1 => c2 y0 hy0 y1 hy1
    _ = _ := by simp [card_sigma]

/-! ### Phase II -/

variable (Gs) in
open Classical in
/-- The Phase II configurations for the bottom row `bt = (a, b, x)` and the vertex `x'` with no
excluded edges (encoded by `y` with `y 2 = y 0`). -/
noncomputable def good2 (bt : Fin 3 → Fin n) (x' : Fin n) : Finset (Cfg n) :=
  univ.filter fun y => y 2 = y 0 ∧ Function.Injective (emb bt (top2 y x')) ∧
    ∀ e ∈ newEdges (emb bt (top2 y x')) fixed2, e ∈ Gs.edgeSet

omit [DecidableRel G.Adj] [DecidableRel Gs.Adj] in
theorem adj2 {bt y : Fin 3 → Fin n} {x' : Fin n}
    (h0 : ∀ q : Pos, q.1 ≠ 0 → Gs.Adj (y 0) (emb bt (top2 y x') q))
    (h1 : ∀ q : Pos, q.1 ≠ 1 → Gs.Adj (y 1) (emb bt (top2 y x') q)) :
    ∀ p q : Pos, p.1 ≠ q.1 → ¬ (p ∈ fixed2 ∧ q ∈ fixed2) →
      Gs.Adj (emb bt (top2 y x') p) (emb bt (top2 y x') q) := by
  have key : ∀ p q : Pos, p.1 ≠ q.1 → p ∉ fixed2 →
      Gs.Adj (emb bt (top2 y x') p) (emb bt (top2 y x') q) := by
    rintro ⟨j, i⟩ q hjq hp
    simp only [fixed2, mem_filter, mem_univ, true_and, not_or] at hp hjq
    rcases fin2_cases i with rfl | rfl
    · exact absurd rfl hp.1
    · fin_cases j
      · simpa using h0 q (Ne.symm hjq)
      · simpa using h1 q (Ne.symm hjq)
      · exact absurd rfl hp.2
  intro p q hpq hF
  by_cases hp : p ∈ fixed2
  · have hq : q ∉ fixed2 := fun hq => hF ⟨hp, hq⟩
    exact (key q p (Ne.symm hpq) hq).symm
  · exact key p q hpq hp

/-- **Lemma 2.10, Phase II case.** -/
theorem card_good2_ge (hT : IsPairTypical G Gs ε 16) (hε : ε ≤ 1 / 32)
    (hδ : 8 ≤ density Gs ^ 4 * n) (bt : Fin 3 → Fin n) (hbt : Function.Injective bt) (x' : Fin n)
    (hx' : ∀ j, bt j ≠ x') :
    9 / 16 * density Gs ^ 7 * n ^ 2 ≤ ((good2 Gs bt x').card : ℝ) := by
  classical
  set δ := density Gs with hδdef
  have hδ0 : 0 ≤ δ := dens_nonneg Gs
  set A0 := (pairNbhd G Gs {bt 1, bt 2, x'} {bt 1, bt 2, x'}).erase (bt 0) with hA0
  set A1 := fun y0 : Fin n =>
    (pairNbhd G Gs {bt 0, bt 2, x', y0} {bt 0, bt 2, x', y0}).erase (bt 1) with hA1
  have m0 : ∀ y0 ∈ A0, y0 ≠ bt 0 ∧ Gs.Adj (bt 1) y0 ∧ Gs.Adj (bt 2) y0 ∧ Gs.Adj x' y0 := by
    intro y0 h
    rw [hA0, mem_erase, mem_pairNbhd_self] at h
    exact ⟨h.1, h.2 _ (by simp), h.2 _ (by simp), h.2 _ (by simp)⟩
  have m1 : ∀ y0 y1, y1 ∈ A1 y0 → y1 ≠ bt 1 ∧ Gs.Adj (bt 0) y1 ∧ Gs.Adj (bt 2) y1 ∧
      Gs.Adj x' y1 ∧ Gs.Adj y0 y1 := by
    intro y0 y1 h
    rw [hA1, mem_erase, mem_pairNbhd_self] at h
    exact ⟨h.1, h.2 _ (by simp), h.2 _ (by simp), h.2 _ (by simp), h.2 _ (by simp)⟩
  have b01 : bt 0 ≠ bt 1 := hbt.ne (by decide)
  have b02 : bt 0 ≠ bt 2 := hbt.ne (by decide)
  have b12 : bt 1 ≠ bt 2 := hbt.ne (by decide)
  have c0 : 3 / 4 * δ ^ 3 * n ≤ (A0.card : ℝ) := by
    refine level_ge hT hε hδ ?_ (by norm_num) _
    rw [card_eq_three]
    exact ⟨_, _, _, b12, hx' 1, hx' 2, rfl⟩
  have c1 : ∀ y0 ∈ A0, 3 / 4 * δ ^ 4 * n ≤ ((A1 y0).card : ℝ) := by
    intro y0 hy0
    obtain ⟨h0, h1, h2, h3⟩ := m0 y0 hy0
    refine level_ge hT hε hδ ?_ (by norm_num) _
    rw [card_insert_of_notMem, card_eq_three.2 ⟨_, _, _, hx' 2, Gs.ne_of_adj h2,
      Gs.ne_of_adj h3, rfl⟩]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨b02, hx' 0, Ne.symm h0⟩
  have hle : ((A0.sigma fun y0 => A1 y0).card : ℝ) ≤ (good2 Gs bt x').card := by
    refine (Nat.cast_le.2 (card_le_card_of_injOn
      (fun z : (Σ _ : Fin n, Fin n) => (![z.1, z.2, z.1] : Cfg n)) ?_ ?_))
    · rintro ⟨y0, y1⟩ hz
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at hz
      obtain ⟨h0, h1, h2, h3⟩ := m0 y0 hz.1
      obtain ⟨g0, g1, g2, g3, g4⟩ := m1 y0 y1 hz.2
      have hadj := adj2 (bt := bt) (y := ![y0, y1, y0]) (x' := x') (Gs := Gs) ?_ ?_
      · refine mem_filter.2 ⟨mem_univ _, rfl, inj_of_adj hadj ?_ ?_, gs_of_adj hadj⟩
        · rintro ⟨j, i⟩ hp ⟨j', i'⟩ hq hpq
          simp only [fixed2, mem_filter, mem_univ, true_and] at hp hq
          rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases i' with rfl | rfl
          · have : j ≠ j' := fun h => hpq (by rw [h])
            simpa using hbt.ne this
          · rcases hq with hq | hq
            · exact absurd hq (by decide)
            · subst hq; simpa using hx' j
          · rcases hp with hp | hp
            · exact absurd hp (by decide)
            · subst hp; simpa using (hx' j').symm
          · rcases hp with hp | hp
            · exact absurd hp (by decide)
            · rcases hq with hq | hq
              · exact absurd hq (by decide)
              · exact absurd (by rw [hp, hq]) hpq
        · intro j
          fin_cases j
          · simpa using Ne.symm h0
          · simpa using Ne.symm g0
          · simpa using hx' 2
      · rintro ⟨j, i⟩ hj
        simp only at hj
        fin_cases j
        · exact absurd rfl hj
        · rcases fin2_cases i with rfl | rfl
          · simpa using h1.symm
          · simpa using g4
        · rcases fin2_cases i with rfl | rfl
          · simpa using h2.symm
          · simpa using h3.symm
      · rintro ⟨j, i⟩ hj
        simp only at hj
        fin_cases j
        · rcases fin2_cases i with rfl | rfl
          · simpa using g1.symm
          · simpa using g4.symm
        · exact absurd rfl hj
        · rcases fin2_cases i with rfl | rfl
          · simpa using g2.symm
          · simpa using g3.symm
    · rintro ⟨y0, y1⟩ - ⟨y0', y1'⟩ - h
      have e0 := congrFun h 0
      have e1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at e0 e1
      subst e0 e1
      rfl
  refine le_trans ?_ hle
  rw [card_sigma]
  push_cast
  calc 9 / 16 * δ ^ 7 * (n : ℝ) ^ 2 = (3 / 4 * δ ^ 3 * n) * (3 / 4 * δ ^ 4 * n) := by ring
    _ ≤ ∑ y0 ∈ A0, (3 / 4 * δ ^ 4 * n) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right c0 (by positivity)
    _ ≤ ∑ y0 ∈ A0, ((A1 y0).card : ℝ) := sum_le_sum fun y0 hy0 => c1 y0 hy0

end Octa

end Keevash
