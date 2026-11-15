/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.Octahedral
public import KeevashRAC.CT.ExtGood

/-!
# The Octahedral Elimination Algorithm with good configurations (Phase I)

For the `c`-typical version of Theorem 2.1 the Octahedral Elimination Algorithm only takes
configurations that keep the vertex sets it will later count in `G*` good (`QG`):

* Phase I, step `k` (triangle `a = tri k`, top row `y`): the octahedron is good relative to `a`
  (`GoodRel (triSet a) (triSet a ∪ triSet y)`), and for every pairing `i` whose other shallow
  triangle was chosen earlier (vertex `z`, old edge `{a', b'}`), `GoodRel {a', b', z} {a', b', z, y j}`.
* Phase II (pair `i`, bottom row `(a, b, x)`, top row `(y 0, y 1, x')`):
  `GoodRel {a, b, x, x'} {a, b, x, x', y 0}`.

`level_geG`: one level of the greedy count of `card_good1_ge` for a good set `S`, after removing
at most `δ^4 n / 16` further vertices, still has `(3/4) δ^s n` elements.
`card_good1G_ge`: the Phase I configurations satisfying `QG` still number `(27/64) δ^9 n^3`.
-/

@[expose] public section

namespace KeevashRAC.CT

open Finset Pseudorandom Pseudorandom.Keevash Keevash Keevash.Octa Equiv

variable {n t r : ℕ}

open Classical in
/-- The filter on configurations used for the `c`-typical version (see the module docstring). -/
noncomputable def QG (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ)
    (tri : Fin t → Fin 3 → Fin n) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)) :
    Fin (t + r) → St n t → Cfg n → Prop :=
  fun k s y =>
    if hk : (k : ℕ) < t then
      GoodRel G c (triSet (tri ⟨k, hk⟩)) (triSet (tri ⟨k, hk⟩) ∪ triSet y) ∧
      ∀ (i : Fin r) (j : Fin 3) (w : Cfg n),
        ((pr i).1 = (⟨k, hk⟩, j) → s.top (pr i).2.1 = some w →
          GoodRel G c (insert (w (pr i).2.2) (oppEdge (tri ⟨k, hk⟩) j))
            (insert (y j) (insert (w (pr i).2.2) (oppEdge (tri ⟨k, hk⟩) j)))) ∧
        ((pr i).2 = (⟨k, hk⟩, j) → s.top (pr i).1.1 = some w →
          GoodRel G c (insert (w (pr i).1.2) (oppEdge (tri ⟨k, hk⟩) j))
            (insert (y j) (insert (w (pr i).1.2) (oppEdge (tri ⟨k, hk⟩) j))))
    else
      ∀ (hk' : (k : ℕ) - t < r) (w w' : Cfg n), s.top (pr ⟨k - t, hk'⟩).1.1 = some w →
        s.top (pr ⟨k - t, hk'⟩).2.1 = some w' →
        GoodRel G c (insert (w' (pr ⟨k - t, hk'⟩).2.2)
            (triSet (base2 (tri (pr ⟨k - t, hk'⟩).1.1) (pr ⟨k - t, hk'⟩).1.2
              (w (pr ⟨k - t, hk'⟩).1.2))))
          (insert (y 0) (insert (w' (pr ⟨k - t, hk'⟩).2.2)
            (triSet (base2 (tri (pr ⟨k - t, hk'⟩).1.1) (pr ⟨k - t, hk'⟩).1.2
              (w (pr ⟨k - t, hk'⟩).1.2)))))

variable {G Gs : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel Gs.Adj] {c ε : ℝ}

/-- A common `G*`-neighbourhood of a good set. -/
theorem card_commonGs_geG (hT : IsPairTypicalOn G Gs ε 16 (GoodSet G c)) (S : Finset (Fin n))
    (hS : S.card ≤ 16) (hgood : GoodSet G c S) :
    (1 - S.card * ε) * density Gs ^ S.card * n ≤ ((pairNbhd G Gs S S).card : ℝ) := by
  have h := hT S S subset_rfl hS hgood
  rw [Nat.sub_self, pow_zero, mul_one] at h
  linarith [(abs_le.1 h).1]

/-- One level of the greedy count for a good set, after removing at most `δ^4 n / 16` vertices. -/
theorem level_geG (hT : IsPairTypicalOn G Gs ε 16 (GoodSet G c)) (hε : ε ≤ 1 / 32)
    (hδ : 16 ≤ density Gs ^ 4 * n) {S : Finset (Fin n)} {s : ℕ} (hS : S.card = s) (hs : s ≤ 4)
    (hgood : GoodSet G c S) (z : Fin n) (E : Finset (Fin n))
    (hE : (E.card : ℝ) ≤ density Gs ^ 4 * n / 16) :
    3 / 4 * density Gs ^ s * n ≤ ((((pairNbhd G Gs S S).erase z) \ E).card : ℝ) := by
  have h1 := card_commonGs_geG hT S (by omega) hgood
  rw [hS] at h1
  have h2 : ((pairNbhd G Gs S S).card : ℝ) - 1 - E.card ≤
      ((((pairNbhd G Gs S S).erase z) \ E).card : ℝ) := by
    have h3 : (pairNbhd G Gs S S).card ≤ ((pairNbhd G Gs S S).erase z).card + 1 := by
      have := pred_card_le_card_erase (s := pairNbhd G Gs S S) (a := z); omega
    have h4 : ((pairNbhd G Gs S S).erase z).card ≤
        (((pairNbhd G Gs S S).erase z) \ E).card + E.card := card_le_card_sdiff_add_card
    have : ((pairNbhd G Gs S S).card : ℝ) ≤ (((pairNbhd G Gs S S).erase z) \ E).card + E.card + 1 :=
      by exact_mod_cast (show (pairNbhd G Gs S S).card ≤
        (((pairNbhd G Gs S S).erase z) \ E).card + E.card + 1 by omega)
    linarith
  have hδ0 := dens_nonneg Gs
  have hδ1 := dens_le_one Gs
  have hpow : density Gs ^ 4 ≤ density Gs ^ s := pow_le_pow_of_le_one hδ0 hδ1 hs
  have hs' : (s : ℝ) ≤ 4 := by exact_mod_cast hs
  have hε' : (s : ℝ) * ε ≤ 1 / 8 := by
    rcases le_or_gt 0 ε with he | he
    · nlinarith
    · nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have hX : 16 ≤ density Gs ^ s * n := le_trans hδ (by gcongr)
  have hE' : (E.card : ℝ) ≤ density Gs ^ s * n / 16 := hE.trans (by gcongr)
  nlinarith


/-! ### Exclusions in Phase I -/

/-- The partner condition of `QG` for coordinate `j` of a Phase I configuration on `a = tri kk`
with value `x`. -/
def PartnerOK (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ)
    (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)) (s : St n t) (kk : Fin t) (j : Fin 3)
    (a : Fin 3 → Fin n) (x : Fin n) : Prop :=
  ∀ (i : Fin r) (w : Cfg n),
    ((pr i).1 = (kk, j) → s.top (pr i).2.1 = some w →
      GoodRel G c (insert (w (pr i).2.2) (oppEdge a j))
        (insert x (insert (w (pr i).2.2) (oppEdge a j)))) ∧
    ((pr i).2 = (kk, j) → s.top (pr i).1.1 = some w →
      GoodRel G c (insert (w (pr i).1.2) (oppEdge a j))
        (insert x (insert (w (pr i).1.2) (oppEdge a j))))

theorem card_oppEdge_le (a : Fin 3 → Fin n) (j : Fin 3) : (oppEdge a j).card ≤ 2 := by
  unfold oppEdge; exact card_insert_le _ _ |>.trans (by simp)

open Classical in
/-- At most `32 · 4^15 η` values violate the partner condition (each shallow triangle is paired at
most once on each side). -/
theorem card_not_partnerOK_le {η : ℝ}
    (hbad : ∀ T : Finset (Fin n), GoodSet G c T → T.card ≤ 15 →
      ((univ.filter fun x => ¬ GoodSet G c (insert x T)).card : ℝ) ≤ η) (hη : 0 ≤ η)
    (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)) (hinjp : Function.Injective fun i => (pr i).1)
    (hinjn : Function.Injective fun i => (pr i).2) (s : St n t) (kk : Fin t) (j : Fin 3)
    (a : Fin 3 → Fin n) :
    ((univ.filter fun x => ¬ PartnerOK G c pr s kk j a x).card : ℝ) ≤ 32 * 4 ^ 15 * η := by
  classical
  -- one-element bounds
  have hone : ∀ X : Finset (Fin n), X.card ≤ 3 →
      ((univ.filter fun x => ¬ GoodRel G c X (insert x X)).card : ℝ) ≤ 16 * 4 ^ 15 * η := by
    intro X hX
    have h := card_not_GoodRel_le G c hbad hη (subset_refl X) (goodRel_self G c X)
    have hX' : ((X.card : ℝ) + 1) ^ 15 ≤ 4 ^ 15 := by
      have : (X.card : ℝ) ≤ 3 := by exact_mod_cast hX
      gcongr; linarith
    calc _ ≤ 16 * ((X.card : ℝ) + 1) ^ 15 * η := h
      _ ≤ 16 * 4 ^ 15 * η := by gcongr
  set I1 := univ.filter fun i : Fin r => (pr i).1 = (kk, j)
  set I2 := univ.filter fun i : Fin r => (pr i).2 = (kk, j)
  have hI1 : I1.card ≤ 1 := card_le_one.2 fun i hi i' hi' => hinjp (by
    simp only [I1, mem_filter, mem_univ, true_and] at hi hi'; simp only; rw [hi, hi'])
  have hI2 : I2.card ≤ 1 := card_le_one.2 fun i hi i' hi' => hinjn (by
    simp only [I2, mem_filter, mem_univ, true_and] at hi hi'; simp only; rw [hi, hi'])
  set U1 := I1.biUnion fun i => (s.top (pr i).2.1).toFinset.biUnion fun w =>
    univ.filter fun x => ¬ GoodRel G c (insert (w (pr i).2.2) (oppEdge a j))
      (insert x (insert (w (pr i).2.2) (oppEdge a j)))
  set U2 := I2.biUnion fun i => (s.top (pr i).1.1).toFinset.biUnion fun w =>
    univ.filter fun x => ¬ GoodRel G c (insert (w (pr i).1.2) (oppEdge a j))
      (insert x (insert (w (pr i).1.2) (oppEdge a j)))
  have hsub : univ.filter (fun x => ¬ PartnerOK G c pr s kk j a x) ⊆ U1 ∪ U2 := by
    intro x hx
    have hx' : ¬ PartnerOK G c pr s kk j a x := (mem_filter.1 hx).2
    by_contra hnot
    apply hx'
    intro i w
    constructor
    · intro h1 h2
      by_contra h3
      exact hnot (mem_union_left _ (mem_biUnion.2 ⟨i, by simp [I1, h1],
        mem_biUnion.2 ⟨w, by simp [h2], by simpa using h3⟩⟩))
    · intro h1 h2
      by_contra h3
      exact hnot (mem_union_right _ (mem_biUnion.2 ⟨i, by simp [I2, h1],
        mem_biUnion.2 ⟨w, by simp [h2], by simpa using h3⟩⟩))
  have hU : ∀ (I : Finset (Fin r)) (hI : I.card ≤ 1) (o : Fin r → Option (Cfg n))
      (X : Fin r → Cfg n → Finset (Fin n)), (∀ i w, (X i w).card ≤ 3) →
      ((I.biUnion fun i => (o i).toFinset.biUnion fun w =>
        univ.filter fun x => ¬ GoodRel G c (X i w) (insert x (X i w))).card : ℝ) ≤
        16 * 4 ^ 15 * η := by
    intro I hI o X hX
    calc ((I.biUnion fun i => (o i).toFinset.biUnion fun w =>
          univ.filter fun x => ¬ GoodRel G c (X i w) (insert x (X i w))).card : ℝ)
        ≤ ∑ i ∈ I, (((o i).toFinset.biUnion fun w =>
            univ.filter fun x => ¬ GoodRel G c (X i w) (insert x (X i w))).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ _i ∈ I, 16 * 4 ^ 15 * η := by
          refine sum_le_sum fun i _ => ?_
          cases h : o i with
          | none => simp; positivity
          | some w =>
            simp only [Option.toFinset_some, singleton_biUnion]
            exact hone _ (hX i w)
      _ ≤ 16 * 4 ^ 15 * η := by
          rw [sum_const, nsmul_eq_mul]
          have : (I.card : ℝ) ≤ 1 := by exact_mod_cast hI
          have h0 : 0 ≤ 16 * 4 ^ 15 * η := by positivity
          nlinarith
  have hc : ∀ (w : Cfg n) (v : Fin 3), (insert (w v) (oppEdge a j)).card ≤ 3 := fun w v =>
    (card_insert_le _ _).trans (by have := card_oppEdge_le a j; omega)
  have h1 := hU I1 hI1 (fun i => s.top (pr i).2.1)
    (fun i w => insert (w (pr i).2.2) (oppEdge a j)) (fun i w => hc w _)
  have h2 := hU I2 hI2 (fun i => s.top (pr i).1.1)
    (fun i w => insert (w (pr i).1.2) (oppEdge a j)) (fun i w => hc w _)
  calc ((univ.filter fun x => ¬ PartnerOK G c pr s kk j a x).card : ℝ)
      ≤ ((U1 ∪ U2).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ (U1.card : ℝ) + U2.card := by exact_mod_cast card_union_le _ _
    _ ≤ 32 * 4 ^ 15 * η := by linarith


/-! ### Phase I count -/

open Classical in
/-- The excluded values for coordinate `j` of a Phase I configuration on `a = tri kk`, given the
current vertex set `X ⊇ triSet a`. -/
noncomputable def exclI (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ)
    (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)) (s : St n t) (kk : Fin t)
    (a : Fin 3 → Fin n) (X : Finset (Fin n)) (j : Fin 3) : Finset (Fin n) :=
  univ.filter fun x => ¬ GoodRel G c (triSet a) (insert x X) ∨ ¬ PartnerOK G c pr s kk j a x

theorem card_triSet_le (a : Fin 3 → Fin n) : (triSet a).card ≤ 3 := by
  unfold triSet
  exact (card_insert_le _ _).trans (by have := card_insert_le (a 1) {a 2}; simp at this ⊢; omega)

theorem card_exclI_le {η : ℝ}
    (hbad : ∀ T : Finset (Fin n), GoodSet G c T → T.card ≤ 15 →
      ((univ.filter fun x => ¬ GoodSet G c (insert x T)).card : ℝ) ≤ η) (hη : 0 ≤ η)
    (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)) (hinjp : Function.Injective fun i => (pr i).1)
    (hinjn : Function.Injective fun i => (pr i).2) (s : St n t) (kk : Fin t) (a : Fin 3 → Fin n)
    {X : Finset (Fin n)} (hX0 : triSet a ⊆ X) (hX : GoodRel G c (triSet a) X) (hXc : X.card ≤ 5)
    (j : Fin 3) :
    ((exclI G c pr s kk a X j).card : ℝ) ≤ 16 * 6 ^ 15 * η + 32 * 4 ^ 15 * η := by
  classical
  have h1 := card_not_GoodRel_le G c hbad hη hX0 hX
  have h2 := card_not_partnerOK_le hbad hη pr hinjp hinjn s kk j a
  have hsub : exclI G c pr s kk a X j ⊆ (univ.filter fun x => ¬ GoodRel G c (triSet a) (insert x X)) ∪
      (univ.filter fun x => ¬ PartnerOK G c pr s kk j a x) := by
    intro x hx
    simp only [exclI, mem_filter, mem_univ, true_and] at hx
    rcases hx with h | h
    · exact mem_union_left _ (by simpa using h)
    · exact mem_union_right _ (by simpa using h)
  have hXc' : ((X.card : ℝ) + 1) ^ 15 ≤ 6 ^ 15 := by
    have : (X.card : ℝ) ≤ 5 := by exact_mod_cast hXc
    gcongr; linarith
  calc ((exclI G c pr s kk a X j).card : ℝ)
      ≤ (((univ.filter fun x => ¬ GoodRel G c (triSet a) (insert x X)) ∪
          (univ.filter fun x => ¬ PartnerOK G c pr s kk j a x)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ((univ.filter fun x => ¬ GoodRel G c (triSet a) (insert x X)).card : ℝ) +
          (univ.filter fun x => ¬ PartnerOK G c pr s kk j a x).card := by
        exact_mod_cast card_union_le _ _
    _ ≤ 16 * ((X.card : ℝ) + 1) ^ 15 * η + 32 * 4 ^ 15 * η := add_le_add h1 h2
    _ ≤ 16 * 6 ^ 15 * η + 32 * 4 ^ 15 * η := by gcongr

theorem mem_exclI_not {pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)} {s : St n t} {kk : Fin t}
    {a : Fin 3 → Fin n} {X : Finset (Fin n)} {j : Fin 3} {x : Fin n}
    (h : x ∉ exclI G c pr s kk a X j) :
    GoodRel G c (triSet a) (insert x X) ∧ PartnerOK G c pr s kk j a x := by
  classical
  simp only [exclI, mem_filter, mem_univ, true_and, not_or, not_not] at h
  exact h

/-- A set meeting `triSet a` in at most two vertices inside a set good relative to `triSet a`
is good. -/
theorem goodSet_of_goodRel {a : Fin 3 → Fin n} {X S : Finset (Fin n)}
    (hpair : ∀ S : Finset (Fin n), S.card ≤ 2 → GoodSet G c S) (hX : GoodRel G c (triSet a) X)
    (hSX : S ⊆ X) (hS : S.card ≤ 16) (hSa : (S ∩ triSet a).card ≤ 2) : GoodSet G c S :=
  hX S hSX hS (hpair _ hSa)

open Classical in
/-- **Lemma 2.10, Phase I case, good configurations.** -/
theorem card_good1G_ge (hT : IsPairTypicalOn G Gs ε 16 (GoodSet G c)) (hε : ε ≤ 1 / 32)
    (hδ : 16 ≤ density Gs ^ 4 * n)
    (hpair : ∀ S : Finset (Fin n), S.card ≤ 2 → GoodSet G c S) {η : ℝ} (hη : 0 ≤ η)
    (hbad : ∀ T : Finset (Fin n), GoodSet G c T → T.card ≤ 15 →
      ((univ.filter fun x => ¬ GoodSet G c (insert x T)).card : ℝ) ≤ η)
    (hηδ : 16 * 6 ^ 15 * η + 32 * 4 ^ 15 * η ≤ density Gs ^ 4 * n / 16)
    (tri : Fin t → Fin 3 → Fin n) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3))
    (hinjp : Function.Injective fun i => (pr i).1) (hinjn : Function.Injective fun i => (pr i).2)
    (s : St n t) (k : Fin (t + r)) (hk : (k : ℕ) < t) (ha : Function.Injective (tri ⟨k, hk⟩)) :
    27 / 64 * density Gs ^ 9 * n ^ 3 ≤
      (((good1 Gs (tri ⟨k, hk⟩)).filter (fun y => QG G c tri pr k s y)).card : ℝ) := by
  classical
  set δ := density Gs with hδdef
  have hδ0 : 0 ≤ δ := dens_nonneg Gs
  set kk : Fin t := ⟨k, hk⟩ with hkk
  set a := tri kk with hadef
  set X0 := triSet a with hX0
  have a01 : a 0 ≠ a 1 := ha.ne (by decide)
  have a02 : a 0 ≠ a 2 := ha.ne (by decide)
  have a12 : a 1 ≠ a 2 := ha.ne (by decide)
  have hmemX0 : ∀ v, v ∈ X0 ↔ v = a 0 ∨ v = a 1 ∨ v = a 2 := fun v => by simp [hX0, triSet]
  set E := exclI G c pr s kk a with hEdef
  set A0 := ((pairNbhd G Gs {a 1, a 2} {a 1, a 2}).erase (a 0)) \ E X0 0 with hA0
  set A1 := fun y0 : Fin n =>
    ((pairNbhd G Gs {a 0, a 2, y0} {a 0, a 2, y0}).erase (a 1)) \ E (insert y0 X0) 1 with hA1
  set A2 := fun y0 y1 : Fin n =>
    ((pairNbhd G Gs {a 0, a 1, y0, y1} {a 0, a 1, y0, y1}).erase (a 2)) \
      E (insert y1 (insert y0 X0)) 2 with hA2
  have m0 : ∀ y0 ∈ A0, y0 ≠ a 0 ∧ Gs.Adj (a 1) y0 ∧ Gs.Adj (a 2) y0 ∧
      GoodRel G c X0 (insert y0 X0) ∧ PartnerOK G c pr s kk 0 a y0 := by
    intro y0 h
    rw [hA0, mem_sdiff, mem_erase, mem_pairNbhd_self] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact ⟨h1, h2 _ (by simp), h2 _ (by simp), mem_exclI_not h3⟩
  have m1 : ∀ y0 y1, y1 ∈ A1 y0 →
      y1 ≠ a 1 ∧ Gs.Adj (a 0) y1 ∧ Gs.Adj (a 2) y1 ∧ Gs.Adj y0 y1 ∧
      GoodRel G c X0 (insert y1 (insert y0 X0)) ∧ PartnerOK G c pr s kk 1 a y1 := by
    intro y0 y1 h
    rw [hA1, mem_sdiff, mem_erase, mem_pairNbhd_self] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact ⟨h1, h2 _ (by simp), h2 _ (by simp), h2 _ (by simp), mem_exclI_not h3⟩
  have m2 : ∀ y0 y1 y2, y2 ∈ A2 y0 y1 → y2 ≠ a 2 ∧ Gs.Adj (a 0) y2 ∧ Gs.Adj (a 1) y2 ∧
      Gs.Adj y0 y2 ∧ Gs.Adj y1 y2 ∧
      GoodRel G c X0 (insert y2 (insert y1 (insert y0 X0))) ∧ PartnerOK G c pr s kk 2 a y2 := by
    intro y0 y1 y2 h
    rw [hA2, mem_sdiff, mem_erase, mem_pairNbhd_self] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact ⟨h1, h2 _ (by simp), h2 _ (by simp), h2 _ (by simp), h2 _ (by simp), mem_exclI_not h3⟩
  have hX0c : X0.card ≤ 3 := card_triSet_le a
  have hEc : ∀ {X : Finset (Fin n)}, X0 ⊆ X → GoodRel G c X0 X → X.card ≤ 5 → ∀ j,
      ((E X j).card : ℝ) ≤ δ ^ 4 * n / 16 := fun hX0' hX hXc j =>
    (card_exclI_le hbad hη pr hinjp hinjn s kk a hX0' hX hXc j).trans hηδ
  have c0 : 3 / 4 * δ ^ 2 * n ≤ (A0.card : ℝ) :=
    level_geG hT hε hδ (card_pair a12) (by norm_num) (hpair _ (by rw [card_pair a12]))
      _ _ (hEc subset_rfl (goodRel_self G c X0) (by omega) 0)
  have c1 : ∀ y0 ∈ A0, 3 / 4 * δ ^ 3 * n ≤ ((A1 y0).card : ℝ) := by
    intro y0 hy0
    obtain ⟨h0, h1, h2, hg, -⟩ := m0 y0 hy0
    have hy0X : y0 ∉ X0 := by
      rw [hmemX0]; rintro (h | h | h)
      · exact h0 h
      · exact Gs.ne_of_adj h1 h.symm
      · exact Gs.ne_of_adj h2 h.symm
    have hS3 : ({a 0, a 2, y0} : Finset (Fin n)).card = 3 := by
      rw [card_eq_three]
      exact ⟨_, _, _, a02, Ne.symm h0, (Gs.ne_of_adj h2), rfl⟩
    refine level_geG hT hε hδ hS3 (by norm_num) ?_ _ _ ?_
    · refine goodSet_of_goodRel hpair hg (fun v hv => ?_) (by omega) ?_
      · simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact mem_insert_of_mem (by simp [hX0, triSet])
        · exact mem_insert_of_mem (by simp [hX0, triSet])
        · exact mem_insert_self _ _
      · calc _ ≤ ({a 0, a 2} : Finset (Fin n)).card := card_le_card (fun v hv => by
              rw [mem_inter] at hv
              simp only [mem_insert, mem_singleton] at hv ⊢
              rcases hv.1 with h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · exact absurd (h ▸ hv.2) hy0X)
          _ ≤ 2 := card_le_two
    · refine hEc (subset_insert _ _) hg ?_ 1
      exact (card_insert_le _ _).trans (by omega)
  have c2 : ∀ y0 ∈ A0, ∀ y1 ∈ A1 y0, 3 / 4 * δ ^ 4 * n ≤ ((A2 y0 y1).card : ℝ) := by
    intro y0 hy0 y1 hy1
    obtain ⟨h0, h1, h2, -, -⟩ := m0 y0 hy0
    obtain ⟨g0, g1, g2, g3, hg, -⟩ := m1 y0 y1 hy1
    have hy0X : y0 ∉ X0 := by
      rw [hmemX0]; rintro (h | h | h)
      · exact h0 h
      · exact Gs.ne_of_adj h1 h.symm
      · exact Gs.ne_of_adj h2 h.symm
    have hy1X : y1 ∉ X0 := by
      rw [hmemX0]; rintro (h | h | h)
      · exact Gs.ne_of_adj g1 h.symm
      · exact g0 h
      · exact Gs.ne_of_adj g2 h.symm
    have hS4 : ({a 0, a 1, y0, y1} : Finset (Fin n)).card = 4 := by
      rw [card_insert_of_notMem, card_eq_three.2 ⟨_, _, _, Gs.ne_of_adj h1, Ne.symm g0,
        Gs.ne_of_adj g3, rfl⟩]
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨a01, Ne.symm h0, Gs.ne_of_adj g1⟩
    refine level_geG hT hε hδ hS4 (by norm_num) ?_ _ _ ?_
    · refine goodSet_of_goodRel hpair hg (fun v hv => ?_) (by omega) ?_
      · simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact mem_insert_of_mem (mem_insert_of_mem (by simp [hX0, triSet]))
        · exact mem_insert_of_mem (mem_insert_of_mem (by simp [hX0, triSet]))
        · exact mem_insert_of_mem (mem_insert_self _ _)
        · exact mem_insert_self _ _
      · calc _ ≤ ({a 0, a 1} : Finset (Fin n)).card := card_le_card (fun v hv => by
              rw [mem_inter] at hv
              simp only [mem_insert, mem_singleton] at hv ⊢
              rcases hv.1 with h | h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · exact absurd (h ▸ hv.2) hy0X
              · exact absurd (h ▸ hv.2) hy1X)
          _ ≤ 2 := card_le_two
    · refine hEc ((subset_insert _ _).trans (subset_insert _ _)) hg ?_ 2
      exact (card_insert_le _ _).trans ((Nat.add_le_add_right (card_insert_le _ _) _).trans
        (by omega))
  -- the injection from the greedy choices
  have hle : ((A0.sigma fun y0 => (A1 y0).sigma fun y1 => A2 y0 y1).card : ℝ) ≤
      ((good1 Gs a).filter (fun y => QG G c tri pr k s y)).card := by
    refine (Nat.cast_le.2 (card_le_card_of_injOn
      (fun z : (Σ _ : Fin n, Σ _ : Fin n, Fin n) => (![z.1, z.2.1, z.2.2] : Cfg n))
      ?_ ?_))
    · rintro ⟨y0, y1, y2⟩ hz
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at hz
      obtain ⟨h0, h1, h2, -, p0⟩ := m0 y0 hz.1
      obtain ⟨g0, g1, g2, g3, -, p1⟩ := m1 y0 y1 hz.2.1
      obtain ⟨k0, k1, k2, k3, k4, hgood, p2⟩ := m2 y0 y1 y2 hz.2.2
      rw [mem_coe, mem_filter]
      refine ⟨mem_good1 ha ?_ ?_ ?_, ?_⟩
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
      · simp only [QG, hk, ↓reduceDIte]
        refine ⟨?_, fun i j w => ?_⟩
        · have heq : triSet (tri ⟨k, hk⟩) ∪ triSet (![y0, y1, y2] : Cfg n) =
              insert y2 (insert y1 (insert y0 X0)) := by
            ext v; simp only [hX0, hadef, hkk, triSet, mem_union, mem_insert, mem_singleton,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
              Matrix.tail_cons]
            tauto
          rw [heq]; exact hgood
        · fin_cases j
          · exact p0 i w
          · exact p1 i w
          · exact p2 i w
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


/-! ### Phase II count -/

open Classical in
/-- **Lemma 2.10, Phase II case, good configurations**: if `{b, x, x'}` and `{a, x, x'}` are good
(`bt = (a, b, x)`), the Phase II configurations keeping `{a, b, x, x', y 0}` good relative to
`{a, b, x, x'}` still number `(9/16) δ^7 n^2`. -/
theorem card_good2G_ge (hT : IsPairTypicalOn G Gs ε 16 (GoodSet G c)) (hε : ε ≤ 1 / 32)
    (hδ : 16 ≤ density Gs ^ 4 * n) {η : ℝ} (hη : 0 ≤ η)
    (hbad : ∀ T : Finset (Fin n), GoodSet G c T → T.card ≤ 15 →
      ((univ.filter fun x => ¬ GoodSet G c (insert x T)).card : ℝ) ≤ η)
    (hηδ : 16 * 5 ^ 15 * η ≤ density Gs ^ 4 * n / 16)
    (bt : Fin 3 → Fin n) (hbt : Function.Injective bt) (x' : Fin n)
    (hx' : ∀ j, bt j ≠ x') (hg1 : GoodSet G c {bt 1, bt 2, x'}) (hg0 : GoodSet G c {bt 0, bt 2, x'}) :
    9 / 16 * density Gs ^ 7 * n ^ 2 ≤ (((good2 Gs bt x').filter
      (fun y => GoodRel G c (insert x' (triSet bt)) (insert (y 0) (insert x' (triSet bt))))).card :
        ℝ) := by
  classical
  set δ := density Gs with hδdef
  have hδ0 : 0 ≤ δ := dens_nonneg Gs
  set B := insert x' (triSet bt) with hB
  have hBc : B.card ≤ 4 := (card_insert_le _ _).trans (by have := card_triSet_le bt; omega)
  set E0 := univ.filter fun y0 => ¬ GoodRel G c B (insert y0 B) with hE0
  have hE0c : (E0.card : ℝ) ≤ density Gs ^ 4 * n / 16 := by
    have h := card_not_GoodRel_le G c hbad hη (subset_refl B) (goodRel_self G c B)
    have hB' : ((B.card : ℝ) + 1) ^ 15 ≤ 5 ^ 15 := by
      have : (B.card : ℝ) ≤ 4 := by exact_mod_cast hBc
      gcongr; linarith
    calc (E0.card : ℝ) ≤ 16 * ((B.card : ℝ) + 1) ^ 15 * η := h
      _ ≤ 16 * 5 ^ 15 * η := by gcongr
      _ ≤ _ := hηδ
  set A0 := ((pairNbhd G Gs {bt 1, bt 2, x'} {bt 1, bt 2, x'}).erase (bt 0)) \ E0 with hA0
  set A1 := fun y0 : Fin n =>
    (pairNbhd G Gs {bt 0, bt 2, x', y0} {bt 0, bt 2, x', y0}).erase (bt 1) with hA1
  have m0 : ∀ y0 ∈ A0, y0 ≠ bt 0 ∧ Gs.Adj (bt 1) y0 ∧ Gs.Adj (bt 2) y0 ∧ Gs.Adj x' y0 ∧
      GoodRel G c B (insert y0 B) := by
    intro y0 h
    rw [hA0, mem_sdiff, mem_erase, mem_pairNbhd_self] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨h1, h2 _ (by simp), h2 _ (by simp), h2 _ (by simp), ?_⟩
    simpa [hE0] using h3
  have m1 : ∀ y0 y1, y1 ∈ A1 y0 → y1 ≠ bt 1 ∧ Gs.Adj (bt 0) y1 ∧ Gs.Adj (bt 2) y1 ∧
      Gs.Adj x' y1 ∧ Gs.Adj y0 y1 := by
    intro y0 y1 h
    rw [hA1, mem_erase, mem_pairNbhd_self] at h
    exact ⟨h.1, h.2 _ (by simp), h.2 _ (by simp), h.2 _ (by simp), h.2 _ (by simp)⟩
  have b01 : bt 0 ≠ bt 1 := hbt.ne (by decide)
  have b02 : bt 0 ≠ bt 2 := hbt.ne (by decide)
  have b12 : bt 1 ≠ bt 2 := hbt.ne (by decide)
  have c0 : 3 / 4 * δ ^ 3 * n ≤ (A0.card : ℝ) := by
    refine level_geG hT hε hδ ?_ (by norm_num) hg1 _ _ hE0c
    rw [card_eq_three]
    exact ⟨_, _, _, b12, hx' 1, hx' 2, rfl⟩
  have c1 : ∀ y0 ∈ A0, 3 / 4 * δ ^ 4 * n ≤ ((A1 y0).card : ℝ) := by
    intro y0 hy0
    obtain ⟨h0, h1, h2, h3, hg⟩ := m0 y0 hy0
    have hy0B : y0 ∉ B := by
      simp only [hB, triSet, mem_insert, mem_singleton, not_or]
      exact ⟨Gs.ne_of_adj h3 |>.symm, h0, (Gs.ne_of_adj h1).symm, (Gs.ne_of_adj h2).symm⟩
    have hSB : ({bt 0, bt 2, x', y0} : Finset (Fin n)) ∩ B = {bt 0, bt 2, x'} := by
      ext v
      simp only [hB, triSet, mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h | h | h | h, h'⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · subst h
          exact absurd (by simp only [hB, triSet, mem_insert, mem_singleton]; tauto) hy0B
      · rintro (h | h | h)
        · exact ⟨Or.inl h, Or.inr (Or.inl h)⟩
        · exact ⟨Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr h))⟩
        · exact ⟨Or.inr (Or.inr (Or.inl h)), Or.inl h⟩
    have hS : GoodSet G c ({bt 0, bt 2, x', y0} : Finset (Fin n)) := by
      refine hg _ (fun v hv => ?_) ?_ (by rw [hSB]; exact hg0)
      · simp only [mem_insert, mem_singleton] at hv
        simp only [hB, triSet, mem_insert, mem_singleton]
        tauto
      · exact (card_insert_le _ _).trans ((Nat.add_le_add_right (card_insert_le _ _) _).trans
          ((Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) _) _).trans
            (by simp)))
    refine (level_geG hT hε hδ ?_ (by norm_num) hS _ ∅ (by simp; positivity)).trans
      (le_of_eq (by rw [sdiff_empty]))
    rw [card_insert_of_notMem, card_eq_three.2 ⟨_, _, _, hx' 2, Gs.ne_of_adj h2,
      Gs.ne_of_adj h3, rfl⟩]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨b02, hx' 0, Ne.symm h0⟩
  have hle : ((A0.sigma fun y0 => A1 y0).card : ℝ) ≤ ((good2 Gs bt x').filter
      (fun y => GoodRel G c (insert x' (triSet bt)) (insert (y 0) (insert x' (triSet bt))))).card :=
      by
    refine (Nat.cast_le.2 (card_le_card_of_injOn
      (fun z : (Σ _ : Fin n, Fin n) => (![z.1, z.2, z.1] : Cfg n)) ?_ ?_))
    · rintro ⟨y0, y1⟩ hz
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at hz
      obtain ⟨h0, h1, h2, h3, hgood⟩ := m0 y0 hz.1
      obtain ⟨g0, g1, g2, g3, g4⟩ := m1 y0 y1 hz.2
      have hadj := adj2 (bt := bt) (y := ![y0, y1, y0]) (x' := x') (Gs := Gs) ?_ ?_
      · refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl, inj_of_adj hadj ?_ ?_, gs_of_adj hadj⟩,
          by simpa using hgood⟩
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


/-! ### The goodness of the Phase II bottom sets in a run -/

/-- A set of at most three vertices containing `v ∉ B`, inside a set good relative to `B`, is good
(its part in `B` has at most two vertices). -/
theorem good_of_rel3 (hpair : ∀ S : Finset (Fin n), S.card ≤ 2 → GoodSet G c S)
    {B T : Finset (Fin n)} {v : Fin n} (hGR : GoodRel G c B (insert v B)) (hvB : v ∉ B)
    (hT : T ⊆ insert v B) (hvT : v ∈ T) (hT3 : T.card ≤ 3) : GoodSet G c T :=
  hGR T hT (by omega) (hpair _ ((card_le_card (s := T ∩ B) (t := T.erase v) fun x hx =>
    mem_erase.2 ⟨fun h => hvB (by rw [← h]; exact (mem_inter.1 hx).2), (mem_inter.1 hx).1⟩).trans
      (by rw [card_erase_of_mem hvT]; omega)))

section Run

variable (Gs) {Q : Fin (t + r) → St n t → Cfg n → Prop}
  {tri : Fin t → Fin 3 → Fin n} {pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)}

theorem chosen_of_top {ω : Fin (t + r) → Perm (Cfg n)} {K : ℕ} {s : St n t}
    (hs : run Gs Q tri pr K ω = some s) {m : Fin t} (hm : (m : ℕ) < K) {w : Cfg n}
    (hw : s.top m = some w) : chosen Gs Q tri pr (Fin.castAdd r m) ω = some w := by
  obtain ⟨y, hy, hy'⟩ := top_of_run Gs Q m hm hs
  rw [hw] at hy'
  cases hy'
  exact hy

/-- A configuration recorded in the state satisfied the filter `Q` when it was chosen. -/
theorem q_of_top {ω : Fin (t + r) → Perm (Cfg n)} {K : ℕ} {s : St n t}
    (hs : run Gs Q tri pr K ω = some s) {m : Fin t} (hm : (m : ℕ) < K) {w : Cfg n}
    (hw : s.top m = some w) :
    ∃ sm, run Gs Q tri pr (Fin.castAdd r m : Fin (t + r)) ω = some sm ∧
      Q (Fin.castAdd r m) sm w := by
  obtain ⟨sm, hsm, -⟩ := run_le Gs Q (show ((Fin.castAdd r m : Fin (t + r)) : ℕ) ≤ K by
    simp only [Fin.val_castAdd]; omega) hs
  exact ⟨sm, hsm, ((mem_avail Gs Q tri pr).1
    (chosen_mem_avail Gs Q tri pr hsm (chosen_of_top Gs hs hm hw))).2⟩

end Run

/-- **The bottom sets of a Phase II octahedron are good** in a run of the algorithm with filter
`QG`: with `bt = (a, b, x)` and `x'` as in `card_avail2_ge`, `{b, x, x'}` and `{a, x, x'}` are
good. -/
theorem phase2_good (hpair : ∀ S : Finset (Fin n), S.card ≤ 2 → GoodSet G c S)
    {tri : Fin t → Fin 3 → Fin n} {pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)}
    {sg : Fin t → ℤ} {S : SimpleGraph (Fin n)}
    (htri : ∀ k, Function.Injective (tri k)) (hP : IsPairing tri sg S pr)
    {ω : Fin (t + r) → Perm (Cfg n)} {K : ℕ} {s : St n t}
    (hs : run Gs (QG G c tri pr) tri pr K ω = some s) (hK : t ≤ K) (i : Fin r) {w w' : Cfg n}
    (hw : s.top (pr i).1.1 = some w) (hw' : s.top (pr i).2.1 = some w') :
    GoodSet G c {base2 (tri (pr i).1.1) (pr i).1.2 (w (pr i).1.2) 1,
        base2 (tri (pr i).1.1) (pr i).1.2 (w (pr i).1.2) 2, w' (pr i).2.2} ∧
      GoodSet G c {base2 (tri (pr i).1.1) (pr i).1.2 (w (pr i).1.2) 0,
        base2 (tri (pr i).1.1) (pr i).1.2 (w (pr i).1.2) 2, w' (pr i).2.2} := by
  classical
  obtain ⟨hbinj, hbx'⟩ := phase2_bottom Gs tri pr htri hP hs hK i hw hw'
  set k₁ := (pr i).1.1 with hk₁
  set j₁ := (pr i).1.2 with hj₁
  set k₂ := (pr i).2.1 with hk₂
  set j₂ := (pr i).2.2 with hj₂
  set bt := base2 (tri k₁) j₁ (w j₁) with hbt
  have hb0 : bt 0 = tri k₁ (j₁ + 1) := rfl
  have hb1 : bt 1 = tri k₁ (j₁ + 2) := rfl
  have hb2 : bt 2 = w j₁ := rfl
  have hedge : oppEdge (tri k₂) j₂ = {bt 0, bt 1} := by
    rw [← hP.edge i]; rfl
  have hk12 : k₁ ≠ k₂ := by
    intro h
    have hpos := hP.pos i
    have hneg := hP.neg i
    rw [← hk₁, h, hk₂, hneg] at hpos
    norm_num at hpos
  have hne : ∀ p q : Fin 3, p ≠ q → bt p ≠ bt q := fun p q h => hbinj.ne h
  -- the two target sets lie in `{bt 0, bt 1, bt 2, x'}`
  rcases lt_or_gt_of_ne (show (k₁ : ℕ) ≠ k₂ from fun h => hk12 (Fin.ext h)) with hlt | hlt
  · -- the negative step `k₂` came later: its partner condition at that step
    obtain ⟨sm, hsm, hq⟩ := q_of_top Gs hs (show (k₂ : ℕ) < K by have := k₂.2; omega) hw'
    have hk2t : ((Fin.castAdd r k₂ : Fin (t + r)) : ℕ) < t := by simp
    simp only [QG, hk2t, ↓reduceDIte] at hq
    have hkk : (⟨((Fin.castAdd r k₂ : Fin (t + r)) : ℕ), hk2t⟩ : Fin t) = k₂ := Fin.ext (by simp)
    rw [hkk] at hq
    obtain ⟨y, hy, hy'⟩ := top_of_run Gs (QG G c tri pr) k₁ (show (k₁ : ℕ) < (k₂ : ℕ) by
      exact hlt) hsm
    have hyw : y = w := by
      have := chosen_of_top Gs hs (show (k₁ : ℕ) < K by have := k₁.2; omega) hw
      rw [hy] at this; exact Option.some.inj this
    subst hyw
    have hGR := (hq.2 i j₂ y).2 (by rw [hk₂, hj₂]) hy'
    rw [hedge] at hGR
    have hvB : w' j₂ ∉ insert (y j₁) ({bt 0, bt 1} : Finset (Fin n)) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h => hbx' 2 (by rw [hb2, h]), fun h => hbx' 0 h.symm,
        fun h => hbx' 1 h.symm⟩
    refine ⟨good_of_rel3 hpair hGR hvB ?_ (by simp) (card_le_three), good_of_rel3 hpair hGR hvB ?_
      (by simp) (card_le_three)⟩
    · intro v hv
      simp only [mem_insert, mem_singleton] at hv ⊢
      rcases hv with h | h | h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl (h.trans hb2))
      · exact Or.inl h
    · intro v hv
      simp only [mem_insert, mem_singleton] at hv ⊢
      rcases hv with h | h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl (h.trans hb2))
      · exact Or.inl h
  · -- the positive step `k₁` came later
    obtain ⟨sm, hsm, hq⟩ := q_of_top Gs hs (show (k₁ : ℕ) < K by have := k₁.2; omega) hw
    have hk1t : ((Fin.castAdd r k₁ : Fin (t + r)) : ℕ) < t := by simp
    simp only [QG, hk1t, ↓reduceDIte] at hq
    have hkk : (⟨((Fin.castAdd r k₁ : Fin (t + r)) : ℕ), hk1t⟩ : Fin t) = k₁ := Fin.ext (by simp)
    rw [hkk] at hq
    obtain ⟨y, hy, hy'⟩ := top_of_run Gs (QG G c tri pr) k₂ (show (k₂ : ℕ) < (k₁ : ℕ) by
      exact hlt) hsm
    have hyw : y = w' := by
      have := chosen_of_top Gs hs (show (k₂ : ℕ) < K by have := k₂.2; omega) hw'
      rw [hy] at this; exact Option.some.inj this
    subst hyw
    have hGR := (hq.2 i j₁ y).1 (by rw [hk₁, hj₁]) hy'
    have hedge1 : oppEdge (tri k₁) j₁ = {bt 0, bt 1} := rfl
    rw [hedge1] at hGR
    have hvB : w j₁ ∉ insert (y j₂) ({bt 0, bt 1} : Finset (Fin n)) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h => hbx' 2 (by rw [hb2, h]), fun h => hne 2 0 (by decide) (by rw [hb2, h]),
        fun h => hne 2 1 (by decide) (by rw [hb2, h])⟩
    refine ⟨good_of_rel3 hpair hGR hvB ?_ (by simp [hb2]) (card_le_three),
      good_of_rel3 hpair hGR hvB ?_ (by simp [hb2]) (card_le_three)⟩
    · intro v hv
      simp only [mem_insert, mem_singleton] at hv ⊢
      rcases hv with h | h | h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inl (h.trans hb2)
      · exact Or.inr (Or.inl h)
    · intro v hv
      simp only [mem_insert, mem_singleton] at hv ⊢
      rcases hv with h | h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl (h.trans hb2)
      · exact Or.inr (Or.inl h)


/-! ### Availability -/

open Classical in
/-- **Phase I availability, good configurations.** -/
theorem card_avail1G_ge (hT : IsPairTypicalOn G Gs ε 16 (GoodSet G c)) (hε : ε ≤ 1 / 32)
    (hδ : 16 ≤ density Gs ^ 4 * n)
    (hpair : ∀ S : Finset (Fin n), S.card ≤ 2 → GoodSet G c S) {η : ℝ} (hη : 0 ≤ η)
    (hbadη : ∀ T : Finset (Fin n), GoodSet G c T → T.card ≤ 15 →
      ((univ.filter fun x => ¬ GoodSet G c (insert x T)).card : ℝ) ≤ η)
    (hηδ : 16 * 6 ^ 15 * η + 32 * 4 ^ 15 * η ≤ density Gs ^ 4 * n / 16)
    (tri : Fin t → Fin 3 → Fin n) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3))
    (hinjp : Function.Injective fun i => (pr i).1) (hinjn : Function.Injective fun i => (pr i).2)
    (htri : ∀ k, Function.Injective (tri k)) {k : Fin (t + r)}
    (hk : (k : ℕ) < t) (s : St n t) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ v, (degX (forb tri s) v : ℝ) ≤ K) :
    27 / 64 * density Gs ^ 9 * n ^ 3 - 18 * (K * n ^ 2) ≤
      ((avail Gs (QG G c tri pr) tri pr k s).card : ℝ) := by
  classical
  set a := tri ⟨k, hk⟩ with ha
  set bad := univ.filter fun y : Cfg n => ∃ e ∈ newEdges (emb a y) fixed1, e ∈ forb tri s
    with hbad
  set GA := (good1 Gs a).filter (fun y => QG G c tri pr k s y) with hGA
  have hsub : GA \ bad ⊆ avail Gs (QG G c tri pr) tri pr k s := by
    intro y hy
    rw [mem_sdiff] at hy
    obtain ⟨hy1, hy2⟩ := hy
    simp only [hGA, good1, mem_filter, mem_univ, true_and] at hy1
    rw [mem_avail]
    refine ⟨⟨Or.inl hk, emb a y, stepEmb_of_lt hk s y, hy1.1.1, fun e he => ?_⟩, hy1.2⟩
    rw [fixedAt_of_lt hk] at he
    refine ⟨hy1.1.2 e he, fun hf => hy2 ?_⟩
    exact mem_filter.2 ⟨mem_univ _, e, he, hf⟩
  obtain ⟨hfl, hflK⟩ := floor_bound hK0 hK
  have hb : bad.card ≤ 18 * (⌊K⌋₊ * n ^ 2) := card_bad1_le a (forb tri s) hfl
  have hb' : (bad.card : ℝ) ≤ 18 * (K * n ^ 2) := by
    have : (bad.card : ℝ) ≤ 18 * ((⌊K⌋₊ : ℝ) * n ^ 2) := by exact_mod_cast hb
    have hn : (0 : ℝ) ≤ n ^ 2 := by positivity
    nlinarith
  have hg := card_good1G_ge hT hε hδ hpair hη hbadη hηδ tri pr hinjp hinjn s k hk (htri _)
  have h1 : ((GA).card : ℝ) - bad.card ≤ ((GA \ bad).card : ℝ) := by
    have := le_card_sdiff bad (GA)
    have h' : (GA).card ≤ (GA \ bad).card + bad.card := by
      have := card_le_card_sdiff_add_card (s := GA) (t := bad)
      omega
    have : ((GA).card : ℝ) ≤ (GA \ bad).card + bad.card := by exact_mod_cast h'
    linarith
  have h2 : ((GA \ bad).card : ℝ) ≤ (avail Gs (QG G c tri pr) tri pr k s).card := by
    exact_mod_cast card_le_card hsub
  linarith


open Classical in
/-- **Phase II availability, good configurations.** -/
theorem card_avail2G_ge {sg : Fin t → ℤ} {S : SimpleGraph (Fin n)}
    (hT : IsPairTypicalOn G Gs ε 16 (GoodSet G c)) (hε : ε ≤ 1 / 32)
    (hδ : 16 ≤ density Gs ^ 4 * n)
    (hpair : ∀ S : Finset (Fin n), S.card ≤ 2 → GoodSet G c S) {η : ℝ} (hη : 0 ≤ η)
    (hbadη : ∀ T : Finset (Fin n), GoodSet G c T → T.card ≤ 15 →
      ((univ.filter fun x => ¬ GoodSet G c (insert x T)).card : ℝ) ≤ η)
    (hηδ : 16 * 5 ^ 15 * η ≤ density Gs ^ 4 * n / 16)
    (tri : Fin t → Fin 3 → Fin n) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3))
    (htri : ∀ k, Function.Injective (tri k)) (hP : IsPairing tri sg S pr) {k : Fin (t + r)}
    (hk : ¬ (k : ℕ) < t) {ω : Fin (t + r) → Perm (Cfg n)} {s : St n t}
    (hs : run Gs (QG G c tri pr) tri pr k ω = some s) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ v, (degX (forb tri s) v : ℝ) ≤ K) :
    9 / 16 * density Gs ^ 7 * n ^ 2 - 14 * (K * n) ≤
      ((avail Gs (QG G c tri pr) tri pr k s).card : ℝ) := by
  classical
  have hk' : (k : ℕ) - t < r := by have := k.2; omega
  set i : Fin r := ⟨k - t, hk'⟩ with hi
  obtain ⟨w, -, hw⟩ := top_of_run Gs (QG G c tri pr) (pr i).1.1 (k := k) (by have := (pr i).1.1.2; omega) hs
  obtain ⟨w', -, hw'⟩ := top_of_run Gs (QG G c tri pr) (pr i).2.1 (k := k) (by have := (pr i).2.1.2; omega) hs
  obtain ⟨hbt, hx'⟩ := phase2_bottom Gs tri pr htri hP hs (by omega) i hw hw'
  obtain ⟨hg1, hg0⟩ := phase2_good hpair htri hP hs (by omega) i hw hw'
  set bt := base2 (tri (pr i).1.1) (pr i).1.2 (w (pr i).1.2) with hbtdef
  set x' := w' (pr i).2.2 with hx'def
  have hφ : ∀ y, stepEmb tri pr k s y = some (emb bt (top2 y x')) :=
    fun y => stepEmb_of_ge tri pr hk y hw hw'
  set bad := univ.filter fun y : Cfg n => y 2 = y 0 ∧
    ∃ e ∈ newEdges (emb bt (top2 y x')) fixed2, e ∈ forb tri s with hbad
  set B := insert x' (triSet bt) with hB
  set GB := (good2 Gs bt x').filter (fun y => GoodRel G c B (insert (y 0) B)) with hGB
  have hsub : GB \ bad ⊆ avail Gs (QG G c tri pr) tri pr k s := by
    intro y hy
    rw [mem_sdiff] at hy
    obtain ⟨hy1, hy2⟩ := hy
    simp only [hGB, good2, mem_filter, mem_univ, true_and] at hy1
    rw [mem_avail]
    refine ⟨⟨Or.inr hy1.1.1, emb bt (top2 y x'), hφ y, hy1.1.2.1, fun e he => ?_⟩, ?_⟩
    · rw [fixedAt_of_ge hk] at he
      refine ⟨hy1.1.2.2 e he, fun hf => hy2 ?_⟩
      exact mem_filter.2 ⟨mem_univ _, hy1.1.1, e, he, hf⟩
    · simp only [QG, hk, ↓reduceDIte]
      intro hk'' w₀ w₀' hw₀ hw₀'
      have hii : (⟨(k : ℕ) - t, hk''⟩ : Fin r) = i := Fin.ext rfl
      rw [hii] at hw₀ hw₀' ⊢
      rw [hw] at hw₀; rw [hw'] at hw₀'
      cases hw₀; cases hw₀'
      exact hy1.2
  obtain ⟨hfl, hflK⟩ := floor_bound hK0 hK
  have hb : bad.card ≤ 14 * (⌊K⌋₊ * n) := card_bad2_le bt x' (forb tri s) hfl
  have hb' : (bad.card : ℝ) ≤ 14 * (K * n) := by
    have : (bad.card : ℝ) ≤ 14 * ((⌊K⌋₊ : ℝ) * n) := by exact_mod_cast hb
    have hn : (0 : ℝ) ≤ n := by positivity
    nlinarith
  have hg := card_good2G_ge hT hε hδ hη hbadη hηδ bt hbt x' hx' hg1 hg0
  have h1 : ((GB).card : ℝ) - bad.card ≤ ((GB \ bad).card : ℝ) := by
    have h' : (GB).card ≤ (GB \ bad).card + bad.card := by
      have := card_le_card_sdiff_add_card (s := GB) (t := bad)
      omega
    have : ((GB).card : ℝ) ≤ (GB \ bad).card + bad.card := by
      exact_mod_cast h'
    linarith
  have h2 : ((GB \ bad).card : ℝ) ≤ (avail Gs (QG G c tri pr) tri pr k s).card := by
    exact_mod_cast card_le_card hsub
  linarith


end KeevashRAC.CT
