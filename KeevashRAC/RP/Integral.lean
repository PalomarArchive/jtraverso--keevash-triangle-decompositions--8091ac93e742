/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Integral triangle decompositions (Keevash, §3.1, Lemma 3.1 — algebraic part)

We work on the complete graph `K_V` on a finite vertex type `V`.  Integer edge weightings
("intgraphs") are functions `J : Finset V → ℤ`, of which only the values on `2`-subsets matter;
integer triangle weightings are functions `Φ : Finset V → ℤ`, of which only the values on
`3`-subsets matter.

* `bd2 Φ` is the boundary/shadow map `∂₂ : ℤ^{K₃} → ℤ^{K₂}`, `(∂₂ Φ)_e = ∑_{e ⊆ f} Φ_f`.
* `deg v J = (∂₁ J)_v = ∑_{v ∈ e} J_e`, and `total J = ∂₀ J = ∑_e J_e`.
* `J` is *tridivisible* if `3 ∣ ∑_e J_e` and `2 ∣ ∑_{v ∈ e} J_e` for every vertex `v`.

Main result (`exists_integral_decomposition`): if `|V| ≥ 5` then every tridivisible `J` is of the
form `∂₂ Φ` for some integer triangle weighting `Φ`; conversely (`tridivisible_bd2`) every `∂₂ Φ`
is tridivisible.  The proof follows the three steps of the proof of Lemma 3.1 in the paper
(reduce `∂₀`, then `∂₁`, then `∂₂` to zero, the last step via signed four-cycles), with the random
choices replaced by deterministic ones (the boundedness part of Lemma 3.1 is probabilistic and
is not part of this algebraic statement).
-/

@[expose] public section

open Finset

namespace Keevash

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem pair_eq_pair_iff' {p q a b : V} (hpq : p ≠ q) :
    ({p, q} : Finset V) = {a, b} ↔ (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
  constructor
  · intro h
    have hp : p ∈ ({a, b} : Finset V) := h ▸ (by simp)
    have hq : q ∈ ({a, b} : Finset V) := h ▸ (by simp)
    have ha : a ∈ ({p, q} : Finset V) := h.symm ▸ (by simp)
    simp only [mem_insert, mem_singleton] at hp hq ha
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact pair_comm _ _

/-- The indicator of a single edge (or set) `e`. -/
def ind (e : Finset V) : Finset V → ℤ := fun f => if f = e then 1 else 0

/-- The edge indicator of the triangle `t` (as an intgraph, on `2`-subsets it is `∂₂ {t}`). -/
def triE (t : Finset V) : Finset V → ℤ := fun f => if f ⊆ t then 1 else 0

/-- The boundary map `∂₂ : ℤ^{K₃(K_V)} → ℤ^{K₂(K_V)}`. -/
def bd2 (Φ : Finset V → ℤ) : Finset V → ℤ :=
  fun e => ∑ t ∈ (univ.powersetCard 3).filter (fun t => e ⊆ t), Φ t

/-- `deg v J = (∂₁ J)_v`, the signed degree of `v` in the intgraph `J`. -/
def deg (v : V) : (Finset V → ℤ) →+ ℤ where
  toFun J := ∑ e ∈ (univ.powersetCard 2).filter (fun e => v ∈ e), J e
  map_zero' := by simp
  map_add' J K := by simp [sum_add_distrib]

/-- `total J = ∂₀ J`, the sum of all edge values of `J`. -/
def total : (Finset V → ℤ) →+ ℤ where
  toFun J := ∑ e ∈ univ.powersetCard 2, J e
  map_zero' := by simp
  map_add' J K := by simp [sum_add_distrib]

/-- `J` is tridivisible: `3 ∣ ∂₀ J` and every `(∂₁ J)_v` is even. -/
def Tridivisible (J : Finset V → ℤ) : Prop := 3 ∣ total J ∧ ∀ v, 2 ∣ deg v J

/-- The intgraphs of the form `∂₂ Φ` (compared on `2`-subsets only). -/
def bdGroup : AddSubgroup (Finset V → ℤ) where
  carrier := {J | ∃ Φ : Finset V → ℤ, ∀ e : Finset V, e.card = 2 → bd2 Φ e = J e}
  zero_mem' := ⟨0, by simp [bd2]⟩
  add_mem' := by
    rintro J K ⟨Φ, hΦ⟩ ⟨Ψ, hΨ⟩
    exact ⟨Φ + Ψ, fun e he => by simp [bd2, sum_add_distrib, ← hΦ e he, ← hΨ e he]⟩
  neg_mem' := by
    rintro J ⟨Φ, hΦ⟩
    exact ⟨-Φ, fun e he => by simp [bd2, ← hΦ e he]⟩

lemma mem_bdGroup_congr {J K : Finset V → ℤ} (hJ : J ∈ bdGroup) (h : ∀ e, e.card = 2 → J e = K e) :
    K ∈ bdGroup := by
  obtain ⟨Φ, hΦ⟩ := hJ
  exact ⟨Φ, fun e he => (hΦ e he).trans (h e he)⟩

lemma deg_congr (v : V) {J K : Finset V → ℤ} (h : ∀ e, e.card = 2 → J e = K e) :
    deg v J = deg v K := by
  change ∑ e ∈ _, J e = ∑ e ∈ _, K e
  refine sum_congr rfl fun e he => h e ?_
  simp only [mem_filter, mem_powersetCard] at he; exact he.1.2

omit [DecidableEq V] in
lemma total_congr {J K : Finset V → ℤ} (h : ∀ e, e.card = 2 → J e = K e) :
    total J = total K := by
  change ∑ e ∈ _, J e = ∑ e ∈ _, K e
  refine sum_congr rfl fun e he => h e ?_
  simp only [mem_powersetCard] at he; exact he.2

lemma deg_ind (v : V) {e : Finset V} (he : e.card = 2) : deg v (ind e) = if v ∈ e then 1 else 0 := by
  change ∑ f ∈ _, (if f = e then (1 : ℤ) else 0) = _
  rw [sum_ite_eq']
  simp [mem_filter, mem_powersetCard, he]

lemma total_ind {e : Finset V} (he : e.card = 2) : total (ind e) = 1 := by
  change ∑ f ∈ _, (if f = e then (1 : ℤ) else 0) = _
  rw [sum_ite_eq']
  simp [mem_powersetCard, he]

lemma triE_mem {t : Finset V} (ht : t.card = 3) : triE t ∈ bdGroup := by
  refine ⟨Pi.single t 1, fun e _ => ?_⟩
  simp only [bd2, triE]
  rw [sum_pi_single']
  simp [mem_filter, mem_powersetCard, ht]

omit [Fintype V] in
lemma triE_eq {x a b : V} (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b) {e : Finset V}
    (he : e.card = 2) : triE {x, a, b} e = ind {x, a} e + ind {x, b} e + ind {a, b} e := by
  obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 he
  simp only [triE, ind, insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton,
    pair_eq_pair_iff' hpq]
  by_cases h1 : p = x <;> by_cases h2 : p = a <;> by_cases h3 : p = b <;> by_cases h4 : q = x <;>
    by_cases h5 : q = a <;> by_cases h6 : q = b <;> simp_all

omit [Fintype V] in
lemma card_triple {x a b : V} (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b) :
    ({x, a, b} : Finset V).card = 3 := by
  rw [card_insert_of_notMem (by simp [hxa, hxb]), card_pair hab]

lemma deg_triE {x a b : V} (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b) (v : V) :
    deg v (triE {x, a, b}) = if v = x ∨ v = a ∨ v = b then 2 else 0 := by
  rw [deg_congr v (fun e he => triE_eq hxa hxb hab he)]
  have : (fun e => ind {x, a} e + ind {x, b} e + ind {a, b} e) = ind {x, a} + ind {x, b} + ind {a, b} :=
    rfl
  rw [this, map_add, map_add, deg_ind v (card_pair hxa), deg_ind v (card_pair hxb),
    deg_ind v (card_pair hab)]
  simp only [mem_insert, mem_singleton]
  by_cases h1 : v = x <;> by_cases h2 : v = a <;> by_cases h3 : v = b <;> simp_all

lemma total_triE {x a b : V} (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b) :
    total (triE {x, a, b}) = 3 := by
  rw [total_congr (fun e he => triE_eq hxa hxb hab he)]
  have : (fun e => ind {x, a} e + ind {x, b} e + ind {a, b} e) = ind {x, a} + ind {x, b} + ind {a, b} :=
    rfl
  rw [this, map_add, map_add, total_ind (card_pair hxa), total_ind (card_pair hxb),
    total_ind (card_pair hab)]
  norm_num

/-- The signed four-cycle `{ab} - {bc} + {cd} - {da}`. -/
def cyc (a b c d : V) : Finset V → ℤ := ind {a, b} - ind {b, c} + ind {c, d} - ind {d, a}

/-- A signed four-cycle is the boundary of the four triangles obtained by joining it to an
outside vertex `x`. -/
lemma cyc_mem {a b c d x : V} (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hxd : x ≠ d) : cyc a b c d ∈ bdGroup := by
  have hK : triE {x, a, b} - triE {x, b, c} + triE {x, c, d} - triE {x, d, a} ∈ bdGroup :=
    sub_mem (add_mem (sub_mem (triE_mem (card_triple hxa hxb hab))
      (triE_mem (card_triple hxb hxc hbc))) (triE_mem (card_triple hxc hxd hcd)))
      (triE_mem (card_triple hxd hxa hda))
  refine mem_bdGroup_congr hK fun e he => ?_
  simp only [Pi.sub_apply, Pi.add_apply, cyc]
  rw [triE_eq hxa hxb hab he, triE_eq hxb hxc hbc he, triE_eq hxc hxd hcd he,
    triE_eq hxd hxa hda he]
  ring

lemma deg_cyc {a b c d : V} (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) (v : V) :
    deg v (cyc a b c d) = 0 := by
  simp only [cyc, map_sub, map_add, deg_ind v (card_pair hab), deg_ind v (card_pair hbc),
    deg_ind v (card_pair hcd), deg_ind v (card_pair hda), mem_insert, mem_singleton]
  by_cases h1 : v = a <;> by_cases h2 : v = b <;> by_cases h3 : v = c <;> by_cases h4 : v = d <;>
    simp_all

omit [Fintype V] [DecidableEq V] in
/-- A general "clearing" principle: if for every target position `e ∈ T` there is an element of
`Z` which is `1` at `e`, `0` at the other targets and `0` on `K`, then any `J` agrees on `T` with
some element of `Z` vanishing on `K`. -/
lemma clear_on (Z : AddSubgroup (Finset V → ℤ)) (T K : Finset (Finset V))
    (h : ∀ e ∈ T, ∃ C ∈ Z, C e = 1 ∧ (∀ e' ∈ T, e' ≠ e → C e' = 0) ∧ ∀ f ∈ K, C f = 0)
    (J : Finset V → ℤ) : ∃ C ∈ Z, (∀ e ∈ T, C e = J e) ∧ ∀ f ∈ K, C f = 0 := by
  choose! M hMZ hM1 hM0 hMK using h
  refine ⟨∑ e ∈ T, J e • M e, sum_mem fun e he => zsmul_mem (hMZ e he) _, fun e₀ he₀ => ?_,
    fun f hf => ?_⟩
  · rw [Finset.sum_apply, sum_eq_single e₀]
    · simp [hM1 e₀ he₀]
    · intro e he hne; simp [hM0 e he e₀ he₀ (Ne.symm hne)]
    · intro h; exact absurd he₀ h
  · rw [Finset.sum_apply]
    exact sum_eq_zero fun e he => by simp [hMK e he f hf]

omit [Fintype V] in
lemma eq_pair_of_mem {e : Finset V} (he : e.card = 2) {v : V} (hv : v ∈ e) :
    ∃ u, u ≠ v ∧ e = {v, u} := by
  obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 he
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ⟨q, Ne.symm hpq, rfl⟩
  · exact ⟨p, hpq, pair_comm _ _⟩

/-- **Step 2 of Lemma 3.1.** If `|V| ≥ 5` and every `(∂₁ J)_v` vanishes, then `J = ∂₂ Φ`
(this goes through signed four-cycles). -/
theorem mem_bdGroup_of_deg_zero (h5 : 5 ≤ Fintype.card V) (J : Finset V → ℤ)
    (hJ : ∀ v, deg v J = 0) : J ∈ bdGroup := by
  -- three distinct base vertices and the existence of fresh vertices
  have fresh : ∀ s : Finset V, s.card < 5 → ∃ x, x ∉ s := by
    intro s hs
    by_contra hcon
    push Not at hcon
    have : s = univ := eq_univ_of_forall hcon
    rw [this, card_univ] at hs; omega
  obtain ⟨v0, -⟩ := fresh ∅ (by simp)
  obtain ⟨v1, hv1⟩ := fresh {v0} (by simp)
  obtain ⟨v2, hv2⟩ := fresh {v0, v1} (by
    have := card_le_two (a := v0) (b := v1); omega)
  simp only [mem_singleton, mem_insert, not_or] at hv1 hv2
  have h4 : ∀ a b c d : V, ∃ x, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
    intro a b c d
    obtain ⟨x, hx⟩ := fresh {a, b, c, d} (by
      have h1 := card_insert_le a ({b, c, d} : Finset V)
      have h2 := card_insert_le b ({c, d} : Finset V)
      have h3 := card_le_two (a := c) (b := d)
      omega)
    simp only [mem_insert, mem_singleton, not_or] at hx
    exact ⟨x, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩
  have cycm : ∀ a b c d : V, a ≠ b → b ≠ c → c ≠ d → d ≠ a → cyc a b c d ∈ bdGroup := by
    intro a b c d hab hbc hcd hda
    obtain ⟨x, hxa, hxb, hxc, hxd⟩ := h4 a b c d
    exact cyc_mem hab hbc hcd hda hxa hxb hxc hxd
  -- the subgroup of elements of `bdGroup` with zero degrees
  let Z : AddSubgroup (Finset V → ℤ) :=
    { carrier := {C | C ∈ bdGroup ∧ ∀ v, deg v C = 0}
      zero_mem' := ⟨zero_mem _, fun v => map_zero _⟩
      add_mem' := fun {C D} hC hD => ⟨add_mem hC.1 hD.1, fun v => by
        rw [map_add, hC.2 v, hD.2 v, add_zero]⟩
      neg_mem' := fun {C} hC => ⟨neg_mem hC.1, fun v => by rw [map_neg, hC.2 v, neg_zero]⟩ }
  have cycZ : ∀ a b c d : V, a ≠ b → b ≠ c → c ≠ d → d ≠ a → cyc a b c d ∈ Z :=
    fun a b c d hab hbc hcd hda => ⟨cycm a b c d hab hbc hcd hda, deg_cyc hab hbc hcd hda⟩
  let P2 := (univ : Finset V).powersetCard 2
  let Far := P2.filter (fun e => v0 ∉ e ∧ v1 ∉ e)
  let T2 := P2.filter (fun e => v0 ∈ e ∧ v1 ∉ e ∧ v2 ∉ e)
  -- Phase 1: clear the edges avoiding `v0, v1`
  obtain ⟨C1, hC1Z, hC1, -⟩ := clear_on Z Far ∅ (by
    intro e he
    simp only [Far, P2, mem_filter, mem_powersetCard] at he
    obtain ⟨u, w, huw, rfl⟩ := card_eq_two.1 he.1.2
    simp only [mem_insert, mem_singleton, not_or] at he
    obtain ⟨-, ⟨hu0, hw0⟩, hu1, hw1⟩ := he
    refine ⟨cyc u w v0 v1, cycZ _ _ _ _ huw (Ne.symm hw0) (Ne.symm hv1) hu1, ?_, ?_, by simp⟩
    · simp only [cyc, ind, Pi.sub_apply, Pi.add_apply, ite_true]
      rw [ite_eq_right, ite_eq_right, ite_eq_right]
      · norm_num
      · intro h; have : v1 ∈ ({u, w} : Finset V) := h ▸ (by simp); simp at this; tauto
      · intro h; have : v0 ∈ ({u, w} : Finset V) := h ▸ (by simp); simp at this; tauto
      · intro h; have : v0 ∈ ({u, w} : Finset V) := h ▸ (by simp); simp at this; tauto
    · intro e' he' hne
      simp only [Far, P2, mem_filter] at he'
      simp only [cyc, ind, Pi.sub_apply, Pi.add_apply]
      rw [ite_eq_right hne, ite_eq_right, ite_eq_right, ite_eq_right]
      · norm_num
      · rintro rfl; exact he'.2.2 (by simp)
      · rintro rfl; exact he'.2.1 (by simp)
      · rintro rfl; exact he'.2.1 (by simp)) J
  set J1 := J - C1 with hJ1
  have hJ1deg : ∀ v, deg v J1 = 0 := fun v => by rw [hJ1, map_sub, hJ v, hC1Z.2 v, sub_zero]
  have hJ1far : ∀ e ∈ Far, J1 e = 0 := fun e he => by simp [hJ1, hC1 e he]
  -- Phase 2: clear the edges `{v0, u}` with `u ∉ {v1, v2}`, keeping the far edges clear
  obtain ⟨C2, hC2Z, hC2, hC2far⟩ := clear_on Z T2 Far (by
    intro e he
    simp only [T2, P2, mem_filter, mem_powersetCard] at he
    obtain ⟨u, hu0, rfl⟩ := eq_pair_of_mem he.1.2 he.2.1
    simp only [mem_insert, mem_singleton, not_or] at he
    obtain ⟨-, -, ⟨hv10, hu1⟩, hv20, hu2⟩ := he
    refine ⟨cyc v0 u v1 v2, cycZ _ _ _ _ (Ne.symm hu0) (Ne.symm hu1) (Ne.symm hv2.2) hv2.1, ?_, ?_, ?_⟩
    · simp only [cyc, ind, Pi.sub_apply, Pi.add_apply, ite_true]
      rw [ite_eq_right, ite_eq_right, ite_eq_right]
      · norm_num
      · intro h; have : v2 ∈ ({v0, u} : Finset V) := h ▸ (by simp); simp at this; tauto
      · intro h; have : v1 ∈ ({v0, u} : Finset V) := h ▸ (by simp); simp at this; tauto
      · intro h; have : v1 ∈ ({v0, u} : Finset V) := h ▸ (by simp); simp at this; tauto
    · intro e' he' hne
      simp only [T2, P2, mem_filter] at he'
      simp only [cyc, ind, Pi.sub_apply, Pi.add_apply]
      rw [ite_eq_right hne, ite_eq_right, ite_eq_right, ite_eq_right]
      · norm_num
      · rintro rfl; exact he'.2.2.2 (by simp)
      · rintro rfl; exact he'.2.2.1 (by simp)
      · rintro rfl; exact he'.2.2.1 (by simp)
    · intro f hf
      simp only [Far, P2, mem_filter] at hf
      simp only [cyc, ind, Pi.sub_apply, Pi.add_apply]
      rw [ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right]
      · norm_num
      · rintro rfl; exact hf.2.1 (by simp)
      · rintro rfl; exact hf.2.2 (by simp)
      · rintro rfl; exact hf.2.2 (by simp)
      · rintro rfl; exact hf.2.1 (by simp)) J1
  set J2 := J1 - C2 with hJ2
  have hJ2deg : ∀ v, deg v J2 = 0 := fun v => by rw [hJ2, map_sub, hJ1deg v, hC2Z.2 v, sub_zero]
  have hJ2far : ∀ e ∈ Far, J2 e = 0 := fun e he => by
    simp [hJ2, hJ1far e he, hC2far e he]
  have hJ2T : ∀ e ∈ T2, J2 e = 0 := fun e he => by simp [hJ2, hC2 e he]
  -- membership in `Far` / `T2` for explicit pairs
  have farP : ∀ a b : V, a ≠ b → a ≠ v0 → a ≠ v1 → b ≠ v0 → b ≠ v1 → J2 {a, b} = 0 := by
    intro a b hab ha0 ha1 hb0 hb1
    refine hJ2far _ ?_
    simp only [Far, P2, mem_filter, mem_powersetCard, subset_univ, true_and, card_pair hab,
      mem_insert, mem_singleton]
    tauto
  have t2P : ∀ u : V, u ≠ v0 → u ≠ v1 → u ≠ v2 → J2 {v0, u} = 0 := by
    intro u hu0 hu1 hu2
    refine hJ2T _ ?_
    simp only [T2, P2, mem_filter, mem_powersetCard, subset_univ, true_and, card_pair (Ne.symm hu0),
      mem_insert, mem_singleton]
    refine ⟨Or.inl trivial, ?_, ?_⟩ <;> rintro (h | h) <;> simp_all
  -- degrees at a vertex as a sum over its neighbours
  have degEq : ∀ x : V, deg x J2 = ∑ y ∈ univ.erase x, J2 {x, y} := by
    intro x
    change ∑ e ∈ _, J2 e = _
    have himg : (univ.powersetCard 2).filter (fun e => x ∈ e) =
        (univ.erase x).image (fun y => ({x, y} : Finset V)) := by
      ext e
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_image, mem_erase,
        mem_univ, and_true]
      constructor
      · rintro ⟨he, hx⟩
        obtain ⟨u, hu, rfl⟩ := eq_pair_of_mem he hx
        exact ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨card_pair (Ne.symm hu), by simp⟩
    rw [himg, sum_image]
    intro y hy z hz hyz
    simp only [coe_erase, Set.mem_sdiff, Set.mem_singleton_iff] at hy hz
    have hyz' : ({x, y} : Finset V) = {x, z} := hyz
    have : z ∈ ({x, y} : Finset V) := hyz' ▸ (by simp)
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h
    · exact absurd h hz.2
    · exact h.symm
  have hu1 : ∀ u : V, u ≠ v0 → u ≠ v1 → u ≠ v2 → J2 {v1, u} = 0 := by
    intro u hu0 hu1 hu2
    have h := hJ2deg u
    rw [degEq, sum_eq_single v1] at h
    · rw [pair_comm]; exact h
    · intro y hy hy1
      rw [mem_erase] at hy
      by_cases hy0 : y = v0
      · subst hy0; rw [pair_comm]; exact t2P u hu0 hu1 hu2
      · exact farP u y (Ne.symm hy.1) hu0 hu1 hy0 hy1
    · intro h; exact absurd (mem_erase.2 ⟨Ne.symm hu1, mem_univ _⟩) h
  have hd0 : J2 {v0, v1} + J2 {v0, v2} = 0 := by
    have h := hJ2deg v0
    rw [degEq, sum_eq_add v1 v2 (Ne.symm hv2.2)] at h
    · exact h
    · intro y hy hy12
      rw [mem_erase] at hy
      exact t2P y hy.1 hy12.1 hy12.2
    · intro h; exact absurd (mem_erase.2 ⟨hv1, mem_univ _⟩) h
    · intro h; exact absurd (mem_erase.2 ⟨hv2.1, mem_univ _⟩) h
  have hd1 : J2 {v1, v0} + J2 {v1, v2} = 0 := by
    have h := hJ2deg v1
    rw [degEq, sum_eq_add v0 v2 (Ne.symm hv2.1)] at h
    · exact h
    · intro y hy hy02
      rw [mem_erase] at hy
      exact hu1 y hy02.1 hy.1 hy02.2
    · intro h; exact absurd (mem_erase.2 ⟨Ne.symm hv1, mem_univ _⟩) h
    · intro h; exact absurd (mem_erase.2 ⟨hv2.2, mem_univ _⟩) h
  have hd2 : J2 {v2, v0} + J2 {v2, v1} = 0 := by
    have h := hJ2deg v2
    rw [degEq, sum_eq_add v0 v1 (Ne.symm hv1)] at h
    · exact h
    · intro y hy hy01
      rw [mem_erase] at hy
      exact farP v2 y (Ne.symm hy.1) hv2.1 hv2.2 hy01.1 hy01.2
    · intro h; exact absurd (mem_erase.2 ⟨Ne.symm hv2.1, mem_univ _⟩) h
    · intro h; exact absurd (mem_erase.2 ⟨Ne.symm hv2.2, mem_univ _⟩) h
  rw [pair_comm v1 v0] at hd1
  rw [pair_comm v2 v0, pair_comm v2 v1] at hd2
  have hJ2zero : ∀ e : Finset V, e.card = 2 → J2 e = 0 := by
    intro e he
    by_cases h0 : v0 ∈ e
    · obtain ⟨u, hu, rfl⟩ := eq_pair_of_mem he h0
      by_cases hu1' : u = v1
      · subst hu1'; linarith
      by_cases hu2' : u = v2
      · subst hu2'; linarith
      exact t2P u hu hu1' hu2'
    by_cases h1 : v1 ∈ e
    · obtain ⟨u, hu, rfl⟩ := eq_pair_of_mem he h1
      have hu0 : u ≠ v0 := by rintro rfl; exact h0 (by simp)
      by_cases hu2' : u = v2
      · subst hu2'; linarith
      exact hu1 u hu0 hu hu2'
    obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 he
    simp only [mem_insert, mem_singleton, not_or] at h0 h1
    exact farP p q hpq (Ne.symm h0.1) (Ne.symm h1.1) (Ne.symm h0.2) (Ne.symm h1.2)
  have hJ2mem : J2 ∈ bdGroup := mem_bdGroup_congr (zero_mem _) fun e he => (hJ2zero e he).symm
  have : J = C1 + C2 + J2 := by rw [hJ2, hJ1]; abel
  rw [this]
  exact add_mem (add_mem hC1Z.1 hC2Z.1) hJ2mem

/-- Handshake identity: `∑_v (∂₁ J)_v = 2 ∂₀ J`. -/
lemma sum_deg (J : Finset V → ℤ) : ∑ v, deg v J = 2 * total J := by
  change ∑ v, ∑ e ∈ (univ.powersetCard 2).filter (fun e => v ∈ e), J e =
    2 * ∑ e ∈ univ.powersetCard 2, J e
  simp only [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [mem_powersetCard] at he
  rw [sum_ite_mem, univ_inter, sum_const, he.2]
  simp

lemma deg_triE_diff {v v0 a b : V} (hv : v ≠ v0) (hab : a ≠ b) (hav : a ≠ v) (hbv : b ≠ v)
    (hav0 : a ≠ v0) (hbv0 : b ≠ v0) (u : V) :
    deg u (triE {v, a, b} - triE {v0, a, b}) = (if u = v then 2 else 0) - (if u = v0 then 2 else 0) := by
  rw [map_sub, deg_triE (Ne.symm hav) (Ne.symm hbv) hab, deg_triE (Ne.symm hav0) (Ne.symm hbv0) hab]
  by_cases h1 : u = v <;> by_cases h2 : u = v0 <;> by_cases h3 : u = a <;> by_cases h4 : u = b <;>
    simp_all

/-- **Lemma 3.1 (algebraic part).** If `|V| ≥ 5`, every tridivisible integer edge weighting `J`
of `K_V` is an integral combination of triangles: `J = ∂₂ Φ` for some `Φ ∈ ℤ^{K₃(K_V)}`. -/
theorem exists_integral_decomposition (h5 : 5 ≤ Fintype.card V) (J : Finset V → ℤ)
    (hJ : Tridivisible J) : ∃ Φ : Finset V → ℤ, ∀ e : Finset V, e.card = 2 → bd2 Φ e = J e := by
  have fresh : ∀ s : Finset V, s.card < 5 → ∃ x, x ∉ s := by
    intro s hs
    by_contra hcon
    push Not at hcon
    have : s = univ := eq_univ_of_forall hcon
    rw [this, card_univ] at hs; omega
  have two : ∀ v w : V, ∃ a b : V, a ≠ b ∧ a ≠ v ∧ b ≠ v ∧ a ≠ w ∧ b ≠ w := by
    intro v w
    obtain ⟨a, ha⟩ := fresh {v, w} (by have := card_le_two (a := v) (b := w); omega)
    obtain ⟨b, hb⟩ := fresh {a, v, w} (by
      have h1 := card_insert_le a ({v, w} : Finset V)
      have := card_le_two (a := v) (b := w); omega)
    simp only [mem_insert, mem_singleton, not_or] at ha hb
    exact ⟨a, b, Ne.symm hb.1, ha.1, hb.2.1, ha.2, hb.2.2⟩
  obtain ⟨v0, -⟩ := fresh ∅ (by simp)
  obtain ⟨a0, b0, hab0, ha0, hb0, -, -⟩ := two v0 v0
  -- Step 0: make the total vanish
  obtain ⟨k, hk⟩ := hJ.1
  set J1 := J - k • triE {v0, a0, b0} with hJ1
  have hJ1tot : total J1 = 0 := by
    rw [hJ1, map_sub, map_zsmul, total_triE (Ne.symm ha0) (Ne.symm hb0) hab0, hk]
    simp [mul_comm]
  have hJ1deg : ∀ v, 2 ∣ deg v J1 := by
    intro v
    rw [hJ1, map_sub, map_zsmul, deg_triE (Ne.symm ha0) (Ne.symm hb0) hab0]
    refine dvd_sub (hJ.2 v) ?_
    split_ifs <;> simp
  -- Step 1: make all vertex degrees vanish
  choose A B hAB using two
  set D : V → Finset V → ℤ := fun v => triE {v, A v v0, B v v0} - triE {v0, A v v0, B v v0}
    with hD
  set J2 := J1 - ∑ v ∈ univ.erase v0, (deg v J1 / 2) • D v with hJ2
  have hDdeg : ∀ v ∈ univ.erase v0, ∀ u, deg u (D v) =
      (if u = v then 2 else 0) - (if u = v0 then 2 else 0) := by
    intro v hv u
    rw [mem_erase] at hv
    obtain ⟨h1, h2, h3, h4, h5⟩ := hAB v v0
    exact deg_triE_diff hv.1 h1 h2 h3 h4 h5 u
  have hJ2deg : ∀ u, deg u J2 = 0 := by
    intro u
    rw [hJ2, map_sub, map_sum]
    simp only [map_zsmul, smul_eq_mul]
    rw [sum_congr rfl fun v hv => by rw [hDdeg v hv u]]
    simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero]
    rw [sum_ite_eq (univ.erase v0) u]
    by_cases hu : u = v0
    · subst hu
      simp only [mem_erase, ne_eq, not_true_eq_false, false_and, ite_false, ite_true]
      have hsum := sum_deg J1
      rw [hJ1tot, ← add_sum_erase _ _ (mem_univ u)] at hsum
      have : ∀ v ∈ univ.erase u, deg v J1 / 2 * 2 = deg v J1 := fun v _ =>
        Int.ediv_mul_cancel (hJ1deg v)
      rw [sum_congr rfl this]
      linarith
    · simp only [mem_erase, ne_eq, hu, not_false_eq_true, mem_univ, and_self, ite_true, ite_false,
        sum_const_zero, sub_zero]
      rw [Int.ediv_mul_cancel (hJ1deg u)]
      ring
  have hJ2mem := mem_bdGroup_of_deg_zero h5 J2 hJ2deg
  have hDmem : ∀ v ∈ univ.erase v0, D v ∈ bdGroup := by
    intro v hv
    rw [mem_erase] at hv
    obtain ⟨h1, h2, h3, h4, h5⟩ := hAB v v0
    exact sub_mem (triE_mem (card_triple (Ne.symm h2) (Ne.symm h3) h1))
      (triE_mem (card_triple (Ne.symm h4) (Ne.symm h5) h1))
  have hJ : J = k • triE {v0, a0, b0} + ∑ v ∈ univ.erase v0, (deg v J1 / 2) • D v + J2 := by
    rw [hJ2, hJ1]; abel
  have : J ∈ bdGroup := by
    rw [hJ]
    exact add_mem (add_mem (zsmul_mem (triE_mem (card_triple (Ne.symm ha0) (Ne.symm hb0) hab0)) _)
      (sum_mem fun v hv => zsmul_mem (hDmem v hv) _)) hJ2mem
  exact this

lemma deg_triE_of_card {t : Finset V} (ht : t.card = 3) (v : V) :
    deg v (triE t) = if v ∈ t then 2 else 0 := by
  obtain ⟨x, a, b, hxa, hxb, hab, rfl⟩ := card_eq_three.1 ht
  rw [deg_triE hxa hxb hab]
  simp

lemma total_triE_of_card {t : Finset V} (ht : t.card = 3) : total (triE t) = 3 := by
  obtain ⟨x, a, b, hxa, hxb, hab, rfl⟩ := card_eq_three.1 ht
  exact total_triE hxa hxb hab

/-- Conversely, every boundary `∂₂ Φ` is tridivisible: `∂₀ ∂₂ Φ = 3 ∑ Φ` and
`(∂₁ ∂₂ Φ)_v = 2 ∑_{v ∈ f} Φ_f`. -/
theorem tridivisible_bd2 (Φ : Finset V → ℤ) : Tridivisible (bd2 Φ) := by
  have hcongr : ∀ e : Finset V, e.card = 2 →
      bd2 Φ e = (∑ t ∈ univ.powersetCard 3, Φ t • triE t) e := by
    intro e _
    simp only [bd2, Finset.sum_apply, Pi.smul_apply, triE, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [sum_filter]
  refine ⟨?_, fun v => ?_⟩
  · rw [total_congr hcongr, map_sum]
    refine dvd_sum fun t ht => ?_
    rw [mem_powersetCard] at ht
    rw [map_zsmul, total_triE_of_card ht.2, smul_eq_mul]
    exact dvd_mul_left _ _
  · rw [deg_congr v hcongr, map_sum]
    refine dvd_sum fun t ht => ?_
    rw [mem_powersetCard] at ht
    rw [map_zsmul, deg_triE_of_card ht.2, smul_eq_mul]
    split_ifs <;> simp

/-- **Integral decomposition, characterisation.** For `|V| ≥ 5`, an integer edge weighting of
`K_V` is of the form `∂₂ Φ` if and only if it is tridivisible. -/
theorem isBoundary_iff_tridivisible (h5 : 5 ≤ Fintype.card V) (J : Finset V → ℤ) :
    (∃ Φ : Finset V → ℤ, ∀ e : Finset V, e.card = 2 → bd2 Φ e = J e) ↔ Tridivisible J := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    have h := tridivisible_bd2 Φ
    refine ⟨?_, fun v => ?_⟩
    · rw [← total_congr hΦ]; exact h.1
    · rw [← deg_congr v hΦ]; exact h.2 v
  · exact exists_integral_decomposition h5 J


/-- The hypothesis `|V| ≥ 5` in `exists_integral_decomposition` cannot be dropped: on `4`
vertices the intgraph `6·{01}` is tridivisible but is not of the form `∂₂ Φ`. -/
theorem not_integral_decomposition_four :
    Tridivisible (6 • ind ({0, 1} : Finset (Fin 4))) ∧
    ¬ ∃ Φ : Finset (Fin 4) → ℤ, ∀ e : Finset (Fin 4), e.card = 2 →
      bd2 Φ e = (6 • ind ({0, 1} : Finset (Fin 4))) e := by
  constructor
  · refine ⟨?_, fun v => ?_⟩
    · rw [map_nsmul, total_ind (by decide)]; norm_num
    · rw [map_nsmul, deg_ind v (by decide)]
      split_ifs <;> norm_num
  · rintro ⟨Φ, hΦ⟩
    have key : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → ∀ d : Fin 4, d ≠ a → d ≠ b → d ≠ c →
        bd2 Φ {a, b} = Φ {a, b, c} + Φ {a, b, d} := by
      intro a b c hab hac hbc d hda hdb hdc
      have : ((univ : Finset (Fin 4)).powersetCard 3).filter (fun t => {a, b} ⊆ t) =
          {{a, b, c}, {a, b, d}} := by
        revert a b c d; decide
      rw [bd2, this, sum_pair]
      intro h
      have : d ∈ ({a, b, c} : Finset (Fin 4)) := h ▸ (by simp)
      simp at this; tauto
    have h01 := hΦ {0, 1} (by decide)
    have h02 := hΦ {0, 2} (by decide)
    have h03 := hΦ {0, 3} (by decide)
    have h12 := hΦ {1, 2} (by decide)
    have h13 := hΦ {1, 3} (by decide)
    have h23 := hΦ {2, 3} (by decide)
    rw [key 0 1 2 (by decide) (by decide) (by decide) 3 (by decide) (by decide) (by decide)] at h01
    rw [key 0 2 1 (by decide) (by decide) (by decide) 3 (by decide) (by decide) (by decide)] at h02
    rw [key 0 3 1 (by decide) (by decide) (by decide) 2 (by decide) (by decide) (by decide)] at h03
    rw [key 1 2 0 (by decide) (by decide) (by decide) 3 (by decide) (by decide) (by decide)] at h12
    rw [key 1 3 0 (by decide) (by decide) (by decide) 2 (by decide) (by decide) (by decide)] at h13
    rw [key 2 3 0 (by decide) (by decide) (by decide) 1 (by decide) (by decide) (by decide)] at h23
    simp only [Pi.smul_apply, ind, nsmul_eq_mul] at h01 h02 h03 h12 h13 h23
    have e1 : ({0, 2, 1} : Finset (Fin 4)) = {0, 1, 2} := by decide
    have e3 : ({0, 3, 1} : Finset (Fin 4)) = {0, 1, 3} := by decide
    have e4 : ({0, 3, 2} : Finset (Fin 4)) = {0, 2, 3} := by decide
    have e5 : ({1, 2, 0} : Finset (Fin 4)) = {0, 1, 2} := by decide
    have e6 : ({1, 3, 0} : Finset (Fin 4)) = {0, 1, 3} := by decide
    have e7 : ({1, 3, 2} : Finset (Fin 4)) = {1, 2, 3} := by decide
    have e8 : ({2, 3, 0} : Finset (Fin 4)) = {0, 2, 3} := by decide
    have e9 : ({2, 3, 1} : Finset (Fin 4)) = {1, 2, 3} := by decide
    rw [e1] at h02
    rw [e3, e4] at h03
    rw [e5] at h12
    rw [e6, e7] at h13
    rw [e8, e9] at h23
    simp (config := { decide := true }) at h01 h02 h03 h12 h13 h23
    omega

end Keevash
