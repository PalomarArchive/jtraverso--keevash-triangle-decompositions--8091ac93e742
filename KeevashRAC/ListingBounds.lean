/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.TriGlue
public import KeevashRAC.CompMain

/-!
# The signed family `Φ = M^c + M^i − M^o` and its listing

* `bd2_phiC`: `∂₂ Φ = L` on pairs.
* `multiBounded_phiC`: `∂₂ Φ⁺` is `(c₁ + c₂ + c₃)`-bounded.
* `listing_bounds`: for a listing, every vertex is in fewer than `(c₁ + c₂ + c₃) n` listed
  triangles, there are at most `n · Dt / 3` of them, the old edges have degree at most `2 Dt`,
  and a pairing has `r ≤ 3 t`.
-/

@[expose] public section

namespace KeevashRAC

open Finset Keevash Keevash.Octa TriGlue

namespace ListB

variable {n : ℕ}

/-- `Φ = M^c + M^i − M^o`. -/
def phiC (Mc Mi Mo : Finset (Finset (Fin n))) : Finset (Fin n) → ℤ := indM Mc + indM Mi - indM Mo

theorem phiC_support (Mc Mi Mo : Finset (Finset (Fin n))) (h3 : ∀ t ∈ Mc ∪ Mi ∪ Mo, t.card = 3) :
    ∀ f : Finset (Fin n), f.card ≠ 3 → phiC Mc Mi Mo f = 0 := by
  intro f hf
  have h1 : f ∉ Mc := fun h => hf (h3 f (by simp [h]))
  have h2 : f ∉ Mi := fun h => hf (h3 f (by simp [h]))
  have h4 : f ∉ Mo := fun h => hf (h3 f (by simp [h]))
  simp [phiC, indM, h1, h2, h4]

theorem bd2_phiC (L S : SimpleGraph (Fin n)) [DecidableRel L.Adj] [DecidableRel S.Adj]
    (Mc Mi Mo : Finset (Finset (Fin n))) (h3 : ∀ t ∈ Mc ∪ Mi ∪ Mo, t.card = 3)
    (hLS : ∀ u v, L.Adj u v → ¬ S.Adj u v)
    (hMc : ∀ u v : Fin n, u ≠ v → cover Mc {u, v} = if L.Adj u v ∨ S.Adj u v then 1 else 0)
    (hMo : ∀ u v : Fin n, u ≠ v → cover Mo {u, v} = (if S.Adj u v then 1 else 0) + cover Mi {u, v})
    {u v : Fin n} (huv : u ≠ v) :
    bd2 (phiC Mc Mi Mo) {u, v} = if L.Adj u v then 1 else 0 := by
  unfold phiC
  rw [Hole.bd2_sub, Hole.bd2_add]
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [bd2_indM Mc (fun t ht => h3 t (by simp [ht])), bd2_indM Mi (fun t ht => h3 t (by simp [ht])),
    bd2_indM Mo (fun t ht => h3 t (by simp [ht])), hMc u v huv, hMo u v huv]
  by_cases hl : L.Adj u v
  · have hs := hLS u v hl
    simp [hl, hs]
  · by_cases hs : S.Adj u v <;> simp [hl, hs]

theorem sum_erase_ind (X : SimpleGraph (Fin n)) [DecidableRel X.Adj] (v : Fin n) :
    (∑ u ∈ univ.erase v, (if X.Adj u v then (1 : ℤ) else 0) : ℤ) =
      Pseudorandom.Keevash.nbrCount X v := by
  classical
  rw [sum_boole]
  unfold Pseudorandom.Keevash.nbrCount
  congr 1
  congr 1
  ext u
  simp only [mem_filter, mem_erase, mem_univ, true_and, and_true]
  constructor
  · exact fun h => h.2.symm
  · exact fun h => ⟨fun e => X.loopless.irrefl v (e ▸ h), h.symm⟩

theorem multiBounded_phiC (L S : SimpleGraph (Fin n)) [DecidableRel L.Adj] [DecidableRel S.Adj]
    (Mc Mi Mo : Finset (Finset (Fin n))) (h3 : ∀ t ∈ Mc ∪ Mi ∪ Mo, t.card = 3)
    (hMc : ∀ u v : Fin n, u ≠ v → cover Mc {u, v} = if L.Adj u v ∨ S.Adj u v then 1 else 0)
    (hMo : ∀ u v : Fin n, u ≠ v → cover Mo {u, v} = (if S.Adj u v then 1 else 0) + cover Mi {u, v})
    (hMo1 : ∀ u v : Fin n, u ≠ v → cover Mo {u, v} ≤ 1)
    {c₁ c₂ c₃ : ℝ} (hL : Pseudorandom.Keevash.IsBounded L c₁)
    (hS : Pseudorandom.Keevash.IsBounded S c₂)
    (hO : Pseudorandom.Keevash.IsBounded (Octa.shadow Mo) c₃) :
    IsMultiBounded (bd2 (Hole.posPart (phiC Mc Mi Mo))) (c₁ + c₂ + c₃) := by
  classical
  intro v
  have hpt : ∀ u ∈ univ.erase v, bd2 (Hole.posPart (phiC Mc Mi Mo)) {u, v} ≤
      (if L.Adj u v then 1 else 0) + (if S.Adj u v then 1 else 0) +
        (if (Octa.shadow Mo).Adj u v then 1 else 0) := by
    intro u hu
    have huv : u ≠ v := (mem_erase.1 hu).1
    have hle : bd2 (Hole.posPart (phiC Mc Mi Mo)) {u, v} ≤ bd2 (indM Mc + indM Mi) {u, v} := by
      unfold bd2
      refine sum_le_sum fun t _ => ?_
      simp only [Hole.posPart, phiC, Pi.add_apply, Pi.sub_apply, indM]
      split_ifs <;> simp
    rw [Hole.bd2_add, Pi.add_apply, bd2_indM Mc (fun t ht => h3 t (by simp [ht])),
      bd2_indM Mi (fun t ht => h3 t (by simp [ht]))] at hle
    have hmo := hMo u v huv
    have hmo1 := hMo1 u v huv
    have hsh : cover Mo {u, v} ≥ 1 → (Octa.shadow Mo).Adj u v := by
      intro h
      obtain ⟨T, hT⟩ := card_pos.1 (show 0 < cover Mo {u, v} by omega)
      obtain ⟨hTM, hsub⟩ := mem_filter.1 hT
      exact ⟨huv, T, hTM, hsub (mem_insert_self _ _), hsub (by simp)⟩
    have hA : (cover Mc {u, v} : ℤ) ≤ (if L.Adj u v then 1 else 0) + (if S.Adj u v then 1 else 0) := by
      have := hMc u v huv
      by_cases hl : L.Adj u v <;> by_cases hs : S.Adj u v <;> simp [hl, hs] at this ⊢ <;> omega
    have hB : (cover Mi {u, v} : ℤ) ≤ if (Octa.shadow Mo).Adj u v then 1 else 0 := by
      by_cases hsa : (Octa.shadow Mo).Adj u v
      · rw [if_pos hsa]; omega
      · rw [if_neg hsa]
        have : cover Mi {u, v} = 0 := by
          by_contra h0
          exact hsa (hsh (by omega))
        omega
    linarith

  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, sum_add_distrib, sum_erase_ind, sum_erase_ind, sum_erase_ind] at hsum
  have h1 := hL v
  have h2 := hS v
  have h3' := hO v
  have : ((∑ u ∈ univ.erase v, bd2 (Hole.posPart (phiC Mc Mi Mo)) {u, v} : ℤ) : ℝ) ≤
      (Pseudorandom.Keevash.nbrCount L v : ℝ) + Pseudorandom.Keevash.nbrCount S v +
        Pseudorandom.Keevash.nbrCount (Octa.shadow Mo) v := by exact_mod_cast hsum
  linarith

variable {t : ℕ} {tri : Fin t → Fin 3 → Fin n}

theorem filter_eq_listDeg (x : Fin n) :
    (univ.filter fun k : Fin t => ∃ j, tri k j = x).card = listDeg tri x := by
  unfold listDeg
  congr 1
  ext k
  simp only [mem_filter, mem_univ, true_and, triSet, mem_insert, mem_singleton]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j <;> simp
  · rintro (h | h | h)
    exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩]

/-- The old edges have degree at most twice the listing degree. -/
theorem degCnt_oldLab_le {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F]
    [DecidableEq F] {π : Fin n → F} (hπ : Function.Injective π) {Dt : ℕ}
    (hD : ∀ x, listDeg tri x ≤ Dt) (u : F) :
    degCnt (Comp.oldLab tri π) u ≤ 2 * Dt := by
  classical
  unfold degCnt Comp.oldLab
  by_cases hu : ∃ x, π x = u
  · obtain ⟨x, rfl⟩ := hu
    have hsub : ((oldEdges tri).image (Sym2.map π)).filter (fun e => π x ∈ e) ⊆
        ((univ.filter fun k => x ∈ triSet (tri k)).biUnion fun k =>
          ((triSet (tri k)).erase x).image fun y => s(x, y)).image (Sym2.map π) := by
      intro e he
      obtain ⟨he1, hx⟩ := mem_filter.1 he
      obtain ⟨e0, he0, rfl⟩ := mem_image.1 he1
      refine mem_image.2 ⟨e0, ?_, rfl⟩
      obtain ⟨hnd, k, hk⟩ := (mem_filter.1 he0).2
      induction e0 using Sym2.ind with
      | h a b =>
        rw [Sym2.map_mk, Sym2.mem_iff] at hx
        have hab : a ≠ b := fun h => hnd (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
        rcases hx with h | h
        · have ha : a = x := hπ h.symm
          subst ha
          refine mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_univ _, hk a (Sym2.mem_mk_left _ _)⟩,
            mem_image.2 ⟨b, mem_erase.2 ⟨Ne.symm hab, hk b (Sym2.mem_mk_right _ _)⟩, rfl⟩⟩
        · have hb : b = x := hπ h.symm
          subst hb
          refine mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_univ _, hk b (Sym2.mem_mk_right _ _)⟩,
            mem_image.2 ⟨a, mem_erase.2 ⟨hab, hk a (Sym2.mem_mk_left _ _)⟩, Sym2.eq_swap⟩⟩
    refine (card_le_card hsub).trans (card_image_le.trans (card_biUnion_le.trans ?_))
    calc ∑ k ∈ univ.filter (fun k => x ∈ triSet (tri k)),
          (((triSet (tri k)).erase x).image fun y => s(x, y)).card
        ≤ ∑ _k ∈ univ.filter (fun k => x ∈ triSet (tri k)), 2 := by
          refine sum_le_sum fun k hk => card_image_le.trans ?_
          rw [card_erase_of_mem (mem_filter.1 hk).2]
          have : (triSet (tri k)).card ≤ 3 := by unfold triSet; exact card_le_three
          omega
      _ = 2 * listDeg tri x := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
      _ ≤ 2 * Dt := by have := hD x; omega
  · have : ((oldEdges tri).image (Sym2.map π)).filter (fun e => u ∈ e) = ∅ := by
      rw [filter_eq_empty_iff]
      intro e he hue
      obtain ⟨e0, -, rfl⟩ := mem_image.1 he
      induction e0 using Sym2.ind with
      | h a b =>
        rw [Sym2.map_mk, Sym2.mem_iff] at hue
        rcases hue with h | h
        · exact hu ⟨a, h.symm⟩
        · exact hu ⟨b, h.symm⟩
    rw [this, card_empty]; omega

theorem r_le (sg : Fin t → ℤ) {r : ℕ} {L : SimpleGraph (Fin n)}
    {pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)} (hP : IsPairing tri sg L pr) : r ≤ 3 * t := by
  have := Fintype.card_le_of_injective _ hP.injp
  simp only [Fintype.card_fin, Fintype.card_prod] at this
  omega

end ListB

end KeevashRAC
