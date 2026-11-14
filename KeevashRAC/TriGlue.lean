/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.Bridge
public import KeevashRAC.CoverGlue

/-!
# Graphs as integer edge vectors

* `gInd X`: the indicator of the edges of a graph `X` on `2`-sets.
* `bd2_indM`: `∂₂` of the indicator of a family of triangles is its cover.
* `sum_erase_eq_sum_pairs`, `absDeg_gInd`, `isBoundedZ_gInd`, `isMultiBounded_of_isBoundedZ`:
  boundedness of graphs, edge vectors and multigraphs agree.
* `tridivisible_spill`: the spill `S` of the Cover step is tridivisible when `G` is, from
  `[S] = cover M^c + cover N + cover T − [G]` on pairs.
-/

@[expose] public section

namespace KeevashRAC

open Finset Keevash Keevash.Hole

namespace TriGlue

variable {n : ℕ}

/-- The indicator of the edges of `X` on `2`-sets. -/
def gInd (X : SimpleGraph (Fin n)) [DecidableRel X.Adj] : Finset (Fin n) → ℤ := fun e =>
  if e.card = 2 ∧ ∀ u ∈ e, ∀ v ∈ e, u ≠ v → X.Adj u v then 1 else 0

theorem gInd_pair (X : SimpleGraph (Fin n)) [DecidableRel X.Adj] {u v : Fin n} (huv : u ≠ v) :
    gInd X {u, v} = if X.Adj u v then 1 else 0 := by
  unfold gInd
  rw [card_pair huv]
  by_cases h : X.Adj u v
  · rw [if_pos h, if_pos]
    refine ⟨rfl, fun x hx y hy hxy => ?_⟩
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact h
    · exact h.symm
    · exact absurd rfl hxy
  · rw [if_neg h, if_neg]
    rintro ⟨-, h'⟩
    exact h (h' u (by simp) v (by simp) huv)

/-- The indicator of a family. -/
def indM (M : Finset (Finset (Fin n))) : Finset (Fin n) → ℤ := fun t => if t ∈ M then 1 else 0

theorem bd2_indM (M : Finset (Finset (Fin n))) (hM : ∀ t ∈ M, t.card = 3) (e : Finset (Fin n)) :
    bd2 (indM M) e = cover M e := by
  classical
  unfold bd2 indM cover
  rw [sum_boole]
  push_cast
  congr 1
  congr 1
  ext t
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨⟨-, he⟩, ht⟩; exact ⟨ht, he⟩
  · rintro ⟨ht, he⟩; exact ⟨⟨hM t ht, he⟩, ht⟩

theorem tridivisible_congr {J K : Finset (Fin n) → ℤ} (h : ∀ e : Finset (Fin n), e.card = 2 → J e = K e)
    (hJ : Tridivisible J) : Tridivisible K := by
  have hdeg : ∀ v, deg v J = deg v K := fun v => by
    show ∑ e ∈ (univ.powersetCard 2).filter (fun e => v ∈ e), J e =
      ∑ e ∈ (univ.powersetCard 2).filter (fun e => v ∈ e), K e
    exact sum_congr rfl fun e he => h e (mem_powersetCard.1 (mem_filter.1 he).1).2
  have htot : total J = total K := by
    show ∑ e ∈ univ.powersetCard 2, J e = ∑ e ∈ univ.powersetCard 2, K e
    exact sum_congr rfl fun e he => h e (mem_powersetCard.1 he).2
  exact ⟨htot ▸ hJ.1, fun v => hdeg v ▸ hJ.2 v⟩

theorem tridivisible_add {J K : Finset (Fin n) → ℤ} (hJ : Tridivisible J) (hK : Tridivisible K) :
    Tridivisible (J + K) :=
  ⟨by rw [map_add]; exact dvd_add hJ.1 hK.1, fun v => by rw [map_add]; exact dvd_add (hJ.2 v) (hK.2 v)⟩

theorem tridivisible_sub' {J K : Finset (Fin n) → ℤ} (hJ : Tridivisible J) (hK : Tridivisible K) :
    Tridivisible (J - K) :=
  ⟨by rw [map_sub]; exact dvd_sub hJ.1 hK.1, fun v => by rw [map_sub]; exact dvd_sub (hJ.2 v) (hK.2 v)⟩

/-- **The spill is tridivisible.** -/
theorem tridivisible_spill (G Gs L S : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel Gs.Adj] [DecidableRel L.Adj] [DecidableRel S.Adj] (hGs : Gs ≤ G) (hSGs : S ≤ Gs)
    (hL : ∀ u v, L.Adj u v → G.Adj u v ∧ ¬ Gs.Adj u v)
    (N Mc T : Finset (Finset (Fin n))) (hN3 : ∀ t ∈ N, t.card = 3) (hMc3 : ∀ t ∈ Mc, t.card = 3)
    (hT3 : ∀ t ∈ T, t.card = 3)
    (hN : ∀ u v : Fin n, u ≠ v →
      cover N {u, v} = if (G.Adj u v ∧ ¬ Gs.Adj u v) ∧ ¬ L.Adj u v then 1 else 0)
    (hMc : ∀ u v : Fin n, u ≠ v → cover Mc {u, v} = if L.Adj u v ∨ S.Adj u v then 1 else 0)
    (hT : ∀ u v : Fin n, u ≠ v → cover T {u, v} = if Gs.Adj u v then 1 else 0)
    (hG : Tridivisible (gInd G)) : Tridivisible (gInd S) := by
  have h := tridivisible_sub' (tridivisible_add (tridivisible_add (tridivisible_bd2 (indM Mc))
    (tridivisible_bd2 (indM N))) (tridivisible_bd2 (indM T))) hG
  refine tridivisible_congr (fun e he => ?_) h
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 he
  simp only [Pi.add_apply, Pi.sub_apply, bd2_indM Mc hMc3, bd2_indM N hN3, bd2_indM T hT3]
  rw [hMc u v huv, hN u v huv, hT u v huv, gInd_pair G huv, gInd_pair S huv]
  by_cases hs : Gs.Adj u v
  · have hg := hGs hs
    have hl : ¬ L.Adj u v := fun h => (hL u v h).2 hs
    by_cases hS : S.Adj u v <;> simp [hs, hg, hl, hS]
  · have hS : ¬ S.Adj u v := fun h => hs (hSGs h)
    by_cases hl : L.Adj u v
    · simp [hs, hl, hS, (hL u v hl).1]
    · by_cases hg : G.Adj u v <;> simp [hs, hl, hS, hg]

/-- The sum over the other vertices is the sum over the `2`-sets containing `v`. -/
theorem sum_erase_eq_sum_pairs (f : Finset (Fin n) → ℤ) (v : Fin n) :
    ∑ u ∈ univ.erase v, f {u, v} = ∑ e ∈ (univ.powersetCard 2).filter (fun e => v ∈ e), f e := by
  classical
  refine sum_bij (fun u _ => ({u, v} : Finset (Fin n))) (fun u hu => ?_) (fun u hu w hw h => ?_)
    (fun e he => ?_) (fun _ _ => rfl)
  · have huv : u ≠ v := (mem_erase.1 hu).1
    simp [mem_powersetCard, card_pair huv]
  · have huv : u ≠ v := (mem_erase.1 hu).1
    have hwv : w ≠ v := (mem_erase.1 hw).1
    have : u ∈ ({w, v} : Finset (Fin n)) := h ▸ mem_insert_self u {v}
    simp only [mem_insert, mem_singleton] at this
    rcases this with h1 | h1
    · exact h1
    · exact absurd h1 huv
  · obtain ⟨he2, hv⟩ := mem_filter.1 he
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 he2).2
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨y, mem_erase.2 ⟨Ne.symm hxy, mem_univ _⟩, pair_comm _ _⟩
    · exact ⟨x, mem_erase.2 ⟨hxy, mem_univ _⟩, rfl⟩

theorem absDeg_gInd (X : SimpleGraph (Fin n)) [DecidableRel X.Adj] (v : Fin n) :
    (absDeg (gInd X) v : ℝ) = Pseudorandom.Keevash.nbrCount X v := by
  classical
  unfold absDeg
  rw [← sum_erase_eq_sum_pairs (fun e => |gInd X e|) v]
  have : ∀ u ∈ univ.erase v, |gInd X {u, v}| = if X.Adj v u then 1 else 0 := by
    intro u hu
    rw [gInd_pair X (mem_erase.1 hu).1]
    by_cases h : X.Adj u v
    · simp [h, h.symm]
    · simp only [h, if_false, abs_zero]
      rw [if_neg fun h' : X.Adj v u => h h'.symm]
  rw [sum_congr rfl this, sum_boole]
  unfold Pseudorandom.Keevash.nbrCount
  push_cast
  congr 1
  congr 1
  ext u
  simp only [mem_filter, mem_erase, mem_univ, true_and, and_true]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨fun e => X.loopless.irrefl v (e ▸ h), h⟩

theorem isBoundedZ_gInd (X : SimpleGraph (Fin n)) [DecidableRel X.Adj] {c : ℝ}
    (h : Pseudorandom.Keevash.IsBounded X c) : IsBoundedZ (gInd X) c := fun v => by
  rw [absDeg_gInd]; exact h v

theorem isMultiBounded_of_isBoundedZ {J : Finset (Fin n) → ℤ} (hJ : ∀ e, 0 ≤ J e) {c : ℝ}
    (h : IsBoundedZ J c) : Keevash.Octa.IsMultiBounded J c := fun v => by
  have e1 := sum_erase_eq_sum_pairs J v
  have e2 : absDeg J v = ∑ e ∈ (univ.powersetCard 2).filter (fun e => v ∈ e), J e :=
    sum_congr rfl fun e _ => abs_of_nonneg (hJ e)
  have := h v
  rw [e2, ← e1] at this
  exact_mod_cast this

end TriGlue

end KeevashRAC
