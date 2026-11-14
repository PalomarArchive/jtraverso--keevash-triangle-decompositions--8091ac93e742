/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.CompletionDefs

/-!
# Keevash, §4.2: the `𝔽₂`-linear algebra of linear extensions

* `card_fiber_of_shift`: if shifting the `i₀`-th variable by `δ` shifts `ℓ` by `δ`, then every
  fibre `{y ∈ F^g : ℓ y = c}` has exactly `|F|^{g-1}` elements (affine hyperplanes);
* `ker_trivial_of_fullRank`: full column rank of the incidence matrix means that no nonzero
  `λ ∈ 𝔽₂^g` satisfies `∑_{i ∈ S_v} λᵢ = 0` for all `v`; consequently
  `linForm_injective`: `y ↦ (L_v(y))_v` is injective on `F^g`, and `le_card_of_fullRank`:
  `g ≤ |V(H)|`;
* `card_degenerate_le`: if the forms are distinct and the base constants are nonzero, then at most
  `(k + k²) |F|^{g-1}` vectors `y` are *degenerate* (some `L_v(y) = 0` or `L_u(y) = L_v(y)`,
  `u ≠ v`).
-/

@[expose] public section

namespace Keevash.Completion

open Finset

variable {F : Type*} [AddCommGroup F]
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {g : ℕ}

/-! ### Affine hyperplanes -/

section Fiber

variable [Fintype F] [DecidableEq F]

/-- **Affine hyperplanes have `|F|^{g-1}` points.** -/
theorem card_fiber_of_shift (ℓ : (Fin g → F) → F) (i₀ : Fin g)
    (hℓ : ∀ y δ, ℓ (y + Pi.single i₀ δ) = ℓ y + δ) (c : F) :
    (univ.filter (fun y => ℓ y = c)).card = Fintype.card F ^ (g - 1) := by
  have hfib : ∀ c c' : F, (univ.filter (fun y => ℓ y = c)).card =
      (univ.filter (fun y => ℓ y = c')).card := by
    intro c c'
    refine card_bij' (fun y _ => y + Pi.single i₀ (c' - c)) (fun y _ => y + Pi.single i₀ (c - c'))
      ?_ ?_ ?_ ?_
    · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy ⊢; rw [hℓ, hy]; abel
    · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy ⊢; rw [hℓ, hy]; abel
    · intro y _; ext i; simp only [Pi.add_apply]; rw [add_assoc, ← Pi.add_apply,
        ← Pi.single_add]; simp
    · intro y _; ext i; simp only [Pi.add_apply]; rw [add_assoc, ← Pi.add_apply,
        ← Pi.single_add]; simp
  have htot : Fintype.card F ^ g = Fintype.card F * (univ.filter (fun y => ℓ y = c)).card := by
    have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin g → F))) (t := univ) (f := ℓ)
      (fun _ _ => mem_univ _)
    rw [card_univ, Fintype.card_fun, Fintype.card_fin] at h
    rw [h]
    simp only [fun c' => hfib c' c, sum_const, card_univ, smul_eq_mul]
  have hg : 1 ≤ g := by have := i₀.2; omega
  have hpos : 0 < Fintype.card F := Fintype.card_pos_iff.2 ⟨0⟩
  have hp : Fintype.card F ^ g = Fintype.card F * Fintype.card F ^ (g - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hp] at htot
  exact (Nat.eq_of_mul_eq_mul_left hpos htot).symm

lemma linForm_shift (cst : κ → F) (S : κ → Finset (Fin g)) (v : κ) (y : Fin g → F) (i₀ : Fin g)
    (δ : F) : linForm cst S v (y + Pi.single i₀ δ) =
      linForm cst S v y + if i₀ ∈ S v then δ else 0 := by
  simp only [linForm, Pi.add_apply, sum_add_distrib, sum_pi_single']
  abel

/-- `{y : L_v(y) = c}` has `|F|^{g-1}` elements when `S_v ≠ ∅`. -/
theorem card_linForm_eq (cst : κ → F) (S : κ → Finset (Fin g)) {v : κ} (hv : (S v).Nonempty)
    (c : F) : (univ.filter (fun y => linForm cst S v y = c)).card = Fintype.card F ^ (g - 1) := by
  obtain ⟨i₀, hi₀⟩ := hv
  refine card_fiber_of_shift _ i₀ (fun y δ => ?_) c
  rw [linForm_shift]; simp [hi₀]

/-- `{y : L_u(y) = L_v(y)}` has `|F|^{g-1}` elements when `S_u ≠ S_v`. -/
theorem card_linForm_eq_linForm (cst : κ → F) (S : κ → Finset (Fin g)) {u v : κ}
    (huv : S u ≠ S v) :
    (univ.filter (fun y => linForm cst S u y = linForm cst S v y)).card =
      Fintype.card F ^ (g - 1) := by
  have key : ∀ u v : κ, ∀ i₀, i₀ ∈ S u → i₀ ∉ S v →
      (univ.filter (fun y => linForm cst S u y = linForm cst S v y)).card =
        Fintype.card F ^ (g - 1) := by
    intro u v i₀ hu hv
    rw [← card_fiber_of_shift (fun y => linForm cst S u y - linForm cst S v y) i₀
      (fun y δ => by
        rw [linForm_shift, linForm_shift]; simp only [hu, hv, ite_true, ite_false]; abel) 0]
    congr 1; ext y; simp [sub_eq_zero]
  by_cases h : S u ⊆ S v
  · have : ¬ S v ⊆ S u := fun h' => huv (Subset.antisymm h h')
    obtain ⟨i₀, hv, hu⟩ := not_subset.1 this
    rw [← key v u i₀ hv hu]
    congr 1; ext y; simp [eq_comm]
  · obtain ⟨i₀, hu, hv⟩ := not_subset.1 h
    exact key u v i₀ hu hv

/-- The degenerate vectors `y`: some `L_v(y) = 0`, or `L_u(y) = L_v(y)` with `u ≠ v`. -/
def IsDegenerate (cst : κ → F) (S : κ → Finset (Fin g)) (y : Fin g → F) : Prop :=
  (∃ v, linForm cst S v y = 0) ∨ ∃ u v, u ≠ v ∧ linForm cst S u y = linForm cst S v y

open Classical in
/-- **Few degenerate vectors.** If the forms are distinct and every base constant is nonzero, at
most `(k + k²) |F|^{g-1}` vectors are degenerate. -/
theorem card_degenerate_le (cst : κ → F) (S : κ → Finset (Fin g)) (hdist : DistinctForms cst S)
    (hbase : ∀ v ∈ baseSet S, cst v ≠ 0) :
    (univ.filter (IsDegenerate cst S)).card ≤
      (Fintype.card κ + Fintype.card κ ^ 2) * Fintype.card F ^ (g - 1) := by
  set P := Fintype.card F ^ (g - 1)
  have hsub : univ.filter (IsDegenerate cst S) ⊆
      ((univ.filter (fun v => v ∉ baseSet S)).biUnion
        (fun v => univ.filter (fun y => linForm cst S v y = 0))) ∪
      (((univ : Finset (κ × κ)).filter (fun p => S p.1 ≠ S p.2)).biUnion
        (fun p => univ.filter (fun y => linForm cst S p.1 y = linForm cst S p.2 y))) := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and, IsDegenerate] at hy
    simp only [mem_union, mem_biUnion, mem_filter, mem_univ, true_and]
    rcases hy with ⟨v, hv⟩ | ⟨u, v, huv, he⟩
    · left
      refine ⟨v, fun hb => hbase v hb ?_, hv⟩
      have : S v = ∅ := by simpa [baseSet] using hb
      simpa [linForm, this] using hv
    · right
      refine ⟨(u, v), fun hS => ?_, he⟩
      have hc : cst u = cst v := by
        simpa [linForm, show S u = S v from hS] using he
      exact huv (hdist (Prod.ext hc hS))
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have h1 : ((univ.filter (fun v => v ∉ baseSet S)).biUnion
        (fun v => univ.filter (fun y => linForm cst S v y = 0))).card ≤ Fintype.card κ * P := by
    refine card_biUnion_le.trans ?_
    calc ∑ v ∈ univ.filter (fun v => v ∉ baseSet S),
          (univ.filter (fun y => linForm cst S v y = 0)).card
        = ∑ _v ∈ univ.filter (fun v => v ∉ baseSet S), P := by
          refine sum_congr rfl fun v hv => ?_
          have hv' : S v ≠ ∅ := by simpa [baseSet] using hv
          exact card_linForm_eq cst S (nonempty_iff_ne_empty.2 hv') 0
      _ ≤ ∑ _v : κ, P := sum_le_sum_of_subset (subset_univ _)
      _ = Fintype.card κ * P := by simp
  have h2 : (((univ : Finset (κ × κ)).filter (fun p => S p.1 ≠ S p.2)).biUnion
        (fun p => univ.filter (fun y => linForm cst S p.1 y = linForm cst S p.2 y))).card ≤
        Fintype.card κ ^ 2 * P := by
    refine card_biUnion_le.trans ?_
    calc ∑ p ∈ (univ : Finset (κ × κ)).filter (fun p => S p.1 ≠ S p.2),
          (univ.filter (fun y => linForm cst S p.1 y = linForm cst S p.2 y)).card
        = ∑ _p ∈ (univ : Finset (κ × κ)).filter (fun p => S p.1 ≠ S p.2), P := by
          refine sum_congr rfl fun p hp => ?_
          exact card_linForm_eq_linForm cst S (by simpa using hp)
      _ ≤ ∑ _p : κ × κ, P := sum_le_sum_of_subset (subset_univ _)
      _ = Fintype.card κ ^ 2 * P := by simp [Fintype.card_prod, sq]
  linarith

end Fiber

/-! ### Full column rank -/

lemma incidence_mulVec (S : κ → Finset (Fin g)) (lam : Fin g → ZMod 2) (v : κ) :
    (incidence S).mulVec lam v = ∑ i ∈ S v, lam i := by
  simp only [Matrix.mulVec, dotProduct, incidence, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [sum_ite, sum_const_zero, add_zero]
  congr 1; ext i; simp

/-- Full column rank: no nonzero `λ ∈ 𝔽₂^g` has `∑_{i ∈ S_v} λᵢ = 0` for all `v`. -/
theorem ker_trivial_of_fullRank {S : κ → Finset (Fin g)} (hS : HasFullColumnRank S)
    (lam : Fin g → ZMod 2) (h : ∀ v, ∑ i ∈ S v, lam i = 0) : lam = 0 :=
  hS lam (funext fun v => by rw [incidence_mulVec, h v]; rfl)

/-- Full column rank implies `g ≤ |V(H)|`. -/
theorem le_card_of_fullRank {S : κ → Finset (Fin g)} (hS : HasFullColumnRank S) :
    g ≤ Fintype.card κ := by
  have hinj : Function.Injective (fun lam : Fin g → ZMod 2 => (incidence S).mulVec lam) := by
    intro l l' hll
    have : l - l' = 0 := hS (l - l') (by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.2 hll)
    exact sub_eq_zero.1 this
  have := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at this
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this

variable [Module (ZMod 2) F]

/-- Under full column rank, `y ↦ (L_v(y))_v` is injective on `F^g`. -/
theorem linForm_injective {cst : κ → F} {S : κ → Finset (Fin g)} (hS : HasFullColumnRank S)
    {y y' : Fin g → F} (h : ∀ v, linForm cst S v y = linForm cst S v y') : y = y' := by
  have hd : ∀ v, ∑ i ∈ S v, (y i - y' i) = 0 := by
    intro v
    have := h v
    simp only [linForm] at this
    rw [sum_sub_distrib, sub_eq_zero]
    exact add_left_cancel this
  funext i
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff (ZMod 2) (y i - y' i)).1 fun f => ?_
  have := ker_trivial_of_fullRank hS (fun j => f (y j - y' j)) (fun v => by
    rw [← map_sum, hd v, map_zero])
  exact congrFun this i

end Keevash.Completion
