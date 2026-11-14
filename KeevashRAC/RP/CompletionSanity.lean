/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.CompletionLemma41

/-!
# Sanity checks for the definitions of §4.1–4.2 (`Keevash.Completion`)

Small and degenerate cases of the definitions used in Lemmas 4.1 and 4.2.
-/

@[expose] public section

namespace Keevash.Completion.Sanity

open Finset

variable {F : Type*} [AddCommGroup F] [Module (ZMod 2) F]

/-- A vertex with `S_v = ∅` has the constant form `L_v = c_v`. -/
example {κ : Type*} {g : ℕ} (cst : κ → F) (S : κ → Finset (Fin g)) (v : κ) (hv : S v = ∅)
    (y : Fin g → F) : linForm cst S v y = cst v := by
  simp [linForm, hv]

/-- If every `S_v` is empty, the base is everything. -/
example {κ : Type*} [Fintype κ] {g : ℕ} :
    baseSet (fun _ : κ => (∅ : Finset (Fin g))) = univ := by
  simp [baseSet]

/-- With no variable occurring, the incidence matrix does **not** have full column rank `g = 1`. -/
example : ¬ HasFullColumnRank (fun _ : Fin 1 => (∅ : Finset (Fin 1))) := by
  intro h
  have := congrFun (h (fun _ => 1) (by funext v; simp [incidence, Matrix.mulVec, dotProduct]))
    (0 : Fin 1)
  exact absurd this (by decide)

/-- The identity incidence matrix has full column rank. -/
example : HasFullColumnRank (fun v : Fin 2 => ({v} : Finset (Fin 2))) := by
  intro lam h
  funext i
  have := congrFun h i
  rwa [incidence_mulVec, sum_singleton] at this

/-- The empty graph has no edges. -/
example : numEdges (⊥ : SimpleGraph (Fin 3)) = 0 := by
  classical
  simp [numEdges]

/-- `K_{8,8,8}` has `24` vertices and `3 · 64 = 192` edges. -/
example : Fintype.card shufκ = 24 ∧ numEdges shufH = 192 := ⟨card_shufκ, numEdges_shufH⟩

/-- The base of `E_z` is the octahedron (`6` vertices), and `192 - 12 = 180` edges are new. -/
example : (baseSet shufS).card = 6 ∧ newEdges shufH (baseSet shufS) = 180 :=
  ⟨card_baseSet_shufS, newEdges_shufH⟩

/-- In part `0`, the vertex labelled `e₀` is in the base, the vertex labelled `0` is not. -/
example : ((0 : Fin 3), (![1, 0, 0] : Fin 3 → ZMod 2)) ∈ baseSet shufS ∧
    ((0 : Fin 3), (![0, 0, 0] : Fin 3 → ZMod 2)) ∉ baseSet shufS := by
  rw [mem_baseSet_shufS, mem_baseSet_shufS]; decide

/-- The vertex `(1, 0)` has the form `t₁` and `(2, 0)` the form `t₂`. -/
example : shufS (0, 0) = {0} ∧ shufS (1, 0) = {1} ∧ shufS (2, 0) = {0, 1} := by decide

/-- The form of `(i, b)` is `tᵢ + b · x` with `xⱼ = zⱼ + tⱼ`: e.g. `L_{(1, e₁)} = z₁`. -/
example (z : Fin 3 → F) (y : Fin 2 → F) :
    linForm (shufCst z) shufS ((0 : Fin 3), (![1, 0, 0] : Fin 3 → ZMod 2)) y = z 0 := by
  rw [linForm_shuf_eq_shufVal]
  have h : y 0 + (z 0 + y 0) = z 0 := by
    rw [add_comm (z 0), ← add_assoc, add_self_eq_zero', zero_add]
  simpa [shufVal, shuffleT, Fin.sum_univ_three] using h

/-- `z = 0` is never octahedral (`z₁ + z₂ + z₃ ≠ 0` fails). -/
example {n : ℕ} (G : SimpleGraph (Fin n)) (π : Fin n → F) : ¬ IsOctahedral G π 0 := by
  rintro ⟨h, -⟩; simp at h

/-- A triple with `z₁ = z₂` is never linearly independent. -/
example (u w : F) : ¬ ZIndep ![u, u, w] := by
  intro h
  have := congrFun (h ![1, 1, 0] (by simp [Fin.sum_univ_three, add_self_eq_zero'])) 0
  exact absurd this (by decide)

/-- On a graph without edges there are no octahedral triangles. -/
example {n : ℕ} (π : Fin n → F) (z : Fin 3 → F) : ¬ IsOctahedral (⊥ : SimpleGraph (Fin n)) π z := by
  rintro ⟨-, K, -, -, hK⟩
  exact hK (0, 0) (1, 0) (by decide)

/-- Every nonzero vector of `𝔽₂⁵` is a difference of two vertex weights of the shuffle
(this is what makes injectivity of the embedding equivalent to the linear independence of
`{x₁, x₂, x₃, t₁, t₂}`). -/
example : ∀ c : Fin 5 → ZMod 2, c ≠ 0 → ∃ v w, shufWt v - shufWt w = c := shufWt_cover

/-- The expected shuffle count vanishes for the empty graph. -/
example (n a : ℕ) : shuffleMain (⊥ : SimpleGraph (Fin n)) a = 0 := by
  have : Pseudorandom.Keevash.density (⊥ : SimpleGraph (Fin n)) = 0 := by
    simp [Pseudorandom.Keevash.density]
  simp [shuffleMain, this]

end Keevash.Completion.Sanity
