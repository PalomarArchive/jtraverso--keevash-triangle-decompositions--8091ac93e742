/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.Integral

/-!
# The octahedral configuration (Keevash, §3.2)

Consider a copy of `K_{2,2,2}` with parts `{(j,0),(j,1)}`, `j ∈ [3]`, embedded in `V` by an
injection `φ : Fin 3 × Fin 2 → V`.  Its triangles are `f_x = {(j, x_j) : j ∈ [3]}` for
`x ∈ {0,1}³`, with sign `s(f_x) = (-1)^{x₁+x₂+x₃}`, and `Ω = ∑_x s(f_x) {f_x}`.

We prove `∂₂ Ω = 0` (`bd2_octahedron`): every edge lies in one triangle of each sign.  Hence
adding a signed copy of `Ω` to an integral decomposition `Φ` does not change `∂₂ Φ`
(`bd2_add_octahedron`), which is the basis of the Octahedral Elimination Algorithm.
-/

@[expose] public section

open Finset

namespace Keevash

/-- The triangle `f_x` of the abstract octahedron `K_{2,2,2}` on `Fin 3 × Fin 2`. -/
def octTri (x : Fin 3 → Fin 2) : Finset (Fin 3 × Fin 2) := {(0, x 0), (1, x 1), (2, x 2)}

/-- The sign `(-1)^{x₁+x₂+x₃}` of `f_x`. -/
def octSign (x : Fin 3 → Fin 2) : ℤ := (-1) ^ ((x 0 : ℕ) + x 1 + x 2)

set_option maxRecDepth 10000 in
/-- In the abstract octahedron every set of at most two vertices is contained in equally many
triangles of each sign. -/
theorem octahedron_check : ∀ e : Finset (Fin 3 × Fin 2), e.card ≤ 2 →
    ∑ x : Fin 3 → Fin 2, octSign x * (if e ⊆ octTri x then 1 else 0) = 0 := by
  decide

theorem octTri_card (x : Fin 3 → Fin 2) : (octTri x).card = 3 := by
  revert x; decide

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The signed triangle weighting `Ω = ∑_x s(f_x) {φ(f_x)}` of an embedded octahedron. -/
def octahedron (φ : Fin 3 × Fin 2 → V) : Finset V → ℤ :=
  ∑ x : Fin 3 → Fin 2, octSign x • Pi.single ((octTri x).image φ) 1

/-- **`∂₂ Ω = 0`** for every embedded octahedron. -/
theorem bd2_octahedron {φ : Fin 3 × Fin 2 → V} (hφ : Function.Injective φ) (e : Finset V)
    (he : e.card = 2) : bd2 (octahedron φ) e = 0 := by
  have hcard : ∀ x, ((octTri x).image φ).card = 3 := fun x => by
    rw [card_image_of_injective _ hφ, octTri_card]
  have h1 : bd2 (octahedron φ) e =
      ∑ x : Fin 3 → Fin 2, octSign x * (if e ⊆ (octTri x).image φ then 1 else 0) := by
    simp only [bd2, octahedron, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum, sum_pi_single']
    congr 1
    simp [mem_filter, mem_powersetCard, hcard x]
  rw [h1]
  by_cases hr : e ⊆ univ.image φ
  · set e' := e.preimage φ hφ.injOn with he'
    have himg : e'.image φ = e := by
      ext v
      simp only [he', mem_image, mem_preimage]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hv
        obtain ⟨a, -, rfl⟩ := mem_image.1 (hr hv)
        exact ⟨a, hv, rfl⟩
    have hsub : ∀ x, (e ⊆ (octTri x).image φ ↔ e' ⊆ octTri x) := fun x => by
      rw [← himg, image_subset_image_iff hφ]
    simp only [hsub]
    exact octahedron_check e' (by rw [← card_image_of_injective e' hφ, himg, he])
  · refine sum_eq_zero fun x _ => ?_
    rw [ite_eq_right]; · simp
    intro hsub
    exact hr (hsub.trans (image_subset_image (subset_univ _)))

/-- Adding any integer multiple of an embedded octahedron does not change the boundary. -/
theorem bd2_add_octahedron {φ : Fin 3 × Fin 2 → V} (hφ : Function.Injective φ)
    (Φ : Finset V → ℤ) (k : ℤ) (e : Finset V) (he : e.card = 2) :
    bd2 (Φ + k • octahedron φ) e = bd2 Φ e := by
  have : bd2 (Φ + k • octahedron φ) e = bd2 Φ e + k * bd2 (octahedron φ) e := by
    simp only [bd2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, mul_sum]
  rw [this, bd2_octahedron hφ e he, mul_zero, add_zero]

end Keevash
