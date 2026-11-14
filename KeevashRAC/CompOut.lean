/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.ValidRuns

/-!
# The output of the two phases

With `Φ = M^c + M^i - M^o` (so `∂₂ Φ = L`), the deterministic correctness of the Octahedral
Elimination Algorithm (`Keevash.Octa.core_output`, applied in `G* ⊔ L`) gives the output
`Ψ = M₁ - M₂`: `M₁ = {Ψ = 1}`, `M₂ = {Ψ = -1}` are families of edge-disjoint triangles with
`cover M₁ = L + cover M₂`, every triangle of `M₂` lies in `G*`, and is the triangle of an alive
negative member of one of the octahedra (`comp_out`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset Keevash Keevash.Octa

namespace Comp

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]
variable [NeZero n] {π : Fin n → F} (hπ : Function.Injective π) {Gs L : SimpleGraph (Fin n)}
  [DecidableRel Gs.Adj] [DecidableRel L.Adj] {t r : ℕ} {tri : Fin t → Fin 3 → Fin n}
  {sg : Fin t → ℤ} {pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)} {h₁ : ℕ → Fin 3 → F}
  {h₂ : ℕ → Fin 2 → F} {Φ : Finset (Fin n) → ℤ}

/-- The output of the two phases. -/
noncomputable def psiOut (tri : Fin t → Fin 3 → Fin n) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3))
    (π : Fin n → F) (h₁ : ℕ → Fin 3 → F) (h₂ : ℕ → Fin 2 → F) (Φ : Finset (Fin n) → ℤ)
    (sg : Fin t → ℤ) : Finset (Fin n) → ℤ :=
  psiAbs tri pr (topI π h₁) (topII π h₂) Φ sg

include hπ in
/-- **The output of the two phases.** -/
theorem comp_out (hR : RunsOK Gs tri sg pr h₁ h₂ π) (hL : IsSignedListing Φ tri sg)
    (hP : IsPairing tri sg L pr)
    (hbd : ∀ u v : Fin n, u ≠ v → bd2 Φ {u, v} = if L.Adj u v then 1 else 0) :
    (∀ u v : Fin n, u ≠ v → cover (posTri (psiOut tri pr π h₁ h₂ Φ sg)) {u, v} =
      (if L.Adj u v then 1 else 0) + cover (negTri (psiOut tri pr π h₁ h₂ Φ sg)) {u, v}) ∧
    (∀ u v : Fin n, u ≠ v → cover (posTri (psiOut tri pr π h₁ h₂ Φ sg)) {u, v} ≤ 1) ∧
    (∀ u v : Fin n, u ≠ v → cover (negTri (psiOut tri pr π h₁ h₂ Φ sg)) {u, v} ≤ 1) ∧
    (∀ T' ∈ posTri (psiOut tri pr π h₁ h₂ Φ sg), T' ∈ (Gs ⊔ L).cliqueFinset 3) ∧
    (∀ T' ∈ negTri (psiOut tri pr π h₁ h₂ Φ sg), T' ∈ Gs.cliqueFinset 3) ∧
    (∀ T' ∈ negTri (psiOut tri pr π h₁ h₂ Φ sg), ∃ a ∈ alive pr, sgnOf sg a = -1 ∧
      triOf tri pr (topI π h₁) (topII π h₂) a = T') := by
  classical
  unfold psiOut
  have hV := valid_of_runs hπ L hR
  obtain ⟨-, -, -, hpos, hneg, hc1, hc2, hcov, -⟩ :=
    core_output (Gs := Gs ⊔ L) hL hP hV le_sup_right hbd
  refine ⟨hcov, hc1, hc2, hpos, fun T' hT' => ?_, fun T' hT' => ?_⟩
  · have hT := hneg T' hT'
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hT ⊢
    refine ⟨fun u hu v hv huv => ?_, hT.2⟩
    have hadj := hT.1 hu hv huv
    rcases hadj with h | h
    · exact h
    · exfalso
      have h1 := hcov u v huv
      have h2 := hc1 u v huv
      have h3 : 1 ≤ cover (negTri (psiAbs tri pr (topI π h₁) (topII π h₂) Φ sg)) {u, v} := by
        unfold cover
        refine card_pos.2 ⟨T', mem_filter.2 ⟨hT', ?_⟩⟩
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hu
        · exact hv
      rw [if_pos h] at h1
      omega
  · have hs := psiAbs_eq_signedSum (Y₁ := topI π h₁) (Y₂ := topII π h₂) hL hP
    have hval : psiAbs tri pr (topI π h₁) (topII π h₂) Φ sg T' = -1 := (mem_filter.1 hT').2
    rw [hs, signedSum_apply (fun a _ => sgnOf_cases hL a)] at hval
    have : 0 < ((alive pr).filter fun a => sgnOf sg a = -1 ∧
        triOf tri pr (topI π h₁) (topII π h₂) a = T').card := by
      by_contra h0
      push Not at h0
      have : ((alive pr).filter fun a => sgnOf sg a = -1 ∧
          triOf tri pr (topI π h₁) (topII π h₂) a = T').card = 0 := by omega
      rw [this] at hval
      push_cast at hval
      linarith
    obtain ⟨a, ha⟩ := card_pos.1 this
    obtain ⟨ha1, ha2, ha3⟩ := mem_filter.1 ha
    exact ⟨a, ha1, ha2, ha3⟩

end Comp

end KeevashRAC
