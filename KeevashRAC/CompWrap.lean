/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.CompMain

/-!
# Completion with the numerical conditions at upper bounds

`completion'` is `completion` with the conditions `hexcl₁₂₃` stated at upper bounds `T ≥ t`,
`R ≥ r`, `O ≥ |oldLab|`, `D ≥ Dold` (the load bounds are monotone in all of them).
-/

@[expose] public section

namespace KeevashRAC

open Finset Keevash Keevash.Octa Keevash.Completion

namespace Comp

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]

theorem bet1_mono {t T Dt : ℕ} (h : t ≤ T) {N : ℝ} (hN : 0 < N) : bet1 F t Dt N ≤ bet1 F T Dt N := by
  unfold bet1
  have he := exp_one_sub_one_nonneg
  have hT : (t : ℝ) ≤ T := by exact_mod_cast h
  gcongr

theorem bet2_mono {r R : ℕ} (h : r ≤ R) {N b b' : ℝ} (hN : 0 < N) (hb : b ≤ b') :
    bet2 F r N b ≤ bet2 F R N b' := by
  unfold bet2
  have he := exp_one_sub_one_nonneg
  have hR : (r : ℝ) ≤ R := by exact_mod_cast h
  gcongr

theorem bvS_monoD (T : ℕ) {N : ℝ} (hN : 0 < N) {D D' : ℕ} (h : D ≤ D') :
    bvS F T N D ≤ bvS F T N D' := by
  unfold bvS
  have he := exp_one_sub_one_nonneg
  have hD : (D : ℝ) ≤ D' := by exact_mod_cast h
  gcongr

theorem blS_monoD (T : ℕ) {N : ℝ} (hN : 0 < N) {D D' : ℕ} (h : D ≤ D') :
    blS F T N D ≤ blS F T N D' := by
  unfold blS
  have he := exp_one_sub_one_nonneg
  have hD : (D : ℝ) ≤ D' := by exact_mod_cast h
  gcongr

variable [NeZero n]

/-- **Completion, with the numerical conditions at upper bounds.** -/
theorem completion' {π : Fin n → F} (hπ : Function.Injective π) (hπ0 : ∀ x, π x ≠ 0)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {a : ℕ} {c : ℝ} (hOK : LinExtOK G π a c)
    (hF : Fintype.card F = 2 ^ a) (hc : 0 ≤ c) (hd0 : 0 ≤ Pseudorandom.Keevash.density G)
    (hd1 : Pseudorandom.Keevash.density G ≤ 1)
    {Φ : Finset (Fin n) → ℤ} {t r : ℕ} {tri : Fin t → Fin 3 → Fin n} {sg : Fin t → ℤ}
    {pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)} {L : SimpleGraph (Fin n)} [DecidableRel L.Adj]
    (hL : IsSignedListing Φ tri sg) (hP : IsPairing tri sg L pr)
    (hbd : ∀ u v : Fin n, u ≠ v → bd2 Φ {u, v} = if L.Adj u v then 1 else 0)
    {Dt D T R O : ℕ} (hdeg : ∀ x : Fin n, (univ.filter fun k : Fin t => ∃ j, tri k j = x).card ≤ Dt)
    (hDo : ∀ u, degCnt (oldLab tri π) u ≤ D) (ht : t ≤ T) (hr : r ≤ R)
    (hO : (oldLab tri π).card ≤ O)
    (hN1 : 0 < nc1 F n a c (Pseudorandom.Keevash.density G))
    (hN2 : 0 < nc2 F n a c (Pseudorandom.Keevash.density G))
    (hexcl1 : 36 * (2 * (36 * T) * Fintype.card F +
        (2 * bet1 F T Dt (nc1 F n a c (Pseudorandom.Keevash.density G)) +
          2 * bet1 F T Dt (nc1 F n a c (Pseudorandom.Keevash.density G))) *
          (Fintype.card F : ℝ) ^ 2) +
      9 * (2 * O * Fintype.card F + (2 * 0 + 2 * D) * (Fintype.card F : ℝ) ^ 2) ≤
      nc1 F n a c (Pseudorandom.Keevash.density G) / 2)
    (hexcl2 : 30 * (2 * ((36 * T : ℝ) + 30 * R) +
        (2 * (⌊bet1 F T Dt (nc1 F n a c (Pseudorandom.Keevash.density G))⌋₊ +
            bet2 F R (nc2 F n a c (Pseudorandom.Keevash.density G))
              (bet1 F T Dt (nc1 F n a c (Pseudorandom.Keevash.density G)))) +
          2 * (⌊bet1 F T Dt (nc1 F n a c (Pseudorandom.Keevash.density G))⌋₊ +
            bet2 F R (nc2 F n a c (Pseudorandom.Keevash.density G))
              (bet1 F T Dt (nc1 F n a c (Pseudorandom.Keevash.density G))))) *
          Fintype.card F) +
      7 * (2 * O + (2 * 0 + 2 * D) * Fintype.card F) ≤
      nc2 F n a c (Pseudorandom.Keevash.density G) / 2)
    {Nc₃ : ℝ} (hN3 : 0 < Nc₃)
    (hc41 : ∀ z, IsOctahedral G π z → Nc₃ ≤ shuffleCount (templateGraph G π) π z)
    (hexcl3 : 180 * (2 * ((36 * T + 30 * R : ℕ) + 180 * (8 * (T + R) : ℕ)) +
        (2 * (⌊b12 F T R Dt n a c (Pseudorandom.Keevash.density G)⌋₊ +
            blS F (8 * (T + R)) Nc₃ ⌊b12 F T R Dt n a c (Pseudorandom.Keevash.density G)⌋₊) +
          2 * (⌊b12 F T R Dt n a c (Pseudorandom.Keevash.density G)⌋₊ +
            bvS F (8 * (T + R)) Nc₃ ⌊b12 F T R Dt n a c (Pseudorandom.Keevash.density G)⌋₊)) *
          Fintype.card F) ≤ Nc₃ / 2) :
    ∃ M₁ M₂ M₃ M₄ : Finset (Finset (Fin n)),
      (∀ u v : Fin n, u ≠ v → cover M₁ {u, v} = (if L.Adj u v then 1 else 0) + cover M₂ {u, v}) ∧
      (∀ u v : Fin n, u ≠ v → cover M₁ {u, v} ≤ 1) ∧
      (∀ T' ∈ M₁, T' ∈ (templateGraph G π ⊔ L).cliqueFinset 3) ∧
      (∀ T' ∈ M₂, T' ∈ (templateGraph G π).cliqueFinset 3) ∧
      (∀ u v : Fin n, u ≠ v → cover M₃ {u, v} = cover M₄ {u, v}) ∧
      (∀ T' ∈ M₃, T' ∈ (templateGraph G π).cliqueFinset 3 ∧ ∑ v ∈ T', π v = 0) ∧
      (∀ T' ∈ M₄, T' ∈ (templateGraph G π).cliqueFinset 3) ∧ M₂ ⊆ M₄ := by
  set d := Pseudorandom.Keevash.density G
  set N1 := nc1 F n a c d
  set N2 := nc2 F n a c d
  have hF0 : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
  have htR : (t : ℝ) ≤ T := by exact_mod_cast ht
  have hrR : (r : ℝ) ≤ R := by exact_mod_cast hr
  have hOR : ((oldLab tri π).card : ℝ) ≤ O := by exact_mod_cast hO
  have hb1 := bet1_mono (F := F) (Dt := Dt) ht hN1
  have hb2 := bet2_mono (F := F) hr hN2 hb1
  have hfl1 : (⌊bet1 F t Dt N1⌋₊ : ℝ) ≤ ⌊bet1 F T Dt N1⌋₊ := by exact_mod_cast Nat.floor_mono hb1
  have hb12 : b12 F t r Dt n a c d ≤ b12 F T R Dt n a c d := by
    unfold b12; exact add_le_add hb1 hb2
  have hfl12 : ⌊b12 F t r Dt n a c d⌋₊ ≤ ⌊b12 F T R Dt n a c d⌋₊ := Nat.floor_mono hb12
  have hfl12' : (⌊b12 F t r Dt n a c d⌋₊ : ℝ) ≤ ⌊b12 F T R Dt n a c d⌋₊ := by exact_mod_cast hfl12
  have h8 : 8 * (t + r) ≤ 8 * (T + R) := by omega
  have hbl : blS F (8 * (t + r)) Nc₃ ⌊b12 F t r Dt n a c d⌋₊ ≤
      blS F (8 * (T + R)) Nc₃ ⌊b12 F T R Dt n a c d⌋₊ :=
    (blS_mono h8 hN3 _).trans (blS_monoD _ hN3 hfl12)
  have hbv : bvS F (8 * (t + r)) Nc₃ ⌊b12 F t r Dt n a c d⌋₊ ≤
      bvS F (8 * (T + R)) Nc₃ ⌊b12 F T R Dt n a c d⌋₊ :=
    (bvS_mono h8 hN3 _).trans (bvS_monoD _ hN3 hfl12)
  have h36 : ((36 * t + 30 * r : ℕ) : ℝ) ≤ ((36 * T + 30 * R : ℕ) : ℝ) := by
    exact_mod_cast (show 36 * t + 30 * r ≤ 36 * T + 30 * R by omega)
  have h8' : ((8 * (t + r) : ℕ) : ℝ) ≤ ((8 * (T + R) : ℕ) : ℝ) := by exact_mod_cast h8
  refine completion hπ hπ0 hOK hF hc hd0 hd1 hL hP hbd hdeg hDo hN1 hN2 ?_ ?_ hN3 hc41 ?_
  · refine le_trans ?_ hexcl1
    gcongr
  · refine le_trans ?_ hexcl2
    gcongr
  · refine le_trans ?_ hexcl3
    gcongr

end Comp

end KeevashRAC
