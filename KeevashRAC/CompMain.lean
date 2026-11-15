/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.CompDet

/-!
# Completion (deterministic form)

Given the signed listing `Φ` (with `∂₂ Φ = L`) and the pairing of Phase II, a template satisfying
the conclusion of Lemma 4.2 (`LinExtOK`) and of Lemma 4.1 (shuffle counts at least `Nc₃`), and
explicit numerical conditions (`hexcl₁`, `hexcl₂`, `hexcl₃`: at most half of the candidates of
each step are excluded), there are families `M₁, M₂, M₃, M₄` with the properties required by
Strategy 2.2: `cover M₁ = L + cover M₂`, `cover M₃ = cover M₄`, `M₃` consists of template
triangles of `G*`, `M₂ ⊆ M₄`, and all of them are triangles of `G* ⊔ L` (`completion`).

The proof runs Phase I and Phase II (deterministic greedy, `phaseI_run`, `phaseII_run`, candidate
counts from Lemma 4.2, expected hits from `PhaseMu`), applies `comp_out`, and then the shuffle
stage (`completion_shuffles`), with the octahedra bounded by the loads of the two runs.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset Keevash Keevash.Octa Keevash.Completion

namespace Comp

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]

/-- The candidate count of Phase I (Lemma 4.2). -/
noncomputable def nc1 (F : Type*) [Fintype F] (n a : ℕ) (c d : ℝ) : ℝ :=
  (1 - 40 * c) * (d ^ 36 * ((n : ℝ) / 2 ^ a) ^ 12 * (Fintype.card F : ℝ) ^ 3) -
    19 * (Fintype.card F : ℝ) ^ 2

/-- The candidate count of Phase II (Lemma 4.2). -/
noncomputable def nc2 (F : Type*) [Fintype F] (n a : ℕ) (c d : ℝ) : ℝ :=
  (1 - 40 * c) * (d ^ 30 * ((n : ℝ) / 2 ^ a) ^ 9 * (Fintype.card F : ℝ) ^ 2) -
    3 * (Fintype.card F : ℝ)

/-- The load bound of Phase I. -/
noncomputable def bet1 (F : Type*) [Fintype F] (t Dt : ℕ) (N : ℝ) : ℝ :=
  36 * Real.log (Fintype.card (TestW F)) + (Real.exp 1 - 1) *
    (144 / N * (t * (Fintype.card F : ℝ) ^ 2 + (Fintype.card F : ℝ) ^ 3 * Dt))

/-- The load bound of Phase II. -/
noncomputable def bet2 (F : Type*) [Fintype F] (r : ℕ) (N b : ℝ) : ℝ :=
  36 * Real.log (Fintype.card (TestW F)) + (Real.exp 1 - 1) *
    (120 / N * (r * (Fintype.card F : ℝ) + (Fintype.card F : ℝ) ^ 2 * (6 * b)))

/-- The total load bound of the two phases. -/
noncomputable def b12 (F : Type*) [Fintype F] (t r Dt n a : ℕ) (c d : ℝ) : ℝ :=
  bet1 F t Dt (nc1 F n a c d) + bet2 F r (nc2 F n a c d) (bet1 F t Dt (nc1 F n a c d))

theorem log_card_nonneg (α : Type*) [Fintype α] [Nonempty α] : 0 ≤ Real.log (Fintype.card α) :=
  Real.log_nonneg (by exact_mod_cast Fintype.card_pos)

theorem exp_one_sub_one_nonneg : 0 ≤ Real.exp 1 - 1 := by
  have := Real.add_one_le_exp (1 : ℝ); linarith

theorem bvS_mono {T T' : ℕ} (h : T ≤ T') {N : ℝ} (hN : 0 < N) (D : ℕ) :
    bvS F T N D ≤ bvS F T' N D := by
  unfold bvS
  have he := exp_one_sub_one_nonneg
  have hT : (T : ℝ) ≤ T' := by exact_mod_cast h
  have hF : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
  have h1 : 2 / N * (360 * Fintype.card F * T + 360 * (Fintype.card F : ℝ) ^ 2 * D) ≤
      2 / N * (360 * Fintype.card F * T' + 360 * (Fintype.card F : ℝ) ^ 2 * D) := by
    gcongr
  have := mul_le_mul_of_nonneg_left h1 he
  linarith

theorem blS_mono {T T' : ℕ} (h : T ≤ T') {N : ℝ} (hN : 0 < N) (D : ℕ) :
    blS F T N D ≤ blS F T' N D := by
  unfold blS
  have he := exp_one_sub_one_nonneg
  have hT : (T : ℝ) ≤ T' := by exact_mod_cast h
  have hF : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
  have h1 : 2 / N * (180 * Fintype.card F * T + 180 * (Fintype.card F : ℝ) ^ 2 * D) ≤
      2 / N * (180 * Fintype.card F * T' + 180 * (Fintype.card F : ℝ) ^ 2 * D) := by
    gcongr
  have := mul_le_mul_of_nonneg_left h1 he
  linarith

variable [NeZero n]

/-- **Completion.** -/
theorem completion {π : Fin n → F} (hπ : Function.Injective π) (hπ0 : ∀ x, π x ≠ 0)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {a : ℕ} {c : ℝ} (hOK : LinExtOK G π a c)
    (hF : Fintype.card F = 2 ^ a) (hc : 0 ≤ c) (hd0 : 0 ≤ Pseudorandom.Keevash.density G)
    (hd1 : Pseudorandom.Keevash.density G ≤ 1)
    {Φ : Finset (Fin n) → ℤ} {t r : ℕ} {tri : Fin t → Fin 3 → Fin n} {sg : Fin t → ℤ}
    {pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)} {L : SimpleGraph (Fin n)} [DecidableRel L.Adj]
    (hL : IsSignedListing Φ tri sg) (hP : IsPairing tri sg L pr)
    (hbd : ∀ u v : Fin n, u ≠ v → bd2 Φ {u, v} = if L.Adj u v then 1 else 0)
    {Dt Dold : ℕ} (hdeg : ∀ x : Fin n, (univ.filter fun k : Fin t => ∃ j, tri k j = x).card ≤ Dt)
    (hDo : ∀ u, degCnt (oldLab tri π) u ≤ Dold)
    (hN1 : 0 < nc1 F n a c (Pseudorandom.Keevash.density G))
    (hN2 : 0 < nc2 F n a c (Pseudorandom.Keevash.density G))
    (hexcl1 : 36 * (2 * (36 * t) * Fintype.card F +
        (2 * bet1 F t Dt (nc1 F n a c (Pseudorandom.Keevash.density G)) +
          2 * bet1 F t Dt (nc1 F n a c (Pseudorandom.Keevash.density G))) *
          (Fintype.card F : ℝ) ^ 2) +
      9 * (2 * (oldLab tri π).card * Fintype.card F + (2 * 0 + 2 * Dold) * (Fintype.card F : ℝ) ^ 2) ≤
      nc1 F n a c (Pseudorandom.Keevash.density G) / 2)
    (hexcl2 : 30 * (2 * ((36 * t : ℝ) + 30 * r) +
        (2 * (⌊bet1 F t Dt (nc1 F n a c (Pseudorandom.Keevash.density G))⌋₊ +
            bet2 F r (nc2 F n a c (Pseudorandom.Keevash.density G))
              (bet1 F t Dt (nc1 F n a c (Pseudorandom.Keevash.density G)))) +
          2 * (⌊bet1 F t Dt (nc1 F n a c (Pseudorandom.Keevash.density G))⌋₊ +
            bet2 F r (nc2 F n a c (Pseudorandom.Keevash.density G))
              (bet1 F t Dt (nc1 F n a c (Pseudorandom.Keevash.density G))))) *
          Fintype.card F) +
      7 * (2 * (oldLab tri π).card + (2 * 0 + 2 * Dold) * Fintype.card F) ≤
      nc2 F n a c (Pseudorandom.Keevash.density G) / 2)
    {Nc₃ : ℝ} (hN3 : 0 < Nc₃)
    (hc41 : ∀ z, IsOctahedral G π z → Nc₃ ≤ shuffleCount (templateGraph G π) π z)
    (hexcl3 : 180 * (2 * ((36 * t + 30 * r : ℕ) + 180 * (8 * (t + r) : ℕ)) +
        (2 * (⌊b12 F t r Dt n a c (Pseudorandom.Keevash.density G)⌋₊ +
            blS F (8 * (t + r)) Nc₃ ⌊b12 F t r Dt n a c (Pseudorandom.Keevash.density G)⌋₊) +
          2 * (⌊b12 F t r Dt n a c (Pseudorandom.Keevash.density G)⌋₊ +
            bvS F (8 * (t + r)) Nc₃ ⌊b12 F t r Dt n a c (Pseudorandom.Keevash.density G)⌋₊)) *
          Fintype.card F) ≤ Nc₃ / 2) :
    ∃ M₁ M₂ M₃ M₄ : Finset (Finset (Fin n)),
      (∀ u v : Fin n, u ≠ v → cover M₁ {u, v} = (if L.Adj u v then 1 else 0) + cover M₂ {u, v}) ∧
      (∀ u v : Fin n, u ≠ v → cover M₁ {u, v} ≤ 1) ∧
      (∀ T' ∈ M₁, T' ∈ (templateGraph G π ⊔ L).cliqueFinset 3) ∧
      (∀ T' ∈ M₂, T' ∈ (templateGraph G π).cliqueFinset 3) ∧
      (∀ u v : Fin n, u ≠ v → cover M₃ {u, v} = cover M₄ {u, v}) ∧
      (∀ T' ∈ M₃, T' ∈ (templateGraph G π).cliqueFinset 3 ∧ ∑ v ∈ T', π v = 0) ∧
      (∀ T' ∈ M₄, T' ∈ (templateGraph G π).cliqueFinset 3) ∧ M₂ ⊆ M₄ := by
  classical
  set Gs := templateGraph G π with hGsdef
  have hGs : Gs ≤ G := fun _ _ h => h.1
  set N1 := nc1 F n a c (Pseudorandom.Keevash.density G) with hN1def
  set N2 := nc2 F n a c (Pseudorandom.Keevash.density G) with hN2def
  set b1 := bet1 F t Dt N1 with hb1def
  set b2 := bet2 F r N2 b1 with hb2def
  have he := exp_one_sub_one_nonneg
  have hF0 : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
  have : Nonempty F := ⟨0⟩
  have hlog := log_card_nonneg (TestW F)
  have hb1 : 0 ≤ b1 := by
    rw [hb1def]; unfold bet1
    have : 0 ≤ 144 / N1 * (t * (Fintype.card F : ℝ) ^ 2 + (Fintype.card F : ℝ) ^ 3 * Dt) := by
      positivity
    nlinarith
  -- Phase I
  have hcount1 : ∀ k < t, ∀ h, N1 ≤ (candI π Gs tri sg pr (fun _ _ _ => True) k h).card := fun k hk h => by
    rw [hN1def]; unfold nc1
    exact card_candI_ge tri sg pr hπ hπ0 hOK hF hL.inj hP.injp hP.injn hc hd0 hd1 k hk h
  have hB1 : ∀ h w, 36 * Real.log (Fintype.card (TestW F)) +
      (Real.exp 1 - 1) * muTot (candI π Gs tri sg pr (fun _ _ _ => True)) (hitI π tri sg) t h w ≤
        (fun _ => b1) w := by
    intro h w
    have := muTot_I_le π Gs tri sg pr (fun _ _ _ => True) hN1 hcount1 h w (sum_indI_le π tri hπ hdeg w)
    have := mul_le_mul_of_nonneg_left this he
    show _ ≤ b1
    rw [hb1def]; unfold bet1
    linarith
  obtain ⟨h₁, hrun1, hload1⟩ := phaseI_run π Gs tri sg pr (fun _ _ _ => True) (oldLab tri π) hN1 (fun _ => b1)
    hcount1 hDo (fun _ => le_rfl) (fun _ => le_rfl) hexcl1 hB1
  have hl1 : ∀ w, load (hitI π tri sg) t h₁ w ≤ b1 := fun w => (hload1 w).trans (hB1 h₁ w)
  have hR1 : Run1 π Gs tri sg pr (oldLab tri π) h₁ := hrun1
  -- Phase II
  have hcount2 : ∀ i < r, ∀ h, N2 ≤ (candII π Gs tri pr (fun _ _ => True) h₁ i h).card := fun i hi h => by
    rw [hN2def]; unfold nc2
    exact card_candII_ge tri pr h₁ hπ hOK hF hc hd0 hd1 i hi
      (nd_pair hπ hπ0 hL hP hR1 ⟨i, hi⟩) (base_pair hGs hP hR1 ⟨i, hi⟩) h
  have hK : ∀ w, ∑ i : Fin r, indII π tri pr h₁ i w ≤ 6 * b1 := by
    intro w
    refine (sum_indII_le π tri sg pr h₁ hP w).trans ?_
    rcases w with u | s | v
    · have := hl1 (Sum.inl u); show 6 * _ ≤ _; linarith
    · have := hl1 (Sum.inl s); show 6 * _ ≤ _; linarith
    · show 6 * 0 ≤ _; linarith
  have hB2 : ∀ h w, 36 * Real.log (Fintype.card (TestW F)) +
      (Real.exp 1 - 1) * muTot (candII π Gs tri pr (fun _ _ => True) h₁) (hitII π tri pr h₁) r h w ≤
        (fun _ => b2) w := by
    intro h w
    have := muTot_II_le π Gs tri pr (fun _ _ => True) h₁ hN2 hcount2 h w (hK w)
    have := mul_le_mul_of_nonneg_left this he
    show _ ≤ b2
    rw [hb2def]; unfold bet2
    linarith
  have hDp : ∀ u, degCnt (preI π tri sg h₁) u ≤ ⌊b1⌋₊ := fun u => Nat.le_floor
    ((degCnt_prevI_le π tri sg t h₁ u).trans (hl1 (Sum.inl u)))
  have hLp : ∀ s, lineCnt (preI π tri sg h₁) s ≤ ⌊b1⌋₊ := fun s => Nat.le_floor
    ((lineCnt_prevI_le π tri sg t h₁ s).trans (hl1 (Sum.inr (Sum.inl s))))
  have hpre : ((preI π tri sg h₁).card : ℝ) ≤ 36 * t := by
    have : (preI π tri sg h₁).card ≤ 36 * t := card_prevI_le π tri sg t h₁
    exact_mod_cast this
  have hexcl2' : 30 * (2 * ((preI π tri sg h₁).card + 30 * r) + (2 * (⌊b1⌋₊ + b2) +
      2 * (⌊b1⌋₊ + b2)) * Fintype.card F) +
      7 * (2 * (oldLab tri π).card + (2 * 0 + 2 * Dold) * Fintype.card F) ≤ N2 / 2 := by
    linarith
  obtain ⟨h₂, hrun2, hload2⟩ := phaseII_run π Gs tri pr (fun _ _ => True) h₁ (oldLab tri π) (preI π tri sg h₁) hN2
    (fun _ => b2) (fun i hi => hcount2 i hi _) hDo hDp hLp (fun _ => le_rfl) (fun _ => le_rfl) hexcl2' hB2
  have hl2 : ∀ w, load (hitII π tri pr h₁) r h₂ w ≤ b2 := fun w => (hload2 w).trans (hB2 h₂ w)
  have hR : RunsOK Gs tri sg pr h₁ h₂ π := ⟨hrun1, hrun2⟩
  -- the output of the two phases
  obtain ⟨hcov, hc1, -, hpos, hneg, hnegm⟩ := comp_out hπ hR hL hP hbd
  set M₂ := negTri (psiOut tri pr π h₁ h₂ Φ sg)
  -- the shuffle stage
  have hDD : ∀ u, degCnt (Dall tri sg pr h₁ h₂ π) u ≤ ⌊b1 + b2⌋₊ := by
    intro u
    apply Nat.le_floor
    have h1 := degCnt_Dall_le (π := π) tri sg pr h₁ h₂ hP u
    have h2 := hl1 (Sum.inl u)
    have h3 := hl2 (Sum.inl u)
    linarith
  have hLD : ∀ l, lineCnt (Dall tri sg pr h₁ h₂ π) l ≤ ⌊b1 + b2⌋₊ := by
    intro l
    apply Nat.le_floor
    have h1 := lineCnt_Dall_le (π := π) tri sg pr h₁ h₂ hP l
    have h2 := hl1 (Sum.inr (Sum.inl l))
    have h3 := hl2 (Sum.inr (Sum.inl l))
    linarith
  have hM2 : M₂.card ≤ 8 * (t + r) := card_M2_le tri sg pr M₂ hnegm
  have hDc : (Dall tri sg pr h₁ h₂ π).card ≤ 36 * t + 30 * r := card_Dall_le tri sg pr h₁ h₂ hP
  have hexcl3' : 180 * (2 * ((Dall tri sg pr h₁ h₂ π).card + 180 * M₂.card) +
      (2 * (⌊b1 + b2⌋₊ + blS F M₂.card Nc₃ ⌊b1 + b2⌋₊) +
        2 * (⌊b1 + b2⌋₊ + bvS F M₂.card Nc₃ ⌊b1 + b2⌋₊)) * Fintype.card F) ≤ Nc₃ / 2 := by
    have h1 := blS_mono (F := F) hM2 hN3 ⌊b1 + b2⌋₊
    have h2 := bvS_mono (F := F) hM2 hN3 ⌊b1 + b2⌋₊
    have h3 : ((Dall tri sg pr h₁ h₂ π).card : ℝ) ≤ ((36 * t + 30 * r : ℕ) : ℝ) := by
      exact_mod_cast hDc
    have h4 : (M₂.card : ℝ) ≤ ((8 * (t + r) : ℕ) : ℝ) := by exact_mod_cast hM2
    have hb : b12 F t r Dt n a c (Pseudorandom.Keevash.density G) = b1 + b2 := rfl
    rw [hb] at hexcl3
    nlinarith
  obtain ⟨M₃, M₄, h34, -, h3t, h4t, h24⟩ := completion_shuffles tri sg pr h₁ h₂ hπ hR hL hP hGs
    M₂ hnegm hN3 (fun hκ ha0 => hc41 _ (isOctahedral_zOf tri sg pr h₁ h₂ hGs hπ hR hκ ha0)) hDD hLD
    hexcl3'
  exact ⟨posTri (psiOut tri pr π h₁ h₂ Φ sg), M₂, M₃, M₄, hcov, hc1, hpos, hneg, h34, h3t, h4t, h24⟩

end Comp

end KeevashRAC
