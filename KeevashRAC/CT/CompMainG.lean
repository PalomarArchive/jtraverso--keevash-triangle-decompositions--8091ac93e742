/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.CompWrap
public import KeevashRAC.CT.CompOctG

/-!
# The Completion step with good configurations

`completionG` is `completion` for a labelling satisfying only the good-extension form of Lemma 4.2
(`LinExtOKG`, with goodness parameter `c'`) and shuffle counts at octahedral triangles with good
octahedra (`IsOctahedralG`). The phases run with the filters `QIG`, `QIIG`; the extra exclusions of
Phase I (`96·4^15 η |F|^2`) are absorbed by doubling `c` in the candidate counts.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset Keevash Keevash.Octa Keevash.Completion KeevashRAC.CT
open Pseudorandom.Keevash (GoodSet)

namespace Comp

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]

variable [NeZero n]

set_option maxHeartbeats 1600000 in
/-- **Completion with good configurations.** -/
theorem completionG {π : Fin n → F} (hπ : Function.Injective π) (hπ0 : ∀ x, π x ≠ 0)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {a : ℕ} {c c' : ℝ} (hOK : LinExtOKG G c' π a c)
    (hpair : ∀ S : Finset (Fin n), S.card ≤ 2 → GoodSet G c' S) {η : ℝ} (hη : 0 ≤ η)
    (hbad : ∀ T : Finset (Fin n), GoodSet G c' T → T.card ≤ 15 →
      ((univ.filter fun x => ¬ GoodSet G c' (insert x T)).card : ℝ) ≤ η)
    (hηF : 96 * 4 ^ 15 * η * (Fintype.card F : ℝ) ^ 2 ≤
      40 * c * (Pseudorandom.Keevash.density G ^ 36 * ((n : ℝ) / 2 ^ a) ^ 12 *
        (Fintype.card F : ℝ) ^ 3))
    (hF : Fintype.card F = 2 ^ a) (hc : 0 ≤ c) (hd0 : 0 ≤ Pseudorandom.Keevash.density G)
    (hd1 : Pseudorandom.Keevash.density G ≤ 1)
    {Φ : Finset (Fin n) → ℤ} {t r : ℕ} {tri : Fin t → Fin 3 → Fin n} {sg : Fin t → ℤ}
    {pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)} {L : SimpleGraph (Fin n)} [DecidableRel L.Adj]
    (hL : IsSignedListing Φ tri sg) (hP : IsPairing tri sg L pr)
    (hbd : ∀ u v : Fin n, u ≠ v → bd2 Φ {u, v} = if L.Adj u v then 1 else 0)
    {Dt Dold : ℕ} (hdeg : ∀ x : Fin n, (univ.filter fun k : Fin t => ∃ j, tri k j = x).card ≤ Dt)
    (hDo : ∀ u, degCnt (oldLab tri π) u ≤ Dold)
    (hN1 : 0 < nc1 F n a (2 * c) (Pseudorandom.Keevash.density G))
    (hN2 : 0 < nc2 F n a (2 * c) (Pseudorandom.Keevash.density G))
    (hexcl1 : 36 * (2 * (36 * t) * Fintype.card F +
        (2 * bet1 F t Dt (nc1 F n a (2 * c) (Pseudorandom.Keevash.density G)) +
          2 * bet1 F t Dt (nc1 F n a (2 * c) (Pseudorandom.Keevash.density G))) *
          (Fintype.card F : ℝ) ^ 2) +
      9 * (2 * (oldLab tri π).card * Fintype.card F + (2 * 0 + 2 * Dold) * (Fintype.card F : ℝ) ^ 2) ≤
      nc1 F n a (2 * c) (Pseudorandom.Keevash.density G) / 2)
    (hexcl2 : 30 * (2 * ((36 * t : ℝ) + 30 * r) +
        (2 * (⌊bet1 F t Dt (nc1 F n a (2 * c) (Pseudorandom.Keevash.density G))⌋₊ +
            bet2 F r (nc2 F n a (2 * c) (Pseudorandom.Keevash.density G))
              (bet1 F t Dt (nc1 F n a (2 * c) (Pseudorandom.Keevash.density G)))) +
          2 * (⌊bet1 F t Dt (nc1 F n a (2 * c) (Pseudorandom.Keevash.density G))⌋₊ +
            bet2 F r (nc2 F n a (2 * c) (Pseudorandom.Keevash.density G))
              (bet1 F t Dt (nc1 F n a (2 * c) (Pseudorandom.Keevash.density G))))) *
          Fintype.card F) +
      7 * (2 * (oldLab tri π).card + (2 * 0 + 2 * Dold) * Fintype.card F) ≤
      nc2 F n a (2 * c) (Pseudorandom.Keevash.density G) / 2)
    {Nc₃ : ℝ} (hN3 : 0 < Nc₃)
    (hc41 : ∀ z, IsOctahedralG G c' π z → Nc₃ ≤ shuffleCount (templateGraph G π) π z)
    (hexcl3 : 180 * (2 * ((36 * t + 30 * r : ℕ) + 180 * (8 * (t + r) : ℕ)) +
        (2 * (⌊b12 F t r Dt n a (2 * c) (Pseudorandom.Keevash.density G)⌋₊ +
            blS F (8 * (t + r)) Nc₃ ⌊b12 F t r Dt n a (2 * c) (Pseudorandom.Keevash.density G)⌋₊) +
          2 * (⌊b12 F t r Dt n a (2 * c) (Pseudorandom.Keevash.density G)⌋₊ +
            bvS F (8 * (t + r)) Nc₃ ⌊b12 F t r Dt n a (2 * c) (Pseudorandom.Keevash.density G)⌋₊)) *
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
  set N1 := nc1 F n a (2 * c) (Pseudorandom.Keevash.density G) with hN1def
  set N2 := nc2 F n a (2 * c) (Pseudorandom.Keevash.density G) with hN2def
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
  have hcount1 : ∀ k < t, ∀ h, N1 ≤ (candI π Gs tri sg pr (QIG G c' π tri sg pr) k h).card := fun k hk h => by
    rw [hN1def]; unfold nc1
    have := card_candIG_ge tri sg pr hπ hπ0 hOK hpair hη hbad hF hL.inj hP.injp hP.injn hc hd0 hd1
      k hk h
    linarith
  have hB1 : ∀ h w, 36 * Real.log (Fintype.card (TestW F)) +
      (Real.exp 1 - 1) * muTot (candI π Gs tri sg pr (QIG G c' π tri sg pr)) (hitI π tri sg) t h w ≤
        (fun _ => b1) w := by
    intro h w
    have := muTot_I_le π Gs tri sg pr (QIG G c' π tri sg pr) hN1 hcount1 h w (sum_indI_le π tri hπ hdeg w)
    have := mul_le_mul_of_nonneg_left this he
    show _ ≤ b1
    rw [hb1def]; unfold bet1
    linarith
  obtain ⟨h₁, hrun1, hload1⟩ := phaseI_run π Gs tri sg pr (QIG G c' π tri sg pr) (oldLab tri π) hN1 (fun _ => b1)
    hcount1 hDo (fun _ => le_rfl) (fun _ => le_rfl) hexcl1 hB1
  have hl1 : ∀ w, load (hitI π tri sg) t h₁ w ≤ b1 := fun w => (hload1 w).trans (hB1 h₁ w)
  have hRG1 : RunG1 G c' Gs tri sg pr h₁ π := hrun1
  have hR1 : Run1 π Gs tri sg pr (oldLab tri π) h₁ := hRG1.run1'
  -- Phase II
  have hcount2 : ∀ i < r, ∀ h, N2 ≤ (candII π Gs tri pr (QIIG G c' π tri pr h₁) h₁ i h).card := fun i hi h => by
    rw [hN2def]; unfold nc2
    have := card_candIIG_ge tri pr h₁ hπ hOK hF hc hd0 hd1 i hi
      (nd_pair hπ hπ0 hL hP hR1 ⟨i, hi⟩) (hRG1.baseGood2 hπ hpair hGs hP ⟨i, hi⟩) h
    have hM : 0 ≤ c * (Pseudorandom.Keevash.density G ^ 30 * ((n : ℝ) / 2 ^ a) ^ 9 *
        (Fintype.card F : ℝ) ^ 2) :=
      mul_nonneg hc (mul_nonneg (mul_nonneg (pow_nonneg hd0 30) (by positivity)) (by positivity))
    linarith
  have hK : ∀ w, ∑ i : Fin r, indII π tri pr h₁ i w ≤ 6 * b1 := by
    intro w
    refine (sum_indII_le π tri sg pr h₁ hP w).trans ?_
    rcases w with u | s | v
    · have := hl1 (Sum.inl u); show 6 * _ ≤ _; linarith
    · have := hl1 (Sum.inl s); show 6 * _ ≤ _; linarith
    · show 6 * 0 ≤ _; linarith
  have hB2 : ∀ h w, 36 * Real.log (Fintype.card (TestW F)) +
      (Real.exp 1 - 1) * muTot (candII π Gs tri pr (QIIG G c' π tri pr h₁) h₁) (hitII π tri pr h₁) r h w ≤
        (fun _ => b2) w := by
    intro h w
    have := muTot_II_le π Gs tri pr (QIIG G c' π tri pr h₁) h₁ hN2 hcount2 h w (hK w)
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
  obtain ⟨h₂, hrun2, hload2⟩ := phaseII_run π Gs tri pr (QIIG G c' π tri pr h₁) h₁ (oldLab tri π) (preI π tri sg h₁) hN2
    (fun _ => b2) (fun i hi => hcount2 i hi _) hDo hDp hLp (fun _ => le_rfl) (fun _ => le_rfl) hexcl2' hB2
  have hl2 : ∀ w, load (hitII π tri pr h₁) r h₂ w ≤ b2 := fun w => (hload2 w).trans (hB2 h₂ w)
  have hRG : RunG G c' Gs tri sg pr h₁ h₂ π := ⟨hrun1, hrun2⟩
  have hR : RunsOK Gs tri sg pr h₁ h₂ π := hRG.runsOK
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
    have hb : b12 F t r Dt n a (2 * c) (Pseudorandom.Keevash.density G) = b1 + b2 := rfl
    rw [hb] at hexcl3
    nlinarith
  obtain ⟨M₃, M₄, h34, -, h3t, h4t, h24⟩ := completion_shuffles tri sg pr h₁ h₂ hπ hR hL hP hGs
    M₂ hnegm hN3 (fun hκ ha0 => hc41 _ (hRG.isOctahedralG_zOf hGs hπ hpair hP hκ ha0)) hDD hLD
    hexcl3'
  exact ⟨posTri (psiOut tri pr π h₁ h₂ Φ sg), M₂, M₃, M₄, hcov, hc1, hpos, hneg, h34, h3t, h4t, h24⟩

/-- **Completion with good configurations, with the numerical conditions at upper bounds.** -/
theorem completionG' {π : Fin n → F} (hπ : Function.Injective π) (hπ0 : ∀ x, π x ≠ 0)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {a : ℕ} {c c' : ℝ} (hOK : LinExtOKG G c' π a c)
    (hpair : ∀ S : Finset (Fin n), S.card ≤ 2 → GoodSet G c' S) {η : ℝ} (hη : 0 ≤ η)
    (hbad : ∀ T : Finset (Fin n), GoodSet G c' T → T.card ≤ 15 →
      ((univ.filter fun x => ¬ GoodSet G c' (insert x T)).card : ℝ) ≤ η)
    (hηF : 96 * 4 ^ 15 * η * (Fintype.card F : ℝ) ^ 2 ≤
      40 * c * (Pseudorandom.Keevash.density G ^ 36 * ((n : ℝ) / 2 ^ a) ^ 12 *
        (Fintype.card F : ℝ) ^ 3))
    (hF : Fintype.card F = 2 ^ a) (hc : 0 ≤ c) (hd0 : 0 ≤ Pseudorandom.Keevash.density G)
    (hd1 : Pseudorandom.Keevash.density G ≤ 1)
    {Φ : Finset (Fin n) → ℤ} {t r : ℕ} {tri : Fin t → Fin 3 → Fin n} {sg : Fin t → ℤ}
    {pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)} {L : SimpleGraph (Fin n)} [DecidableRel L.Adj]
    (hL : IsSignedListing Φ tri sg) (hP : IsPairing tri sg L pr)
    (hbd : ∀ u v : Fin n, u ≠ v → bd2 Φ {u, v} = if L.Adj u v then 1 else 0)
    {Dt D T R O : ℕ} (hdeg : ∀ x : Fin n, (univ.filter fun k : Fin t => ∃ j, tri k j = x).card ≤ Dt)
    (hDo : ∀ u, degCnt (oldLab tri π) u ≤ D) (ht : t ≤ T) (hr : r ≤ R)
    (hO : (oldLab tri π).card ≤ O)
    (hN1 : 0 < nc1 F n a (2 * c) (Pseudorandom.Keevash.density G))
    (hN2 : 0 < nc2 F n a (2 * c) (Pseudorandom.Keevash.density G))
    (hexcl1 : 36 * (2 * (36 * T) * Fintype.card F +
        (2 * bet1 F T Dt (nc1 F n a (2 * c) (Pseudorandom.Keevash.density G)) +
          2 * bet1 F T Dt (nc1 F n a (2 * c) (Pseudorandom.Keevash.density G))) *
          (Fintype.card F : ℝ) ^ 2) +
      9 * (2 * O * Fintype.card F + (2 * 0 + 2 * D) * (Fintype.card F : ℝ) ^ 2) ≤
      nc1 F n a (2 * c) (Pseudorandom.Keevash.density G) / 2)
    (hexcl2 : 30 * (2 * ((36 * T : ℝ) + 30 * R) +
        (2 * (⌊bet1 F T Dt (nc1 F n a (2 * c) (Pseudorandom.Keevash.density G))⌋₊ +
            bet2 F R (nc2 F n a (2 * c) (Pseudorandom.Keevash.density G))
              (bet1 F T Dt (nc1 F n a (2 * c) (Pseudorandom.Keevash.density G)))) +
          2 * (⌊bet1 F T Dt (nc1 F n a (2 * c) (Pseudorandom.Keevash.density G))⌋₊ +
            bet2 F R (nc2 F n a (2 * c) (Pseudorandom.Keevash.density G))
              (bet1 F T Dt (nc1 F n a (2 * c) (Pseudorandom.Keevash.density G))))) *
          Fintype.card F) +
      7 * (2 * O + (2 * 0 + 2 * D) * Fintype.card F) ≤
      nc2 F n a (2 * c) (Pseudorandom.Keevash.density G) / 2)
    {Nc₃ : ℝ} (hN3 : 0 < Nc₃)
    (hc41 : ∀ z, IsOctahedralG G c' π z → Nc₃ ≤ shuffleCount (templateGraph G π) π z)
    (hexcl3 : 180 * (2 * ((36 * T + 30 * R : ℕ) + 180 * (8 * (T + R) : ℕ)) +
        (2 * (⌊b12 F T R Dt n a (2 * c) (Pseudorandom.Keevash.density G)⌋₊ +
            blS F (8 * (T + R)) Nc₃ ⌊b12 F T R Dt n a (2 * c) (Pseudorandom.Keevash.density G)⌋₊) +
          2 * (⌊b12 F T R Dt n a (2 * c) (Pseudorandom.Keevash.density G)⌋₊ +
            bvS F (8 * (T + R)) Nc₃ ⌊b12 F T R Dt n a (2 * c) (Pseudorandom.Keevash.density G)⌋₊)) *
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
  set N1 := nc1 F n a (2 * c) d
  set N2 := nc2 F n a (2 * c) d
  have hF0 : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
  have htR : (t : ℝ) ≤ T := by exact_mod_cast ht
  have hrR : (r : ℝ) ≤ R := by exact_mod_cast hr
  have hOR : ((oldLab tri π).card : ℝ) ≤ O := by exact_mod_cast hO
  have hb1 := bet1_mono (F := F) (Dt := Dt) ht hN1
  have hb2 := bet2_mono (F := F) hr hN2 hb1
  have hfl1 : (⌊bet1 F t Dt N1⌋₊ : ℝ) ≤ ⌊bet1 F T Dt N1⌋₊ := by exact_mod_cast Nat.floor_mono hb1
  have hb12 : b12 F t r Dt n a (2 * c) d ≤ b12 F T R Dt n a (2 * c) d := by
    unfold b12; exact add_le_add hb1 hb2
  have hfl12 : ⌊b12 F t r Dt n a (2 * c) d⌋₊ ≤ ⌊b12 F T R Dt n a (2 * c) d⌋₊ := Nat.floor_mono hb12
  have hfl12' : (⌊b12 F t r Dt n a (2 * c) d⌋₊ : ℝ) ≤ ⌊b12 F T R Dt n a (2 * c) d⌋₊ := by exact_mod_cast hfl12
  have h8 : 8 * (t + r) ≤ 8 * (T + R) := by omega
  have hbl : blS F (8 * (t + r)) Nc₃ ⌊b12 F t r Dt n a (2 * c) d⌋₊ ≤
      blS F (8 * (T + R)) Nc₃ ⌊b12 F T R Dt n a (2 * c) d⌋₊ :=
    (blS_mono h8 hN3 _).trans (blS_monoD _ hN3 hfl12)
  have hbv : bvS F (8 * (t + r)) Nc₃ ⌊b12 F t r Dt n a (2 * c) d⌋₊ ≤
      bvS F (8 * (T + R)) Nc₃ ⌊b12 F T R Dt n a (2 * c) d⌋₊ :=
    (bvS_mono h8 hN3 _).trans (bvS_monoD _ hN3 hfl12)
  have h36 : ((36 * t + 30 * r : ℕ) : ℝ) ≤ ((36 * T + 30 * R : ℕ) : ℝ) := by
    exact_mod_cast (show 36 * t + 30 * r ≤ 36 * T + 30 * R by omega)
  have h8' : ((8 * (t + r) : ℕ) : ℝ) ≤ ((8 * (T + R) : ℕ) : ℝ) := by exact_mod_cast h8
  refine completionG hπ hπ0 hOK hpair hη hbad hηF hF hc hd0 hd1 hL hP hbd hdeg hDo hN1 hN2 ?_ ?_ hN3 hc41 ?_
  · refine le_trans ?_ hexcl1
    gcongr
  · refine le_trans ?_ hexcl2
    gcongr
  · refine le_trans ?_ hexcl3
    gcongr

end Comp

end KeevashRAC
