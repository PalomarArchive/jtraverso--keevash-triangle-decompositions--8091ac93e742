/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.CompWrap
public import KeevashRAC.ListingBounds
public import KeevashRAC.HoleInput
public import KeevashRAC.TypDiff

/-!
# The deterministic core of Theorem 2.1

`master`: for a template `π` satisfying the conclusions of Lemmas 2.4, 4.1 and 4.2 and explicit
numerical conditions on the parameters, a tridivisible graph `G` has a triangle decomposition.
The proof runs Strategy 2.2: Nibble on `G \ G*` (`TypDiff`), Cover (`cover_stage`), Lemma 3.1 for
the spill (`exists_phi_uniform`), Hole (`hole_step`), Completion (`completion'`) for
`Φ = M^c + M^i − M^o`, and the final assembly.
-/

@[expose] public section

namespace KeevashRAC

open Finset Keevash Keevash.Octa Keevash.Completion TriGlue

namespace Master

variable {n : ℕ}

theorem isTypical_mono {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {b b' : ℝ}
    (h : Pseudorandom.Keevash.IsTypical G b) (hb : b ≤ b') : Pseudorandom.Keevash.IsTypical G b' := by
  have hd : 0 ≤ Pseudorandom.Keevash.density G := by
    unfold Pseudorandom.Keevash.density; positivity
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  refine ⟨fun v => (h.1 v).trans ?_, fun u v huv => (h.2 u v huv).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hb (by positivity)
  · exact mul_le_mul_of_nonneg_right hb (by positivity)

theorem clique_mono {Y G : SimpleGraph (Fin n)} [DecidableRel Y.Adj] [DecidableRel G.Adj]
    (hY : Y ≤ G) {T : Finset (Fin n)} (hT : T ∈ Y.cliqueFinset 3) : T ∈ G.cliqueFinset 3 := by
  have := SimpleGraph.mem_cliqueFinset_iff.1 hT
  exact SimpleGraph.mem_cliqueFinset_iff.2 ⟨fun x hx y hy hxy => hY (this.1 hx hy hxy), this.card_eq⟩

theorem card_oldEdges_le {t : ℕ} (tri : Fin t → Fin 3 → Fin n) : (oldEdges tri).card ≤ 3 * t := by
  classical
  have hsub : oldEdges tri ⊆ (univ : Finset (Fin t)).biUnion fun k =>
      ({s(tri k 0, tri k 1), s(tri k 0, tri k 2), s(tri k 1, tri k 2)} : Finset (Sym2 (Fin n))) := by
    intro e he
    obtain ⟨hnd, k, hk⟩ := (mem_filter.1 he).2
    refine mem_biUnion.2 ⟨k, mem_univ _, ?_⟩
    induction e using Sym2.ind with
    | h a b =>
      have ha := hk a (Sym2.mem_mk_left _ _)
      have hb := hk b (Sym2.mem_mk_right _ _)
      have hab : a ≠ b := fun h => hnd (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
      simp only [triSet, mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact absurd rfl hab | simp [Sym2.eq_swap]
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ k : Fin t, ({s(tri k 0, tri k 1), s(tri k 0, tri k 2), s(tri k 1, tri k 2)} :
        Finset (Sym2 (Fin n))).card ≤ ∑ _k : Fin t, 3 := sum_le_sum fun k _ => card_le_three
    _ = 3 * t := by simp [mul_comm]

set_option maxHeartbeats 1600000 in
/-- **The deterministic core of Theorem 2.1.** -/
theorem master : ∃ b₀ : ℝ, 0 < b₀ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (F : Type*) [Fintype F] [DecidableEq F] [AddCommGroup F] [Module (ZMod 2) F] (a : ℕ),
      Fintype.card F = 2 ^ a →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (π : Fin n → F),
      Function.Injective π → (∀ x, π x ≠ 0) → Tridivisible (gInd G) →
    ∀ (c b c₂ γ Nc₃ : ℝ),
      Pseudorandom.Keevash.IsPairTypical G (templateGraph G π) (6 * c) 16 →
      |Pseudorandom.Keevash.density (templateGraph G π) - γ * Pseudorandom.Keevash.density G ^ 3| ≤
        3 * c * (γ * Pseudorandom.Keevash.density G ^ 3) → 1 / 4 < γ →
      LinExtOK G π a c → 0 < Nc₃ →
      (∀ z, IsOctahedral G π z → Nc₃ ≤ shuffleCount (templateGraph G π) π z) →
      0 ≤ c → c ≤ 1 / 200 →
      Pseudorandom.Keevash.density (templateGraph G π) ≤ 51 / 100 * Pseudorandom.Keevash.density G →
      120 * c ≤ b → (n : ℝ) ^ (-(1 / 1000 : ℝ)) < b → b < b₀ →
      b < Pseudorandom.Keevash.density G - Pseudorandom.Keevash.density (templateGraph G π) →
      b ^ (1 / 4 : ℝ) ≤ Pseudorandom.Keevash.density G ^ 12 / 10 ^ 4 →
      c₂ = 10 ^ 2 * b ^ (1 / 4 : ℝ) / Pseudorandom.Keevash.density G ^ 6 →
      (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ c₂ → c₂ ≤ Pseudorandom.Keevash.density G ^ 54 / 10 ^ 18 →
      (let c₃ := 10 ^ 20 * c₂ / Pseudorandom.Keevash.density G ^ 50
       let Dt := ⌊(b ^ (1 / 4 : ℝ) + c₂ + c₃) * n⌋₊
       let T := n * Dt
       0 < Comp.nc1 F n a c (Pseudorandom.Keevash.density G) ∧
       0 < Comp.nc2 F n a c (Pseudorandom.Keevash.density G) ∧
       36 * (2 * (36 * T) * Fintype.card F +
          (2 * Comp.bet1 F T Dt (Comp.nc1 F n a c (Pseudorandom.Keevash.density G)) +
            2 * Comp.bet1 F T Dt (Comp.nc1 F n a c (Pseudorandom.Keevash.density G))) *
            (Fintype.card F : ℝ) ^ 2) +
        9 * (2 * (3 * T : ℕ) * Fintype.card F + (2 * 0 + 2 * (2 * Dt : ℕ)) *
          (Fintype.card F : ℝ) ^ 2) ≤
        Comp.nc1 F n a c (Pseudorandom.Keevash.density G) / 2 ∧
       30 * (2 * ((36 * T : ℝ) + 30 * (3 * T : ℕ)) +
          (2 * (⌊Comp.bet1 F T Dt (Comp.nc1 F n a c (Pseudorandom.Keevash.density G))⌋₊ +
              Comp.bet2 F (3 * T) (Comp.nc2 F n a c (Pseudorandom.Keevash.density G))
                (Comp.bet1 F T Dt (Comp.nc1 F n a c (Pseudorandom.Keevash.density G)))) +
            2 * (⌊Comp.bet1 F T Dt (Comp.nc1 F n a c (Pseudorandom.Keevash.density G))⌋₊ +
              Comp.bet2 F (3 * T) (Comp.nc2 F n a c (Pseudorandom.Keevash.density G))
                (Comp.bet1 F T Dt (Comp.nc1 F n a c (Pseudorandom.Keevash.density G))))) *
            Fintype.card F) +
        7 * (2 * (3 * T : ℕ) + (2 * 0 + 2 * (2 * Dt : ℕ)) * Fintype.card F) ≤
        Comp.nc2 F n a c (Pseudorandom.Keevash.density G) / 2 ∧
       180 * (2 * ((36 * T + 30 * (3 * T) : ℕ) + 180 * (8 * (T + 3 * T) : ℕ)) +
          (2 * (⌊Comp.b12 F T (3 * T) Dt n a c (Pseudorandom.Keevash.density G)⌋₊ +
              Comp.blS F (8 * (T + 3 * T)) Nc₃
                ⌊Comp.b12 F T (3 * T) Dt n a c (Pseudorandom.Keevash.density G)⌋₊) +
            2 * (⌊Comp.b12 F T (3 * T) Dt n a c (Pseudorandom.Keevash.density G)⌋₊ +
              Comp.bvS F (8 * (T + 3 * T)) Nc₃
                ⌊Comp.b12 F T (3 * T) Dt n a c (Pseudorandom.Keevash.density G)⌋₊)) *
            Fintype.card F) ≤ Nc₃ / 2) →
      ∃ D : Finset (Finset (Fin n)), (∀ T' ∈ D, T' ∈ G.cliqueFinset 3) ∧
        ∀ u v : Fin n, u ≠ v → cover D {u, v} = if G.Adj u v then 1 else 0 := by
  obtain ⟨b₀, hb₀, n₁, hnib⟩ := Keevash.theorem_2_7
  obtain ⟨n₂, hcov⟩ := CoverGlue.cover_stage (a := 1 / 2) (by norm_num)
  obtain ⟨n₃, hphi⟩ := Hole.exists_phi_uniform
  obtain ⟨n₄, hhole⟩ := Keevash.hole_step (a := 1 / 2) (by norm_num)
  refine ⟨b₀, hb₀, max (max (n₁ + 1) n₂) (max n₃ (max n₄ 1)), fun n hn F _ _ _ _ a hF G _ π hπ hπ0
    hG c b c₂ γ Nc₃ hty hdens hγ hOK hN3 hc41 hc0 hc hdd hb120 hbn hbb₀ hbd hc₁ hc₂def hc₂n hc₂d
    hnum => ?_⟩
  classical
  have hn1 : n₁ < n := by have := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn; omega
  have hn2 : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : n₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : n₄ ≤ n := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn0 : 1 ≤ n := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨hN1, hN2, hex1, hex2, hex3⟩ := hnum
  set Gs := templateGraph G π with hGsdef
  have hGs : Gs ≤ G := fun _ _ h => h.1
  have hd0 : 0 ≤ Pseudorandom.Keevash.density G := by
    unfold Pseudorandom.Keevash.density; positivity
  have hd1 : Pseudorandom.Keevash.density G ≤ 1 := CoverStep.density_le_one G
  have hds0 : 0 ≤ Pseudorandom.Keevash.density Gs := by
    unfold Pseudorandom.Keevash.density; positivity
  -- Nibble on `G \ G*`
  have htyp : Pseudorandom.Keevash.IsTypical (G \ Gs) b :=
    isTypical_mono (TypDiff.isTypical_sdiff G Gs hGs hc0
      (fun S Ss hS hcard => hty S Ss hS (by omega)) hds0 hdd) hb120
  have hbdens : b < Pseudorandom.Keevash.density (G \ Gs) := by
    rw [TypDiff.density_sdiff G Gs hGs]; exact hbd
  obtain ⟨N, hN, hNdisj, hLb⟩ := hnib n hn1 b hbn hbb₀ (G \ Gs) htyp hbdens
  set L := Pseudorandom.Keevash.leave (G \ Gs) N with hLdef
  have hLG : ∀ u v, L.Adj u v → G.Adj u v ∧ ¬ Gs.Adj u v := fun u v h => h.1
  -- Cover
  obtain ⟨Mc, hMcG, hMc, hSGs, hSb⟩ := hcov n hn2 G Gs L c (b ^ (1 / 4 : ℝ)) c₂ γ hGs (fun x y h => (hLG x y h).1)
    (fun S Ss hS hcard => hty S Ss hS (hcard.trans (by norm_num))) hdens hγ (fun x y h => (hLG x y h).2) hLb (by linarith) hc₁ hc₂def
    (by rw [show -(1 / 2 : ℝ) = -(1 / 2) by norm_num]; exact hc₂n)
  set S := CoverStep.coveredPart Gs Mc with hSdef
  -- the covers of `N` and of the template
  have hNc : ∀ u v : Fin n, u ≠ v →
      cover N {u, v} = if (G.Adj u v ∧ ¬ Gs.Adj u v) ∧ ¬ L.Adj u v then 1 else 0 := by
    intro u v huv
    rw [Final.cover_nibble (G \ Gs) N hN hNdisj huv]
    by_cases h : (G.Adj u v ∧ ¬ Gs.Adj u v) ∧ ¬ L.Adj u v
    · rw [if_pos h, if_pos (show (G \ Gs).Adj u v ∧
        ¬ (Pseudorandom.Keevash.leave (G \ Gs) N).Adj u v from h)]
    · rw [if_neg h, if_neg (show ¬ ((G \ Gs).Adj u v ∧
        ¬ (Pseudorandom.Keevash.leave (G \ Gs) N).Adj u v) from h)]
  have hTc : ∀ u v : Fin n, u ≠ v →
      cover (templateTriangles G π) {u, v} = if Gs.Adj u v then 1 else 0 :=
    fun u v huv => Final.cover_template G hπ huv
  have hT3 : ∀ T ∈ templateTriangles G π, T.card = 3 := by
    intro T hT
    unfold templateTriangles at hT
    exact (SimpleGraph.mem_cliqueFinset_iff.1 (mem_filter.1 hT).1).card_eq
  -- the spill is tridivisible
  have hStri : Tridivisible (gInd S) := tridivisible_spill G Gs L S hGs hSGs hLG N Mc
    (templateTriangles G π) (fun T hT => (SimpleGraph.mem_cliqueFinset_iff.1 (hN T hT)).card_eq)
    (fun T hT => (SimpleGraph.mem_cliqueFinset_iff.1 (hMcG T hT)).card_eq) hT3 hNc hMc hTc hG
  -- Lemma 3.1 for the spill
  obtain ⟨ΦS, hΦS3, hΦSbd, hΦSpos⟩ := hphi n hn3 c₂ hc₂n (gInd S) hStri (isBoundedZ_gInd S hSb)
  -- Hole
  obtain ⟨Mo, Mi, hMo, hMi, hMo1, hMi1, hMoi, hMob⟩ := hhole n hn4 G Gs S ΦS c c₂ γ hty hdens hγ
    (by linarith) hSGs hSb hΦS3
    (fun u v huv => by rw [hΦSbd {u, v} (card_pair huv), gInd_pair S huv])
    (isMultiBounded_of_isBoundedZ (fun e => Hole.bd2_nonneg (fun t => le_max_right _ _) e) hΦSpos)
    hc₂d (by rw [show -(1 / 2 : ℝ) = -(1 / 2) by norm_num]; exact hc₂n)
  -- the signed family, its listing and pairing
  have h3all : ∀ T ∈ Mc ∪ Mi ∪ Mo, T.card = 3 := by
    intro T hT
    simp only [mem_union] at hT
    rcases hT with (h | h) | h
    · exact (SimpleGraph.mem_cliqueFinset_iff.1 (hMcG T h)).card_eq
    · exact (SimpleGraph.mem_cliqueFinset_iff.1 (hMi T h)).card_eq
    · exact (SimpleGraph.mem_cliqueFinset_iff.1 (hMo T h)).card_eq
  have hLS : ∀ u v, L.Adj u v → ¬ S.Adj u v := fun u v h hs => (hLG u v h).2 (hSGs hs)
  have hΦbd : ∀ u v : Fin n, u ≠ v → bd2 (ListB.phiC Mc Mi Mo) {u, v} = if L.Adj u v then 1 else 0 :=
    fun u v huv => ListB.bd2_phiC L S Mc Mi Mo h3all hLS hMc hMoi huv
  obtain ⟨t, tri, sg, hL⟩ := exists_listing (ListB.phiC Mc Mi Mo) (ListB.phiC_support Mc Mi Mo h3all)
  obtain ⟨r, pr, hP⟩ := exists_pairing hL hΦbd
  -- bounds for the listing
  have hmb := ListB.multiBounded_phiC L S Mc Mi Mo h3all hMc hMoi hMo1 hLb hSb hMob
  obtain ⟨Dt, hDt⟩ : ∃ Dt : ℕ,
      Dt = ⌊(b ^ (1 / 4 : ℝ) + c₂ + 10 ^ 20 * c₂ / Pseudorandom.Keevash.density G ^ 50) * n⌋₊ :=
    ⟨_, rfl⟩
  rw [← hDt] at hex1 hex2 hex3
  have hdeg : ∀ x, listDeg tri x ≤ Dt := fun x => hDt ▸
    Nat.le_floor (listDeg_lt hL hΦbd hmb x).le
  have ht : t ≤ n * Dt := by
    have h3t := three_mul_card_eq hL.inj
    have : ∑ v, listDeg tri v ≤ ∑ _v : Fin n, Dt := sum_le_sum fun v _ => hdeg v
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  have hr : r ≤ 3 * (n * Dt) := (ListB.r_le sg hP).trans (by omega)
  have hO : (Comp.oldLab tri π).card ≤ 3 * (n * Dt) :=
    card_image_le.trans ((card_oldEdges_le tri).trans (by omega))
  -- Completion
  obtain ⟨M₁, M₂, M₃, M₄, h1, -, h1G, -, h34, h3T, h4G, h24⟩ :=
    Comp.completion' hπ hπ0 hOK hF hc0 hd0 hd1 hL hP hΦbd
      (fun x => (ListB.filter_eq_listDeg x).le.trans (hdeg x))
      (ListB.degCnt_oldLab_le hπ hdeg) ht hr hO hN1 hN2 hex1 hex2 hN3 hc41 hex3
  -- the final assembly
  have hM3T : M₃ ⊆ templateTriangles G π := by
    intro T hT
    obtain ⟨hcl, hsum⟩ := h3T T hT
    unfold templateTriangles
    have hcl' := SimpleGraph.mem_cliqueFinset_iff.1 hcl
    refine mem_filter.2 ⟨SimpleGraph.mem_cliqueFinset_iff.2 ?_, hcl'.card_eq, hsum⟩
    exact ⟨fun x hx y hy hxy => hGs (hcl'.1 hx hy hxy), hcl'.card_eq⟩
  refine ⟨N ∪ M₁ ∪ (M₄ \ M₂) ∪ (templateTriangles G π \ M₃), fun T hT => ?_,
    Final.final_assembly G Gs L hGs hLG N (templateTriangles G π) M₁ M₂ M₃ M₄ hNc hTc h1 h34 hM3T h24⟩
  simp only [mem_union, mem_sdiff] at hT
  rcases hT with ((h | h) | ⟨h, -⟩) | ⟨h, -⟩
  · exact clique_mono (Y := G \ Gs) (fun _ _ h => h.1) (hN T h)
  · exact clique_mono (Y := Gs ⊔ L) (sup_le hGs (fun x y h => (hLG x y h).1)) (h1G T h)
  · exact clique_mono (Y := Gs) hGs (h4G T h)
  · unfold templateTriangles at h
    exact (mem_filter.1 h).1

end Master

end KeevashRAC
