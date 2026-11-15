/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.PhaseICand
public import KeevashRAC.PhaseIIMult
public import KeevashRAC.CT.LinExtG
public import KeevashRAC.CT.OctaGood

/-!
# Completion, Phase I, with good configurations

The filter `QIG` of Phase I of the Completion step: the configuration is good relative to its base
`tri k` and, for every pair whose other shallow triangle was chosen before, the partner condition
`PartnerOK` of the Hole step (read off the earlier labels through the state `stOf`). From
`LinExtOKG`, at least `(1 - 40c) d^36 γ^12 |F|^3 - 19 |F|^2 - 96·4^15 η |F|^2` candidates survive
(`card_candIG_ge`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset Keevash Keevash.Completion Keevash.Octa KeevashRAC.CT Pseudorandom.Keevash

namespace Comp

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]

/-- A base embedding where every vertex has at most two base neighbours has a good base (pairs
are good). -/
theorem baseGood_of_le2 {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c' : ℝ} {π : Fin n → F}
    {κ : Type*} [Fintype κ] [DecidableEq κ] {H : SimpleGraph κ} [DecidableRel H.Adj]
    {cst : κ → F} {B : Finset κ}
    (hpair : ∀ S : Finset (Fin n), S.card ≤ 2 → GoodSet G c' S) (hE : BaseEmbedded G π H cst B)
    (h2 : ∀ v, (B.filter fun u => H.Adj u v).card ≤ 2) : BaseGood G c' π H cst B := by
  obtain ⟨φ₀, h1, h2'⟩ := hE
  exact ⟨φ₀, h1, h2', fun v _ => hpair _ (card_image_le.trans (h2 v))⟩

theorem shapeIP_bnbr : ∀ v : Fin 15, (({0, 1, 2} : Finset (Fin 15)).filter fun u =>
    (u, v) ∈ shapeIP.hE ∨ (v, u) ∈ shapeIP.hE).card ≤ 2 := by decide +kernel
theorem shapeIN_bnbr : ∀ v : Fin 15, (({0, 1, 2} : Finset (Fin 15)).filter fun u =>
    (u, v) ∈ shapeIN.hE ∨ (v, u) ∈ shapeIN.hE).card ≤ 2 := by decide +kernel

/-- Every vertex of a Phase I shape has at most two base neighbours. -/
theorem shI_bnbr (s : ℤ) (v : Fin 15) :
    ((baseSet (shI s).vs).filter fun u => (shI s).H.Adj u v).card ≤ 2 := by
  rw [shI_base]
  have key : ∀ σ : CShape 3 3 15, (∀ v : Fin 15, (({0, 1, 2} : Finset (Fin 15)).filter fun u =>
      (u, v) ∈ σ.hE ∨ (v, u) ∈ σ.hE).card ≤ 2) →
      (({0, 1, 2} : Finset (Fin 15)).filter fun u => σ.H.Adj u v).card ≤ 2 :=
    fun σ h => (card_le_card fun u hu => by
      simp only [mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.2⟩).trans (h v)
  unfold shI; split_ifs
  · exact key _ shapeIP_bnbr
  · exact key _ shapeIN_bnbr

variable [NeZero n]

/-- The state of the Octahedral Algorithm recording the configurations chosen before step `k`
(as the vertices with the labels `h k'`). -/
noncomputable def stOf {t : ℕ} (π : Fin n → F) (k : ℕ) (h : ℕ → Fin 3 → F) : St n t :=
  ⟨∅, ∅, fun k' => if (k' : ℕ) < k then some (fun j => vOf π (h k' j)) else none⟩

theorem stOf_trunc {t : ℕ} (π : Fin n → F) (k : ℕ) (h : ℕ → Fin 3 → F) :
    (stOf (t := t) π k (truncH k h)) = stOf π k h := by
  unfold stOf
  congr 1
  funext k'
  split_ifs with hk
  · simp [truncH, hk]
  · rfl

/-- **The filter of Phase I**: the configuration is good relative to its base, and the partner
conditions hold. -/
def QIG (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c' : ℝ) (π : Fin n → F) {t r : ℕ}
    (tri : Fin t → Fin 3 → Fin n) (sg : Fin t → ℤ) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3))
    (k : Fin t) (h : ℕ → Fin 3 → F) (y : Fin 3 → F) : Prop :=
  GoodRel G c' ((shI (sg k)).bSet (betaI π tri k) π y) ((shI (sg k)).cfgSet (betaI π tri k) π y) ∧
    ∀ j, PartnerOK G c' pr (stOf π (k : ℕ) h) k j (tri k) (vOf π (y j))

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {π : Fin n → F} {t r : ℕ}
  (tri : Fin t → Fin 3 → Fin n) (sg : Fin t → ℤ) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3))

open Classical in
/-- **Good values of Phase I with good configurations** from Lemma 4.2. -/
theorem card_goodY_IG (hπ : Function.Injective π) (hπ0 : ∀ x, π x ≠ 0) {a : ℕ} {c c' : ℝ}
    (hOK : LinExtOKG G c' π a c) (hpair : ∀ S : Finset (Fin n), S.card ≤ 2 → GoodSet G c' S) (hF : Fintype.card F = 2 ^ a) (k : Fin t)
    (htri : Function.Injective (tri k)) (hc : 0 ≤ c) (hd0 : 0 ≤ Pseudorandom.Keevash.density G)
    (hd1 : Pseudorandom.Keevash.density G ≤ 1) :
    (1 - 40 * c) * (Pseudorandom.Keevash.density G ^ 36 * ((n : ℝ) / 2 ^ a) ^ 12 *
        (Fintype.card F : ℝ) ^ 3) ≤
      (univ.filter fun y : Fin 3 → F =>
        (shI (sg k)).GoodYG (betaI π tri k) G c' π (templateGraph G π) y).card := by
  set σ := shI (sg k)
  set β := betaI π tri k
  have hck := shI_checks (sg k)
  have hmo := shI_more (sg k)
  have hnd : ∀ D ∈ σ.ndSets, ∑ b ∈ D, β b ≠ 0 := by
    intro D hD
    rcases shI_nd (sg k) D hD with h1 | h2
    · obtain ⟨j, rfl⟩ := card_eq_one.1 h1
      rw [sum_singleton]; exact hπ0 _
    · obtain ⟨j, l, hjl, rfl⟩ := card_eq_two.1 h2
      rw [sum_pair hjl]
      exact add_ne_zero_of_ne fun h => hjl (htri (hπ h))
  have hbase0 : BaseEmbedded G π σ.H (σ.cst β) (baseSet σ.vs) := by
    refine ⟨fun v => if hv : (v : ℕ) < 3 then tri k ⟨v, hv⟩ else tri k 0, fun v hv => ?_,
      fun u hu v hv huv => ?_⟩
    · rw [shI_base] at hv
      simp only [mem_insert, mem_singleton] at hv
      have hlow := fun j : Fin 3 => (shI_low (sg k) j).1
      rcases hv with rfl | rfl | rfl
      · have := hlow 0; simp [CShape.cst, scst, β, betaI] at this ⊢; rw [this]; simp
      · have := hlow 1; simp [CShape.cst, scst, β, betaI] at this ⊢; rw [this]; simp
      · have := hlow 2; simp [CShape.cst, scst, β, betaI] at this ⊢; rw [this]; simp
    · rw [shI_base] at hu hv
      exfalso
      rcases huv.2 with h | h
      · exact shI_noBaseEdge (sg k) _ h ⟨hu, hv⟩
      · exact shI_noBaseEdge (sg k) _ h ⟨hv, hu⟩
  have hbase := baseGood_of_le2 hpair hbase0 (shI_bnbr (sg k))
  have hE1 : 1 ≤ σ.hE.card := by rcases hmo.2.2.2.2 with h | h <;> rw [h] <;> norm_num
  have hE500 : σ.hE.card ≤ 500 := by rcases hmo.2.2.2.2 with h | h <;> rw [h] <;> norm_num
  have hcount := σ.card_good_geG β hπ hOK (by norm_num) hnd hck.2.1 hck.2.2.1 hck.2.2.2.2.2.2
    hmo.2.2.1 (fun i => hmo.2.2.2.1 i) (by norm_num) hE1 hE500 hbase
  rw [σ.newEdges_eq hmo.2.2.1, shI_base] at hcount
  have hcardB : ({0, 1, 2} : Finset (Fin 15)).card = 3 := by decide
  rw [hcardB] at hcount
  unfold mainTerm at hcount
  have hFa : ((2 : ℝ) ^ a) = Fintype.card F := by rw [hF]; push_cast; ring
  rw [show ((2 : ℝ) ^ a) ^ 3 = (Fintype.card F : ℝ) ^ 3 by rw [hFa]] at hcount
  -- compare exponents
  set d := Pseudorandom.Keevash.density G
  set γ := (n : ℝ) / 2 ^ a
  have hγ : 0 ≤ γ := by positivity
  have hFp : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
  have he : (σ.hE.filter fun p => ¬ (p.1 ∈ ({0, 1, 2} : Finset (Fin 15)) ∧
      p.2 ∈ ({0, 1, 2} : Finset (Fin 15)))).card ≤ 36 := by
    unfold σ shI; split_ifs
    · rw [shapeIP_newEdges]
    · rw [shapeIN_newEdges]; norm_num
  have hdpow : d ^ 36 ≤ d ^ (σ.hE.filter fun p => ¬ (p.1 ∈ ({0, 1, 2} : Finset (Fin 15)) ∧
      p.2 ∈ ({0, 1, 2} : Finset (Fin 15)))).card := pow_le_pow_of_le_one hd0 hd1 he
  have hcoef : 1 - 11 / 10 * (σ.hE.card : ℝ) * c ≥ 1 - 40 * c := by
    have : (σ.hE.card : ℝ) ≤ 36 := by
      rcases hmo.2.2.2.2 with h | h <;> rw [h] <;> norm_num
    nlinarith
  by_cases hneg : 1 - 40 * c ≤ 0
  · have : (0 : ℝ) ≤ d ^ 36 * γ ^ 12 * (Fintype.card F : ℝ) ^ 3 := by positivity
    have : (1 - 40 * c) * (d ^ 36 * γ ^ 12 * (Fintype.card F : ℝ) ^ 3) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg this
    exact this.trans (Nat.cast_nonneg _)
  push Not at hneg
  refine le_trans ?_ hcount
  have h15 : (15 : ℕ) - 3 = 12 := rfl
  rw [h15]
  have hX : d ^ 36 * γ ^ 12 * (Fintype.card F : ℝ) ^ 3 ≤
      d ^ (σ.hE.filter fun p => ¬ (p.1 ∈ ({0, 1, 2} : Finset (Fin 15)) ∧
        p.2 ∈ ({0, 1, 2} : Finset (Fin 15)))).card * γ ^ 12 * (Fintype.card F : ℝ) ^ 3 := by
    gcongr
  have hX0 : 0 ≤ d ^ 36 * γ ^ 12 * (Fintype.card F : ℝ) ^ 3 := by positivity
  calc (1 - 40 * c) * (d ^ 36 * γ ^ 12 * (Fintype.card F : ℝ) ^ 3)
      ≤ (1 - 40 * c) * (d ^ (σ.hE.filter fun p => ¬ (p.1 ∈ ({0, 1, 2} : Finset (Fin 15)) ∧
          p.2 ∈ ({0, 1, 2} : Finset (Fin 15)))).card * γ ^ 12 * (Fintype.card F : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hX hneg.le
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right hcoef.le
        exact hX0.trans hX


open Classical in
/-- **The candidates of Phase I with good configurations.** -/
theorem card_candIG_ge (hπ : Function.Injective π) (hπ0 : ∀ x, π x ≠ 0) {a : ℕ} {c c' : ℝ}
    (hOK : LinExtOKG G c' π a c) (hpair : ∀ S : Finset (Fin n), S.card ≤ 2 → GoodSet G c' S)
    {η : ℝ} (hη : 0 ≤ η)
    (hbad : ∀ T : Finset (Fin n), GoodSet G c' T → T.card ≤ 15 →
      ((univ.filter fun x => ¬ GoodSet G c' (insert x T)).card : ℝ) ≤ η)
    (hF : Fintype.card F = 2 ^ a) (htri : ∀ k, Function.Injective (tri k))
    (hinj1 : Function.Injective fun i => (pr i).1) (hinj2 : Function.Injective fun i => (pr i).2)
    (hc : 0 ≤ c) (hd0 : 0 ≤ Pseudorandom.Keevash.density G)
    (hd1 : Pseudorandom.Keevash.density G ≤ 1) (k : ℕ) (hk : k < t) (h : ℕ → Fin 3 → F) :
    (1 - 40 * c) * (Pseudorandom.Keevash.density G ^ 36 * ((n : ℝ) / 2 ^ a) ^ 12 *
        (Fintype.card F : ℝ) ^ 3) - 19 * (Fintype.card F : ℝ) ^ 2 -
        96 * 4 ^ 15 * η * (Fintype.card F : ℝ) ^ 2 ≤
      (candI π (templateGraph G π) tri sg pr (QIG G c' π tri sg pr) k h).card := by
  classical
  obtain ⟨kk, hkk⟩ : ∃ kk : Fin t, kk = ⟨k, hk⟩ := ⟨_, rfl⟩
  have hkv : (kk : ℕ) = k := by rw [hkk]
  have hgood := card_goodY_IG tri sg hπ hπ0 hOK hpair hF kk (htri kk) hc hd0 hd1
  set σ := shI (sg kk)
  set β := betaI π tri kk
  set A := univ.filter fun y : Fin 3 → F => σ.GoodYG β G c' π (templateGraph G π) y
  set X := (univ : Finset (Fin 3 → Fin 2)).erase 0
  set B4 := X.biUnion fun x => univ.filter fun y : Fin 3 → F =>
    sval β y (sadd (sadd (σ.vx (memI x 0)) (σ.vx (memI x 1))) (σ.vx (memI x 2))) = 0
  set B5 := (univ : Finset (Fin 3)).biUnion fun j => (forbVals π tri pr kk h j).biUnion fun v =>
    univ.filter fun y : Fin 3 → F => y j = v
  set Bad : Fin 3 → Finset (Fin n) := fun j =>
    univ.filter fun x => ¬ PartnerOK G c' pr (stOf π k h) kk j (tri kk) x
  set B6 := (univ : Finset (Fin 3)).biUnion fun j => ((Bad j).image π).biUnion fun v =>
    univ.filter fun y : Fin 3 → F => y j = v
  have hsub : A ⊆ candI π (templateGraph G π) tri sg pr (QIG G c' π tri sg pr) k h ∪
      (B4 ∪ (B5 ∪ B6)) := by
    intro y hy
    have hy' := (mem_filter.1 hy).2
    by_cases h6 : ∀ j, PartnerOK G c' pr (stOf π k h) kk j (tri kk) (vOf π (y j))
    · by_cases h4 : ∀ x : Fin 3 → Fin 2, x ≠ 0 → ∑ i, labI π tri sg kk y (memI x i) ≠ 0
      · by_cases h5 : CrossOK π tri pr kk h y
        · refine mem_union_left _ ?_
          unfold candI; rw [dif_pos hk]
          refine (@mem_filter _ _ _ _ _).2 ⟨mem_univ _, ?_⟩
          subst hkk
          refine ⟨⟨hy'.1, h4, h5⟩, hy'.2, fun j => ?_⟩
          have h6j := h6 j
          rw [← stOf_trunc] at h6j
          exact h6j
        · refine mem_union_right _ (mem_union_right _ (mem_union_left _ ?_))
          unfold CrossOK at h5
          push Not at h5
          obtain ⟨j, hj⟩ := h5
          exact mem_biUnion.2 ⟨j, mem_univ _, mem_biUnion.2 ⟨y j, hj,
            mem_filter.2 ⟨mem_univ _, rfl⟩⟩⟩
      · push Not at h4
        obtain ⟨x, hx, hsum⟩ := h4
        refine mem_union_right _ (mem_union_left _ (mem_biUnion.2 ⟨x, mem_erase.2 ⟨hx, mem_univ _⟩,
          mem_filter.2 ⟨mem_univ _, ?_⟩⟩))
        rw [sval_sadd, sval_sadd, ← hsum, Fin.sum_univ_three]
        rfl
    · push Not at h6
      obtain ⟨j, hj⟩ := h6
      have hr : ∃ x, π x = y j := by
        obtain ⟨x, hx⟩ := hy'.1.1 (3 + (j.castLE (by norm_num) : Fin 15))
        exact ⟨x, hx.trans (labI_var π tri sg kk y j)⟩
      have hpv : π (vOf π (y j)) = y j := Function.invFun_eq hr
      refine mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨j, mem_univ _,
        mem_biUnion.2 ⟨y j, mem_image.2 ⟨vOf π (y j), mem_filter.2 ⟨mem_univ _, hj⟩, hpv⟩,
          mem_filter.2 ⟨mem_univ _, rfl⟩⟩⟩)))
  have hB4 : (B4.card : ℝ) ≤ 7 * (Fintype.card F : ℝ) ^ 2 := by
    have : B4.card ≤ 7 * Fintype.card F ^ 2 := by
      refine card_biUnion_le.trans (le_of_eq ?_)
      calc ∑ x ∈ X, (univ.filter fun y : Fin 3 → F =>
            sval β y (sadd (sadd (σ.vx (memI x 0)) (σ.vx (memI x 1))) (σ.vx (memI x 2))) = 0).card
          = ∑ _x ∈ X, Fintype.card F ^ 2 := sum_congr rfl fun x hx =>
            card_vx_eq β (shI_memSum (sg kk) x (mem_erase.1 hx).1) 0
        _ = 7 * Fintype.card F ^ 2 := by
            rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _)]
            simp
    exact_mod_cast this
  have hB5 : (B5.card : ℝ) ≤ 12 * (Fintype.card F : ℝ) ^ 2 := by
    have : B5.card ≤ 12 * Fintype.card F ^ 2 := by
      refine card_biUnion_le.trans ?_
      calc ∑ j : Fin 3, ((forbVals π tri pr kk h j).biUnion fun v =>
            univ.filter fun y : Fin 3 → F => y j = v).card
          ≤ ∑ _j : Fin 3, 4 * Fintype.card F ^ 2 := by
            refine sum_le_sum fun j _ => card_biUnion_le.trans ?_
            calc ∑ v ∈ forbVals π tri pr kk h j, (univ.filter fun y : Fin 3 → F => y j = v).card
                = ∑ _v ∈ forbVals π tri pr kk h j, Fintype.card F ^ 2 :=
                  sum_congr rfl fun v _ => card_coord_eq j v
              _ ≤ 4 * Fintype.card F ^ 2 := by
                  rw [sum_const, smul_eq_mul]
                  exact Nat.mul_le_mul_right _ (card_forbVals_le tri pr kk h hinj1 hinj2 j)
        _ = 12 * Fintype.card F ^ 2 := by simp; ring
    exact_mod_cast this
  have hB6 : (B6.card : ℝ) ≤ 96 * 4 ^ 15 * η * (Fintype.card F : ℝ) ^ 2 := by
    have h1 : B6.card ≤ ∑ j : Fin 3, ((Bad j).image π).card * Fintype.card F ^ 2 := by
      refine card_biUnion_le.trans (sum_le_sum fun j _ => card_biUnion_le.trans (le_of_eq ?_))
      rw [sum_congr rfl fun v _ => card_coord_eq j v, sum_const, smul_eq_mul]
    have h2 : (B6.card : ℝ) ≤ ∑ j : Fin 3, (((Bad j).image π).card : ℝ) *
        (Fintype.card F : ℝ) ^ 2 := by exact_mod_cast h1
    have h3 : ∀ j, (((Bad j).image π).card : ℝ) ≤ 32 * 4 ^ 15 * η := fun j =>
      (by exact_mod_cast card_image_le : (((Bad j).image π).card : ℝ) ≤ (Bad j).card).trans
        (card_not_partnerOK_le hbad hη pr hinj1 hinj2 _ kk j (tri kk))
    have hF2 : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := by positivity
    calc (B6.card : ℝ) ≤ ∑ j : Fin 3, (((Bad j).image π).card : ℝ) * (Fintype.card F : ℝ) ^ 2 := h2
      _ ≤ ∑ _j : Fin 3, 32 * 4 ^ 15 * η * (Fintype.card F : ℝ) ^ 2 :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h3 j) hF2
      _ = 96 * 4 ^ 15 * η * (Fintype.card F : ℝ) ^ 2 := by simp; ring
  have hc' : (A.card : ℝ) ≤ (candI π (templateGraph G π) tri sg pr (QIG G c' π tri sg pr) k h).card +
      (B4.card + (B5.card + B6.card)) := by
    have := (card_le_card hsub).trans ((card_union_le _ _).trans
      (add_le_add le_rfl ((card_union_le _ _).trans (add_le_add le_rfl (card_union_le _ _)))))
    exact_mod_cast this
  linarith

end Comp

end KeevashRAC
