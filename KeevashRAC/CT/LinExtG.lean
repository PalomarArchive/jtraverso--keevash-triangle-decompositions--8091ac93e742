/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.LinExt
public import KeevashRAC.CT.TailGood

/-!
# The conclusion of Lemma 4.2 for good extensions, applied to shapes

`LinExtOKG G c' π a c` is the event of `completion_lemma_4_2G` (for a fixed labelling `π`): every
admissible linear extension whose base is `c'`-good (`BaseGood`) has
`X^good_E(G*) = (1 ± 1.1 |H| c) d(G)^{|H \ H[F]|} γ^{|V(H) \ F|} 2^{g a}`, where `X^good_E` counts
the embeddings whose image is `c'`-good relative to the image of the base. For a configuration shape
it gives a lower bound on the number of good variable values whose configuration is good relative
to its base (`CShape.card_good_geG`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset Keevash Keevash.Completion KeevashRAC.CT Pseudorandom.Keevash

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]

/-- The conclusion of Lemma 4.2 for good extensions, for the labelling `π`. -/
def LinExtOKG (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c' : ℝ) (π : Fin n → F) (a : ℕ)
    (c : ℝ) : Prop :=
  ∀ k ≤ 1000, ∀ (g : ℕ) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (cst : Fin k → F)
    (S : Fin k → Finset (Fin g)),
    DistinctForms cst S → IsDegenerateExt H (baseSet S) 16 → 1 ≤ numEdges H →
    numEdges H ≤ 500 → (∃ M, IsLinTriangleDecomp H (linForm cst S) M) → HasFullColumnRank S →
    1 ≤ g → BaseGood G c' π H cst (baseSet S) →
    |(extCountG G (templateGraph G π) c' π H (linForm cst S) (baseSet S) : ℝ) -
        mainTerm G a (newEdges H (baseSet S)) (k - (baseSet S).card) g| ≤
      11 / 10 * numEdges H * c * mainTerm G a (newEdges H (baseSet S)) (k - (baseSet S).card) g

variable {nb g m : ℕ} (σ : CShape nb g m) (β : Fin nb → F)

/-- The vertices of the configuration with variables `y`. -/
noncomputable def CShape.cfgSet [NeZero n] (π : Fin n → F) (y : Fin g → F) : Finset (Fin n) :=
  univ.image fun v => vOf π (sval β y (σ.vx v))

/-- The vertices of the base of the configuration. -/
noncomputable def CShape.bSet [NeZero n] (π : Fin n → F) (y : Fin g → F) : Finset (Fin n) :=
  (baseSet σ.vs).image fun v => vOf π (sval β y (σ.vx v))

/-- The good variable values whose configuration is good relative to its base. -/
def CShape.GoodYG [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c' : ℝ)
    (π : Fin n → F) (Gs : SimpleGraph (Fin n)) (y : Fin g → F) : Prop :=
  σ.GoodY β π Gs y ∧ GoodRel G c' (σ.bSet β π y) (σ.cfgSet β π y)

open Classical in
/-- **Good embeddings give good variable values.** -/
theorem CShape.extCountG_le_card_goodG [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c' : ℝ) {π : Fin n → F} (hπ : Function.Injective π) (Gs : SimpleGraph (Fin n)) :
    extCountG G Gs c' π σ.H (linForm (σ.cst β) σ.vs) (baseSet σ.vs) ≤
      (univ.filter fun y : Fin g → F => σ.GoodYG β G c' π Gs y).card := by
  unfold extCountG
  have hy : ∀ φ ∈ univ.filter (fun φ => IsLEmbedding Gs π σ.H (linForm (σ.cst β) σ.vs) φ ∧
      GoodRel G c' ((baseSet σ.vs).image φ) (univ.image φ)),
      ∃ y : Fin g → F, ∀ v, π (φ v) = sval β y (σ.vx v) := by
    intro φ hφ
    obtain ⟨-, -, y, hy⟩ := (mem_filter.1 hφ).2.1
    exact ⟨y, hy⟩
  choose! Y hY using hy
  refine card_le_card_of_injOn Y ?_ ?_
  · intro φ hφ
    have hφ' := (mem_filter.1 (mem_coe.1 hφ)).2
    have h := hY φ (mem_coe.1 hφ)
    have hv : ∀ v, vOf π (sval β (Y φ) (σ.vx v)) = φ v := fun v => by rw [← h v, vOf_apply hπ]
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨⟨fun v => ⟨φ v, h v⟩, fun u v huv => ?_, fun u v huv => ?_⟩, ?_⟩
    · simp only at huv
      rw [← h u, ← h v] at huv
      exact hφ'.1.1 (hπ huv)
    · rw [hv, hv]
      exact hφ'.1.2.1 u v huv
    · have e1 : σ.bSet β π (Y φ) = (baseSet σ.vs).image φ := by
        unfold CShape.bSet; exact image_congr fun v _ => hv v
      have e2 : σ.cfgSet β π (Y φ) = univ.image φ := by
        unfold CShape.cfgSet; exact image_congr fun v _ => hv v
      rw [e1, e2]; exact hφ'.2
  · intro φ hφ φ' hφ' he
    funext v
    apply hπ
    rw [hY φ (mem_coe.1 hφ), hY φ' (mem_coe.1 hφ'), he]

open Classical in
/-- **Lower bound on the good variable values with good configurations** from Lemma 4.2. -/
theorem CShape.card_good_geG [NeZero n] {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c' : ℝ}
    {π : Fin n → F} (hπ : Function.Injective π) {a : ℕ} {c : ℝ} (hOK : LinExtOKG G c' π a c)
    (hm : m ≤ 1000) (hnd : ∀ D ∈ σ.ndSets, ∑ b ∈ D, β b ≠ 0) (hok : σ.TrisOK)
    (hcov : σ.TrisCover) (hdeg : σ.DegLe16) (hord : ∀ p ∈ σ.hE, p.1 < p.2)
    (hrank : ∀ i, ∃ v, σ.vs v = {i}) (hg : 1 ≤ g) (hE1 : 1 ≤ σ.hE.card)
    (hE500 : σ.hE.card ≤ 500) (hbase : BaseGood G c' π σ.H (σ.cst β) (baseSet σ.vs)) :
    (1 - 11 / 10 * σ.hE.card * c) *
        mainTerm G a (newEdges σ.H (baseSet σ.vs)) (m - (baseSet σ.vs).card) g ≤
      (univ.filter fun y : Fin g → F => σ.GoodYG β G c' π (templateGraph G π) y).card := by
  have hnum := σ.numEdges_eq hord
  have h := hOK m hm g σ.H (σ.cst β) σ.vs (σ.distinctForms β hnd)
    (degenerate_of_degree _ hdeg) (by rw [hnum]; exact hE1) (by rw [hnum]; exact hE500)
    ⟨_, σ.linTriangleDecomp β hok hcov⟩ (fullColumnRank_of_singletons hrank) hg hbase
  rw [hnum] at h
  have hle := σ.extCountG_le_card_goodG β G c' hπ (templateGraph G π)
  have hle' : (extCountG G (templateGraph G π) c' π σ.H (linForm (σ.cst β) σ.vs) (baseSet σ.vs) :
      ℝ) ≤ (univ.filter fun y : Fin g → F => σ.GoodYG β G c' π (templateGraph G π) y).card := by
    exact_mod_cast hle
  have := (abs_le.1 h).1
  nlinarith

end KeevashRAC
