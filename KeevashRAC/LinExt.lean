/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.ShapeCount
public import KeevashRAC.RP.TemplateDefs

/-!
# The conclusion of Lemma 4.2 for a fixed labelling, applied to shapes

`LinExtOK G π a c` is the event of Lemma 4.2 (for a fixed labelling `π`): every admissible linear
extension has `X_E(G*) = (1 ± 1.1 |H| c) d(G)^{|H \ H[F]|} γ^{|V(H) \ F|} 2^{g a}`. For a
configuration shape with nondegenerate base labels it gives a lower bound on the number of good
variable values (`CShape.card_good_ge`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset Keevash Keevash.Completion

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]

/-- The main term of Lemma 4.2. -/
noncomputable def mainTerm (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a e v g : ℕ) : ℝ :=
  Pseudorandom.Keevash.density G ^ e * ((n : ℝ) / 2 ^ a) ^ v * ((2 : ℝ) ^ a) ^ g

/-- The conclusion of Lemma 4.2 for the labelling `π`. -/
def LinExtOK (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (π : Fin n → F) (a : ℕ) (c : ℝ) :
    Prop :=
  ∀ k ≤ 1000, ∀ (g : ℕ) (H : SimpleGraph (Fin k)) (cst : Fin k → F)
    (S : Fin k → Finset (Fin g)),
    DistinctForms cst S → IsDegenerateExt H (baseSet S) 16 → 1 ≤ numEdges H →
    numEdges H ≤ 500 → (∃ M, IsLinTriangleDecomp H (linForm cst S) M) → HasFullColumnRank S →
    1 ≤ g → BaseEmbedded G π H cst (baseSet S) →
    |(extCount (templateGraph G π) π H (linForm cst S) : ℝ) -
        mainTerm G a (newEdges H (baseSet S)) (k - (baseSet S).card) g| ≤
      11 / 10 * numEdges H * c * mainTerm G a (newEdges H (baseSet S)) (k - (baseSet S).card) g

variable {nb g m : ℕ} (σ : CShape nb g m) (β : Fin nb → F)

/-- The symmetric differences of the base sets of pairs of vertices with the same variables:
the sums of base labels that must be nonzero for the forms to be distinct. -/
def CShape.ndSets : Finset (Finset (Fin nb)) :=
  ((univ : Finset (Fin m × Fin m)).filter fun p => p.1 ≠ p.2 ∧ (σ.vx p.1).2 = (σ.vx p.2).2).image
    fun p => symmDiff (σ.vx p.1).1 (σ.vx p.2).1

theorem CShape.distinctForms (hnd : ∀ D ∈ σ.ndSets, ∑ b ∈ D, β b ≠ 0) :
    DistinctForms (σ.cst β) σ.vs := by
  intro u v huv
  simp only [Prod.mk.injEq] at huv
  by_contra hne
  have hD : symmDiff (σ.vx u).1 (σ.vx v).1 ∈ σ.ndSets :=
    mem_image.2 ⟨(u, v), mem_filter.2 ⟨mem_univ _, hne, huv.2⟩, rfl⟩
  apply hnd _ hD
  rw [sum_symmDiff]
  have : σ.cst β u = σ.cst β v := huv.1
  unfold CShape.cst scst at this
  rw [this]
  exact add_self_eq_zero _

/-- The template decomposition of `H` as a set of triangles. -/
def CShape.trisM : Finset (Finset (Fin m)) := σ.tris.image fun t => {t.1, t.2.1, t.2.2}

theorem CShape.linTriangleDecomp (hok : σ.TrisOK) (hcov : σ.TrisCover) :
    IsLinTriangleDecomp σ.H (linForm (σ.cst β) σ.vs) σ.trisM := by
  refine ⟨fun t ht => ?_, fun u v huv => ?_⟩
  · obtain ⟨t', ht', rfl⟩ := mem_image.1 ht
    obtain ⟨h1, h2, h3, hs⟩ := hok t' ht'
    refine ⟨t'.1, t'.2.1, t'.2.2, rfl, h1, h2, h3, fun w => ?_⟩
    rw [σ.linForm_eq, σ.linForm_eq, σ.linForm_eq, ← sval_sadd, hs]
  · have h1 := hcov u v huv
    obtain ⟨t', ht'⟩ := card_eq_one.1 h1
    have hmem : t' ∈ σ.tris.filter fun t => (u = t.1 ∨ u = t.2.1 ∨ u = t.2.2) ∧
        (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) := by rw [ht']; exact mem_singleton_self _
    obtain ⟨hmt, hu, hv⟩ := mem_filter.1 hmem
    refine ⟨{t'.1, t'.2.1, t'.2.2}, ⟨mem_image.2 ⟨t', hmt, rfl⟩, ?_, ?_⟩, ?_⟩
    · simp only [mem_insert, mem_singleton]; exact hu
    · simp only [mem_insert, mem_singleton]; exact hv
    · rintro s ⟨hs, hus, hvs⟩
      obtain ⟨t'', ht'', rfl⟩ := mem_image.1 hs
      have : t'' ∈ σ.tris.filter fun t => (u = t.1 ∨ u = t.2.1 ∨ u = t.2.2) ∧
          (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) := by
        refine mem_filter.2 ⟨ht'', ?_, ?_⟩
        · simpa only [mem_insert, mem_singleton] using hus
        · simpa only [mem_insert, mem_singleton] using hvs
      rw [ht', mem_singleton] at this
      rw [this]

open Classical in
/-- **Lower bound on the good variable values** from Lemma 4.2. -/
theorem CShape.card_good_ge [NeZero n] {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {π : Fin n → F} (hπ : Function.Injective π) {a : ℕ} {c : ℝ} (hOK : LinExtOK G π a c)
    (hm : m ≤ 1000) (hnd : ∀ D ∈ σ.ndSets, ∑ b ∈ D, β b ≠ 0) (hok : σ.TrisOK)
    (hcov : σ.TrisCover) (hdeg : σ.DegLe16) (hord : ∀ p ∈ σ.hE, p.1 < p.2)
    (hrank : ∀ i, ∃ v, σ.vs v = {i}) (hg : 1 ≤ g) (hE1 : 1 ≤ σ.hE.card)
    (hE500 : σ.hE.card ≤ 500) (hbase : BaseEmbedded G π σ.H (σ.cst β) (baseSet σ.vs)) :
    (1 - 11 / 10 * σ.hE.card * c) *
        mainTerm G a (newEdges σ.H (baseSet σ.vs)) (m - (baseSet σ.vs).card) g ≤
      (univ.filter fun y : Fin g → F => σ.GoodY β π (templateGraph G π) y).card := by
  have hnum := σ.numEdges_eq hord
  have h := hOK m hm g σ.H (σ.cst β) σ.vs (σ.distinctForms β hnd)
    (degenerate_of_degree _ hdeg) (by rw [hnum]; exact hE1) (by rw [hnum]; exact hE500)
    ⟨_, σ.linTriangleDecomp β hok hcov⟩ (fullColumnRank_of_singletons hrank) hg hbase
  rw [hnum] at h
  have hle := σ.extCount_le_card_good β hπ (templateGraph G π)
  have hle' : (extCount (templateGraph G π) π σ.H (linForm (σ.cst β) σ.vs) : ℝ) ≤
      (univ.filter fun y : Fin g → F => σ.GoodY β π (templateGraph G π) y).card := by
    exact_mod_cast hle
  have := (abs_le.1 h).1
  nlinarith

end KeevashRAC
