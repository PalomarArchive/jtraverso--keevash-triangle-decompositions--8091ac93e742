/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.PhaseShapes
public import KeevashRAC.RP.CompletionDefs

/-!
# From linear extensions to candidates

A configuration shape `σ` with base labels `β` is a linear extension in the sense of Lemma 4.2
(`Keevash.Completion`): vertex `v` has the form `L_v(y) = c_v + ∑_{i ∈ S_v} yᵢ` with
`c_v = ∑_{b ∈ B_v} β b`. Every `L`-embedding of `H` in `G*` gives variable values `y` for which
all labels are labels of vertices, pairwise distinct, and all edges of `H` are edges of `G*`;
different embeddings give different `y` (`extCount_le_card_good`). We also check the hypotheses of
Lemma 4.2 that depend only on the shape (`linTriangleDecomp`, `fullColumnRank`, `degenerate`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset Keevash.Completion

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]
variable {nb g m : ℕ} (σ : CShape nb g m) (β : Fin nb → F)

/-- The constants of the linear forms. -/
def CShape.cst : Fin m → F := fun v => scst β (σ.vx v)

/-- The variable sets of the linear forms. -/
def CShape.vs : Fin m → Finset (Fin g) := fun v => (σ.vx v).2

theorem CShape.linForm_eq (v : Fin m) (y : Fin g → F) :
    linForm (σ.cst β) σ.vs v y = sval β y (σ.vx v) := rfl

/-- The vertex with a given label. -/
noncomputable def vOf [NeZero n] (π : Fin n → F) (u : F) : Fin n := Function.invFun π u

theorem vOf_apply [NeZero n] {π : Fin n → F} (hπ : Function.Injective π) (x : Fin n) :
    vOf π (π x) = x := Function.leftInverse_invFun hπ x

/-- The good variable values: labels of distinct vertices spanning `H` in `G*`. -/
def CShape.GoodY [NeZero n] (π : Fin n → F) (Gs : SimpleGraph (Fin n)) (y : Fin g → F) : Prop :=
  (∀ v, ∃ x, π x = sval β y (σ.vx v)) ∧ Function.Injective (fun v => sval β y (σ.vx v)) ∧
    ∀ u v, σ.H.Adj u v → Gs.Adj (vOf π (sval β y (σ.vx u))) (vOf π (sval β y (σ.vx v)))

open Classical in
/-- **Embeddings give good variable values.** -/
theorem CShape.extCount_le_card_good [NeZero n] {π : Fin n → F} (hπ : Function.Injective π)
    (Gs : SimpleGraph (Fin n)) :
    extCount Gs π σ.H (linForm (σ.cst β) σ.vs) ≤
      (univ.filter fun y : Fin g → F => σ.GoodY β π Gs y).card := by
  unfold extCount
  have hy : ∀ φ ∈ univ.filter (IsLEmbedding Gs π σ.H (linForm (σ.cst β) σ.vs)),
      ∃ y : Fin g → F, ∀ v, π (φ v) = sval β y (σ.vx v) := by
    intro φ hφ
    obtain ⟨-, -, y, hy⟩ := (mem_filter.1 hφ).2
    exact ⟨y, hy⟩
  choose! Y hY using hy
  refine card_le_card_of_injOn Y ?_ ?_
  · intro φ hφ
    have hφ' := (mem_filter.1 (mem_coe.1 hφ)).2
    have h := hY φ (mem_coe.1 hφ)
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨fun v => ⟨φ v, h v⟩, fun u v huv => ?_, fun u v huv => ?_⟩
    · simp only at huv
      rw [← h u, ← h v] at huv
      exact hφ'.1 (hπ huv)
    · rw [← h u, ← h v, vOf_apply hπ, vOf_apply hπ]
      exact hφ'.2.1 u v huv
  · intro φ hφ φ' hφ' he
    funext v
    apply hπ
    rw [hY φ (mem_coe.1 hφ), hY φ' (mem_coe.1 hφ'), he]

/-- **Full column rank** when every variable is the variable set of some vertex. -/
theorem fullColumnRank_of_singletons {vs : Fin m → Finset (Fin g)}
    (h : ∀ i, ∃ v, vs v = {i}) : HasFullColumnRank vs := by
  intro lam hlam
  funext i
  obtain ⟨v, hv⟩ := h i
  have := congrFun hlam v
  simp only [Matrix.mulVec, dotProduct, incidence, Matrix.of_apply, hv, mem_singleton,
    ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, Pi.zero_apply] at this
  exact this

/-- **Degeneracy** from a degree bound. -/
theorem degenerate_of_degree {H : SimpleGraph (Fin m)} [DecidableRel H.Adj] (B : Finset (Fin m))
    {D : ℕ} (h : ∀ v, (univ.filter fun u => H.Adj u v).card ≤ D) : IsDegenerateExt H B D := by
  classical
  refine ⟨fun v => (v : ℕ), fun a b hab => Fin.ext hab, fun v _ => le_trans ?_ (h v)⟩
  exact card_le_card fun u hu => by
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    exact hu.1

/-- The edge set of `H` is the image of the ordered pairs `hE`. -/
theorem CShape.edgeFinset_eq (inst : Fintype σ.H.edgeSet) (hord : ∀ p ∈ σ.hE, p.1 < p.2) :
    @SimpleGraph.edgeFinset _ σ.H inst = σ.hE.image fun p => s(p.1, p.2) := by
  ext e
  induction e using Sym2.ind with
  | h u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_image, Prod.exists]
    constructor
    · rintro ⟨huv, h | h⟩
      · exact ⟨u, v, h, rfl⟩
      · exact ⟨v, u, h, Sym2.eq_swap⟩
    · rintro ⟨a, b, hab, he⟩
      have hlt := hord _ hab
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ne_of_lt hlt, Or.inl hab⟩
      · exact ⟨(ne_of_lt hlt).symm, Or.inr hab⟩

theorem injOn_sym2_of_ordered {A : Finset (Fin m × Fin m)} (hord : ∀ p ∈ A, p.1 < p.2) :
    Set.InjOn (fun p : Fin m × Fin m => s(p.1, p.2)) A := by
  intro p hp q hq he
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · have := hord p hp; have := hord q hq
    rw [h1, h2] at *; omega

/-- `|H|` is the number of ordered pairs `hE`. -/
theorem CShape.numEdges_eq (hord : ∀ p ∈ σ.hE, p.1 < p.2) : numEdges σ.H = σ.hE.card := by
  classical
  unfold numEdges
  rw [σ.edgeFinset_eq _ hord]
  exact card_image_of_injOn (injOn_sym2_of_ordered hord)

/-- `|H \ H[B]|` is the number of ordered pairs of `hE` not inside `B`. -/
theorem CShape.newEdges_eq (hord : ∀ p ∈ σ.hE, p.1 < p.2) (B : Finset (Fin m)) :
    newEdges σ.H B = (σ.hE.filter fun p => ¬ (p.1 ∈ B ∧ p.2 ∈ B)).card := by
  classical
  unfold newEdges
  rw [σ.edgeFinset_eq _ hord, card_filter, card_filter, sum_image (injOn_sym2_of_ordered hord)]
  refine sum_congr rfl fun p _ => ?_
  have h : (∀ v ∈ s(p.1, p.2), v ∈ B) ↔ (p.1 ∈ B ∧ p.2 ∈ B) := by
    simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
  by_cases hp : p.1 ∈ B ∧ p.2 ∈ B
  · rw [if_neg (not_not.2 (h.2 hp)), if_neg (not_not.2 hp)]
  · rw [if_pos (fun h' => hp (h.1 h')), if_pos hp]

end KeevashRAC
