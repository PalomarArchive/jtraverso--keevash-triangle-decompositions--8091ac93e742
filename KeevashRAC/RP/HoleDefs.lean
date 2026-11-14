/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.Integral
public import KeevashRAC.PL.Defs

/-!
# Keevash, §3: boundedness of intgraphs and positive parts

We use the notation of `RequestProject/Keevash/Integral.lean`: an intgraph (integer edge
vector) is `J : Finset V → ℤ`, of which only the values on `2`-subsets matter, an integer
triangle vector is `Φ : Finset V → ℤ` (only `3`-subsets matter) and `bd2 Φ` is its edge shadow
`∂₂ Φ`.

* `absDeg J v = |J|(v) = ∑_{v ∈ e} |J_e|`: the degree of `v` counted with multiplicities
  (for a multigraph `J ≥ 0` this is the paper's `|J(v)|`);
* `IsBoundedZ J c`: the paper's "`J` is `c`-bounded", `|J|(v) < c n` for every vertex `v` of
  `V = Fin n`.  For the edge vector of a simple graph this is exactly
  `Pseudorandom.Keevash.IsBounded` (`isBoundedZ_edgeVec_iff`);
* `posPart Φ = Φ⁺`, the positive part `Φ⁺_f = max(Φ_f, 0)`;
* `triCount Ψ v = ∑_{v ∈ f} Ψ_f`, the number of triangles of `Ψ` containing `v` (with
  multiplicity).  For `Ψ ≥ 0`, `|∂₂ Ψ|(v) = 2 triCount Ψ v` (`absDeg_bd2_of_nonneg`).
-/

@[expose] public section

open Finset

namespace Keevash

namespace Hole

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `|J|(v) = ∑_{v ∈ e} |J_e|`, the degree of `v` in the intgraph `J`, with multiplicities. -/
def absDeg (J : Finset V → ℤ) (v : V) : ℤ :=
  ∑ e ∈ (univ.powersetCard 2).filter (fun e => v ∈ e), |J e|

/-- The paper's `c`-boundedness of an intgraph (multigraph) `J` on `V = Fin n`:
`|J|(v) < c n` for every vertex `v`. -/
def IsBoundedZ {n : ℕ} (J : Finset (Fin n) → ℤ) (c : ℝ) : Prop :=
  ∀ v, (absDeg J v : ℝ) < c * n

/-- The positive part `Φ⁺` of an integer vector. -/
def posPart (Φ : Finset V → ℤ) : Finset V → ℤ := fun t => max (Φ t) 0

/-- `triCount Ψ v = ∑_{v ∈ f ∈ K₃} Ψ_f`. -/
def triCount (Ψ : Finset V → ℤ) (v : V) : ℤ :=
  ∑ t ∈ (univ.powersetCard 3).filter (fun t => v ∈ t), Ψ t

/-- The edge vector of a simple graph. -/
def edgeVec (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V → ℤ :=
  fun e => if e.card = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, x ≠ y → G.Adj x y then 1 else 0

/-! ### Linearity of `∂₂` -/

theorem bd2_add (Φ Ψ : Finset V → ℤ) : bd2 (Φ + Ψ) = bd2 Φ + bd2 Ψ := by
  funext e; simp [bd2, sum_add_distrib]

theorem bd2_sub (Φ Ψ : Finset V → ℤ) : bd2 (Φ - Ψ) = bd2 Φ - bd2 Ψ := by
  funext e; simp [bd2, sum_sub_distrib]

theorem bd2_neg (Φ : Finset V → ℤ) : bd2 (-Φ) = -bd2 Φ := by
  funext e; simp [bd2]

theorem bd2_zsmul (c : ℤ) (Φ : Finset V → ℤ) : bd2 (c • Φ) = c • bd2 Φ := by
  funext e; simp [bd2, mul_sum]

theorem bd2_zero : bd2 (0 : Finset V → ℤ) = 0 := by
  funext e; simp [bd2]

theorem bd2_sum {ι : Type*} (s : Finset ι) (Φ : ι → Finset V → ℤ) :
    bd2 (∑ i ∈ s, Φ i) = ∑ i ∈ s, bd2 (Φ i) := by
  funext e
  simp only [bd2, Finset.sum_apply]
  exact sum_comm

/-- The shadow of a single triangle. -/
theorem bd2_ind {t : Finset V} (ht : t.card = 3) (e : Finset V) :
    bd2 (ind t) e = triE t e := by
  simp only [bd2, ind, triE]
  rw [sum_ite_eq']
  simp [mem_filter, mem_powersetCard, ht]

theorem bd2_nonneg {Ψ : Finset V → ℤ} (h : ∀ t, 0 ≤ Ψ t) (e : Finset V) : 0 ≤ bd2 Ψ e :=
  sum_nonneg fun t _ => h t

/-! ### `absDeg` -/

theorem absDeg_nonneg (J : Finset V → ℤ) (v : V) : 0 ≤ absDeg J v :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem absDeg_add_le (J K : Finset V → ℤ) (v : V) :
    absDeg (J + K) v ≤ absDeg J v + absDeg K v := by
  unfold absDeg
  rw [← sum_add_distrib]
  exact sum_le_sum fun e _ => abs_add_le _ _

theorem absDeg_neg (J : Finset V → ℤ) (v : V) : absDeg (-J) v = absDeg J v := by
  simp [absDeg]

theorem absDeg_sub_le (J K : Finset V → ℤ) (v : V) :
    absDeg (J - K) v ≤ absDeg J v + absDeg K v := by
  rw [sub_eq_add_neg]
  exact (absDeg_add_le _ _ v).trans (by rw [absDeg_neg])

theorem absDeg_sum_le {ι : Type*} (s : Finset ι) (J : ι → Finset V → ℤ) (v : V) :
    absDeg (∑ i ∈ s, J i) v ≤ ∑ i ∈ s, absDeg (J i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [absDeg]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (absDeg_add_le _ _ v).trans (by linarith)

theorem absDeg_congr {J K : Finset V → ℤ} (h : ∀ e, e.card = 2 → J e = K e) (v : V) :
    absDeg J v = absDeg K v := by
  unfold absDeg
  refine sum_congr rfl fun e he => ?_
  simp only [mem_filter, mem_powersetCard] at he
  rw [h e he.1.2]

theorem absDeg_mono {J K : Finset V → ℤ} (h : ∀ e, e.card = 2 → |J e| ≤ |K e|) (v : V) :
    absDeg J v ≤ absDeg K v := by
  unfold absDeg
  refine sum_le_sum fun e he => ?_
  simp only [mem_filter, mem_powersetCard] at he
  exact h e he.1.2

/-- `|(∂₁ J)_v| ≤ |J|(v)`. -/
theorem abs_deg_le_absDeg (J : Finset V → ℤ) (v : V) : |deg v J| ≤ absDeg J v := by
  change |∑ e ∈ _, J e| ≤ _
  exact abs_sum_le_sum_abs _ _

/-- The sum of all `|J|(v)` is twice the total absolute weight. -/
theorem sum_absDeg (J : Finset V → ℤ) :
    ∑ v, absDeg J v = 2 * ∑ e ∈ univ.powersetCard 2, |J e| := by
  have h := sum_deg (fun e => |J e|)
  simpa [deg, total, absDeg] using h

omit [DecidableEq V] in
/-- `|∂₀ J| ≤ ∑_e |J_e|`. -/
theorem abs_total_le (J : Finset V → ℤ) : |total J| ≤ ∑ e ∈ univ.powersetCard 2, |J e| := by
  change |∑ e ∈ _, J e| ≤ _
  exact abs_sum_le_sum_abs _ _

/-! ### Triangle counts -/

theorem triCount_add (Φ Ψ : Finset V → ℤ) (v : V) :
    triCount (Φ + Ψ) v = triCount Φ v + triCount Ψ v := by
  simp [triCount, sum_add_distrib]

theorem triCount_sum {ι : Type*} (s : Finset ι) (Φ : ι → Finset V → ℤ) (v : V) :
    triCount (∑ i ∈ s, Φ i) v = ∑ i ∈ s, triCount (Φ i) v := by
  simp only [triCount, Finset.sum_apply]
  exact sum_comm

theorem triCount_mono {Φ Ψ : Finset V → ℤ} (h : ∀ t, t.card = 3 → Φ t ≤ Ψ t) (v : V) :
    triCount Φ v ≤ triCount Ψ v := by
  unfold triCount
  refine sum_le_sum fun t ht => ?_
  simp only [mem_filter, mem_powersetCard] at ht
  exact h t ht.1.2

theorem triCount_ind {t : Finset V} (ht : t.card = 3) (v : V) :
    triCount (ind t) v = if v ∈ t then 1 else 0 := by
  simp only [triCount, ind]
  rw [sum_ite_eq']
  simp [mem_filter, mem_powersetCard, ht]

/-- The number of edges of a triangle `t` containing a vertex `v ∈ t` is `2`. -/
theorem card_edges_at {t : Finset V} (ht : t.card = 3) {v : V} (hv : v ∈ t) :
    ((univ.powersetCard 2).filter (fun e => v ∈ e ∧ e ⊆ t)).card = 2 := by
  have : (univ.powersetCard 2).filter (fun e => v ∈ e ∧ e ⊆ t) =
      ((t.erase v).powersetCard 1).image (insert v) := by
    ext e
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_image]
    constructor
    · rintro ⟨he, hve, het⟩
      refine ⟨e.erase v, ⟨erase_subset_erase v het, ?_⟩, insert_erase hve⟩
      rw [card_erase_of_mem hve, he]
    · rintro ⟨s, ⟨hs, hs1⟩, rfl⟩
      obtain ⟨u, rfl⟩ := card_eq_one.1 hs1
      have hu : u ∈ t.erase v := hs (mem_singleton_self u)
      rw [mem_erase] at hu
      refine ⟨card_pair (Ne.symm hu.1), mem_insert_self _ _, ?_⟩
      rw [insert_subset_iff]
      exact ⟨hv, singleton_subset_iff.2 hu.2⟩
  rw [this, card_image_of_injOn, card_powersetCard, card_erase_of_mem hv, ht]
  · rfl
  · intro s hs s' hs' h
    simp only [mem_coe, mem_powersetCard] at hs hs'
    have hvs : v ∉ s := fun h' => by simpa using hs.1 h'
    have hvs' : v ∉ s' := fun h' => by simpa using hs'.1 h'
    rw [← erase_insert hvs, ← erase_insert hvs']
    exact congrArg (fun x => Finset.erase x v) h

/-- For `Ψ ≥ 0`, `|∂₂ Ψ|(v) = 2 ∑_{v ∈ f} Ψ_f`. -/
theorem absDeg_bd2_of_nonneg {Ψ : Finset V → ℤ} (h : ∀ t, 0 ≤ Ψ t) (v : V) :
    absDeg (bd2 Ψ) v = 2 * triCount Ψ v := by
  have habs : ∀ e, |bd2 Ψ e| = bd2 Ψ e := fun e => abs_of_nonneg (bd2_nonneg h e)
  unfold absDeg triCount
  simp only [habs]
  simp only [bd2]
  have hc : ∀ e t, e ∈ (univ.powersetCard 2).filter (fun e => v ∈ e) ∧
      t ∈ (univ.powersetCard 3).filter (fun t => e ⊆ t) ↔
      e ∈ (univ.powersetCard 2).filter (fun e => v ∈ e ∧ e ⊆ t) ∧
      t ∈ (univ.powersetCard 3).filter (fun t => v ∈ t) := by
    intro e t
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨⟨he, hv⟩, ht, het⟩
      exact ⟨⟨he, hv, het⟩, ht, het hv⟩
    · rintro ⟨⟨he, hv, het⟩, ht, _⟩
      exact ⟨⟨he, hv⟩, ht, het⟩
  rw [sum_comm' hc, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  simp only [mem_filter, mem_powersetCard] at ht
  rw [sum_const, card_edges_at ht.1.2 ht.2, nsmul_eq_mul]
  push_cast; ring

/-! ### Positive parts -/

omit [Fintype V] [DecidableEq V] in
theorem posPart_nonneg (Φ : Finset V → ℤ) (t : Finset V) : 0 ≤ posPart Φ t := le_max_right _ _

omit [Fintype V] [DecidableEq V] in
theorem posPart_add_le (Φ Ψ : Finset V → ℤ) (t : Finset V) :
    posPart (Φ + Ψ) t ≤ posPart Φ t + posPart Ψ t := by
  simp only [posPart, Pi.add_apply]
  exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_nonneg (le_max_right _ _) (le_max_right _ _))

omit [Fintype V] [DecidableEq V] in
theorem posPart_le_of_le {Φ Ψ : Finset V → ℤ} (h : ∀ t, Φ t ≤ Ψ t) (h0 : ∀ t, 0 ≤ Ψ t)
    (t : Finset V) : posPart Φ t ≤ Ψ t :=
  max_le (h t) (h0 t)

/-- The `c`-boundedness of `∂₂ Φ⁺` follows from a bound on the number of triangles containing
each vertex, counted in any nonnegative `Ψ ≥ Φ` (e.g. the positive triangles of a signed
family). -/
theorem isBoundedZ_bd2_posPart {n : ℕ} {Φ Ψ : Finset (Fin n) → ℤ} (h : ∀ t, Φ t ≤ Ψ t)
    (h0 : ∀ t, 0 ≤ Ψ t) {c : ℝ} (hc : ∀ v, 2 * (triCount Ψ v : ℝ) < c * n) :
    IsBoundedZ (bd2 (posPart Φ)) c := by
  intro v
  rw [absDeg_bd2_of_nonneg (posPart_nonneg Φ)]
  have := triCount_mono (fun t _ => posPart_le_of_le h h0 t) v
  have h' : (triCount (posPart Φ) v : ℝ) ≤ triCount Ψ v := by exact_mod_cast this
  push_cast
  linarith [hc v]

/-! ### Simple graphs -/

theorem edgeVec_pair (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (hxy : x ≠ y) :
    edgeVec G {x, y} = if G.Adj x y then 1 else 0 := by
  unfold edgeVec
  have key : (∀ a ∈ ({x, y} : Finset V), ∀ b ∈ ({x, y} : Finset V), a ≠ b → G.Adj a b) ↔
      G.Adj x y := by
    constructor
    · intro h'; exact h' x (by simp) y (by simp) hxy
    · intro h
      simp only [mem_insert, mem_singleton]
      rintro a (rfl | rfl) b (rfl | rfl) hab
      · exact absurd rfl hab
      · exact h
      · exact h.symm
      · exact absurd rfl hab
  simp only [card_pair hxy, true_and, key]

/-- The `|·|(v)`-degree of a simple graph is its degree. -/
theorem absDeg_edgeVec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    absDeg (edgeVec G) v = Pseudorandom.Keevash.nbrCount G v := by
  unfold absDeg Pseudorandom.Keevash.nbrCount
  have hval : ∀ e ∈ (univ.powersetCard 2).filter (fun e => v ∈ e), |edgeVec G e| = edgeVec G e :=
    fun e _ => abs_of_nonneg (by unfold edgeVec; split_ifs <;> norm_num)
  rw [sum_congr rfl hval]
  have hs : (univ.powersetCard 2).filter (fun e => v ∈ e) =
      (univ.filter (fun u => u ≠ v)).image (fun u => ({v, u} : Finset (Fin n))) := by
    ext e
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_image, mem_univ]
    constructor
    · rintro ⟨he, hv⟩
      obtain ⟨u, hu, rfl⟩ := eq_pair_of_mem he hv
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨card_pair (Ne.symm hu), mem_insert_self _ _⟩
  rw [hs, sum_image]
  · rw [sum_congr rfl fun u hu => edgeVec_pair G (Ne.symm (mem_filter.1 hu).2), sum_boole,
      filter_filter]
    congr 2
    ext u
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨G.ne_of_adj h |>.symm, h⟩⟩
  · intro u hu u' hu' h
    simp only [coe_filter, mem_univ, true_and] at hu hu'
    have hmem : u ∈ ({v, u'} : Finset (Fin n)) := by
      simp only at h; rw [← h]; simp
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h1 | h1
    · exact absurd h1 hu
    · exact h1

/-- For the edge vector of a simple graph, `IsBoundedZ` is `IsBounded`. -/
theorem isBoundedZ_edgeVec_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ) :
    IsBoundedZ (edgeVec G) c ↔ Pseudorandom.Keevash.IsBounded G c := by
  unfold IsBoundedZ Pseudorandom.Keevash.IsBounded
  simp only [absDeg_edgeVec, Int.cast_natCast]

end Hole

end Keevash
