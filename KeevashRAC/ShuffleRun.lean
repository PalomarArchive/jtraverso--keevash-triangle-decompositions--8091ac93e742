/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.ShuffleShape
public import KeevashRAC.PhaseIRun
public import KeevashRAC.RP.CompletionDefs

/-!
# The shuffle algorithm

For the triangles `z_s` (`s < T`) to be absorbed (the triangles of `M₂`, as label triples), step
`s` chooses `t = (t₀, t₁) ∈ F²`; with `xᵢ = zᵢ + tᵢ` (`t₂ = t₀ + t₁`) the candidates are the `t`
for which `{x₀, x₁, x₂, t₀, t₁}` is linearly independent and the shuffle `S_{xt}` lies in `G*`
(their number is `shuffleCount G* π z_s`, Lemma 4.1). The new edges (the edges of `S_{xt}` outside
the associated octahedron of `z_s`) must avoid the associated octahedra `D` and the earlier
shuffles.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset Keevash.Completion

namespace Comp

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]

/-- `x = z + t`. -/
def xOf (z : Fin 3 → F) (y : Fin 2 → F) : Fin 3 → F := fun i => z i + Keevash.shuffleT (y 0) (y 1) i

section Data

variable (π : Fin n → F) (Gs : SimpleGraph (Fin n)) {T : ℕ} (z : ℕ → Fin 3 → F)
  (D : Finset (Sym2 F))

/-- A shuffle is a candidate. -/
def GoodS (zs : Fin 3 → F) (y : Fin 2 → F) : Prop :=
  LinearIndependent (ZMod 2) ![xOf zs y 0, xOf zs y 1, xOf zs y 2, y 0, y 1] ∧
    ShuffleIn Gs π (xOf zs y) (y 0) (y 1)

open Classical in
/-- The candidates of step `s`. -/
noncomputable def candS (s : ℕ) (_h : ℕ → Fin 2 → F) : Finset (Fin 2 → F) :=
  if s < T then univ.filter (GoodS π Gs (z s)) else ∅

/-- The new edge labels of step `s`. -/
def newLabS (s : ℕ) (y : Fin 2 → F) : Finset (Sym2 F) := Shuf.shape.labs (z s) y

/-- The forbidden labels before step `s`. -/
def prevS (s : ℕ) (h : ℕ → Fin 2 → F) : Finset (Sym2 F) :=
  D ∪ (range s).biUnion fun s' => if s' < T then newLabS z s' (h s') else ∅

open Classical in
/-- The available candidates. -/
noncomputable def availS (s : ℕ) (h : ℕ → Fin 2 → F) : Finset (Fin 2 → F) :=
  (candS π Gs (T := T) z s h).filter fun y => Disjoint (newLabS z s y) (prevS (T := T) z D s h)

/-- The hits: new edges at a label, new edges on a line. -/
def hitS (s : ℕ) (_h : ℕ → Fin 2 → F) (w : F ⊕ F) (y : Fin 2 → F) : ℝ :=
  if s < T then
    match w with
    | Sum.inl u => (Shuf.shape.hitV (z s) y u : ℝ)
    | Sum.inr l => (Shuf.shape.hitL (z s) y l : ℝ)
  else 0

end Data

/-! ### Labels of the shuffle vertices -/

theorem nsmul_mod_two (m : ℕ) (v : F) : m • v = (m % 2) • v := by
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · rw [two_mul, add_nsmul, add_self_eq_zero]
    have : (q + q) % 2 = 0 := by omega
    rw [this, zero_smul]
  · rw [two_mul, add_nsmul, add_nsmul, add_self_eq_zero, zero_add]
    have : (q + q + 1) % 2 = 1 := by omega
    rw [this]

theorem shuffleT_eq (y : Fin 2 → F) (i : Fin 3) :
    Keevash.shuffleT (y 0) (y 1) i = ∑ c ∈ Shuf.tv i, y c := by
  fin_cases i <;> simp [Keevash.shuffleT, Shuf.tv]

theorem sum_eq_sum_ind (y : Fin 2 → F) (A : Finset (Fin 2)) :
    ∑ c ∈ A, y c = ∑ c, (if c ∈ A then 1 else 0 : ℕ) • y c := by
  simp only [ite_smul, one_smul, zero_smul]
  rw [sum_ite_mem, univ_inter]

/-- The label of a shuffle vertex: `tᵢ + ∑_{l ∈ b} xₗ`. -/
theorem sval_shuf (z : Fin 3 → F) (y : Fin 2 → F) (v : Fin 24) :
    sval z y (Shuf.vx v) = Keevash.shuffleT (y 0) (y 1) (Shuf.part v) +
      ∑ l ∈ Shuf.bits v, xOf z y l := by
  classical
  unfold sval xOf
  simp only [Shuf.vx]
  rw [sum_add_distrib]
  have key : ∑ c ∈ univ.filter (fun c : Fin 2 =>
      ((if c ∈ Shuf.tv (Shuf.part v) then 1 else 0) +
        ∑ l ∈ Shuf.bits v, (if c ∈ Shuf.tv l then 1 else 0)) % 2 = 1), y c =
      Keevash.shuffleT (y 0) (y 1) (Shuf.part v) +
        ∑ l ∈ Shuf.bits v, Keevash.shuffleT (y 0) (y 1) l := by
    simp_rw [shuffleT_eq, sum_eq_sum_ind y]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_smul, ← add_smul]
    conv_rhs => rw [nsmul_mod_two _ (y c)]
    congr 1
    simp only [mem_filter, mem_univ, true_and]
    generalize ((if c ∈ Shuf.tv (Shuf.part v) then 1 else 0) +
      ∑ l ∈ Shuf.bits v, if c ∈ Shuf.tv l then 1 else 0) = m
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
  rw [key]
  abel

/-! ### Hits and exclusions -/

section Run

variable (π : Fin n → F) (Gs : SimpleGraph (Fin n)) {T : ℕ} (z : ℕ → Fin 3 → F)
  (D : Finset (Sym2 F))

theorem hitS_nonneg (s : ℕ) (h : ℕ → Fin 2 → F) (w : F ⊕ F) (y : Fin 2 → F) :
    0 ≤ hitS (T := T) z s h w y := by
  unfold hitS; split_ifs
  · rcases w with u | l <;> positivity
  · exact le_rfl

theorem hitS_le (s : ℕ) (h : ℕ → Fin 2 → F) (w : F ⊕ F) (y : Fin 2 → F) :
    hitS (T := T) z s h w y ≤ 180 := by
  unfold hitS; split_ifs
  · rcases w with u | l <;> dsimp only
    · exact_mod_cast (Shuf.shape.hitV_le (z s) y u).trans_eq Shuf.card_newE
    · exact_mod_cast (Shuf.shape.hitL_le (z s) y l).trans_eq Shuf.card_newE
  · norm_num

theorem availS_sub (s : ℕ) (h : ℕ → Fin 2 → F) :
    availS π Gs (T := T) z D s h ⊆ candS π Gs (T := T) z s h := filter_subset _ _

theorem prevS_congr (s : ℕ) (h h' : ℕ → Fin 2 → F) (hh : ∀ j < s, h j = h' j) :
    prevS (T := T) z D s h = prevS (T := T) z D s h' := by
  unfold prevS
  refine congrArg (D ∪ ·) (biUnion_congr rfl fun s' hs' => ?_)
  rw [hh s' (mem_range.1 hs')]

theorem availS_congr (s : ℕ) (h h' : ℕ → Fin 2 → F) (hh : ∀ j < s, h j = h' j) :
    availS π Gs (T := T) z D s h = availS π Gs (T := T) z D s h' := by
  unfold availS
  rw [prevS_congr z D s h h' hh]
  rfl

theorem degCnt_newLabS_le (s : ℕ) (y : Fin 2 → F) (u : F) :
    (degCnt (newLabS z s y) u : ℝ) ≤ (Shuf.shape.hitV (z s) y u : ℝ) := by
  unfold newLabS
  exact_mod_cast degCnt_labs_le Shuf.shape (z s) y u

theorem lineCnt_newLabS_le (s : ℕ) (y : Fin 2 → F) (l : F) :
    (lineCnt (newLabS z s y) l : ℝ) ≤ (Shuf.shape.hitL (z s) y l : ℝ) := by
  unfold newLabS
  exact_mod_cast lineCnt_labs_le Shuf.shape (z s) y l

theorem degCnt_prevS_le (s : ℕ) (h : ℕ → Fin 2 → F) (u : F) :
    (degCnt (prevS (T := T) z D s h) u : ℝ) ≤
      degCnt D u + load (hitS (T := T) z) s h (Sum.inl u) := by
  unfold load prevS
  refine (Nat.cast_le.2 (degCnt_union_le _ _ u)).trans ?_
  push_cast
  refine add_le_add le_rfl ?_
  have := degCnt_biUnion_le (range s) (fun s' => if s' < T then newLabS z s' (h s') else ∅) u
  refine (Nat.cast_le.2 this).trans ?_
  push_cast
  refine sum_le_sum fun s' _ => ?_
  unfold hitS
  split_ifs
  · exact degCnt_newLabS_le z s' (h s') u
  · simp [degCnt]

theorem lineCnt_prevS_le (s : ℕ) (h : ℕ → Fin 2 → F) (l : F) :
    (lineCnt (prevS (T := T) z D s h) l : ℝ) ≤
      lineCnt D l + load (hitS (T := T) z) s h (Sum.inr l) := by
  unfold load prevS
  refine (Nat.cast_le.2 (lineCnt_union_le _ _ l)).trans ?_
  push_cast
  refine add_le_add le_rfl ?_
  have := lineCnt_biUnion_le (range s) (fun s' => if s' < T then newLabS z s' (h s') else ∅) l
  refine (Nat.cast_le.2 this).trans ?_
  push_cast
  refine sum_le_sum fun s' _ => ?_
  unfold hitS
  split_ifs
  · exact lineCnt_newLabS_le z s' (h s') l
  · simp [lineCnt]

theorem card_prevS_le (s : ℕ) (h : ℕ → Fin 2 → F) :
    (prevS (T := T) z D s h).card ≤ D.card + 180 * s := by
  unfold prevS
  refine (card_union_le _ _).trans (add_le_add le_rfl (card_biUnion_le.trans ?_))
  calc ∑ s' ∈ range s, (if s' < T then newLabS z s' (h s') else ∅).card
      ≤ ∑ s' ∈ range s, 180 := sum_le_sum fun s' _ => by
        split_ifs
        · exact card_image_le.trans_eq Shuf.card_newE
        · simp
    _ = 180 * s := by rw [sum_const, card_range, smul_eq_mul, mul_comm]

/-- **Exclusions in the shuffle algorithm.** -/
theorem card_candS_le (s : ℕ) (h : ℕ → Fin 2 → F) {Lm Dm : ℕ}
    (hL : ∀ l, lineCnt (prevS (T := T) z D s h) l ≤ Lm)
    (hD : ∀ u, degCnt (prevS (T := T) z D s h) u ≤ Dm) :
    ((candS π Gs (T := T) z s h).card : ℝ) ≤ (availS π Gs (T := T) z D s h).card +
      180 * (2 * (prevS (T := T) z D s h).card + (2 * Lm + 2 * Dm) * Fintype.card F) := by
  classical
  set A := candS π Gs (T := T) z s h
  have hsplit : A ⊆ availS π Gs (T := T) z D s h ∪
      (A.filter fun y => ∃ p ∈ Shuf.shape.N, Shuf.shape.lab (z s) y p ∈
        prevS (T := T) z D s h) := by
    intro y hy
    by_cases h1 : Disjoint (newLabS z s y) (prevS (T := T) z D s h)
    · exact mem_union_left _ (mem_filter.2 ⟨hy, h1⟩)
    · refine mem_union_right _ (mem_filter.2 ⟨hy, ?_⟩)
      obtain ⟨e, he1, he2⟩ := not_disjoint_iff.1 h1
      obtain ⟨p, hp, rfl⟩ := (mem_labs_iff Shuf.shape (z s) y e).1 he1
      exact ⟨p, hp, he2⟩
  have h1 := Shuf.shape.card_excl_le (z s) A (prevS (T := T) z D s h) (Lm := Lm) (Dm := Dm)
    (fun _ _ _ l => hL l) hD Shuf.newNonconst
  have hN : (Shuf.shape.N.card : ℝ) = 180 := by exact_mod_cast Shuf.card_newE
  rw [hN] at h1
  simp only [show (2 : ℕ) - 2 = 0 from rfl, show (2 : ℕ) - 1 = 1 from rfl, pow_one, pow_zero, mul_one] at h1
  have hc := (card_le_card hsplit).trans (card_union_le _ _)
  have hc' : (A.card : ℝ) ≤ (availS π Gs (T := T) z D s h).card +
      (A.filter fun y => ∃ p ∈ Shuf.shape.N, Shuf.shape.lab (z s) y p ∈
        prevS (T := T) z D s h).card := by exact_mod_cast hc
  norm_num
  linarith

/-- **The shuffle algorithm.** -/
theorem shuffle_run {Nc Bv Bl : ℝ} (hNc : 0 < Nc) (B : F ⊕ F → ℝ) {DD LD : ℕ}
    (hcount : ∀ s < T, Nc ≤ (candS π Gs (T := T) z s (fun _ _ => 0)).card)
    (hDD : ∀ u, degCnt D u ≤ DD) (hLD : ∀ l, lineCnt D l ≤ LD)
    (hBv : ∀ u, B (Sum.inl u) ≤ Bv) (hBl : ∀ l, B (Sum.inr l) ≤ Bl)
    (hexcl : 180 * (2 * (D.card + 180 * T) + (2 * (LD + Bl) + 2 * (DD + Bv)) *
        Fintype.card F) ≤ Nc / 2)
    (hB : ∀ h w, 180 * Real.log (Fintype.card (F ⊕ F)) +
      (Real.exp 1 - 1) * muTot (candS π Gs (T := T) z) (hitS (T := T) z) T h w ≤ B w) :
    ∃ h : ℕ → Fin 2 → F, (∀ s < T, h s ∈ availS π Gs (T := T) z D s h) ∧
      ∀ w, load (hitS (T := T) z) T h w ≤ 180 * Real.log (Fintype.card (F ⊕ F)) +
        (Real.exp 1 - 1) * muTot (candS π Gs (T := T) z) (hitS (T := T) z) T h w := by
  classical
  haveI : Nonempty F := ⟨0⟩
  refine exists_greedy_run (candS π Gs (T := T) z) (availS π Gs (T := T) z D) (hitS (T := T) z)
    (by norm_num : (0 : ℝ) < 180) (hitS_nonneg (T := T) z) (hitS_le (T := T) z) T B (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (availS_congr π Gs (T := T) z D) (availS_sub π Gs (T := T) z D) ?_ hB (fun _ _ => 0)
  intro s hs h hload
  obtain ⟨l0, hl0⟩ := exists_sup_eq (fun l => lineCnt (prevS (T := T) z D s h) l)
  obtain ⟨u0, hu0⟩ := exists_sup_eq (fun u => degCnt (prevS (T := T) z D s h) u)
  set Lm := (univ : Finset F).sup fun l => lineCnt (prevS (T := T) z D s h) l
  set Dm := (univ : Finset F).sup fun u => degCnt (prevS (T := T) z D s h) u
  have hLm : (Lm : ℝ) ≤ LD + Bl := by
    rw [hl0]
    have := lineCnt_prevS_le (T := T) z D s h l0
    have h2 := (hload _).trans (hBl l0)
    have h3 : (lineCnt D l0 : ℝ) ≤ LD := by exact_mod_cast hLD l0
    linarith
  have hDm : (Dm : ℝ) ≤ DD + Bv := by
    rw [hu0]
    have := degCnt_prevS_le (T := T) z D s h u0
    have h2 := (hload _).trans (hBv u0)
    have h3 : (degCnt D u0 : ℝ) ≤ DD := by exact_mod_cast hDD u0
    linarith
  have hc := card_candS_le π Gs (T := T) z D s h (Lm := Lm) (Dm := Dm)
    (fun l => le_sup (f := fun l => lineCnt (prevS (T := T) z D s h) l) (mem_univ l))
    (fun u => le_sup (f := fun u => degCnt (prevS (T := T) z D s h) u) (mem_univ u))
  have hprev : ((prevS (T := T) z D s h).card : ℝ) ≤ D.card + 180 * T := by
    have := card_prevS_le (T := T) z D s h
    have : ((prevS (T := T) z D s h).card : ℝ) ≤ D.card + 180 * s := by exact_mod_cast this
    have : (s : ℝ) ≤ T := by exact_mod_cast hs.le
    linarith
  have hF : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
  have hE : 180 * (2 * (prevS (T := T) z D s h).card + (2 * Lm + 2 * Dm) *
        (Fintype.card F : ℝ)) ≤
      180 * (2 * (D.card + 180 * T) + (2 * (LD + Bl) + 2 * (DD + Bv)) * Fintype.card F) := by
    gcongr
  have hcn : Nc ≤ (candS π Gs (T := T) z s h).card := by
    have := hcount s hs; unfold candS at this ⊢; exact this
  constructor
  · have : ((candS π Gs (T := T) z s h).card : ℝ) ≤ 2 * (availS π Gs (T := T) z D s h).card := by
      linarith
    exact_mod_cast this
  · rw [nonempty_iff_ne_empty]
    intro he
    rw [he, card_empty, Nat.cast_zero] at hc
    linarith

end Run

end Comp

end KeevashRAC
