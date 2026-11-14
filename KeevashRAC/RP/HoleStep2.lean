/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.HoleBounds
public import KeevashRAC.RP.HoleLadder

/-!
# Lemma 3.1, Step 2: the edge correction

Let `J` be an intgraph with `∂₁ J = 0` (in the proof, `J = J¹`).  We fix a decomposition of `J`
into alternating closed walks (`walks J`, from `exists_walk_decomp`) and the corresponding
ladder `lad J` of signed four-cycles (`HoleLadder.lean`).  The random choices of Step 2 are made
with the engine of `HoleChoice.lean`, with `T₂ = R + N` steps:

* steps `k < R` choose the rung vertices `r_k` (avoiding the at most `3` forbidden corners);
* step `R + j` (`j < N`) chooses the apex `x_j` of the `j`-th four-cycle `Q_j = abcd`, avoiding
  its four corners.

Then `Φ₂ = ∑_j ± x_j * Q_j`, where `x * (abcd) = {xab} - {xbc} + {xcd} - {xda}` (`cone`), so that
`∂₂ Φ₂ = ∑_j ± Q_j = J` (`bd2_Phi2`).  The positive part of `Φ₂` is dominated by
`Ψ₂ = ∑_j (|xab| + |xbc| + |xcd| + |xda|)` and, with the weights `w₂(k) = 2 mult(k)` (`k < R`),
`w₂(R + j) = 4`, the number of triangles of `Ψ₂` at `v` is `2 fix(v) + load₂(v)`
(`triCount_Psi2`), where `fix(v) ≤ |J|(v)` (`fix_le_absDeg`).  The total weight is
`∑_k w₂(k) = 8 N` (`sum_w2`) and `2 N ≤ ∑_v |J|(v)` (`two_N_le`).
-/

@[expose] public section

open Finset Pseudorandom Equiv

namespace Keevash

namespace Hole

variable {n : ℕ}

section Cone

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The cone `x * (abcd) = {xab} - {xbc} + {xcd} - {xda}` over a signed four-cycle. -/
def cone (x a b c d : V) : Finset V → ℤ :=
  ind {x, a, b} - ind {x, b, c} + ind {x, c, d} - ind {x, d, a}

/-- The four triangles of the cone, all with sign `+`. -/
def conePos (x a b c d : V) : Finset V → ℤ :=
  ind {x, a, b} + ind {x, b, c} + ind {x, c, d} + ind {x, d, a}

theorem bd2_cone {x a b c d : V} (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hxd : x ≠ d) {e : Finset V} (he : e.card = 2) :
    bd2 (cone x a b c d) e = cyc a b c d e := by
  unfold cone
  simp only [bd2_sub, bd2_add, Pi.sub_apply, Pi.add_apply]
  rw [bd2_ind (card_triple hxa hxb hab), bd2_ind (card_triple hxb hxc hbc),
    bd2_ind (card_triple hxc hxd hcd), bd2_ind (card_triple hxd hxa hda),
    triE_eq hxa hxb hab he, triE_eq hxb hxc hbc he, triE_eq hxc hxd hcd he,
    triE_eq hxd hxa hda he]
  simp only [cyc, Pi.sub_apply, Pi.add_apply]
  ring

omit [Fintype V] in
theorem ind_nonneg (e t : Finset V) : 0 ≤ ind e t := by
  unfold ind; split_ifs <;> norm_num

omit [Fintype V] in
theorem conePos_nonneg (x a b c d : V) (t : Finset V) : 0 ≤ conePos x a b c d t := by
  unfold conePos
  simp only [Pi.add_apply]
  have := ind_nonneg {x, a, b} t
  have := ind_nonneg {x, b, c} t
  have := ind_nonneg {x, c, d} t
  have := ind_nonneg {x, d, a} t
  linarith

omit [Fintype V] in
theorem smul_cone_le {s : ℤ} (hs : s = 1 ∨ s = -1) (x a b c d : V) (t : Finset V) :
    (s • cone x a b c d) t ≤ conePos x a b c d t := by
  unfold cone conePos
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  have := ind_nonneg {x, a, b} t
  have := ind_nonneg {x, b, c} t
  have := ind_nonneg {x, c, d} t
  have := ind_nonneg {x, d, a} t
  rcases hs with rfl | rfl <;> linarith

theorem triCount_conePos {x a b c d : V} (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hxd : x ≠ d) (v : V) :
    triCount (conePos x a b c d) v = 4 * (if x = v then 1 else 0) +
      2 * ((if a = v then 1 else 0) + (if b = v then 1 else 0) + (if c = v then 1 else 0) +
        (if d = v then 1 else 0)) := by
  unfold conePos
  rw [triCount_add, triCount_add, triCount_add, triCount_ind (card_triple hxa hxb hab),
    triCount_ind (card_triple hxb hxc hbc), triCount_ind (card_triple hxc hxd hcd),
    triCount_ind (card_triple hxd hxa hda), ite_mem_triple hxa hxb hab,
    ite_mem_triple hxb hxc hbc, ite_mem_triple hxc hxd hcd, ite_mem_triple hxd hxa hda]
  ring

end Cone

section LadderCount

variable {V : Type*} [Fintype V] [DecidableEq V] {D : Ladder V}

/-- Every corner is either a fixed vertex or one of the `R` rungs. -/
theorem corner_count (hD : D.WF) {j : ℕ} (hj : j < D.N) :
    ∑ k ∈ range D.R, (univ.filter fun c => D.cr j c = Sum.inr k).card +
      ∑ v, (univ.filter fun c => D.cr j c = Sum.inl v).card = 4 := by
  simp only [card_filter]
  rw [sum_comm, sum_comm (s := (univ : Finset V)), ← sum_add_distrib]
  have h1 : ∀ c : Fin 4, (∑ k ∈ range D.R, if D.cr j c = Sum.inr k then 1 else 0) +
      (∑ v, if D.cr j c = Sum.inl v then 1 else 0) = 1 := fun c => by
    rcases h : D.cr j c with u | i
    · simp
    · have := hD.cr_lt j hj c i h
      simp [this]
  rw [sum_congr rfl fun c _ => h1 c]
  simp

/-- `∑_{k < R} mult(k) + ∑_v fix(v) = 4 N`. -/
theorem sum_mult_add_sum_fix (hD : D.WF) :
    ∑ k ∈ range D.R, D.mult k + ∑ v, D.fix v = 4 * D.N := by
  unfold Ladder.mult Ladder.fix
  rw [sum_comm, sum_comm (s := (univ : Finset V)), ← sum_add_distrib,
    sum_congr rfl fun j hj => corner_count hD (mem_range.1 hj)]
  simp [mul_comm]

omit [Fintype V] in
/-- The corners of four-cycle `j` equal to `v`: fixed ones plus rungs mapped to `v`. -/
theorem sum_corner_eq (hD : D.WF) (r : ℕ → V) {j : ℕ} (hj : j < D.N) (v : V) :
    (∑ c : Fin 4, if D.corner r j c = v then (1 : ℤ) else 0) =
      ((univ.filter fun c => D.cr j c = Sum.inl v).card : ℤ) +
        ∑ k ∈ range D.R, ((univ.filter fun c => D.cr j c = Sum.inr k).card : ℤ) *
          (if r k = v then 1 else 0) := by
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  unfold Ladder.corner
  rcases h : D.cr j c with u | i
  · simp only [Corner.eval, Sum.elim_inl, id, Sum.inl.injEq, reduceCtorEq, ite_false,
      zero_mul, sum_const_zero, add_zero]
    exact if_congr Iff.rfl rfl rfl
  · have := hD.cr_lt j hj c i h
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb])
      (fun h' => absurd (mem_range.2 this) h')]
    simp only [Corner.eval, Sum.elim_inr, reduceCtorEq, ite_false, zero_add, ite_true, one_mul]
    exact if_congr Iff.rfl rfl rfl

omit [Fintype V] in
/-- Summing over the four-cycles: `∑_j #{c : corner_j(c) = v} = fix(v) + ∑_k mult(k) [r_k = v]`. -/
theorem sum_sum_corner_eq (hD : D.WF) (r : ℕ → V) (v : V) :
    (∑ j ∈ range D.N, ∑ c : Fin 4, if D.corner r j c = v then (1 : ℤ) else 0) =
      (D.fix v : ℤ) + ∑ k ∈ range D.R, (D.mult k : ℤ) * (if r k = v then 1 else 0) := by
  rw [sum_congr rfl fun j hj => sum_corner_eq hD r (mem_range.1 hj) v, sum_add_distrib, sum_comm]
  unfold Ladder.fix Ladder.mult
  push_cast
  simp only [sum_mul]

end LadderCount

/-! ### The random construction -/

/-- A decomposition of `J` into alternating closed walks (empty if `∂₁ J ≠ 0`). -/
noncomputable def walks (J : Finset (Fin n) → ℤ) : List (Walk (Fin n)) :=
  if h : ∀ v, deg v J = 0 then Classical.choose (exists_walk_decomp J h) else []

/-- The ladder of four-cycles of `J`. -/
noncomputable def lad (J : Finset (Fin n) → ℤ) : Ladder (Fin n) := Ladder.ofList (walks J)

/-- The forbidden sets of Step 2: rung `k < R` avoids its forbidden corners, apex `R + j`
avoids the four corners of four-cycle `j`. -/
def rule2 (D : Ladder (Fin n)) : Rule n := fun k h =>
  if k < D.R then (D.fb k).image (Corner.eval h)
  else univ.image fun c => Corner.eval h (D.cr (k - D.R) c)

/-- The number of random choices of Step 2. -/
noncomputable def T2 (J : Finset (Fin n) → ℤ) : ℕ := (lad J).R + (lad J).N

/-- The weights of Step 2. -/
noncomputable def w2 (D : Ladder (Fin n)) (k : ℕ) : ℝ := if k < D.R then 2 * D.mult k else 4

variable [NeZero n]

/-- The rung vertices. -/
noncomputable def rung (J : Finset (Fin n) → ℤ) (ω : Fin (T2 J) → Perm (Fin n)) : ℕ → Fin n :=
  choice (rule2 (lad J)) ω

/-- The apex of four-cycle `j`. -/
noncomputable def apex (J : Finset (Fin n) → ℤ) (ω : Fin (T2 J) → Perm (Fin n)) (j : ℕ) :
    Fin n :=
  choice (rule2 (lad J)) ω ((lad J).R + j)

/-- The corners of four-cycle `j`. -/
noncomputable def qc (J : Finset (Fin n) → ℤ) (ω : Fin (T2 J) → Perm (Fin n)) (j : ℕ)
    (c : Fin 4) : Fin n :=
  (lad J).corner (rung J ω) j c

/-- `Φ₂ = ∑_j ± x_j * Q_j`. -/
noncomputable def Phi2 (J : Finset (Fin n) → ℤ) (ω : Fin (T2 J) → Perm (Fin n)) :
    Finset (Fin n) → ℤ :=
  ∑ j ∈ range (lad J).N, (lad J).sg j •
    cone (apex J ω j) (qc J ω j 0) (qc J ω j 1) (qc J ω j 2) (qc J ω j 3)

/-- `Ψ₂`: the triangles of Step 2, all with sign `+`. -/
noncomputable def Psi2 (J : Finset (Fin n) → ℤ) (ω : Fin (T2 J) → Perm (Fin n)) :
    Finset (Fin n) → ℤ :=
  ∑ j ∈ range (lad J).N,
    conePos (apex J ω j) (qc J ω j 0) (qc J ω j 1) (qc J ω j 2) (qc J ω j 3)

omit [NeZero n] in
theorem walks_closed (J : Finset (Fin n) → ℤ) : ∀ W ∈ walks J, W.IsClosed := by
  unfold walks
  split_ifs with h
  · exact (Classical.choose_spec (exists_walk_decomp J h)).1
  · simp

omit [NeZero n] in
theorem walks_sum {J : Finset (Fin n) → ℤ} (hdeg : ∀ v, deg v J = 0) {e : Finset (Fin n)}
    (he : e.card = 2) : ((walks J).map Walk.sum).sum e = J e := by
  unfold walks
  split_ifs
  exact (Classical.choose_spec (exists_walk_decomp J hdeg)).2.1 e he

omit [NeZero n] in
theorem walks_occ (J : Finset (Fin n) → ℤ) (v : Fin n) :
    ((((walks J).map fun W => 2 * W.occ v).sum : ℕ) : ℤ) ≤ absDeg J v := by
  unfold walks
  split_ifs with h
  · exact (Classical.choose_spec (exists_walk_decomp J h)).2.2 v
  · simpa using absDeg_nonneg J v

omit [NeZero n] in
theorem lad_spec (J : Finset (Fin n) → ℤ) :
    (lad J).WF ∧ (∀ r, (lad J).total r = ((walks J).map Walk.sum).sum) ∧
      (lad J).N = ((walks J).map fun W => 2 * W.m).sum ∧
      ∀ v, (lad J).fix v = ((walks J).map fun W => 2 * W.occ v).sum :=
  ofList_spec (walks J) (walks_closed J)

omit [NeZero n] in
theorem lad_WF (J : Finset (Fin n) → ℤ) : (lad J).WF := (lad_spec J).1

omit [NeZero n] in
/-- `fix(v) ≤ |J|(v)`. -/
theorem fix_le_absDeg (J : Finset (Fin n) → ℤ) (v : Fin n) : ((lad J).fix v : ℤ) ≤ absDeg J v := by
  rw [(lad_spec J).2.2.2 v]
  exact walks_occ J v

omit [NeZero n] in
/-- `2 N = ∑_v fix(v) ≤ ∑_v |J|(v)`. -/
theorem two_N_eq (J : Finset (Fin n) → ℤ) : (2 * (lad J).N : ℤ) = ∑ v, ((lad J).fix v : ℤ) := by
  rw [sum_congr rfl fun v _ => by rw [(lad_spec J).2.2.2 v], (lad_spec J).2.2.1]
  have : ∀ l : List (Walk (Fin n)), (2 * ((l.map fun W => 2 * W.m).sum : ℕ) : ℤ) =
      ∑ v, (((l.map fun W => 2 * W.occ v).sum : ℕ) : ℤ) := by
    intro l
    induction l with
    | nil => simp
    | cons W l ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, sum_add_distrib,
        mul_add, ← ih, ← mul_sum]
      rw [sum_occ]
      push_cast
      ring
  exact this _

omit [NeZero n] in
theorem two_N_le (J : Finset (Fin n) → ℤ) : (2 * (lad J).N : ℤ) ≤ ∑ v, absDeg J v := by
  rw [two_N_eq]
  exact sum_le_sum fun v _ => fix_le_absDeg J v

omit [NeZero n] in
theorem rule2_card (J : Finset (Fin n) → ℤ) (k : ℕ) (h : ℕ → Fin n) :
    (rule2 (lad J) k h).card ≤ 4 := by
  unfold rule2
  split_ifs
  · exact card_image_le.trans ((lad_WF J).fb_card k |>.trans (by norm_num))
  · exact card_image_le.trans (by simp)

omit [NeZero n] in
theorem rule2_of_lt {D : Ladder (Fin n)} {k : ℕ} (hk : k < D.R) (h : ℕ → Fin n) :
    rule2 D k h = (D.fb k).image (Corner.eval h) := by
  simp [rule2, hk]

omit [NeZero n] in
theorem rule2_of_ge {D : Ladder (Fin n)} {k : ℕ} (hk : D.R ≤ k) (h : ℕ → Fin n) :
    rule2 D k h = univ.image fun c => Corner.eval h (D.cr (k - D.R) c) := by
  simp [rule2, show ¬ k < D.R by omega]

theorem eval_pre_eq {J : Finset (Fin n) → ℤ} (ω : Fin (T2 J) → Perm (Fin n)) {k : ℕ}
    {c : Fin n ⊕ ℕ} (hc : ∀ i, c = Sum.inr i → i < k) :
    Corner.eval (pre (rule2 (lad J)) ω k) c = Corner.eval (rung J ω) c := by
  rcases c with u | i
  · rfl
  · exact pre_apply_of_lt (rule2 (lad J)) ω (hc i rfl)

theorem rung_valid (hn : 5 ≤ n) (J : Finset (Fin n) → ℤ) (ω : Fin (T2 J) → Perm (Fin n)) :
    (lad J).Valid (rung J ω) := by
  intro k hk c hc
  have hT : k < T2 J := by unfold T2; omega
  have hc4 := rule2_card J k (pre (rule2 (lad J)) ω k)
  have h := choice_notMem (rule2 (lad J)) ω hT (by omega)
  rw [rule2_of_lt hk] at h
  intro heq
  apply h
  rw [mem_image]
  refine ⟨c, hc, ?_⟩
  rw [eval_pre_eq ω fun i hi => (lad_WF J).fb_lt k i (hi ▸ hc)]
  exact heq.symm

theorem apex_ne (hn : 5 ≤ n) (J : Finset (Fin n) → ℤ) (ω : Fin (T2 J) → Perm (Fin n)) {j : ℕ}
    (hj : j < (lad J).N) (c : Fin 4) : apex J ω j ≠ qc J ω j c := by
  have hT : (lad J).R + j < T2 J := by unfold T2; omega
  have hc4 := rule2_card J ((lad J).R + j) (pre (rule2 (lad J)) ω ((lad J).R + j))
  have h := choice_notMem (rule2 (lad J)) ω hT (by omega)
  rw [rule2_of_ge (by omega), show (lad J).R + j - (lad J).R = j by omega] at h
  intro heq
  apply h
  rw [mem_image]
  refine ⟨c, mem_univ _, ?_⟩
  rw [eval_pre_eq ω fun i hi => by
    have := (lad_WF J).cr_lt j hj c i hi; omega]
  exact heq.symm

theorem qc_nondeg (hn : 5 ≤ n) (J : Finset (Fin n) → ℤ) (ω : Fin (T2 J) → Perm (Fin n)) {j : ℕ}
    (hj : j < (lad J).N) :
    qc J ω j 0 ≠ qc J ω j 1 ∧ qc J ω j 1 ≠ qc J ω j 2 ∧ qc J ω j 2 ≠ qc J ω j 3 ∧
      qc J ω j 3 ≠ qc J ω j 0 :=
  (lad_WF J).nondeg _ (rung_valid hn J ω) j hj

/-- **Step 2 corrects all edges**: `∂₂ Φ₂ = J` on edges. -/
theorem bd2_Phi2 (hn : 5 ≤ n) {J : Finset (Fin n) → ℤ} (hdeg : ∀ v, deg v J = 0)
    (ω : Fin (T2 J) → Perm (Fin n)) {e : Finset (Fin n)} (he : e.card = 2) :
    bd2 (Phi2 J ω) e = J e := by
  rw [← walks_sum hdeg he, ← (lad_spec J).2.1 (rung J ω)]
  unfold Phi2 Ladder.total
  rw [bd2_sum, Finset.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  obtain ⟨h1, h2, h3, h4⟩ := qc_nondeg hn J ω hj'
  rw [bd2_zsmul, Pi.smul_apply, Pi.smul_apply,
    bd2_cone h1 h2 h3 h4 (apex_ne hn J ω hj' 0) (apex_ne hn J ω hj' 1) (apex_ne hn J ω hj' 2)
      (apex_ne hn J ω hj' 3) he]
  rfl

omit [NeZero n] in
theorem sg_pm' (J : Finset (Fin n) → ℤ) {j : ℕ} (hj : j < (lad J).N) :
    (lad J).sg j = 1 ∨ (lad J).sg j = -1 := (lad_WF J).sg_pm j hj

theorem Phi2_le_Psi2 (J : Finset (Fin n) → ℤ) (ω : Fin (T2 J) → Perm (Fin n))
    (t : Finset (Fin n)) : Phi2 J ω t ≤ Psi2 J ω t := by
  unfold Phi2 Psi2
  rw [Finset.sum_apply, Finset.sum_apply]
  exact sum_le_sum fun j hj => smul_cone_le (sg_pm' J (mem_range.1 hj)) _ _ _ _ _ t

theorem Psi2_nonneg (J : Finset (Fin n) → ℤ) (ω : Fin (T2 J) → Perm (Fin n))
    (t : Finset (Fin n)) : 0 ≤ Psi2 J ω t := by
  unfold Psi2
  rw [Finset.sum_apply]
  exact sum_nonneg fun j _ => conePos_nonneg _ _ _ _ _ t

/-- The load of Step 2: `load₂(v) = ∑_{k < R} 2 mult(k) [r_k = v] + ∑_{j < N} 4 [x_j = v]`. -/
theorem load2_eq (J : Finset (Fin n) → ℤ) (ω : Fin (T2 J) → Perm (Fin n)) (v : Fin n) :
    load (rule2 (lad J)) (w2 (lad J)) ω v =
      ((∑ k ∈ range (lad J).R, 2 * ((lad J).mult k : ℤ) * (if rung J ω k = v then 1 else 0) +
        ∑ j ∈ range (lad J).N, 4 * (if apex J ω j = v then 1 else 0) : ℤ) : ℝ) := by
  rw [load_eq_sum_range]
  unfold T2
  rw [sum_range_add]
  push_cast
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    simp [w2, mem_range.1 hk]
    rfl
  · refine sum_congr rfl fun j _ => ?_
    simp [w2]
    rfl

/-- **Triangle count of Step 2**: `#{triangles of Ψ₂ at v} = 2 fix(v) + load₂(v)`. -/
theorem triCount_Psi2 (hn : 5 ≤ n) (J : Finset (Fin n) → ℤ) (ω : Fin (T2 J) → Perm (Fin n))
    (v : Fin n) : (triCount (Psi2 J ω) v : ℝ) =
      2 * ((lad J).fix v : ℝ) + load (rule2 (lad J)) (w2 (lad J)) ω v := by
  rw [load2_eq]
  have h : triCount (Psi2 J ω) v = ∑ j ∈ range (lad J).N,
      (4 * (if apex J ω j = v then 1 else 0) +
        2 * ∑ c : Fin 4, if (lad J).corner (rung J ω) j c = v then (1 : ℤ) else 0) := by
    unfold Psi2
    rw [triCount_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    obtain ⟨h1, h2, h3, h4⟩ := qc_nondeg hn J ω hj'
    rw [triCount_conePos h1 h2 h3 h4 (apex_ne hn J ω hj' 0) (apex_ne hn J ω hj' 1)
      (apex_ne hn J ω hj' 2) (apex_ne hn J ω hj' 3), Fin.sum_univ_four]
    rfl
  have h2 := sum_sum_corner_eq (lad_WF J) (rung J ω) v
  rw [h, sum_add_distrib, ← mul_sum, ← mul_sum, h2]
  push_cast
  simp only [mul_assoc, ← mul_sum]
  ring

omit [NeZero n] in
/-- The total weight of Step 2 is `8 N`. -/
theorem sum_w2 (J : Finset (Fin n) → ℤ) : ∑ k ∈ range (T2 J), w2 (lad J) k = 8 * (lad J).N := by
  have h1 := sum_mult_add_sum_fix (lad_WF J)
  have h2 := two_N_eq J
  have h3 : ∑ k ∈ range (lad J).R, ((lad J).mult k : ℤ) = 2 * (lad J).N := by
    have : (∑ k ∈ range (lad J).R, ((lad J).mult k : ℤ)) + ∑ v, ((lad J).fix v : ℤ) =
        4 * (lad J).N := by exact_mod_cast h1
    linarith
  unfold T2
  rw [sum_range_add]
  have e1 : ∑ k ∈ range (lad J).R, w2 (lad J) k = ∑ k ∈ range (lad J).R,
      2 * ((lad J).mult k : ℝ) := sum_congr rfl fun k hk => by simp [w2, mem_range.1 hk]
  have e2 : ∑ j ∈ range (lad J).N, w2 (lad J) ((lad J).R + j) = ∑ j ∈ range (lad J).N, 4 :=
    sum_congr rfl fun j _ => by simp [w2]
  have h3r : ∑ k ∈ range (lad J).R, ((lad J).mult k : ℝ) = 2 * (lad J).N := by exact_mod_cast h3
  rw [e1, e2, ← mul_sum, h3r]
  simp
  ring

omit [NeZero n] in
theorem w2_nonneg (D : Ladder (Fin n)) (k : ℕ) : 0 ≤ w2 D k := by
  unfold w2; split_ifs <;> positivity

omit [NeZero n] in
theorem w2_le (J : Finset (Fin n) → ℤ) (k : ℕ) : w2 (lad J) k ≤ 8 := by
  unfold w2
  split_ifs
  · have := (lad_WF J).mult_le k
    have : ((lad J).mult k : ℝ) ≤ 4 := by exact_mod_cast this
    linarith
  · norm_num

end Hole

end Keevash
