/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.OctahedralExt

/-! # Degree bookkeeping along a run of the Octahedral Elimination Algorithm

* `degX_union_newEdges_le`, `pairCnt_fixed1`, `pairCnt_fixed2`: adding the new edges of an
  octahedron raises the degree of `v` by at most `2 [v ∈ a] + 4 [v ∈ y]` (Phase I) and
  `[v = a] + [v = b] + 2 [v = x] + 4 [v = y₀] + 4 [v = y₁] + 2 [v = x']` (Phase II).
* `potA s v = deg_{U₁}(v) + 4 · #{(m, j) : top m = y, y j = v}`: the Phase I potential.  The
  second term pays in advance for the Phase II edges at `v` through the new vertices `x, x'` of
  shallow triangles.
* `inc1`, `inc2`: the random increments (functions of the configuration chosen at a step);
  `detAt`: the deterministic part of the Phase II increments.
* `path_bound`: along every run, `potA ≤ ∑ inc1` and `deg_{U₂} ≤ ∑ (detAt + inc2)`.
* `sum_detAt_le`: `∑_k detAt k v ≤ 2 listDeg v + 4 topCnt v`.
-/

@[expose] public section

namespace Keevash

namespace Octa

open Finset Pseudorandom Equiv

variable {n : ℕ}

/-! ### Counting coordinates -/

/-- The number of coordinates of `y` equal to `v`. -/
def cntEq (y : Fin 3 → Fin n) (v : Fin n) : ℕ := (univ.filter fun j => y j = v).card

theorem cntEq_le_three (y : Fin 3 → Fin n) (v : Fin n) : cntEq y v ≤ 3 :=
  (card_filter_le _ _).trans (by simp)

theorem cntEq_eq_sum (y : Fin 3 → Fin n) (v : Fin n) :
    cntEq y v = (if y 0 = v then 1 else 0) + (if y 1 = v then 1 else 0) +
      (if y 2 = v then 1 else 0) := by
  rw [cntEq, card_filter, Fin.sum_univ_three]

theorem cntEq_le_mem {y : Fin 3 → Fin n} (hy : Function.Injective y) (v : Fin n) :
    cntEq y v ≤ if v ∈ triSet y then 1 else 0 := by
  split_ifs with hv
  · rw [cntEq, card_le_one]
    intro i hi j hj
    simp only [mem_filter, mem_univ, true_and] at hi hj
    exact hy (hi.trans hj.symm)
  · rw [Nat.le_zero, cntEq, card_eq_zero, filter_eq_empty_iff]
    intro j _ hj
    apply hv
    subst hj
    simp only [triSet, mem_insert, mem_singleton]
    fin_cases j <;> simp

/-! ### Degree increase from the new edges of an octahedron -/

/-- The number of ordered new pairs `(p, q)` with `φ p = v`. -/
def pairCnt (φ : Pos → Fin n) (F : Finset Pos) (v : Fin n) : ℕ :=
  ((newPairs F).filter fun pq => φ pq.1 = v).card

theorem degX_union_newEdges_le (U : Finset (Sym2 (Fin n))) (φ : Pos → Fin n) (F : Finset Pos)
    (v : Fin n) : degX (U ∪ newEdges φ F) v ≤ degX U v + pairCnt φ F v := by
  unfold degX CoverStep.degIn
  calc (univ.filter fun w => s(v, w) ∈ U ∪ newEdges φ F).card
      ≤ ((univ.filter fun w => s(v, w) ∈ U) ∪ (univ.filter fun w => s(v, w) ∈ newEdges φ F)).card :=
        card_le_card (by intro w; simp)
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := by
        refine Nat.add_le_add_left ?_ _
        refine le_trans (card_le_card ?_) (card_image_le (f := fun pq : Pos × Pos => φ pq.2)
          (s := (newPairs F).filter fun pq => φ pq.1 = v))
        intro w hw
        simp only [mem_filter, mem_univ, true_and] at hw
        obtain ⟨p, q, h1, h2, he⟩ := mem_newEdges_iff.1 hw
        rw [mem_image]
        rcases Sym2.eq_iff.1 he with ⟨hp, hq⟩ | ⟨hp, hq⟩
        · exact ⟨(p, q), mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h1, h2⟩, hp⟩, hq⟩
        · exact ⟨(q, p), mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, Ne.symm h1,
            fun h => h2 ⟨h.2, h.1⟩⟩, hq⟩, hp⟩

theorem pairCnt_eq (φ : Pos → Fin n) (F : Finset Pos) (v : Fin n) :
    pairCnt φ F v = ∑ p : Pos, if φ p = v then ((newPairs F).filter fun pq => pq.1 = p).card
      else 0 := by
  rw [pairCnt, card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun p _ => ?_
  rw [filter_filter]
  split_ifs with h
  · congr 1
    exact filter_congr fun pq _ => ⟨fun h' => h'.2, fun h' => ⟨h' ▸ h, h'⟩⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro pq - ⟨h1, h2⟩
    exact h (h2 ▸ h1)

theorem partners1 : ∀ p : Pos,
    ((newPairs fixed1).filter fun pq => pq.1 = p).card = if p.2 = 0 then 2 else 4 := by
  decide

theorem partners2 : ∀ p : Pos, ((newPairs fixed2).filter fun pq => pq.1 = p).card =
    if p = (0, 0) ∨ p = (1, 0) then 1 else if p.1 = 2 then 2 else 4 := by
  decide

theorem pairCnt_fixed1 (a y : Fin 3 → Fin n) (v : Fin n) :
    pairCnt (emb a y) fixed1 v = 2 * cntEq a v + 4 * cntEq y v := by
  rw [pairCnt_eq, Fintype.sum_prod_type, cntEq_eq_sum, cntEq_eq_sum]
  simp only [partners1, Fin.sum_univ_three, Fin.sum_univ_two, emb_bot, emb_top]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
  split_ifs <;> omega

theorem pairCnt_fixed2 (bt y : Fin 3 → Fin n) (x' v : Fin n) :
    pairCnt (emb bt (top2 y x')) fixed2 v = (if bt 0 = v then 1 else 0) +
      (if bt 1 = v then 1 else 0) + 2 * (if bt 2 = v then 1 else 0) +
      4 * ((if y 0 = v then 1 else 0) + (if y 1 = v then 1 else 0)) +
      2 * (if x' = v then 1 else 0) := by
  rw [pairCnt_eq, Fintype.sum_prod_type]
  simp only [partners2, Fin.sum_univ_three, Fin.sum_univ_two, emb_bot, emb_top, top2_zero,
    top2_one, top2_two]
  simp only [Fin.isValue, Prod.mk.injEq, and_true, true_and, and_false, or_false, false_or,
    ↓reduceIte, one_ne_zero, zero_ne_one]
  split_ifs <;> simp_all <;> omega

/-! ### The potential and the increments -/

variable {t r : ℕ}

/-- `∑_m #{j : top m = y, y j = v}`. -/
def topCnt (s : St n t) (v : Fin n) : ℕ := ∑ m, ((s.top m).map fun y => cntEq y v).getD 0

/-- The Phase I potential `deg_{U₁}(v) + 4 topCnt v`. -/
def potA (s : St n t) (v : Fin n) : ℕ := degX s.U₁ v + 4 * topCnt s v

variable (tri : Fin t → Fin 3 → Fin n) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3))

/-- The deterministic part of the degree increase at `v` in Phase II step `k`:
`[v = a] + [v = b] + 2 [v = x] + 2 [v = x']`. -/
def detAt (s : St n t) (k : Fin (t + r)) (v : Fin n) : ℕ :=
  if hk : (k : ℕ) < t then 0 else
    have hk' : (k : ℕ) - t < r := by omega
    (if tri (pr ⟨k - t, hk'⟩).1.1 ((pr ⟨k - t, hk'⟩).1.2 + 1) = v then 1 else 0) +
    (if tri (pr ⟨k - t, hk'⟩).1.1 ((pr ⟨k - t, hk'⟩).1.2 + 2) = v then 1 else 0) +
    2 * ((s.top (pr ⟨k - t, hk'⟩).1.1).map
      fun w => if w (pr ⟨k - t, hk'⟩).1.2 = v then 1 else 0).getD 0 +
    2 * ((s.top (pr ⟨k - t, hk'⟩).2.1).map
      fun w => if w (pr ⟨k - t, hk'⟩).2.2 = v then 1 else 0).getD 0

variable (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] (Q : Fin (t + r) → St n t → Cfg n → Prop)

/-- The Phase I increment at `v`: `2 [v ∈ tri k] + 8 [v ∈ y]` for the chosen top row `y`. -/
noncomputable def inc1 (v : Fin n) (k : Fin (t + r)) (ω : Fin (t + r) → Perm (Cfg n)) : ℝ :=
  if hk : (k : ℕ) < t then
    ((chosen Gs Q tri pr k ω).map fun y => ((2 * cntEq (tri ⟨k, hk⟩) v + 8 * cntEq y v : ℕ) : ℝ)).getD 0
  else 0

/-- The random part `4 ([v = y₀] + [v = y₁])` of the Phase II increment at `v`. -/
noncomputable def inc2 (v : Fin n) (k : Fin (t + r)) (ω : Fin (t + r) → Perm (Cfg n)) : ℝ :=
  if (k : ℕ) < t then 0 else
    ((chosen Gs Q tri pr k ω).map fun y =>
      ((4 * ((if y 0 = v then 1 else 0) + (if y 1 = v then 1 else 0)) : ℕ) : ℝ)).getD 0

theorem inc1_nonneg (v : Fin n) (k : Fin (t + r)) (ω : Fin (t + r) → Perm (Cfg n)) :
    0 ≤ inc1 tri pr Gs Q v k ω := by
  unfold inc1
  split_ifs
  · cases chosen Gs Q tri pr k ω <;>
      simp only [Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, le_refl] <;>
      positivity
  · exact le_rfl

theorem inc2_nonneg (v : Fin n) (k : Fin (t + r)) (ω : Fin (t + r) → Perm (Cfg n)) :
    0 ≤ inc2 tri pr Gs Q v k ω := by
  unfold inc2
  split_ifs
  · exact le_rfl
  · cases chosen Gs Q tri pr k ω <;>
      simp only [Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, le_refl] <;>
      positivity

theorem inc1_le (v : Fin n) (k : Fin (t + r)) (ω : Fin (t + r) → Perm (Cfg n)) :
    inc1 tri pr Gs Q v k ω ≤ 30 := by
  unfold inc1
  split_ifs with hk
  · cases chosen Gs Q tri pr k ω with
    | none => simp
    | some y =>
      simp only [Option.map_some, Option.getD_some]
      have h1 := cntEq_le_three (tri ⟨k, hk⟩) v
      have h2 := cntEq_le_three y v
      have : 2 * cntEq (tri ⟨k, hk⟩) v + 8 * cntEq y v ≤ 30 := by omega
      exact_mod_cast this
  · norm_num

theorem inc2_le (v : Fin n) (k : Fin (t + r)) (ω : Fin (t + r) → Perm (Cfg n)) :
    inc2 tri pr Gs Q v k ω ≤ 8 := by
  unfold inc2
  split_ifs
  · norm_num
  · cases chosen Gs Q tri pr k ω with
    | none => simp
    | some y =>
      simp only [Option.map_some, Option.getD_some]
      have : 4 * ((if y 0 = v then 1 else 0) + (if y 1 = v then 1 else 0)) ≤ 8 := by
        split_ifs <;> omega
      exact_mod_cast this

theorem inc1_adapted (v : Fin n) (k : Fin (t + r)) :
    Adapted ((k : ℕ) + 1) (inc1 tri pr Gs Q v k) := by
  intro ω ω' h
  unfold inc1
  rw [chosen_adapted Gs Q tri pr k ω ω' h]

theorem inc2_adapted (v : Fin n) (k : Fin (t + r)) :
    Adapted ((k : ℕ) + 1) (inc2 tri pr Gs Q v k) := by
  intro ω ω' h
  unfold inc2
  rw [chosen_adapted Gs Q tri pr k ω ω' h]

/-! ### The path bound -/

theorem detAt_of_lt (s : St n t) {k : Fin (t + r)} (hk : (k : ℕ) < t) (v : Fin n) :
    detAt tri pr s k v = 0 := by
  simp [detAt, hk]

theorem inc2_of_lt {k : Fin (t + r)} (hk : (k : ℕ) < t) (v : Fin n)
    (ω : Fin (t + r) → Perm (Cfg n)) : inc2 tri pr Gs Q v k ω = 0 := by
  simp [inc2, hk]

theorem inc1_of_ge {k : Fin (t + r)} (hk : ¬ (k : ℕ) < t) (v : Fin n)
    (ω : Fin (t + r) → Perm (Cfg n)) : inc1 tri pr Gs Q v k ω = 0 := by
  simp [inc1, hk]

theorem topCnt_update_none (s : St n t) (U U' : Finset (Sym2 (Fin n))) (m : Fin t)
    (hm : s.top m = none) (y : Cfg n) (v : Fin n) :
    topCnt (⟨U, U', Function.update s.top m (some y)⟩ : St n t) v = topCnt s v + cntEq y v := by
  unfold topCnt
  dsimp only
  rw [← sum_erase_add _ _ (mem_univ m), ← sum_erase_add _ _ (mem_univ m), Function.update_self, hm]
  simp only [Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, add_zero]
  congr 1
  exact sum_congr rfl fun m' hm' => by rw [Function.update_of_ne (ne_of_mem_erase hm')]

omit [DecidableRel Gs.Adj] in
theorem detAt_congr {s s' : St n t} (h : s.top = s'.top) (k : Fin (t + r)) (v : Fin n) :
    detAt tri pr s k v = detAt tri pr s' k v := by
  unfold detAt; rw [h]

omit [DecidableRel Gs.Adj] in
theorem stepEmb_of_ge {k : Fin (t + r)} (hk : ¬ (k : ℕ) < t) {s : St n t} (y : Cfg n)
    {w w' : Cfg n} (hw : s.top (pr ⟨k - t, by have := k.2; omega⟩).1.1 = some w)
    (hw' : s.top (pr ⟨k - t, by have := k.2; omega⟩).2.1 = some w') :
    stepEmb tri pr k s y = some (emb (base2 (tri (pr ⟨k - t, by have := k.2; omega⟩).1.1)
      (pr ⟨k - t, by have := k.2; omega⟩).1.2 (w (pr ⟨k - t, by have := k.2; omega⟩).1.2))
      (top2 y (w' (pr ⟨k - t, by have := k.2; omega⟩).2.2))) := by
  simp [stepEmb, hk, hw, hw']

/-- **Path bound**: along every run, `potA ≤ ∑ inc1` and `deg_{U₂} ≤ ∑ (detAt + inc2)`. -/
theorem path_bound (v : Fin n) (ω : Fin (t + r) → Perm (Cfg n)) :
    ∀ k, k ≤ t + r → ∀ s, run Gs Q tri pr k ω = some s →
      (potA s v : ℝ) ≤ ∑ j ∈ univ.filter (fun j : Fin (t + r) => (j : ℕ) < k),
        inc1 tri pr Gs Q v j ω ∧
      (degX s.U₂ v : ℝ) ≤ ∑ j ∈ univ.filter (fun j : Fin (t + r) => (j : ℕ) < k),
        ((detAt tri pr s j v : ℝ) + inc2 tri pr Gs Q v j ω)
  | 0, _, s, hs => by
    simp only [run, Option.some.injEq] at hs
    subst hs
    simp [potA, topCnt, initSt, degX, CoverStep.degIn]
  | k + 1, hk, s', hs' => by
    set kk : Fin (t + r) := ⟨k, by omega⟩ with hkk
    obtain ⟨s, y, hs, hy, rfl⟩ := exists_step_of_run Gs Q tri pr (k := kk) hs'
    obtain ⟨ih1, ih2⟩ := path_bound v ω k (by omega) s hs
    have hfilt : univ.filter (fun j : Fin (t + r) => (j : ℕ) < k + 1) =
        insert kk (univ.filter (fun j : Fin (t + r) => (j : ℕ) < k)) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, hkk]
      omega
    have hnot : kk ∉ univ.filter (fun j : Fin (t + r) => (j : ℕ) < k) := by simp [hkk]
    by_cases hkt : k < t
    · -- Phase I
      have hφ := stepEmb_of_lt (tri := tri) (pr := pr) (k := kk) hkt s y
      rw [nextSt_of_lt hkt hφ]
      have hnone : s.top ⟨k, hkt⟩ = none := top_none Gs Q k s hs ⟨k, hkt⟩ le_rfl
      constructor
      · rw [hfilt, sum_insert hnot]
        have hinc : inc1 tri pr Gs Q v kk ω =
            ((2 * cntEq (tri ⟨k, hkt⟩) v + 8 * cntEq y v : ℕ) : ℝ) := by
          unfold inc1
          rw [dif_pos (show (kk : ℕ) < t from hkt), hy]
          rfl
        have hdeg := degX_union_newEdges_le s.U₁ (emb (tri ⟨k, hkt⟩) y) fixed1 v
        rw [pairCnt_fixed1] at hdeg
        have htop := topCnt_update_none s (s.U₁ ∪ newEdges (emb (tri ⟨k, hkt⟩) y) fixed1) s.U₂
          ⟨k, hkt⟩ hnone y v
        unfold potA at ih1 ⊢
        rw [htop, hinc]
        dsimp only
        have : degX (s.U₁ ∪ newEdges (emb (tri ⟨k, hkt⟩) y) fixed1) v +
            4 * (topCnt s v + cntEq y v) ≤
            (2 * cntEq (tri ⟨k, hkt⟩) v + 8 * cntEq y v) + (degX s.U₁ v + 4 * topCnt s v) := by
          omega
        have h' : ((degX (s.U₁ ∪ newEdges (emb (tri ⟨k, hkt⟩) y) fixed1) v +
            4 * (topCnt s v + cntEq y v) : ℕ) : ℝ) ≤
            ((2 * cntEq (tri ⟨k, hkt⟩) v + 8 * cntEq y v : ℕ) : ℝ) +
              ((degX s.U₁ v + 4 * topCnt s v : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at h' ih1 ⊢
        linarith
      · have hz : ∀ s'' : St n t, ∀ m : ℕ, m ≤ t →
            ∑ j ∈ univ.filter (fun j : Fin (t + r) => (j : ℕ) < m),
              ((detAt tri pr s'' j v : ℝ) + inc2 tri pr Gs Q v j ω) = 0 := by
          intro s'' m hm
          refine sum_eq_zero fun j hj => ?_
          simp only [mem_filter, mem_univ, true_and] at hj
          rw [detAt_of_lt tri pr s'' (by omega), inc2_of_lt tri pr Gs Q (by omega)]
          simp
        rw [hz _ (k + 1) (by omega)]
        rw [hz s k (by omega)] at ih2
        exact ih2
    · -- Phase II
      have hk' : k - t < r := by omega
      set i : Fin r := ⟨k - t, hk'⟩ with hi
      obtain ⟨w, -, hw⟩ := top_of_run Gs Q (pr i).1.1 (k := k) (by have := (pr i).1.1.2; omega) hs
      obtain ⟨w', -, hw'⟩ := top_of_run Gs Q (pr i).2.1 (k := k) (by have := (pr i).2.1.2; omega) hs
      have hφ : stepEmb tri pr kk s y = some (emb (base2 (tri (pr i).1.1) (pr i).1.2
          (w (pr i).1.2)) (top2 y (w' (pr i).2.2))) :=
        stepEmb_of_ge tri pr (k := kk) hkt (s := s) y hw hw'
      rw [nextSt_of_ge hkt hφ]
      set N := newEdges (emb (base2 (tri (pr i).1.1) (pr i).1.2
          (w (pr i).1.2)) (top2 y (w' (pr i).2.2))) fixed2 with hN
      rw [hfilt, sum_insert hnot, sum_insert hnot]
      constructor
      · rw [inc1_of_ge tri pr Gs Q hkt, zero_add]
        exact ih1
      · rw [sum_congr rfl fun j _ => by
          rw [detAt_congr tri pr (s := ⟨s.U₁, s.U₂ ∪ N, s.top⟩) (s' := s) rfl j v]]
        have hdeg := degX_union_newEdges_le s.U₂ (emb (base2 (tri (pr i).1.1) (pr i).1.2
          (w (pr i).1.2)) (top2 y (w' (pr i).2.2))) fixed2 v
        rw [← hN] at hdeg
        rw [pairCnt_fixed2] at hdeg
        have hdet : detAt tri pr (⟨s.U₁, s.U₂ ∪ N, s.top⟩ : St n t) kk v =
            (if base2 (tri (pr i).1.1) (pr i).1.2 (w (pr i).1.2) 0 = v then 1 else 0) +
            (if base2 (tri (pr i).1.1) (pr i).1.2 (w (pr i).1.2) 1 = v then 1 else 0) +
            2 * (if base2 (tri (pr i).1.1) (pr i).1.2 (w (pr i).1.2) 2 = v then 1 else 0) + 2 * (if w' (pr i).2.2 = v then 1 else 0) := by
          simp only [detAt, hkk, hkt, dif_neg, not_false_eq_true]
          rw [hw, hw']
          rfl
        have hinc : inc2 tri pr Gs Q v kk ω =
            ((4 * ((if y 0 = v then 1 else 0) + (if y 1 = v then 1 else 0)) : ℕ) : ℝ) := by
          unfold inc2
          rw [if_neg (show ¬ (kk : ℕ) < t from hkt), hy]
          rfl
        rw [hdet, hinc]
        have h' : (degX (s.U₂ ∪ N) v : ℝ) ≤ degX s.U₂ v +
            (((if base2 (tri (pr i).1.1) (pr i).1.2 (w (pr i).1.2) 0 = v then 1 else 0) +
            (if base2 (tri (pr i).1.1) (pr i).1.2 (w (pr i).1.2) 1 = v then 1 else 0) +
            2 * (if base2 (tri (pr i).1.1) (pr i).1.2 (w (pr i).1.2) 2 = v then 1 else 0) + 2 * (if w' (pr i).2.2 = v then 1 else 0) : ℕ)
              : ℝ) +
            ((4 * ((if y 0 = v then 1 else 0) + (if y 1 = v then 1 else 0)) : ℕ) : ℝ) := by
          have : degX (s.U₂ ∪ N) v ≤ degX s.U₂ v +
            (((if base2 (tri (pr i).1.1) (pr i).1.2 (w (pr i).1.2) 0 = v then 1 else 0) +
            (if base2 (tri (pr i).1.1) (pr i).1.2 (w (pr i).1.2) 1 = v then 1 else 0) +
            2 * (if base2 (tri (pr i).1.1) (pr i).1.2 (w (pr i).1.2) 2 = v then 1 else 0) + 2 * (if w' (pr i).2.2 = v then 1 else 0))) +
            (4 * ((if y 0 = v then 1 else 0) + (if y 1 = v then 1 else 0))) :=
            hdeg.trans (le_of_eq (by ring))
          exact_mod_cast this
        dsimp only
        linarith

/-! ### The total deterministic part -/

omit [DecidableRel Gs.Adj] in
theorem detAt_natAdd (s : St n t) (i : Fin r) (v : Fin n) :
    detAt tri pr s (Fin.natAdd t i) v =
      ((if tri (pr i).1.1 ((pr i).1.2 + 1) = v then 1 else 0) +
        (if tri (pr i).1.1 ((pr i).1.2 + 2) = v then 1 else 0)) +
      2 * ((s.top (pr i).1.1).map fun w => if w (pr i).1.2 = v then 1 else 0).getD 0 +
      2 * ((s.top (pr i).2.1).map fun w => if w (pr i).2.2 = v then 1 else 0).getD 0 := by
  have hi : (⟨(Fin.natAdd t i : ℕ) - t, by simp⟩ : Fin r) = i := Fin.ext (by simp)
  unfold detAt
  rw [dif_neg (by simp)]
  simp only [hi]

omit [DecidableRel Gs.Adj] in
theorem sum_inj_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) (g : κ → ℕ) : ∑ i, g (f i) ≤ ∑ x, g x := by
  rw [← sum_image (fun a _ b _ h => hf h)]
  exact sum_le_sum_of_subset (subset_univ _)

omit [DecidableRel Gs.Adj] in
theorem sum_opp_eq (a : Fin 3 → Fin n) (v : Fin n) :
    ∑ j : Fin 3, ((if a (j + 1) = v then 1 else 0) + (if a (j + 2) = v then 1 else 0)) =
      2 * cntEq a v := by
  rw [cntEq_eq_sum, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.reduceAdd]
  omega

omit [DecidableRel Gs.Adj] in
/-- **The deterministic part of Phase II** at `v` is at most `2 listDeg v + 4 topCnt v`. -/
theorem sum_detAt_le (htri : ∀ k, Function.Injective (tri k))
    (hinjp : Function.Injective fun i => (pr i).1) (hinjn : Function.Injective fun i => (pr i).2)
    (s : St n t) (v : Fin n) :
    ∑ j, detAt tri pr s j v ≤ 2 * listDeg tri v + 4 * topCnt s v := by
  set g : Fin t × Fin 3 → ℕ := fun x =>
    (if tri x.1 (x.2 + 1) = v then 1 else 0) + (if tri x.1 (x.2 + 2) = v then 1 else 0) with hg
  set h : Fin t × Fin 3 → ℕ := fun x =>
    ((s.top x.1).map fun w => if w x.2 = v then 1 else 0).getD 0 with hh
  have hsplit : ∑ j, detAt tri pr s j v =
      ∑ i : Fin r, (g (pr i).1 + 2 * h (pr i).1 + 2 * h (pr i).2) := by
    rw [Fin.sum_univ_add]
    rw [sum_eq_zero fun k _ => detAt_of_lt tri pr s (by simp) v, zero_add]
    exact sum_congr rfl fun i _ => detAt_natAdd tri pr s i v
  have hg_sum : ∑ x, g x ≤ 2 * listDeg tri v := by
    rw [Fintype.sum_prod_type]
    calc ∑ k, ∑ j, g (k, j) = ∑ k, 2 * cntEq (tri k) v :=
          sum_congr rfl fun k _ => sum_opp_eq (tri k) v
      _ ≤ ∑ k, 2 * (if v ∈ triSet (tri k) then 1 else 0) :=
          sum_le_sum fun k _ => Nat.mul_le_mul_left _ (cntEq_le_mem (htri k) v)
      _ = 2 * listDeg tri v := by rw [← mul_sum, listDeg, card_filter]
  have hh_sum : ∑ x, h x = topCnt s v := by
    rw [Fintype.sum_prod_type, topCnt]
    refine sum_congr rfl fun k _ => ?_
    simp only [hh]
    cases s.top k with
    | none => simp
    | some w => simp only [Option.map_some, Option.getD_some, cntEq, card_filter]
  rw [hsplit, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  have h1 := sum_inj_le hinjp g
  have h2 := sum_inj_le hinjp h
  have h3 := sum_inj_le hinjn h
  omega

end Octa

end Keevash
