/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.ShuffleOut

/-!
# Candidate counts and expected hits in the shuffle algorithm

* `card_candS`: the candidates of step `s` are in bijection with the shuffles counted by
  `Keevash.Completion.shuffleCount` (Lemma 4.1), via `y ↦ (z + t(y), y₀, y₁)`.
* `sum_hitV_shuf`, `sum_hitL_shuf`: summed over any set of candidates, the new edges of the shuffles
  at a label `u` (resp. of label sum `l`) number at most `360 |F| + 360 |F|²` (resp.
  `180 |F| + 180 |F|²`), and the `|F|²` term only occurs when `u` is a label of the associated
  octahedron (resp. `l` is a label sum of one of its edges).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset Keevash Keevash.Completion

namespace Comp

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] [DecidableEq F]

/-! ### Candidates and shuffles -/

theorem xOf_eq_iff (z : Fin 3 → F) (y : Fin 2 → F) (x : Fin 3 → F) :
    xOf z y = x ↔ ∀ i, shuffleT (y 0) (y 1) i + x i = z i := by
  constructor
  · rintro rfl i
    simp only [xOf]
    rw [add_left_comm, add_self_eq_zero, add_zero]
  · intro hx
    funext i
    simp only [xOf]
    rw [← hx i, add_right_comm, add_self_eq_zero, zero_add]

theorem fin2_eq (y : Fin 2 → F) : ![y 0, y 1] = y := by
  funext i; fin_cases i <;> rfl

open Classical in
/-- **The candidates of a step are the shuffles of Lemma 4.1.** -/
theorem card_candS (π : Fin n → F) (Gs : SimpleGraph (Fin n)) {T : ℕ} (z : ℕ → Fin 3 → F)
    (h : ℕ → Fin 2 → F) {s : ℕ} (hs : s < T) :
    (candS π Gs (T := T) z s h).card = shuffleCount Gs π (z s) := by
  unfold candS shuffleCount
  rw [if_pos hs]
  refine card_nbij' (fun y => (xOf (z s) y, y 0, y 1)) (fun p => ![p.2.1, p.2.2]) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hy ⊢
    obtain ⟨hli, hin⟩ := hy
    exact ⟨hli, (xOf_eq_iff _ _ _).1 rfl, hin⟩
  · intro p hp
    simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hp ⊢
    obtain ⟨hli, hz, hin⟩ := hp
    have hx : xOf (z s) ![p.2.1, p.2.2] = p.1 := (xOf_eq_iff _ _ _).2 hz
    unfold GoodS
    rw [hx]
    exact ⟨hli, hin⟩
  · intro y _
    exact fin2_eq y
  · intro p hp
    simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hp
    obtain ⟨-, hz, -⟩ := hp
    have hx : xOf (z s) ![p.2.1, p.2.2] = p.1 := (xOf_eq_iff _ _ _).2 hz
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [hx]

/-! ### Hits of the new edges of a shuffle -/

/-- The labels of the associated octahedron. -/
def octV (z : Fin 3 → F) : Finset F := univ.image (octL z)

/-- The label sums of the edges of the associated octahedron. -/
def octS (z : Fin 3 → F) : Finset F := (octE z).image psum

theorem scst_const_mem {z : Fin 3 → F} {v : Fin 24} (hv : (Shuf.shape.vx v).2 = ∅) :
    scst z (Shuf.shape.vx v) ∈ octV z := by
  obtain ⟨q, -, hq⟩ := sval_isK z 0 ((Shuf.const_iff v).1 hv)
  have e : sval z 0 (Shuf.vx v) = scst z (Shuf.vx v) := by
    unfold sval scst
    rw [show (Shuf.vx v).2 = ∅ from hv, sum_empty, add_zero]
  show scst z (Shuf.vx v) ∈ octV z
  rw [← e, hq]
  exact mem_image_of_mem _ (mem_univ q)

theorem mem_octS_of {z : Fin 3 → F} {q q' : Fin 3 × Fin 2} (h : q.1 ≠ q'.1) :
    octL z q + octL z q' ∈ octS z :=
  mem_image.2 ⟨s(octL z q, octL z q'), mem_image.2 ⟨(q, q'), mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩,
    rfl⟩

theorem z_mem_octS (z : Fin 3 → F) (m : Fin 3) : z m ∈ octS z := by
  have hne : (m + 1, (0 : Fin 2)).1 ≠ (m + 2, (1 : Fin 2)).1 := Shuf.add_one_ne_add_two m
  have e : z m = octL z (m + 1, 0) + octL z (m + 2, 1) := by
    fin_cases m <;> simp [octL] <;> char2
  rw [e]
  exact mem_octS_of hne

theorem scst_sum_mem {z : Fin 3 → F} {p : Fin 24 × Fin 24} (hp : p ∈ Shuf.shape.N)
    (hc : (sadd (Shuf.shape.vx p.1) (Shuf.shape.vx p.2)).2 = ∅) :
    scst z (sadd (Shuf.shape.vx p.1) (Shuf.shape.vx p.2)) ∈ octS z := by
  rcases Shuf.sum_const p hp hc with h1 | h2
  · obtain ⟨m, hm⟩ := card_eq_one.1 h1
    unfold scst
    show ∑ b ∈ (sadd (Shuf.vx p.1) (Shuf.vx p.2)).1, z b ∈ octS z
    rw [hm, sum_singleton]
    exact z_mem_octS z m
  · obtain ⟨i, j, hij, hm⟩ := card_eq_two.1 h2
    unfold scst
    show ∑ b ∈ (sadd (Shuf.vx p.1) (Shuf.vx p.2)).1, z b ∈ octS z
    rw [hm, sum_pair hij]
    exact mem_octS_of (q := (i, 0)) (q' := (j, 0)) hij

theorem sum_hitV_shuf (z : Fin 3 → F) (A : Finset (Fin 2 → F)) (u : F) :
    ∑ y ∈ A, (Shuf.shape.hitV z y u : ℝ) ≤
      360 * Fintype.card F + 360 * (if u ∈ octV z then (Fintype.card F : ℝ) ^ 2 else 0) := by
  refine (Shuf.shape.sum_hitV_le z A u).trans ?_
  have hF : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := by positivity
  have hX : (0 : ℝ) ≤ if u ∈ octV z then (Fintype.card F : ℝ) ^ 2 else 0 := by
    split_ifs <;> simp
  have key : ∀ p ∈ Shuf.shape.N, (2 * (Fintype.card F : ℝ) ^ (2 - 1) +
      ((if (Shuf.shape.vx p.1).2 = ∅ ∧ scst z (Shuf.shape.vx p.1) = u then
          (Fintype.card F : ℝ) ^ 2 else 0) +
       (if (Shuf.shape.vx p.2).2 = ∅ ∧ scst z (Shuf.shape.vx p.2) = u then
          (Fintype.card F : ℝ) ^ 2 else 0))) ≤
      2 * (Fintype.card F : ℝ) + 2 * (if u ∈ octV z then (Fintype.card F : ℝ) ^ 2 else 0) := by
    intro p _
    have h1 : (if (Shuf.shape.vx p.1).2 = ∅ ∧ scst z (Shuf.shape.vx p.1) = u then
        (Fintype.card F : ℝ) ^ 2 else 0) ≤ if u ∈ octV z then (Fintype.card F : ℝ) ^ 2 else 0 := by
      split_ifs with ha hb
      · exact le_rfl
      · exact absurd (ha.2 ▸ scst_const_mem ha.1) hb
      · exact hF
      · exact le_rfl
    have h2 : (if (Shuf.shape.vx p.2).2 = ∅ ∧ scst z (Shuf.shape.vx p.2) = u then
        (Fintype.card F : ℝ) ^ 2 else 0) ≤ if u ∈ octV z then (Fintype.card F : ℝ) ^ 2 else 0 := by
      split_ifs with ha hb
      · exact le_rfl
      · exact absurd (ha.2 ▸ scst_const_mem ha.1) hb
      · exact hF
      · exact le_rfl
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    linarith
  refine (sum_le_sum key).trans ?_
  rw [sum_const, show Shuf.shape.N.card = 180 from Shuf.card_newE, nsmul_eq_mul]
  push_cast
  linarith

theorem sum_hitL_shuf (z : Fin 3 → F) (A : Finset (Fin 2 → F)) (l : F) :
    ∑ y ∈ A, (Shuf.shape.hitL z y l : ℝ) ≤
      180 * Fintype.card F + 180 * (if l ∈ octS z then (Fintype.card F : ℝ) ^ 2 else 0) := by
  refine (Shuf.shape.sum_hitL_le z A l).trans ?_
  have hF : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := by positivity
  have key : ∀ p ∈ Shuf.shape.N, ((Fintype.card F : ℝ) ^ (2 - 1) +
      (if (sadd (Shuf.shape.vx p.1) (Shuf.shape.vx p.2)).2 = ∅ ∧
          scst z (sadd (Shuf.shape.vx p.1) (Shuf.shape.vx p.2)) = l then
        (Fintype.card F : ℝ) ^ 2 else 0)) ≤
      (Fintype.card F : ℝ) + (if l ∈ octS z then (Fintype.card F : ℝ) ^ 2 else 0) := by
    intro p hp
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    refine add_le_add le_rfl ?_
    split_ifs with ha hb
    · exact le_rfl
    · exact absurd (ha.2 ▸ scst_sum_mem hp ha.1) hb
    · exact hF
    · exact le_rfl
  refine (sum_le_sum key).trans ?_
  rw [sum_const, show Shuf.shape.N.card = 180 from Shuf.card_newE, nsmul_eq_mul]
  push_cast
  linarith

/-! ### Octahedron labels against the octahedra graph `D` -/

theorem ind_octV_le (z : Fin 3 → F) (u : F) :
    (if u ∈ octV z then (1 : ℝ) else 0) ≤ degCnt (octE z) u := by
  split_ifs with hu
  · obtain ⟨q, -, rfl⟩ := mem_image.1 hu
    have hne : q.1 ≠ (q.1 + 1, (0 : Fin 2)).1 := by
      show q.1 ≠ q.1 + 1
      fin_cases q <;> decide
    have : 0 < degCnt (octE z) (octL z q) := card_pos.2 ⟨s(octL z q, octL z (q.1 + 1, 0)),
      mem_filter.2 ⟨mem_image.2 ⟨(q, (q.1 + 1, 0)), mem_filter.2 ⟨mem_univ _, hne⟩, rfl⟩,
        Sym2.mem_mk_left _ _⟩⟩
    exact_mod_cast this
  · exact Nat.cast_nonneg _

theorem ind_octS_le (z : Fin 3 → F) (l : F) :
    (if l ∈ octS z then (1 : ℝ) else 0) ≤ lineCnt (octE z) l := by
  split_ifs with hl
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hl
    have : 0 < lineCnt (octE z) (psum e) := card_pos.2 ⟨e, mem_filter.2 ⟨he, rfl⟩⟩
    exact_mod_cast this
  · exact Nat.cast_nonneg _

theorem sum_degCnt_le {T : ℕ} (z : ℕ → Fin 3 → F) (D : Finset (Sym2 F))
    (hD : ∀ s < T, octE (z s) ⊆ D)
    (hO : ∀ s < T, ∀ s' < T, s ≠ s' → Disjoint (octE (z s)) (octE (z s'))) (u : F) :
    ∑ s ∈ range T, degCnt (octE (z s)) u ≤ degCnt D u := by
  unfold degCnt
  rw [← card_biUnion]
  · refine card_le_card fun e he => ?_
    obtain ⟨s, hs, he⟩ := mem_biUnion.1 he
    exact mem_filter.2 ⟨hD s (mem_range.1 hs) (mem_filter.1 he).1, (mem_filter.1 he).2⟩
  · intro s hs s' hs' hne
    exact disjoint_filter_filter (hO s (mem_range.1 hs) s' (mem_range.1 hs') hne)

theorem sum_lineCnt_le {T : ℕ} (z : ℕ → Fin 3 → F) (D : Finset (Sym2 F))
    (hD : ∀ s < T, octE (z s) ⊆ D)
    (hO : ∀ s < T, ∀ s' < T, s ≠ s' → Disjoint (octE (z s)) (octE (z s'))) (l : F) :
    ∑ s ∈ range T, lineCnt (octE (z s)) l ≤ lineCnt D l := by
  unfold lineCnt
  rw [← card_biUnion]
  · refine card_le_card fun e he => ?_
    obtain ⟨s, hs, he⟩ := mem_biUnion.1 he
    exact mem_filter.2 ⟨hD s (mem_range.1 hs) (mem_filter.1 he).1, (mem_filter.1 he).2⟩
  · intro s hs s' hs' hne
    exact disjoint_filter_filter (hO s (mem_range.1 hs) s' (mem_range.1 hs') hne)

/-! ### The total expected hits of the shuffle algorithm -/

theorem qStep_le {C W : Type*} (cand : ℕ → (ℕ → C) → Finset C) (hit : ℕ → (ℕ → C) → W → C → ℝ)
    (k : ℕ) (h : ℕ → C) (w : W) {Nc B : ℝ} (hNc : 0 < Nc) (hc : Nc ≤ (cand k h).card)
    (hB : ∑ c ∈ cand k h, hit k h w c ≤ B) (hB0 : 0 ≤ B) :
    qStep cand hit k h w ≤ 2 * B / Nc := by
  unfold qStep
  exact div_le_div₀ (by linarith) (by linarith) hNc hc

section Mu

variable (π : Fin n → F) (Gs : SimpleGraph (Fin n)) {T : ℕ} (z : ℕ → Fin 3 → F)
  (D : Finset (Sym2 F)) (hD : ∀ s < T, octE (z s) ⊆ D)
  (hO : ∀ s < T, ∀ s' < T, s ≠ s' → Disjoint (octE (z s)) (octE (z s')))
  {Nc : ℝ} (hNc : 0 < Nc) (hcount : ∀ s < T, Nc ≤ shuffleCount Gs π (z s))

include hD hO hNc hcount in
/-- **Expected vertex hits of the shuffle algorithm.** -/
theorem muTot_shufV (h : ℕ → Fin 2 → F) (u : F) :
    muTot (candS π Gs (T := T) z) (hitS (T := T) z) T h (Sum.inl u) ≤
      2 / Nc * (360 * Fintype.card F * T + 360 * (Fintype.card F : ℝ) ^ 2 * degCnt D u) := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ, ∀ k, d k = degCnt (octE (z k)) u := ⟨_, fun _ => rfl⟩
  obtain ⟨dD, hdD⟩ : ∃ dD : ℝ, dD = degCnt D u := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q : ℝ, q = Fintype.card F := ⟨_, rfl⟩
  have hS : ∑ k ∈ range T, d k ≤ dD := by
    rw [hdD]
    simp only [hd]
    exact_mod_cast sum_degCnt_le z D hD hO u
  rw [← hdD, ← hq']
  have hq0 : 0 ≤ q := by rw [hq']; exact Nat.cast_nonneg _
  have hd0 : ∀ k, 0 ≤ d k := fun k => by rw [hd k]; exact Nat.cast_nonneg _
  unfold muTot
  have hq : ∀ k ∈ range T, qStep (candS π Gs (T := T) z) (hitS (T := T) z) k h (Sum.inl u) ≤
      2 / Nc * (360 * q) + 2 / Nc * (360 * q ^ 2) * d k := by
    intro k hk
    have hk' := mem_range.1 hk
    have hind := ind_octV_le (z k) u
    rw [← hd k] at hind
    have hdk := hd0 k
    have hB : ∑ c ∈ candS π Gs (T := T) z k h, hitS (T := T) z k h (Sum.inl u) c ≤
        360 * q + 360 * q ^ 2 * d k := by
      have e : ∀ y, hitS (T := T) z k h (Sum.inl u) y = (Shuf.shape.hitV (z k) y u : ℝ) := by
        intro y; unfold hitS; rw [if_pos hk']
      simp only [e]
      refine (sum_hitV_shuf (z k) _ u).trans ?_
      rw [← hq']
      split_ifs at hind ⊢ <;> nlinarith
    have hc : Nc ≤ ((candS π Gs (T := T) z k h).card : ℝ) := by
      rw [card_candS π Gs z h hk']
      exact hcount k hk'
    have hB0 : 0 ≤ 360 * q + 360 * q ^ 2 * d k :=
      add_nonneg (by linarith) (mul_nonneg (by positivity) hdk)
    have h1 : qStep (candS π Gs (T := T) z) (hitS (T := T) z) k h (Sum.inl u) ≤
        2 * (360 * q + 360 * q ^ 2 * d k) / Nc :=
      qStep_le _ _ k h _ hNc hc hB hB0
    calc _ ≤ _ := h1
      _ = _ := by ring
  refine (sum_le_sum hq).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  have hc2 : 0 ≤ 2 / Nc * (360 * q ^ 2) := by positivity
  have hc1 : 0 ≤ 2 / Nc * (360 * q) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hS hc2]

include hD hO hNc hcount in
/-- **Expected line hits of the shuffle algorithm.** -/
theorem muTot_shufL (h : ℕ → Fin 2 → F) (l : F) :
    muTot (candS π Gs (T := T) z) (hitS (T := T) z) T h (Sum.inr l) ≤
      2 / Nc * (180 * Fintype.card F * T + 180 * (Fintype.card F : ℝ) ^ 2 * lineCnt D l) := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ, ∀ k, d k = lineCnt (octE (z k)) l := ⟨_, fun _ => rfl⟩
  obtain ⟨dD, hdD⟩ : ∃ dD : ℝ, dD = lineCnt D l := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q : ℝ, q = Fintype.card F := ⟨_, rfl⟩
  have hS : ∑ k ∈ range T, d k ≤ dD := by
    rw [hdD]
    simp only [hd]
    exact_mod_cast sum_lineCnt_le z D hD hO l
  rw [← hdD, ← hq']
  have hq0 : 0 ≤ q := by rw [hq']; exact Nat.cast_nonneg _
  have hd0 : ∀ k, 0 ≤ d k := fun k => by rw [hd k]; exact Nat.cast_nonneg _
  unfold muTot
  have hq : ∀ k ∈ range T, qStep (candS π Gs (T := T) z) (hitS (T := T) z) k h (Sum.inr l) ≤
      2 / Nc * (180 * q) + 2 / Nc * (180 * q ^ 2) * d k := by
    intro k hk
    have hk' := mem_range.1 hk
    have hind := ind_octS_le (z k) l
    rw [← hd k] at hind
    have hdk := hd0 k
    have hB : ∑ c ∈ candS π Gs (T := T) z k h, hitS (T := T) z k h (Sum.inr l) c ≤
        180 * q + 180 * q ^ 2 * d k := by
      have e : ∀ y, hitS (T := T) z k h (Sum.inr l) y = (Shuf.shape.hitL (z k) y l : ℝ) := by
        intro y; unfold hitS; rw [if_pos hk']
      simp only [e]
      refine (sum_hitL_shuf (z k) _ l).trans ?_
      rw [← hq']
      split_ifs at hind ⊢ <;> nlinarith
    have hc : Nc ≤ ((candS π Gs (T := T) z k h).card : ℝ) := by
      rw [card_candS π Gs z h hk']
      exact hcount k hk'
    have hB0 : 0 ≤ 180 * q + 180 * q ^ 2 * d k :=
      add_nonneg (by linarith) (mul_nonneg (by positivity) hdk)
    have h1 : qStep (candS π Gs (T := T) z) (hitS (T := T) z) k h (Sum.inr l) ≤
        2 * (180 * q + 180 * q ^ 2 * d k) / Nc :=
      qStep_le _ _ k h _ hNc hc hB hB0
    calc _ ≤ _ := h1
      _ = _ := by ring
  refine (sum_le_sum hq).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  have hc2 : 0 ≤ 2 / Nc * (180 * q ^ 2) := by positivity
  have hc1 : 0 ≤ 2 / Nc * (180 * q) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hS hc2]

end Mu

/-! ### The shuffle stage -/

/-- The load bound for vertex test sets. -/
noncomputable def bvS (F : Type*) [Fintype F] (T : ℕ) (Nc : ℝ) (DD : ℕ) : ℝ :=
  180 * Real.log (Fintype.card (F ⊕ F)) +
    (Real.exp 1 - 1) * (2 / Nc * (360 * Fintype.card F * T + 360 * (Fintype.card F : ℝ) ^ 2 * DD))

/-- The load bound for line test sets. -/
noncomputable def blS (F : Type*) [Fintype F] (T : ℕ) (Nc : ℝ) (LD : ℕ) : ℝ :=
  180 * Real.log (Fintype.card (F ⊕ F)) +
    (Real.exp 1 - 1) * (2 / Nc * (180 * Fintype.card F * T + 180 * (Fintype.card F : ℝ) ^ 2 * LD))

/-- **The shuffle stage (Completion, part 1).** If every triangle `z_s` to be absorbed has at
least `Nc` shuffles (Lemma 4.1), the associated octahedra are edge-disjoint with union inside
`D`, and `D` is bounded so that at most half of the shuffles of a step are ever excluded, then
there are `M₃`, `M₄` with `cover M₃ = cover M₄ ≤ 1`, `M₃` made of template triangles of `G*`,
`M₄` of triangles of `G*`, and every `z_s` in `M₄`. -/
theorem shuffle_stage (π : Fin n → F) (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] {T : ℕ}
    (z : ℕ → Fin 3 → F) (D : Finset (Sym2 F)) (hπ : Function.Injective π)
    (hD : ∀ s < T, octE (z s) ⊆ D)
    (hO : ∀ s < T, ∀ s' < T, s ≠ s' → Disjoint (octE (z s)) (octE (z s')))
    {Nc : ℝ} (hNc : 0 < Nc) (hcount : ∀ s < T, Nc ≤ shuffleCount Gs π (z s)) {DD LD : ℕ}
    (hDD : ∀ u, degCnt D u ≤ DD) (hLD : ∀ l, lineCnt D l ≤ LD)
    (hexcl : 180 * (2 * (D.card + 180 * T) + (2 * (LD + blS F T Nc LD) +
        2 * (DD + bvS F T Nc DD)) * Fintype.card F) ≤ Nc / 2) :
    ∃ h : ℕ → Fin 2 → F,
      (∀ u v : Fin n, u ≠ v → cover (M3out π T z h) {u, v} = cover (M4out π T z h) {u, v}) ∧
      (∀ u v : Fin n, u ≠ v → cover (M3out π T z h) {u, v} ≤ 1) ∧
      (∀ t ∈ M3out π T z h, t ∈ Gs.cliqueFinset 3 ∧ ∑ v ∈ t, π v = 0) ∧
      (∀ t ∈ M4out π T z h, t ∈ Gs.cliqueFinset 3) ∧
      ∀ s < T, vtri π (z s) ∈ M4out π T z h := by
  classical
  have he1 : 0 ≤ Real.exp 1 - 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hN : 0 ≤ 2 / Nc := by positivity
  have hF0 : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
  let B : F ⊕ F → ℝ := Sum.elim
    (fun u => 180 * Real.log (Fintype.card (F ⊕ F)) + (Real.exp 1 - 1) *
      (2 / Nc * (360 * Fintype.card F * T + 360 * (Fintype.card F : ℝ) ^ 2 * degCnt D u)))
    (fun l => 180 * Real.log (Fintype.card (F ⊕ F)) + (Real.exp 1 - 1) *
      (2 / Nc * (180 * Fintype.card F * T + 180 * (Fintype.card F : ℝ) ^ 2 * lineCnt D l)))
  have hBv : ∀ u, B (Sum.inl u) ≤ bvS F T Nc DD := by
    intro u
    show _ + _ ≤ _ + _
    have h1 : (degCnt D u : ℝ) ≤ DD := by exact_mod_cast hDD u
    have h2 : 360 * (Fintype.card F : ℝ) ^ 2 * degCnt D u ≤
        360 * (Fintype.card F : ℝ) ^ 2 * DD := by gcongr
    have h3 := mul_le_mul_of_nonneg_left (add_le_add_left h2 (360 * Fintype.card F * T)) hN
    have h4 := mul_le_mul_of_nonneg_left h3 he1
    linarith
  have hBl : ∀ l, B (Sum.inr l) ≤ blS F T Nc LD := by
    intro l
    show _ + _ ≤ _ + _
    have h1 : (lineCnt D l : ℝ) ≤ LD := by exact_mod_cast hLD l
    have h2 : 180 * (Fintype.card F : ℝ) ^ 2 * lineCnt D l ≤
        180 * (Fintype.card F : ℝ) ^ 2 * LD := by gcongr
    have h3 := mul_le_mul_of_nonneg_left (add_le_add_left h2 (180 * Fintype.card F * T)) hN
    have h4 := mul_le_mul_of_nonneg_left h3 he1
    linarith
  have hB : ∀ (h : ℕ → Fin 2 → F) w, 180 * Real.log (Fintype.card (F ⊕ F)) +
      (Real.exp 1 - 1) * muTot (candS π Gs (T := T) z) (hitS (T := T) z) T h w ≤ B w := by
    intro h w
    rcases w with u | l
    · show _ ≤ _ + _
      have := mul_le_mul_of_nonneg_left (muTot_shufV π Gs z D hD hO hNc hcount h u) he1
      linarith
    · show _ ≤ _ + _
      have := mul_le_mul_of_nonneg_left (muTot_shufL π Gs z D hD hO hNc hcount h l) he1
      linarith
  have hcount' : ∀ s < T, Nc ≤ (candS π Gs (T := T) z s (fun _ _ => 0)).card := by
    intro s hs
    rw [card_candS π Gs z _ hs]
    exact hcount s hs
  obtain ⟨h, hrun, -⟩ := shuffle_run π Gs z D hNc B hcount' hDD hLD hBv hBl hexcl hB
  exact ⟨h, shuffle_out (Gs := Gs) hπ hrun hD hO⟩

end Comp

end KeevashRAC
