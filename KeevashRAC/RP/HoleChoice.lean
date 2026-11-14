/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.CoverProb
public import KeevashRAC.RP.CoverUniform

/-!
# Sequential uniform random choices (the random engine of Lemma 3.1)

All three random steps in the proof of Lemma 3.1 (Keevash, §3.1) consist of a sequence of
uniformly random choices of a vertex from `V(G) = Fin n` minus a small forbidden set, which
may depend on the earlier choices:

* Step 0: a uniformly random triangle `xyz` is chosen as `x`, then `y ≠ x`, then `z ∉ {x, y}`;
* Step 1: a uniformly random pair `ab ⊆ V \ {x⁺, x⁻}` is chosen as `a ∉ {x⁺, x⁻}`, then
  `b ∉ {x⁺, x⁻, a}`;
* Step 2: the rung vertices of the ladders and the apexes of the four-cycles.

As in `CoverDefs.lean`, a uniformly random element of a set `A` is modelled as the first element
of `A` in a uniformly random ordering of `Fin n` (`CoverStep.pickFirst`, which is uniform on `A`
by `CoverStep.card_pickFirst_eq`).  The random input is `ω : Fin T → Perm (Fin n)` with the
uniform product distribution `CoverStep.unifPerm T n`.

* `Rule n`: a forbidden-set rule `F k h`, giving the forbidden set at step `k` as a function of
  the history `h` (`h j` is the `j`-th choice for `j < k`);
* `choice F ω k`: the `k`-th choice, the first vertex outside `F k (pre F ω k)` in the order
  `ω k`, where `pre F ω k` is the history of the first `k` choices;
* `load F w ω v = ∑_{k < T} w k · [choice F ω k = v]`, a weighted count of the steps choosing `v`.

Main result (`load_tail`, `exists_load_tail`): if every forbidden set has at most `4` elements,
`n > 4` and `0 ≤ w k ≤ C`, then for every `μ ≥ ∑_k w k / (n - 4)` and `δ > 0`,
`P(∃ v, load v ≥ (1 + δ) μ) ≤ n exp(-μ δ² / (2 (1 + δ) C))`.  This is Lemma 2.8 applied to the
`(C, μ)`-dominated sum `load v`: conditionally on the history, step `k` chooses `v` with
probability at most `1 / (n - 4)`.
-/

@[expose] public section

namespace Keevash

namespace Hole

open Finset Pseudorandom Pseudorandom.Keevash Equiv

variable {n : ℕ}

/-- The first element of `A` in the order `σ` (`0` if `A` is empty, which will never happen). -/
def pick [NeZero n] (A : Finset (Fin n)) (σ : Perm (Fin n)) : Fin n :=
  (CoverStep.pickFirst A σ).getD 0

/-- A forbidden-set rule: the forbidden set at step `k` as a function of the history. -/
abbrev Rule (n : ℕ) := ℕ → (ℕ → Fin n) → Finset (Fin n)

/-- The `k`-th sequential choice. -/
noncomputable def choice [NeZero n] (F : Rule n) {T : ℕ} (ω : Fin T → Perm (Fin n)) (k : ℕ) :
    Fin n :=
  if h : k < T then
    pick (univ \ F k (fun j => if _hj : j < k then choice F ω j else 0)) (ω ⟨k, h⟩)
  else 0
termination_by k
decreasing_by assumption

/-- The history of the first `k` choices. -/
noncomputable def pre [NeZero n] (F : Rule n) {T : ℕ} (ω : Fin T → Perm (Fin n)) (k : ℕ) :
    ℕ → Fin n :=
  fun j => if j < k then choice F ω j else 0

/-- The weighted number of steps choosing `v`. -/
noncomputable def load [NeZero n] (F : Rule n) {T : ℕ} (w : ℕ → ℝ) (ω : Fin T → Perm (Fin n))
    (v : Fin n) : ℝ :=
  ∑ k : Fin T, w k * if choice F ω k = v then 1 else 0

variable [NeZero n] (F : Rule n) {T : ℕ}

theorem choice_eq (ω : Fin T → Perm (Fin n)) (k : ℕ) :
    choice F ω k = if h : k < T then pick (univ \ F k (pre F ω k)) (ω ⟨k, h⟩) else 0 := by
  rw [choice]
  rfl

theorem choice_of_lt (ω : Fin T → Perm (Fin n)) {k : ℕ} (h : k < T) :
    choice F ω k = pick (univ \ F k (pre F ω k)) (ω ⟨k, h⟩) := by
  rw [choice_eq]; simp [h]

theorem pre_apply_of_lt (ω : Fin T → Perm (Fin n)) {k j : ℕ} (h : j < k) :
    pre F ω k j = choice F ω j := by
  simp [pre, h]

/-- The history agrees with the later histories. -/
theorem pre_pre (ω : Fin T → Perm (Fin n)) {k k' j : ℕ} (hk : k ≤ k') (hj : j < k) :
    pre F ω k' j = pre F ω k j := by
  simp [pre, hj, lt_of_lt_of_le hj hk]

/-- The `k`-th choice only depends on the first `k + 1` coordinates. -/
theorem choice_adapted (k : ℕ) :
    Adapted (k + 1) (fun ω : Fin T → Perm (Fin n) => choice F ω k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ω ω' h
    simp only
    rw [choice_eq, choice_eq]
    by_cases hk : k < T
    · simp only [hk, ↓reduceDIte]
      have hpre : pre F ω k = pre F ω' k := by
        funext j
        simp only [pre]
        split_ifs with hj
        · exact ih j hj ω ω' fun i hi => h i (by omega)
        · rfl
      rw [hpre, h ⟨k, hk⟩ (Nat.lt_succ_self k)]
    · simp only [hk, ↓reduceDIte]

theorem pre_adapted (k : ℕ) : Adapted k (fun ω : Fin T → Perm (Fin n) => pre F ω k) := by
  intro ω ω' h
  funext j
  simp only [pre]
  split_ifs with hj
  · exact choice_adapted F j ω ω' fun i hi => h i (by omega)
  · rfl

theorem pick_mem {A : Finset (Fin n)} (hA : A.Nonempty) (σ : Perm (Fin n)) : pick A σ ∈ A := by
  obtain ⟨z, hz⟩ := CoverStep.pickFirst_isSome hA σ
  rw [pick, hz, Option.getD_some]
  exact CoverStep.pickFirst_mem hz

omit [NeZero n] in
theorem nonempty_sdiff_of_card {B : Finset (Fin n)} (hB : B.card < n) : (univ \ B).Nonempty := by
  rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  omega

/-- The `k`-th choice avoids the forbidden set. -/
theorem choice_notMem (ω : Fin T → Perm (Fin n)) {k : ℕ} (hk : k < T)
    (hF : (F k (pre F ω k)).card < n) : choice F ω k ∉ F k (pre F ω k) := by
  rw [choice_of_lt F ω hk]
  have := pick_mem (nonempty_sdiff_of_card hF) (ω ⟨k, hk⟩)
  exact (mem_sdiff.1 this).2

/-- Uniformity: the probability that `pick A σ = v` is at most `1 / |A|`. -/
theorem sum_unif_pick_le {A : Finset (Fin n)} (hA : A.Nonempty) (v : Fin n) :
    ∑ σ : Perm (Fin n), 1 / (Nat.factorial n : ℝ) * (if pick A σ = v then 1 else 0) ≤
      1 / (A.card : ℝ) := by
  have hfac : (0 : ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast card_pos.2 hA
  have hpick : ∀ σ, pick A σ = v ↔ CoverStep.pickFirst A σ = some v := by
    intro σ
    obtain ⟨z, hz⟩ := CoverStep.pickFirst_isSome hA σ
    rw [pick, hz, Option.getD_some, Option.some.injEq]
  rw [← mul_sum, sum_boole]
  simp_rw [hpick]
  by_cases hv : v ∈ A
  · rw [CoverStep.card_pickFirst_eq hv]
    apply le_of_eq
    field_simp
  · rw [CoverStep.card_pickFirst_eq_zero hv]
    norm_num

/-- **Domination bound for one step**: conditionally on the history, step `k` chooses `v` with
probability at most `1 / (n - 4)`. -/
theorem condExpPrefix_choice_le (hF : ∀ k h, (F k h).card ≤ 4) (hn : 4 < n) (w : ℕ → ℝ)
    (hw0 : ∀ k, 0 ≤ w k) (v : Fin n) (k : Fin T) (ω : Fin T → Perm (Fin n)) :
    condExpPrefix (CoverStep.unifPerm T n) k
        (fun ω' => |w k * if choice F ω' k = v then 1 else 0|) ω ≤ w k / ((n : ℝ) - 4) := by
  have hadapt : Adapted ((k : ℕ) + 1)
      (fun ω' : Fin T → Perm (Fin n) => |w k * if choice F ω' k = v then 1 else 0|) :=
    fun ω ω' h => by simp only [choice_adapted F k ω ω' h]
  rw [condExpPrefix_eq_of_adapted (CoverStep.unifPerm_isPMF T n) k hadapt ω]
  set A := univ \ F k (pre F ω k) with hA
  have hne : A.Nonempty := nonempty_sdiff_of_card (by have := hF k (pre F ω k); omega)
  have hAcard : (n : ℝ) - 4 ≤ A.card := by
    rw [hA, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have := hF k (pre F ω k)
    rw [Nat.cast_sub (by omega)]
    have : ((F k (pre F ω k)).card : ℝ) ≤ 4 := by exact_mod_cast this
    linarith
  have hterm : ∀ σ, |w k * if choice F (Function.update ω k σ) k = v then (1 : ℝ) else 0| =
      w k * if pick A σ = v then 1 else 0 := by
    intro σ
    have hpre : pre F (Function.update ω k σ) k = pre F ω k :=
      (pre_adapted F k).update k le_rfl ω σ
    rw [choice_of_lt F _ k.2, hpre, Fin.eta, Function.update_self]
    rw [abs_of_nonneg (by have := hw0 k; split_ifs <;> simp [this])]
  simp only [hterm, CoverStep.unifPerm]
  have hn4 : (0 : ℝ) < (n : ℝ) - 4 := by
    have : (4 : ℝ) < n := by exact_mod_cast hn
    linarith
  calc ∑ σ : Perm (Fin n), 1 / (Nat.factorial n : ℝ) * (w k * if pick A σ = v then 1 else 0)
      = w k * ∑ σ : Perm (Fin n), 1 / (Nat.factorial n : ℝ) * (if pick A σ = v then 1 else 0) := by
        rw [mul_sum]; exact sum_congr rfl fun σ _ => by ring
    _ ≤ w k * (1 / (A.card : ℝ)) := mul_le_mul_of_nonneg_left (sum_unif_pick_le hne v) (hw0 k)
    _ ≤ w k / ((n : ℝ) - 4) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left (hw0 k) hn4 hAcard

/-- **Concentration of a weighted load at one vertex** (Lemma 2.8). -/
theorem load_tail (hF : ∀ k h, (F k h).card ≤ 4) (hn : 4 < n) (w : ℕ → ℝ)
    (hw0 : ∀ k, 0 ≤ w k) {C μ δ : ℝ} (hwC : ∀ k, w k ≤ C) (hC : 0 < C)
    (hμ : ∑ k ∈ range T, w k / ((n : ℝ) - 4) ≤ μ) (hμ0 : 0 < μ) (hδ : 0 < δ) (v : Fin n) :
    pProb (CoverStep.unifPerm T n) (fun ω => (1 + δ) * μ ≤ load F w ω v) ≤
      Real.exp (-(μ * δ ^ 2 / (2 * (1 + δ) * C))) := by
  have hP := CoverStep.unifPerm_isPMF T n
  set Y : Fin T → (Fin T → Perm (Fin n)) → ℝ :=
    fun k ω => w k * if choice F ω k = v then 1 else 0 with hY
  have hY0 : ∀ k ω, 0 ≤ Y k ω := fun k ω => by
    simp only [hY]; have := hw0 k; split_ifs <;> simp [this]
  have hdom : IsDominated (CoverStep.unifPerm T n) Y C μ := by
    refine ⟨fun k ω => ?_, fun k => ?_, fun k => w k / ((n : ℝ) - 4), fun k ω => ?_, ?_⟩
    · rw [abs_of_nonneg (hY0 k ω)]
      simp only [hY]
      split_ifs
      · simpa using hwC k
      · simpa using hC.le
    · intro ω ω' h
      simp only [hY, choice_adapted F k ω ω' h]
    · exact condExpPrefix_choice_le F hF hn w hw0 v k ω
    · rw [← sum_range (fun k => w k / ((n : ℝ) - 4))]
      exact hμ
  refine le_trans (pProb_mono hP fun ω h => ?_) (dominated_upper_tail hP hdom hδ hC hμ0)
  simp only [abs_of_nonneg (hY0 _ ω)]
  exact h

/-- **Concentration of the loads at all vertices** (Lemma 2.8 and a union bound). -/
theorem exists_load_tail (hF : ∀ k h, (F k h).card ≤ 4) (hn : 4 < n) (w : ℕ → ℝ)
    (hw0 : ∀ k, 0 ≤ w k) {C μ δ : ℝ} (hwC : ∀ k, w k ≤ C) (hC : 0 < C)
    (hμ : ∑ k ∈ range T, w k / ((n : ℝ) - 4) ≤ μ) (hμ0 : 0 < μ) (hδ : 0 < δ) :
    pProb (CoverStep.unifPerm T n) (fun ω => ∃ v, (1 + δ) * μ ≤ load F w ω v) ≤
      n * Real.exp (-(μ * δ ^ 2 / (2 * (1 + δ) * C))) := by
  have hP := CoverStep.unifPerm_isPMF T n
  calc pProb (CoverStep.unifPerm T n) (fun ω => ∃ v, (1 + δ) * μ ≤ load F w ω v)
      = pProb (CoverStep.unifPerm T n)
          (fun ω => ∃ v ∈ (univ : Finset (Fin n)), (1 + δ) * μ ≤ load F w ω v) :=
        pProb_congr fun ω => by simp
    _ ≤ ∑ v : Fin n, pProb (CoverStep.unifPerm T n) (fun ω => (1 + δ) * μ ≤ load F w ω v) :=
        pProb_exists_le hP _ _
    _ ≤ ∑ _v : Fin n, Real.exp (-(μ * δ ^ 2 / (2 * (1 + δ) * C))) :=
        sum_le_sum fun v _ => load_tail F hF hn w hw0 hwC hC hμ hμ0 hδ v
    _ = n * Real.exp (-(μ * δ ^ 2 / (2 * (1 + δ) * C))) := by simp

theorem load_nonneg (w : ℕ → ℝ) (hw0 : ∀ k, 0 ≤ w k) (ω : Fin T → Perm (Fin n)) (v : Fin n) :
    0 ≤ load F w ω v :=
  sum_nonneg fun k _ => mul_nonneg (hw0 k) (by split_ifs <;> norm_num)

end Hole

end Keevash
