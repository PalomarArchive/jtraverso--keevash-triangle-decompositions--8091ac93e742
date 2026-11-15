/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.OctahedralDeg

/-! # The probabilistic core of Lemma 3.2

We follow the stopping-time pattern of `CoverProb.lean` (Lemma 2.9).

* `GoodSt B₁ B₂ s`: for every vertex `v`, the Phase I potential satisfies `potA s v < B₁ n` and
  the Phase II degree `deg_{U₂}(v) < B₂ n`.  `Good k ω`: the algorithm has not aborted in the
  first `k` steps and the state is `GoodSt`.  `Good` is decreasing in `k` (`good_anti`).
* `stop1`, `stop2`: the increments `inc1`, `inc2` stopped at the first time `Good` fails.
* `exists_large_of_not_good`: if `Good (t + r)` fails (and while `Good` holds the algorithm can
  always continue) then some vertex has `∑ stop1 ≥ B₁ n` or `∑ stop2 ≥ (B₂ - 2ℓ - B₁) n`, where
  `listDeg ≤ ℓ n`.
* `condExpPrefix_stop1_le`, `condExpPrefix_stop2_le`: if at least `D₁ / 2` (resp. `D₂ / 2`)
  configurations are available while `Good` holds, the conditional expectations are at most
  `2 [v ∈ tri k] + 48 n² / D₁` (resp. `16 n / D₂`).
* `octa_fail_prob_le`: with Lemma 2.8 (`dominated_upper_tail`) and a union bound,
  `P(¬ Good (t + r)) ≤ n exp(-M₁/120) + n exp(-M₂/32)`.
-/

@[expose] public section

namespace Keevash

namespace Octa

open Finset Pseudorandom Pseudorandom.Keevash Equiv

variable {n t r : ℕ} (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj]
  (Q : Fin (t + r) → St n t → Cfg n → Prop)
  (tri : Fin t → Fin 3 → Fin n) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)) (B₁ B₂ : ℝ)

/-- The state is good: `potA < B₁ n` and `deg_{U₂} < B₂ n` at every vertex. -/
def GoodSt (s : St n t) : Prop := ∀ v, (potA s v : ℝ) < B₁ * n ∧ (degX s.U₂ v : ℝ) < B₂ * n

/-- After `k` steps the algorithm has not aborted and its state is good. -/
def Good (k : ℕ) (ω : Fin (t + r) → Perm (Cfg n)) : Prop :=
  ∃ s, run Gs Q tri pr k ω = some s ∧ GoodSt B₁ B₂ s

open Classical in
/-- The Phase I increment, stopped when `Good` fails. -/
noncomputable def stop1 (v : Fin n) (k : Fin (t + r)) (ω : Fin (t + r) → Perm (Cfg n)) : ℝ :=
  if Good Gs Q tri pr B₁ B₂ k ω then inc1 tri pr Gs Q v k ω else 0

open Classical in
/-- The random Phase II increment, stopped when `Good` fails. -/
noncomputable def stop2 (v : Fin n) (k : Fin (t + r)) (ω : Fin (t + r) → Perm (Cfg n)) : ℝ :=
  if Good Gs Q tri pr B₁ B₂ k ω then inc2 tri pr Gs Q v k ω else 0

theorem good_adapted (k : ℕ) : Adapted k (Good Gs Q tri pr B₁ B₂ k) := by
  intro ω ω' h
  unfold Good
  rw [run_adapted Gs Q tri pr k ω ω' h]

theorem stop1_adapted (v : Fin n) (k : Fin (t + r)) :
    Adapted ((k : ℕ) + 1) (stop1 Gs Q tri pr B₁ B₂ v k) := by
  intro ω ω' h
  unfold stop1
  rw [good_adapted Gs Q tri pr B₁ B₂ k ω ω' (fun i hi => h i (by omega)),
    inc1_adapted tri pr Gs Q v k ω ω' h]

theorem stop2_adapted (v : Fin n) (k : Fin (t + r)) :
    Adapted ((k : ℕ) + 1) (stop2 Gs Q tri pr B₁ B₂ v k) := by
  intro ω ω' h
  unfold stop2
  rw [good_adapted Gs Q tri pr B₁ B₂ k ω ω' (fun i hi => h i (by omega)),
    inc2_adapted tri pr Gs Q v k ω ω' h]

theorem stop1_nonneg (v : Fin n) (k : Fin (t + r)) (ω : Fin (t + r) → Perm (Cfg n)) :
    0 ≤ stop1 Gs Q tri pr B₁ B₂ v k ω := by
  unfold stop1; split_ifs
  · exact inc1_nonneg tri pr Gs Q v k ω
  · exact le_rfl

theorem stop2_nonneg (v : Fin n) (k : Fin (t + r)) (ω : Fin (t + r) → Perm (Cfg n)) :
    0 ≤ stop2 Gs Q tri pr B₁ B₂ v k ω := by
  unfold stop2; split_ifs
  · exact inc2_nonneg tri pr Gs Q v k ω
  · exact le_rfl

theorem abs_stop1_le (v : Fin n) (k : Fin (t + r)) (ω : Fin (t + r) → Perm (Cfg n)) :
    |stop1 Gs Q tri pr B₁ B₂ v k ω| ≤ 30 := by
  rw [abs_of_nonneg (stop1_nonneg Gs Q tri pr B₁ B₂ v k ω)]
  unfold stop1; split_ifs
  · exact inc1_le tri pr Gs Q v k ω
  · norm_num

theorem abs_stop2_le (v : Fin n) (k : Fin (t + r)) (ω : Fin (t + r) → Perm (Cfg n)) :
    |stop2 Gs Q tri pr B₁ B₂ v k ω| ≤ 8 := by
  rw [abs_of_nonneg (stop2_nonneg Gs Q tri pr B₁ B₂ v k ω)]
  unfold stop2; split_ifs
  · exact inc2_le tri pr Gs Q v k ω
  · norm_num

/-! ### Monotonicity of `Good` -/

theorem degX_mono {U U' : Finset (Sym2 (Fin n))} (h : U ⊆ U') (x : Fin n) :
    degX U x ≤ degX U' x :=
  card_le_card fun w hw => by
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact h hw

theorem topCnt_mono {s s' : St n t} (h : ∀ m w, s.top m = some w → s'.top m = some w)
    (v : Fin n) : topCnt s v ≤ topCnt s' v := by
  unfold topCnt
  refine sum_le_sum fun m _ => ?_
  cases hm : s.top m with
  | none => simp
  | some w => rw [h m w hm]

theorem goodSt_anti {s s' : St n t} (hle : StLe s s') (h : GoodSt B₁ B₂ s') :
    GoodSt B₁ B₂ s := by
  intro v
  obtain ⟨h1, h2⟩ := h v
  have e1 : potA s v ≤ potA s' v :=
    Nat.add_le_add (degX_mono hle.1 v) (Nat.mul_le_mul_left _ (topCnt_mono hle.2.2 v))
  have e2 := degX_mono hle.2.1 v
  exact ⟨lt_of_le_of_lt (by exact_mod_cast e1) h1, lt_of_le_of_lt (by exact_mod_cast e2) h2⟩

/-- `Good` is decreasing in time. -/
theorem good_anti {ω : Fin (t + r) → Perm (Cfg n)} {j k : ℕ} (hjk : j ≤ k)
    (h : Good Gs Q tri pr B₁ B₂ k ω) : Good Gs Q tri pr B₁ B₂ j ω := by
  obtain ⟨s', hs', hg⟩ := h
  obtain ⟨s, hs, hle⟩ := run_le Gs Q hjk hs'
  exact ⟨s, hs, goodSt_anti B₁ B₂ hle hg⟩

/-! ### The stopping-time step -/

variable {Gs Q tri pr B₁ B₂}

/-- **Stopping-time step.** If `Good (t + r)` fails, then some vertex has a large stopped sum. -/
theorem exists_large_of_not_good {ℓ : ℝ} (hB₁ : 0 < B₁ * n) (hB₂ : 0 < B₂ * n)
    (htri : ∀ k, Function.Injective (tri k))
    (hinjp : Function.Injective fun i => (pr i).1) (hinjn : Function.Injective fun i => (pr i).2)
    (hℓ : ∀ v, (listDeg tri v : ℝ) ≤ ℓ * n)
    (hav : ∀ (k : Fin (t + r)) (ω : Fin (t + r) → Perm (Cfg n)) (s : St n t),
      run Gs Q tri pr k ω = some s → GoodSt B₁ B₂ s → (avail Gs Q tri pr k s).Nonempty)
    (ω : Fin (t + r) → Perm (Cfg n)) :
    ∀ k, k ≤ t + r → ¬ Good Gs Q tri pr B₁ B₂ k ω →
      ∃ v, B₁ * n ≤ ∑ j, stop1 Gs Q tri pr B₁ B₂ v j ω ∨
        (B₂ - 2 * ℓ - B₁) * n ≤ ∑ j, stop2 Gs Q tri pr B₁ B₂ v j ω
  | 0, _, h => by
    refine absurd ⟨initSt, rfl, fun v => ?_⟩ h
    simp only [potA, topCnt, initSt, degX, CoverStep.degIn]
    simp [hB₁, hB₂]
  | k + 1, hk, h => by
    by_cases hg : Good Gs Q tri pr B₁ B₂ k ω
    · obtain ⟨s, hs, hgs⟩ := hg
      set kk : Fin (t + r) := ⟨k, by omega⟩ with hkk
      obtain ⟨y, hy⟩ := pick_isSome (hav kk ω s hs hgs) (ω kk)
      have hch : chosen Gs Q tri pr kk ω = some y := by
        rw [chosen_eq_pick Gs Q tri pr hs]; exact hy
      have hs' : run Gs Q tri pr (k + 1) ω = some (nextSt tri pr kk s y) :=
        (run_succ_eq_some_iff Gs Q tri pr kk ω _).2 ⟨s, y, hs, hch, rfl⟩
      have hbad : ¬ GoodSt B₁ B₂ (nextSt tri pr kk s y) := fun hb => h ⟨_, hs', hb⟩
      unfold GoodSt at hbad
      push Not at hbad
      obtain ⟨v, hv⟩ := hbad
      refine ⟨v, ?_⟩
      obtain ⟨hp1, hp2⟩ := path_bound tri pr Gs Q v ω (k + 1) hk _ hs'
      have hgood : ∀ j ∈ univ.filter (fun j : Fin (t + r) => (j : ℕ) < k + 1),
          Good Gs Q tri pr B₁ B₂ j ω := fun j hj => by
        simp only [mem_filter, mem_univ, true_and] at hj
        exact good_anti Gs Q tri pr B₁ B₂ (show (j : ℕ) ≤ k by omega) ⟨s, hs, hgs⟩
      have hs1 : ∑ j ∈ univ.filter (fun j : Fin (t + r) => (j : ℕ) < k + 1), inc1 tri pr Gs Q v j ω
          ≤ ∑ j, stop1 Gs Q tri pr B₁ B₂ v j ω := by
        rw [sum_congr rfl fun j hj => (show inc1 tri pr Gs Q v j ω = stop1 Gs Q tri pr B₁ B₂ v j ω
          by unfold stop1; rw [if_pos (hgood j hj)])]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun j _ _ => stop1_nonneg Gs Q tri pr B₁ B₂ v j ω
      have hs2 : ∑ j ∈ univ.filter (fun j : Fin (t + r) => (j : ℕ) < k + 1), inc2 tri pr Gs Q v j ω
          ≤ ∑ j, stop2 Gs Q tri pr B₁ B₂ v j ω := by
        rw [sum_congr rfl fun j hj => (show inc2 tri pr Gs Q v j ω = stop2 Gs Q tri pr B₁ B₂ v j ω
          by unfold stop2; rw [if_pos (hgood j hj)])]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun j _ _ => stop2_nonneg Gs Q tri pr B₁ B₂ v j ω
      by_cases hA : B₁ * n ≤ potA (nextSt tri pr kk s y) v
      · left
        linarith
      · right
        push Not at hA
        have hB := hv hA
        rw [sum_add_distrib] at hp2
        have hdet : (∑ j ∈ univ.filter (fun j : Fin (t + r) => (j : ℕ) < k + 1),
            (detAt tri pr (nextSt tri pr kk s y) j v : ℝ)) ≤
            2 * listDeg tri v + 4 * topCnt (nextSt tri pr kk s y) v := by
          have h1 := sum_detAt_le tri pr htri hinjp hinjn (nextSt tri pr kk s y) v
          calc (∑ j ∈ univ.filter (fun j : Fin (t + r) => (j : ℕ) < k + 1),
                (detAt tri pr (nextSt tri pr kk s y) j v : ℝ))
              ≤ ∑ j, (detAt tri pr (nextSt tri pr kk s y) j v : ℝ) :=
                sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
            _ ≤ _ := by exact_mod_cast h1
        have htop : (4 * topCnt (nextSt tri pr kk s y) v : ℝ) ≤
            potA (nextSt tri pr kk s y) v := by
          unfold potA; push_cast; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ degX (nextSt tri pr kk s y).U₁ v)]
        have := hℓ v
        nlinarith
    · exact exists_large_of_not_good hB₁ hB₂ htri hinjp hinjn hℓ hav ω k (by omega) hg

/-! ### Conditional expectations -/

theorem sum_cntEq_le (A : Finset (Cfg n)) (v : Fin n) :
    (∑ y ∈ A, (cntEq y v : ℝ)) ≤ 3 * n ^ 2 := by
  have : ∑ y ∈ A, cntEq y v ≤ 3 * n ^ 2 := by
    calc ∑ y ∈ A, cntEq y v ≤ ∑ y : Cfg n, cntEq y v := sum_le_sum_of_subset (subset_univ _)
      _ = ∑ j : Fin 3, (univ.filter fun y : Cfg n => y j = v).card := by
          simp only [cntEq, card_filter]; exact sum_comm
      _ ≤ ∑ _j : Fin 3, n ^ 2 := sum_le_sum fun j _ => card_fiber1 j v
      _ = 3 * n ^ 2 := by simp
  exact_mod_cast this

theorem sum_ind2_le (A : Finset (Cfg n)) (hA : ∀ y ∈ A, y 2 = y 0) (v : Fin n) :
    (∑ y ∈ A, (((if y 0 = v then 1 else 0) + (if y 1 = v then 1 else 0) : ℕ) : ℝ)) ≤ 2 * n := by
  have h : ∀ j : Fin 3, j ≠ 2 → (∑ y ∈ A, (if y j = v then 1 else 0)) ≤ n := by
    intro j hj
    rw [sum_boole, Nat.cast_id]
    refine le_trans (card_le_card ?_) (card_fiberC j hj v)
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact ⟨hA y hy.1, hy.2⟩
  have : ∑ y ∈ A, ((if y 0 = v then 1 else 0) + (if y 1 = v then 1 else 0)) ≤ 2 * n := by
    rw [sum_add_distrib]
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    omega
  exact_mod_cast this

variable (tri) in
/-- The bound `μ_k` for `stop1`. -/
noncomputable def mu1 (D₁ : ℝ) (v : Fin n) (k : Fin (t + r)) : ℝ :=
  if hk : (k : ℕ) < t then 2 * (cntEq (tri ⟨k, hk⟩) v : ℝ) + 48 * n ^ 2 / D₁ else 0

/-- The bound `μ_k` for `stop2`. -/
noncomputable def mu2 (D₂ : ℝ) (k : Fin (t + r)) : ℝ :=
  if (k : ℕ) < t then 0 else 16 * n / D₂

variable (Gs Q tri pr B₁ B₂) in
theorem stop_update {k : Fin (t + r)} {ω : Fin (t + r) → Perm (Cfg n)} {s : St n t}
    (hs : run Gs Q tri pr k ω = some s) (σ : Perm (Cfg n)) :
    run Gs Q tri pr k (Function.update ω k σ) = some s ∧
      chosen Gs Q tri pr k (Function.update ω k σ) = pick (avail Gs Q tri pr k s) σ ∧
      (Good Gs Q tri pr B₁ B₂ k (Function.update ω k σ) ↔ Good Gs Q tri pr B₁ B₂ k ω) := by
  have hs' : run Gs Q tri pr k (Function.update ω k σ) = some s := by
    rw [(run_adapted Gs Q tri pr k).update k le_rfl ω σ, hs]
  refine ⟨hs', ?_, ?_⟩
  · rw [chosen_eq_pick Gs Q tri pr hs', Function.update_self]
  · rw [(good_adapted Gs Q tri pr B₁ B₂ k).update k le_rfl ω σ]

theorem condExpPrefix_stop1_le {D₁ : ℝ} (hD : 0 < D₁)
    (hav1 : ∀ k : Fin (t + r), (k : ℕ) < t → ∀ (ω : Fin (t + r) → Perm (Cfg n)) (s : St n t),
      run Gs Q tri pr k ω = some s → GoodSt B₁ B₂ s → D₁ / 2 < (avail Gs Q tri pr k s).card)
    (v : Fin n) (k : Fin (t + r)) (ω : Fin (t + r) → Perm (Cfg n)) :
    condExpPrefix (unifP (t + r) (Cfg n)) k (fun ω' => |stop1 Gs Q tri pr B₁ B₂ v k ω'|) ω ≤
      mu1 tri D₁ v k := by
  have hadapt : Adapted ((k : ℕ) + 1) (fun ω' => |stop1 Gs Q tri pr B₁ B₂ v k ω'|) :=
    fun ω ω' h => by simp only [stop1_adapted Gs Q tri pr B₁ B₂ v k ω ω' h]
  rw [condExpPrefix_eq_of_adapted (unifP_isPMF _) k hadapt ω]
  unfold mu1
  by_cases hk : (k : ℕ) < t
  · rw [dif_pos hk]
    have hμ0 : 0 ≤ 2 * (cntEq (tri ⟨k, hk⟩) v : ℝ) + 48 * n ^ 2 / D₁ := by positivity
    by_cases hg : Good Gs Q tri pr B₁ B₂ k ω
    · obtain ⟨s, hs, hgs⟩ := hg
      set A := avail Gs Q tri pr k s with hAdef
      have hA := hav1 k hk ω s hs hgs
      have hApos : (0 : ℝ) < A.card := by linarith
      have hne : A.Nonempty := card_pos.1 (by exact_mod_cast hApos)
      set g : Cfg n → ℝ := fun y => ((2 * cntEq (tri ⟨k, hk⟩) v + 8 * cntEq y v : ℕ) : ℝ) with hg
      have hterm : ∀ σ, |stop1 Gs Q tri pr B₁ B₂ v k (Function.update ω k σ)| =
          ((pick A σ).map g).getD 0 := by
        intro σ
        obtain ⟨-, hch, hgd⟩ := stop_update Gs Q tri pr B₁ B₂ hs σ
        rw [abs_of_nonneg (stop1_nonneg Gs Q tri pr B₁ B₂ v k _)]
        unfold stop1
        rw [if_pos (hgd.2 ⟨s, hs, hgs⟩)]
        unfold inc1
        rw [dif_pos hk, hch]
      simp only [hterm, unifP]
      rw [sum_unif_pick hne g, div_le_iff₀ hApos]
      have hS := sum_cntEq_le A v
      have hsum : ∑ z ∈ A, g z = A.card * (2 * (cntEq (tri ⟨k, hk⟩) v : ℝ)) +
          8 * ∑ z ∈ A, (cntEq z v : ℝ) := by
        simp only [hg]
        push_cast
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      rw [hsum]
      have key : 24 * (n : ℝ) ^ 2 ≤ 48 * n ^ 2 / D₁ * A.card := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hD]
        have : (0 : ℝ) ≤ n ^ 2 := by positivity
        nlinarith
      nlinarith
    · have hzero : ∀ σ, |stop1 Gs Q tri pr B₁ B₂ v k (Function.update ω k σ)| = 0 := by
        intro σ
        unfold stop1
        rw [if_neg (by rw [(good_adapted Gs Q tri pr B₁ B₂ k).update k le_rfl ω σ]; exact hg),
          abs_zero]
      simp only [hzero, mul_zero, sum_const_zero]
      exact hμ0
  · rw [dif_neg hk]
    have hzero : ∀ σ, |stop1 Gs Q tri pr B₁ B₂ v k (Function.update ω k σ)| = 0 := by
      intro σ
      unfold stop1
      split_ifs
      · rw [inc1_of_ge tri pr Gs Q hk, abs_zero]
      · exact abs_zero
    simp [hzero]

theorem condExpPrefix_stop2_le {D₂ : ℝ} (hD : 0 < D₂)
    (hav2 : ∀ k : Fin (t + r), ¬ (k : ℕ) < t → ∀ (ω : Fin (t + r) → Perm (Cfg n)) (s : St n t),
      run Gs Q tri pr k ω = some s → GoodSt B₁ B₂ s → D₂ / 2 < (avail Gs Q tri pr k s).card)
    (v : Fin n) (k : Fin (t + r)) (ω : Fin (t + r) → Perm (Cfg n)) :
    condExpPrefix (unifP (t + r) (Cfg n)) k (fun ω' => |stop2 Gs Q tri pr B₁ B₂ v k ω'|) ω ≤
      mu2 (n := n) (t := t) (r := r) D₂ k := by
  have hadapt : Adapted ((k : ℕ) + 1) (fun ω' => |stop2 Gs Q tri pr B₁ B₂ v k ω'|) :=
    fun ω ω' h => by simp only [stop2_adapted Gs Q tri pr B₁ B₂ v k ω ω' h]
  rw [condExpPrefix_eq_of_adapted (unifP_isPMF _) k hadapt ω]
  unfold mu2
  by_cases hk : (k : ℕ) < t
  · rw [if_pos hk]
    have hzero : ∀ σ, |stop2 Gs Q tri pr B₁ B₂ v k (Function.update ω k σ)| = 0 := by
      intro σ
      unfold stop2
      split_ifs
      · rw [inc2_of_lt tri pr Gs Q hk, abs_zero]
      · exact abs_zero
    simp [hzero]
  · rw [if_neg hk]
    have hμ0 : 0 ≤ 16 * (n : ℝ) / D₂ := by positivity
    by_cases hg : Good Gs Q tri pr B₁ B₂ k ω
    · obtain ⟨s, hs, hgs⟩ := hg
      set A := avail Gs Q tri pr k s with hAdef
      have hA := hav2 k hk ω s hs hgs
      have hApos : (0 : ℝ) < A.card := by linarith
      have hne : A.Nonempty := card_pos.1 (by exact_mod_cast hApos)
      set g : Cfg n → ℝ := fun y =>
        ((4 * ((if y 0 = v then 1 else 0) + (if y 1 = v then 1 else 0)) : ℕ) : ℝ) with hg
      have hterm : ∀ σ, |stop2 Gs Q tri pr B₁ B₂ v k (Function.update ω k σ)| =
          ((pick A σ).map g).getD 0 := by
        intro σ
        obtain ⟨-, hch, hgd⟩ := stop_update Gs Q tri pr B₁ B₂ hs σ
        rw [abs_of_nonneg (stop2_nonneg Gs Q tri pr B₁ B₂ v k _)]
        unfold stop2
        rw [if_pos (hgd.2 ⟨s, hs, hgs⟩)]
        unfold inc2
        rw [if_neg hk, hch]
      simp only [hterm, unifP]
      rw [sum_unif_pick hne g, div_le_iff₀ hApos]
      have hA2 : ∀ y ∈ A, y 2 = y 0 := by
        intro y hy
        have := ((mem_avail Gs Q tri pr).1 hy).1.1
        tauto
      have hS := sum_ind2_le A hA2 v
      have hsum : ∑ z ∈ A, g z = 4 * ∑ z ∈ A,
          (((if z 0 = v then 1 else 0) + (if z 1 = v then 1 else 0) : ℕ) : ℝ) := by
        simp only [hg]
        push_cast
        rw [mul_sum]
      rw [hsum]
      have key : 8 * (n : ℝ) ≤ 16 * n / D₂ * A.card := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hD]
        have : (0 : ℝ) ≤ n := by positivity
        nlinarith
      nlinarith
    · have hzero : ∀ σ, |stop2 Gs Q tri pr B₁ B₂ v k (Function.update ω k σ)| = 0 := by
        intro σ
        unfold stop2
        rw [if_neg (by rw [(good_adapted Gs Q tri pr B₁ B₂ k).update k le_rfl ω σ]; exact hg),
          abs_zero]
      simp only [hzero, mul_zero, sum_const_zero]
      exact hμ0

theorem sum_mu1_le (htri : ∀ k, Function.Injective (tri k)) {D₁ : ℝ} (v : Fin n) :
    ∑ k, mu1 (r := r) tri D₁ v k ≤ 2 * listDeg tri v + t * (48 * n ^ 2 / D₁) := by
  rw [Fin.sum_univ_add]
  have h2 : ∑ i : Fin r, mu1 tri D₁ v (Fin.natAdd t i) = 0 :=
    sum_eq_zero fun i _ => by unfold mu1; rw [dif_neg (by simp)]
  have h1 : ∀ k : Fin t, mu1 tri D₁ v (Fin.castAdd r k) =
      2 * (cntEq (tri k) v : ℝ) + 48 * n ^ 2 / D₁ := fun k => by
    unfold mu1; rw [dif_pos (by simp)]; rfl
  rw [h2, add_zero, sum_congr rfl fun k _ => h1 k, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  have : ∑ k, cntEq (tri k) v ≤ listDeg tri v := by
    rw [listDeg, card_filter]
    exact sum_le_sum fun k _ => cntEq_le_mem (htri k) v
  have : (∑ k, (cntEq (tri k) v : ℝ)) ≤ listDeg tri v := by exact_mod_cast this
  linarith

theorem sum_mu2_eq {D₂ : ℝ} : ∑ k, mu2 (n := n) (t := t) (r := r) D₂ k = r * (16 * n / D₂) := by
  rw [Fin.sum_univ_add]
  have h1 : ∑ k : Fin t, mu2 (n := n) (t := t) (r := r) D₂ (Fin.castAdd r k) = 0 :=
    sum_eq_zero fun k _ => by unfold mu2; rw [if_pos (by simp)]
  have h2 : ∀ i : Fin r, mu2 (n := n) (t := t) (r := r) D₂ (Fin.natAdd t i) = 16 * n / D₂ :=
    fun i => by unfold mu2; rw [if_neg (by simp)]
  rw [h1, zero_add, sum_congr rfl fun i _ => h2 i, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- **Probabilistic core of Lemma 3.2.**  Suppose that while the state is good at least `D₁ / 2`
(Phase I) resp. `D₂ / 2` (Phase II) configurations are available, every vertex lies in at most
`ℓ n` listed triangles, and the parameters satisfy `2 ℓ n + 48 t n² / D₁ ≤ M₁ ≤ B₁ n / 2` and
`16 r n / D₂ ≤ M₂ ≤ (B₂ - 2ℓ - B₁) n / 2`.  Then the probability that the algorithm aborts or
ends in a state which is not good is at most `n exp(-M₁/120) + n exp(-M₂/32)`. -/
theorem octa_fail_prob_le {ℓ D₁ D₂ M₁ M₂ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hM₁ : 0 < M₁)
    (hM₂ : 0 < M₂) (htri : ∀ k, Function.Injective (tri k))
    (hinjp : Function.Injective fun i => (pr i).1) (hinjn : Function.Injective fun i => (pr i).2)
    (hℓ : ∀ v, (listDeg tri v : ℝ) ≤ ℓ * n)
    (hav1 : ∀ k : Fin (t + r), (k : ℕ) < t → ∀ (ω : Fin (t + r) → Perm (Cfg n)) (s : St n t),
      run Gs Q tri pr k ω = some s → GoodSt B₁ B₂ s → D₁ / 2 < (avail Gs Q tri pr k s).card)
    (hav2 : ∀ k : Fin (t + r), ¬ (k : ℕ) < t → ∀ (ω : Fin (t + r) → Perm (Cfg n)) (s : St n t),
      run Gs Q tri pr k ω = some s → GoodSt B₁ B₂ s → D₂ / 2 < (avail Gs Q tri pr k s).card)
    (hμ₁ : 2 * ℓ * n + t * (48 * n ^ 2 / D₁) ≤ M₁) (hμ₂ : r * (16 * n / D₂) ≤ M₂)
    (hB₁ : 2 * M₁ ≤ B₁ * n) (hB₂ : 2 * M₂ ≤ (B₂ - 2 * ℓ - B₁) * n) (hℓ0 : 0 ≤ ℓ) :
    pProb (unifP (t + r) (Cfg n)) (fun ω => ¬ Good Gs Q tri pr B₁ B₂ (t + r) ω) ≤
      n * Real.exp (-(M₁ / 120)) + n * Real.exp (-(M₂ / 32)) := by
  have hP := unifP_isPMF (β := Cfg n) (t + r)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hB₁0 : 0 < B₁ * n := by linarith
  have hB₂0 : 0 < B₂ * n := by nlinarith
  have hav : ∀ (k : Fin (t + r)) (ω : Fin (t + r) → Perm (Cfg n)) (s : St n t),
      run Gs Q tri pr k ω = some s → GoodSt B₁ B₂ s → (avail Gs Q tri pr k s).Nonempty := by
    intro k ω s hs hg
    rw [← card_pos]
    by_cases hk : (k : ℕ) < t
    · have := hav1 k hk ω s hs hg
      have : (0 : ℝ) < (avail Gs Q tri pr k s).card := by linarith
      exact_mod_cast this
    · have := hav2 k hk ω s hs hg
      have : (0 : ℝ) < (avail Gs Q tri pr k s).card := by linarith
      exact_mod_cast this
  have hdom1 : ∀ v, IsDominated (unifP (t + r) (Cfg n)) (stop1 Gs Q tri pr B₁ B₂ v) 30 M₁ :=
    fun v => ⟨abs_stop1_le Gs Q tri pr B₁ B₂ v, stop1_adapted Gs Q tri pr B₁ B₂ v, mu1 tri D₁ v,
      condExpPrefix_stop1_le hD₁ hav1 v, (sum_mu1_le htri v).trans (by nlinarith [hℓ v])⟩
  have hdom2 : ∀ v, IsDominated (unifP (t + r) (Cfg n)) (stop2 Gs Q tri pr B₁ B₂ v) 8 M₂ :=
    fun v => ⟨abs_stop2_le Gs Q tri pr B₁ B₂ v, stop2_adapted Gs Q tri pr B₁ B₂ v, mu2 D₂,
      condExpPrefix_stop2_le hD₂ hav2 v, by rw [sum_mu2_eq]; exact hμ₂⟩
  calc pProb (unifP (t + r) (Cfg n)) (fun ω => ¬ Good Gs Q tri pr B₁ B₂ (t + r) ω)
      ≤ pProb (unifP (t + r) (Cfg n)) (fun ω =>
          (∃ v ∈ (univ : Finset (Fin n)), (1 + 1) * M₁ ≤ ∑ k, |stop1 Gs Q tri pr B₁ B₂ v k ω|) ∨
          (∃ v ∈ (univ : Finset (Fin n)), (1 + 1) * M₂ ≤ ∑ k, |stop2 Gs Q tri pr B₁ B₂ v k ω|)) := by
        refine pProb_mono hP fun ω h => ?_
        obtain ⟨v, hv⟩ := exists_large_of_not_good hB₁0 hB₂0 htri hinjp hinjn hℓ hav ω (t + r)
          le_rfl h
        rcases hv with hv | hv
        · exact Or.inl ⟨v, mem_univ _, by
            simp only [abs_of_nonneg (stop1_nonneg Gs Q tri pr B₁ B₂ v _ ω)]; linarith⟩
        · exact Or.inr ⟨v, mem_univ _, by
            simp only [abs_of_nonneg (stop2_nonneg Gs Q tri pr B₁ B₂ v _ ω)]; linarith⟩
    _ ≤ _ := pProb_or_le hP _ _
    _ ≤ ∑ v : Fin n, pProb (unifP (t + r) (Cfg n)) (fun ω =>
          (1 + 1) * M₁ ≤ ∑ k, |stop1 Gs Q tri pr B₁ B₂ v k ω|) +
        ∑ v : Fin n, pProb (unifP (t + r) (Cfg n)) (fun ω =>
          (1 + 1) * M₂ ≤ ∑ k, |stop2 Gs Q tri pr B₁ B₂ v k ω|) :=
        add_le_add (pProb_exists_le hP _ _) (pProb_exists_le hP _ _)
    _ ≤ ∑ _v : Fin n, Real.exp (-(M₁ / 120)) + ∑ _v : Fin n, Real.exp (-(M₂ / 32)) := by
        refine add_le_add (sum_le_sum fun v _ => ?_) (sum_le_sum fun v _ => ?_)
        · refine (dominated_upper_tail hP (hdom1 v) one_pos (by norm_num) hM₁).trans
            (le_of_eq ?_)
          congr 1; ring
        · refine (dominated_upper_tail hP (hdom2 v) one_pos (by norm_num) hM₂).trans
            (le_of_eq ?_)
          congr 1; ring
    _ = _ := by simp

end Octa

end Keevash
