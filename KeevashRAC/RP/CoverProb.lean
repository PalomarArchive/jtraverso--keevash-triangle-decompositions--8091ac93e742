/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.CoverAlgo

/-! # The probabilistic core of Lemma 2.9

We run the stopping-time argument of the paper with explicit, abstract parameters.

* `Good c₂ k ω`: the algorithm has not aborted during the first `k` steps and the graph
  `S_k` of `G*`-edges used so far is `c₂`-bounded.  `Good` is decreasing in `k`.
* `stoppedIncr v k ω`: the number of edges at `v` added to `S` at step `k`, counted only while
  `Good k` holds (the process stopped at the stopping time `τ` of the paper).
* If `Good t` fails, there is a vertex `v` with `∑_k stoppedIncr v k ≥ c₂ n`
  (`exists_large_sum_of_not_good`); here we use that, while `Good` holds, fewer than
  `2 c₂ n ≤ D / 2` candidates are excluded, so the algorithm cannot abort.
* Conditionally on the first `k` steps, the expected value of `stoppedIncr v k` is at most
  `[v ∈ e_k] + [v ∈ candidates(e_k)] · 4 / D` (`condExpPrefix_stoppedIncr_le`), since the apex
  is uniform among at least `D / 2` available apexes.
* Hence `∑_k stoppedIncr v k` is `(2, c₂ n / 2)`-dominated and Lemma 2.8 (in the one-sided form
  `dominated_upper_tail`) together with a union bound over `v` gives
  `P(¬ Good t) ≤ n exp(-c₂ n / 16)` (`cover_fail_prob_le`).
-/

@[expose] public section

namespace Keevash

namespace CoverStep

open Finset Pseudorandom Pseudorandom.Keevash Equiv

variable {n : ℕ} (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] {t : ℕ}
  (ends : Fin t → Fin n × Fin n) (c₂ : ℝ)

/-- After `k` steps the algorithm has not aborted and `S_k` is `c₂`-bounded. -/
def Good (k : ℕ) (ω : Fin t → Perm (Fin n)) : Prop :=
  ∃ U, usedAfter Gs ends k ω = some U ∧ ∀ x, (degIn U x : ℝ) < c₂ * n

/-- The number of edges at `v` added to `S` at step `k` (`0` if the algorithm has aborted). -/
def incrAt (v : Fin n) (k : Fin t) (ω : Fin t → Perm (Fin n)) : ℝ :=
  ((apex Gs ends k ω).map fun z => (stepIncr (ends k) z v : ℝ)).getD 0

open Classical in
/-- The increment at step `k`, stopped at the first time `Good` fails. -/
noncomputable def stoppedIncr (v : Fin n) (k : Fin t) (ω : Fin t → Perm (Fin n)) : ℝ :=
  if Good Gs ends c₂ k ω then incrAt Gs ends v k ω else 0

/-- The conditional-expectation bound `μ_k` for vertex `v` at step `k`. -/
noncomputable def stepBound (D : ℝ) (v : Fin n) (k : Fin t) : ℝ :=
  (if v = (ends k).1 ∨ v = (ends k).2 then 1 else 0) +
    (if v ∈ candidates Gs (ends k) then 4 / D else 0)

theorem unifPerm_isPMF (t n : ℕ) : IsPMF (unifPerm t n) := by
  refine ⟨fun _ _ => by unfold unifPerm; positivity, fun _ => ?_⟩
  simp only [unifPerm, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem good_adapted (k : ℕ) : Adapted k (Good Gs ends c₂ k) := by
  intro ω ω' h
  unfold Good
  rw [usedAfter_adapted Gs ends k ω ω' h]

theorem incrAt_adapted (v : Fin n) (k : Fin t) :
    Adapted ((k : ℕ) + 1) (incrAt Gs ends v k) := by
  intro ω ω' h
  unfold incrAt
  rw [apex_adapted Gs ends k ω ω' h]

theorem stoppedIncr_adapted (v : Fin n) (k : Fin t) :
    Adapted ((k : ℕ) + 1) (stoppedIncr Gs ends c₂ v k) := by
  intro ω ω' h
  unfold stoppedIncr
  rw [good_adapted Gs ends c₂ k ω ω' (fun i hi => h i (by omega)),
    incrAt_adapted Gs ends v k ω ω' h]

theorem incrAt_of_apex {v : Fin n} {k : Fin t} {ω : Fin t → Perm (Fin n)} {z : Fin n}
    (hz : apex Gs ends k ω = some z) : incrAt Gs ends v k ω = stepIncr (ends k) z v := by
  simp [incrAt, hz]

theorem incrAt_nonneg (v : Fin n) (k : Fin t) (ω : Fin t → Perm (Fin n)) :
    0 ≤ incrAt Gs ends v k ω := by
  unfold incrAt
  cases apex Gs ends k ω <;> simp

theorem incrAt_le_two (v : Fin n) (k : Fin t) (ω : Fin t → Perm (Fin n)) :
    incrAt Gs ends v k ω ≤ 2 := by
  unfold incrAt
  cases apex Gs ends k ω with
  | none => simp
  | some z => simpa using (show ((stepIncr (ends k) z v : ℕ) : ℝ) ≤ 2 by
      exact_mod_cast stepIncr_le_two _ _ _)

theorem stoppedIncr_nonneg (v : Fin n) (k : Fin t) (ω : Fin t → Perm (Fin n)) :
    0 ≤ stoppedIncr Gs ends c₂ v k ω := by
  unfold stoppedIncr
  split_ifs
  · exact incrAt_nonneg Gs ends v k ω
  · exact le_rfl

theorem abs_stoppedIncr_le (v : Fin n) (k : Fin t) (ω : Fin t → Perm (Fin n)) :
    |stoppedIncr Gs ends c₂ v k ω| ≤ 2 := by
  rw [abs_of_nonneg (stoppedIncr_nonneg Gs ends c₂ v k ω)]
  unfold stoppedIncr
  split_ifs
  · exact incrAt_le_two Gs ends v k ω
  · norm_num

/-- `Good` is decreasing in time. -/
theorem good_anti {ω : Fin t → Perm (Fin n)} {j k : ℕ} (hjk : j ≤ k)
    (h : Good Gs ends c₂ k ω) : Good Gs ends c₂ j ω := by
  obtain ⟨U', hU', hb⟩ := h
  obtain ⟨U, hU, hsub⟩ := usedAfter_mono Gs ends hjk hU'
  exact ⟨U, hU, fun x => lt_of_le_of_lt (by exact_mod_cast degIn_mono hsub x) (hb x)⟩

theorem apex_ne_ends {k : Fin t} {ω : Fin t → Perm (Fin n)} {U : Finset (Sym2 (Fin n))}
    {z : Fin n} (hU : usedAfter Gs ends k ω = some U) (hz : apex Gs ends k ω = some z) :
    z ≠ (ends k).1 ∧ z ≠ (ends k).2 := by
  have hav := (mem_available Gs).1 (apex_mem_available Gs ends hU hz)
  exact ⟨(Gs.ne_of_adj hav.1.1).symm, (Gs.ne_of_adj hav.1.2).symm⟩

/-- The degree of `v` in the used graph is at most the sum of the increments. -/
theorem degIn_le_sum_incrAt (v : Fin n) (ω : Fin t → Perm (Fin n)) :
    ∀ k, k ≤ t → ∀ U, usedAfter Gs ends k ω = some U →
      (degIn U v : ℝ) ≤ ∑ j ∈ univ.filter (fun j : Fin t => (j : ℕ) < k), incrAt Gs ends v j ω
  | 0, _, U, hU => by
    simp only [usedAfter, Option.some.injEq] at hU
    subst hU
    simp [degIn_empty]
  | k + 1, hk, U', hU' => by
    obtain ⟨U, z, hU, hz, rfl⟩ :=
      (usedAfter_succ_eq_some_iff Gs ends ⟨k, by omega⟩ ω U').1 hU'
    have ih := degIn_le_sum_incrAt v ω k (by omega) U hU
    have hne := apex_ne_ends Gs ends hU hz
    have hstep := degIn_union_newEdges_le U (ends ⟨k, by omega⟩) hne.1 hne.2 v
    have hfilt : univ.filter (fun j : Fin t => (j : ℕ) < k + 1) =
        insert ⟨k, by omega⟩ (univ.filter (fun j : Fin t => (j : ℕ) < k)) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    rw [hfilt, sum_insert (by simp), incrAt_of_apex Gs ends hz]
    have : (degIn (U ∪ newEdges (ends ⟨k, by omega⟩) z) v : ℝ) ≤
        degIn U v + stepIncr (ends ⟨k, by omega⟩) z v := by exact_mod_cast hstep
    linarith

variable {Gs ends c₂}

/-- While `Good k` holds, at least half of the candidates are available. -/
theorem card_available_ge {D : ℝ} (hexcl : 4 * c₂ * n ≤ D) {k : Fin t}
    (hD : D ≤ ((candidates Gs (ends k)).card : ℝ)) {U : Finset (Sym2 (Fin n))}
    (hb : ∀ x, (degIn U x : ℝ) < c₂ * n) :
    D / 2 < ((available Gs U (ends k)).card : ℝ) := by
  have h := card_candidates_le Gs U (ends k)
  have h' : ((candidates Gs (ends k)).card : ℝ) ≤ (available Gs U (ends k)).card +
      (degIn U (ends k).1 + degIn U (ends k).2) := by exact_mod_cast h
  have h1 := hb (ends k).1
  have h2 := hb (ends k).2
  linarith

/-- **Stopping-time step.**  If `Good t` fails then some vertex has stopped degree sum at least
`c₂ n`. -/
theorem exists_large_sum_of_not_good (hn : 0 < n) (hc₂ : 0 < c₂) {D : ℝ}
    (hD : ∀ k, D ≤ ((candidates Gs (ends k)).card : ℝ)) (hexcl : 4 * c₂ * n ≤ D)
    (ω : Fin t → Perm (Fin n)) :
    ∀ k, k ≤ t → ¬ Good Gs ends c₂ k ω →
      ∃ v, c₂ * n ≤ ∑ j, stoppedIncr Gs ends c₂ v j ω
  | 0, _, h => by
    exact absurd ⟨∅, rfl, fun x => by rw [degIn_empty, Nat.cast_zero]; positivity⟩ h
  | k + 1, hk, h => by
    by_cases hg : Good Gs ends c₂ k ω
    · obtain ⟨U, hU, hb⟩ := hg
      set kk : Fin t := ⟨k, by omega⟩ with hkk
      have hav := card_available_ge hexcl (hD kk) hb
      have hDpos : 0 < D := by
        have : 0 < c₂ * n := by positivity
        linarith
      have hne : (available Gs U (ends kk)).Nonempty := by
        rw [← card_pos]
        have : (0 : ℝ) < (available Gs U (ends kk)).card := by linarith
        exact_mod_cast this
      obtain ⟨z, hz⟩ := pickFirst_isSome hne (ω kk)
      have hapex : apex Gs ends kk ω = some z := by
        rw [apex_eq_pickFirst Gs ends hU]; exact hz
      have hU' : usedAfter Gs ends (k + 1) ω = some (U ∪ newEdges (ends kk) z) :=
        (usedAfter_succ_eq_some_iff Gs ends kk ω _).2 ⟨U, z, hU, hapex, rfl⟩
      have : ¬ ∀ x, (degIn (U ∪ newEdges (ends kk) z) x : ℝ) < c₂ * n :=
        fun hb' => h ⟨_, hU', hb'⟩
      push Not at this
      obtain ⟨v, hv⟩ := this
      refine ⟨v, ?_⟩
      have hle := degIn_le_sum_incrAt Gs ends v ω (k + 1) hk _ hU'
      have hgood : ∀ j ∈ univ.filter (fun j : Fin t => (j : ℕ) < k + 1),
          incrAt Gs ends v j ω = stoppedIncr Gs ends c₂ v j ω := by
        intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj
        unfold stoppedIncr
        rw [ite_eq_left (good_anti Gs ends c₂ (show (j : ℕ) ≤ k by omega) ⟨U, hU, hb⟩)]
      rw [sum_congr rfl hgood] at hle
      calc c₂ * n ≤ _ := hv
        _ ≤ _ := hle
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun j _ _ => stoppedIncr_nonneg Gs ends c₂ v j ω
    · exact exists_large_sum_of_not_good hn hc₂ hD hexcl ω k (by omega) hg

/-- The per-step expectation bound for a uniformly random choice of permutation. -/
theorem sum_unif_stepIncr_le (A : Finset (Fin n)) (hA : A.Nonempty) (p : Fin n × Fin n)
    (v : Fin n) :
    ∑ σ : Perm (Fin n), 1 / (Nat.factorial n : ℝ) *
        ((pickFirst A σ).map fun z => (stepIncr p z v : ℝ)).getD 0 ≤
      (if v = p.1 ∨ v = p.2 then 1 else 0) + (if v ∈ A then 2 / (A.card : ℝ) else 0) := by
  set a : ℝ := if v = p.1 ∨ v = p.2 then 1 else 0 with ha
  have hfac : (0 : ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  have hpt : ∀ σ : Perm (Fin n), ((pickFirst A σ).map fun z => (stepIncr p z v : ℝ)).getD 0 ≤
      a + 2 * (if pickFirst A σ = some v then 1 else 0) := by
    intro σ
    obtain ⟨z, hz⟩ := pickFirst_isSome hA σ
    rw [hz]
    simp only [Option.map_some, Option.getD_some, Option.some.injEq, ha, stepIncr]
    by_cases h1 : v = p.1 ∨ v = p.2
    · simp only [h1, ite_true, Nat.cast_one]
      split_ifs <;> norm_num
    · simp only [h1, ite_false, zero_add]
      by_cases h2 : v = z
      · subst h2; simp
      · simp [h2, Ne.symm h2]
  have hcard : (univ : Finset (Perm (Fin n))).card = Nat.factorial n := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  calc ∑ σ : Perm (Fin n), 1 / (Nat.factorial n : ℝ) *
        ((pickFirst A σ).map fun z => (stepIncr p z v : ℝ)).getD 0
      ≤ ∑ σ : Perm (Fin n), 1 / (Nat.factorial n : ℝ) *
          (a + 2 * (if pickFirst A σ = some v then 1 else 0)) :=
        sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (by positivity)
    _ = a + 2 / (Nat.factorial n : ℝ) *
          ((univ.filter fun σ : Perm (Fin n) => pickFirst A σ = some v).card : ℝ) := by
        rw [← mul_sum, sum_add_distrib, sum_const, ← mul_sum, sum_boole, hcard, nsmul_eq_mul]
        field_simp
    _ ≤ a + (if v ∈ A then 2 / (A.card : ℝ) else 0) := by
        gcongr
        split_ifs with hv
        · rw [card_pickFirst_eq hv]
          apply le_of_eq
          field_simp
        · rw [card_pickFirst_eq_zero hv]
          simp

/-- **Domination bound**: conditionally on the first `k` steps, the stopped increment at
step `k` has expectation at most `stepBound D v k`. -/
theorem condExpPrefix_stoppedIncr_le {D : ℝ} (hc₂ : 0 < c₂) (hn : 0 < n)
    (hD : ∀ k, D ≤ ((candidates Gs (ends k)).card : ℝ)) (hexcl : 4 * c₂ * n ≤ D)
    (v : Fin n) (k : Fin t) (ω : Fin t → Perm (Fin n)) :
    condExpPrefix (unifPerm t n) k (fun ω' => |stoppedIncr Gs ends c₂ v k ω'|) ω ≤
      stepBound Gs ends D v k := by
  have hDpos : 0 < D := by
    have : 0 < c₂ * n := by positivity
    linarith
  have hadapt : Adapted ((k : ℕ) + 1) (fun ω' => |stoppedIncr Gs ends c₂ v k ω'|) :=
    fun ω ω' h => by simp only [stoppedIncr_adapted Gs ends c₂ v k ω ω' h]
  rw [condExpPrefix_eq_of_adapted (unifPerm_isPMF t n) k hadapt ω]
  have hμ0 : 0 ≤ stepBound Gs ends D v k := by
    unfold stepBound; split_ifs <;> positivity
  have hgood : ∀ σ, Good Gs ends c₂ k (Function.update ω k σ) = Good Gs ends c₂ k ω :=
    fun σ => (good_adapted Gs ends c₂ k).update k le_rfl ω σ
  by_cases hg : Good Gs ends c₂ k ω
  · obtain ⟨U, hU, hb⟩ := hg
    set A := available Gs U (ends k) with hAdef
    have hA := card_available_ge hexcl (hD k) hb
    have hne : A.Nonempty := by
      rw [← card_pos]
      have : (0 : ℝ) < A.card := by linarith
      exact_mod_cast this
    have hterm : ∀ σ, |stoppedIncr Gs ends c₂ v k (Function.update ω k σ)| =
        ((pickFirst A σ).map fun z => (stepIncr (ends k) z v : ℝ)).getD 0 := by
      intro σ
      have hU' : usedAfter Gs ends k (Function.update ω k σ) = some U := by
        rw [(usedAfter_adapted Gs ends k).update k le_rfl ω σ, hU]
      have hap : apex Gs ends k (Function.update ω k σ) = pickFirst A σ := by
        rw [apex_eq_pickFirst Gs ends hU', Function.update_self]
      rw [abs_of_nonneg (stoppedIncr_nonneg Gs ends c₂ v k _)]
      unfold stoppedIncr
      rw [ite_eq_left ((hgood σ).symm ▸ ⟨U, hU, hb⟩), incrAt, hap]
    simp only [hterm, unifPerm]
    refine (sum_unif_stepIncr_le A hne (ends k) v).trans ?_
    unfold stepBound
    gcongr
    split_ifs with h1 h2 h2
    · rw [div_le_div_iff₀ (by exact_mod_cast card_pos.2 hne) hDpos]
      linarith
    · exact absurd ((mem_filter.1 h1).1) h2
    · positivity
    · exact le_rfl
  · have hzero : ∀ σ, |stoppedIncr Gs ends c₂ v k (Function.update ω k σ)| = 0 := by
      intro σ
      unfold stoppedIncr
      rw [ite_eq_right (by rw [hgood σ]; exact hg), abs_zero]
    simp only [hzero, mul_zero, sum_const_zero]
    exact hμ0

/-- **Probabilistic core of Lemma 2.9.**  If every edge of `L` has at least `D` candidate
apexes, `4 c₂ n ≤ D`, and the domination bounds sum to at most `c₂ n / 2` at every vertex, then
the probability that the algorithm aborts or produces a graph `S` which is not `c₂`-bounded is
at most `n exp(-c₂ n / 16)`. -/
theorem cover_fail_prob_le (hn : 0 < n) (hc₂ : 0 < c₂) {D : ℝ}
    (hD : ∀ k, D ≤ ((candidates Gs (ends k)).card : ℝ)) (hexcl : 4 * c₂ * n ≤ D)
    (hμ : ∀ v, ∑ k, stepBound Gs ends D v k ≤ c₂ * n / 2) :
    pProb (unifPerm t n) (fun ω => ¬ Good Gs ends c₂ t ω) ≤
      n * Real.exp (-(c₂ * n / 16)) := by
  have hP := unifPerm_isPMF t n
  have hμpos : 0 < c₂ * n / 2 := by positivity
  have hdom : ∀ v, IsDominated (unifPerm t n) (stoppedIncr Gs ends c₂ v) 2 (c₂ * n / 2) :=
    fun v => ⟨abs_stoppedIncr_le Gs ends c₂ v, stoppedIncr_adapted Gs ends c₂ v,
      stepBound Gs ends D v, condExpPrefix_stoppedIncr_le hc₂ hn hD hexcl v, hμ v⟩
  calc pProb (unifPerm t n) (fun ω => ¬ Good Gs ends c₂ t ω)
      ≤ pProb (unifPerm t n) (fun ω => ∃ v ∈ (univ : Finset (Fin n)),
          (1 + 1) * (c₂ * n / 2) ≤ ∑ k, |stoppedIncr Gs ends c₂ v k ω|) := by
        refine pProb_mono hP fun ω h => ?_
        obtain ⟨v, hv⟩ := exists_large_sum_of_not_good hn hc₂ hD hexcl ω t le_rfl h
        refine ⟨v, mem_univ _, ?_⟩
        simp only [abs_of_nonneg (stoppedIncr_nonneg Gs ends c₂ v _ ω)]
        linarith
    _ ≤ ∑ v : Fin n, pProb (unifPerm t n) (fun ω =>
          (1 + 1) * (c₂ * n / 2) ≤ ∑ k, |stoppedIncr Gs ends c₂ v k ω|) :=
        pProb_exists_le hP _ _
    _ ≤ ∑ _v : Fin n, Real.exp (-(c₂ * n / 16)) := by
        refine sum_le_sum fun v _ => (dominated_upper_tail hP (hdom v) one_pos two_pos
          hμpos).trans (le_of_eq ?_)
        congr 1
        ring
    _ = n * Real.exp (-(c₂ * n / 16)) := by simp

end CoverStep

end Keevash
