/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.HoleStep2
public import PseudorandomLib.Asymptotics

/-!
# Lemma 3.1 of Keevash, *Counting Steiner triple systems*: integral decomposition with a
bounded positive part

Let `S` be a tridivisible integer edge vector on `V = Fin n` which is `c₂`-bounded
(`|S|(v) < c₂ n` for all `v`, with multiplicities; `IsBoundedZ`).  The random construction
`Phi S ω₀ ω₁ ω₂ = Φ₀ + Φ₁ + Φ₂` of `HoleAlgo.lean`/`HoleStep2.lean` (three rounds of random
choices, the later ones depending on the earlier ones) always satisfies `∂₂ Φ = S` on edges, and

* `lemma_3_1_explicit`: for `n ≥ 404`, the probability that `∂₂ Φ⁺` is **not**
  `100 c₂`-bounded is at most `3 n exp(-c₂ n / 500)`;
* `lemma_3_1_whp`: for `a < 1` there are `β > 0` and `n₀` such that, for `n ≥ n₀` and
  `c₂ ≥ n^{-a}`, the failure probability is at most `exp(-n^β)`;
* `exists_bounded_integral_decomposition`: for every `c₂ > 0` and all large `n`, every
  tridivisible `c₂`-bounded `S` has an integral decomposition `∂₂ Φ = S` with `∂₂ Φ⁺`
  `100 c₂`-bounded.

The probability is the iterated expectation `failProb` over the three rounds (each a product of
uniformly random permutations, `CoverStep.unifPerm`).  The constants: with `D = c₂ n`, the loads
are at most `1.1 · 0.505 D`, `1.1 · 1.01 D` and `1.1 · 24.24 D` whp (`exists_load_tail`, i.e.
Lemma 2.8), and then `2 · #{triangles of Ψ at v} < 84.6 D < 100 D`.

## Deviations from the paper (§3.1)

1. *Input.*  `S` is an arbitrary integer edge vector (the paper has a simple graph `S ⊆ G`);
   the graph `G` plays no role in the statement.  Step 0 uses `m₀ = |∂₀ S| / 3` triangles with
   the sign of `∂₀ S`.
2. *"whp".*  Made explicit: failure probability `≤ 3 n exp(-c₂ n / 500)` for every `n ≥ 404`
   (`lemma_3_1_explicit`; `n ≥ 404` gives `n / (n - 4) ≤ 1.01`), and `≤ exp(-n^β)` with
   `β = (1 - a)/2` once `c₂ ≥ n^{-a}` (`a < 1`) and `n` is large (`lemma_3_1_whp`).
3. *Probability space.*  The three steps are three rounds of random choices; the number of
   choices of a round depends on the earlier rounds (e.g. `m₁` depends on `J⁰`), so the
   probability is the iterated expectation `failProb` instead of a single product space.  Each
   choice is "a uniformly random vertex outside a forbidden set of size `≤ 4`", realised as the
   first allowed vertex in a uniformly random permutation (`HoleChoice.lean`).  In Step 0 a
   uniformly random triangle is an ordered triple of distinct uniformly random vertices.
4. *Concentration.*  Instead of Chernoff/Bernstein for each step we use Lemma 2.8 (dominated
   sums, `exists_load_tail`) for the vertex loads of every step, with `δ = 1/10`.
5. *Step 1.*  The paper states that the pair graph `{a_i b_i}` is `8 c₂`-bounded; we bound the
   loads `#{i : v ∈ {a_i, b_i}} < 1.111 c₂ n` directly and use that the edges `a_i b_i` cancel in
   `∂₂ Φ₁` (`bd2_Phi1_eq`).
6. *Step 2.*  The paper's ladder with rungs `x_i y_i` and its repair of degenerate rungs is not
   correct in general (consecutive degenerate rungs occur); we use rungs through auxiliary
   random vertices (`HoleLadder.lean`) and cones with random apexes over all four-cycles.
7. *Constant.*  The bound `100 c₂` of the paper holds; our budget gives `84.55 c₂`
   (`Sanity.budget`).
8. `∂₂ Φ = S` holds for every outcome (`bd2_Phi`); only the boundedness is probabilistic.
-/

@[expose] public section

open Finset Pseudorandom Equiv Filter

namespace Keevash

namespace Hole

/-! ### Asymptotics -/

/-- `3 x exp(-x^{2b} / 500) ≤ exp(-x^b)` for all large `x`. -/
theorem eventually_three_mul_exp_le (b : ℝ) (hb : 0 < b) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    3 * (n : ℝ) * Real.exp (-((n : ℝ) ^ (2 * b) / 500)) ≤ Real.exp (-(n : ℝ) ^ b) := by
  have h1 := eventually_mul_log_le_rpow (c := 2 * b) (by positivity) 2000
  have h2 := eventually_rpow_le_mul_rpow (σ := b) (γ := 2 * b) (c := 1 / 2000) (by linarith)
    (by norm_num)
  have h3 := eventually_const_le_rpow (c := 2 * b) (by positivity) (2000 * Real.log 3)
  have h4 : ∀ᶠ x : ℝ in atTop,
      3 * x * Real.exp (-(x ^ (2 * b) / 500)) ≤ Real.exp (-x ^ b) := by
    filter_upwards [h1, h2, h3, eventually_ge_atTop 1] with x hx1 hx2 hx3 hx4
    have hx0 : 0 < x := by linarith
    have hp : 0 ≤ x ^ (2 * b) := Real.rpow_nonneg hx0.le _
    calc 3 * x * Real.exp (-(x ^ (2 * b) / 500)) =
          Real.exp (Real.log 3 + Real.log x + -(x ^ (2 * b) / 500)) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log hx0, Real.exp_log (by norm_num)]
      _ ≤ Real.exp (-x ^ b) := Real.exp_le_exp.2 (by linarith)
  exact eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually h4)

/-! ### Iterated random choices -/

section Nested

variable {n : ℕ}

/-- Three rounds of random choices: if each round fails with probability `≤ ε` (uniformly in
the earlier rounds) and the bad event is excluded when no round fails, then the bad event has
probability `≤ 3 ε`. -/
theorem nested_bound {T0 : ℕ} {T1 : (Fin T0 → Perm (Fin n)) → ℕ}
    {T2' : ∀ ω0 : Fin T0 → Perm (Fin n), (Fin (T1 ω0) → Perm (Fin n)) → ℕ}
    (Bad : ∀ ω0 ω1, (Fin (T2' ω0 ω1) → Perm (Fin n)) → Prop)
    (E0 : (Fin T0 → Perm (Fin n)) → Prop) (E1 : ∀ ω0, (Fin (T1 ω0) → Perm (Fin n)) → Prop)
    (E2 : ∀ ω0 ω1, (Fin (T2' ω0 ω1) → Perm (Fin n)) → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (h0 : pProb (CoverStep.unifPerm T0 n) (fun ω0 => ¬ E0 ω0) ≤ ε)
    (h1 : ∀ ω0, pProb (CoverStep.unifPerm (T1 ω0) n) (fun ω1 => ¬ E1 ω0 ω1) ≤ ε)
    (h2 : ∀ ω0 ω1, pProb (CoverStep.unifPerm (T2' ω0 ω1) n) (fun ω2 => ¬ E2 ω0 ω1 ω2) ≤ ε)
    (hgood : ∀ ω0 ω1 ω2, E0 ω0 → E1 ω0 ω1 → E2 ω0 ω1 ω2 → ¬ Bad ω0 ω1 ω2) :
    pE (CoverStep.unifPerm T0 n) (fun ω0 => pE (CoverStep.unifPerm (T1 ω0) n) (fun ω1 =>
      pProb (CoverStep.unifPerm (T2' ω0 ω1) n) (Bad ω0 ω1))) ≤ 3 * ε := by
  classical
  have hP := fun t => CoverStep.unifPerm_isPMF t n
  set I0 : (Fin T0 → Perm (Fin n)) → ℝ := fun ω0 => if E0 ω0 then 0 else 1 with hI0
  set I1 : ∀ ω0, (Fin (T1 ω0) → Perm (Fin n)) → ℝ := fun ω0 ω1 => if E1 ω0 ω1 then 0 else 1
    with hI1
  have hI0n : ∀ ω0, 0 ≤ I0 ω0 := fun ω0 => by simp only [hI0]; split_ifs <;> norm_num
  have hI1n : ∀ ω0 ω1, 0 ≤ I1 ω0 ω1 := fun ω0 ω1 => by simp only [hI1]; split_ifs <;> norm_num
  have inner : ∀ ω0 ω1, pProb (CoverStep.unifPerm (T2' ω0 ω1) n) (Bad ω0 ω1) ≤
      I0 ω0 + I1 ω0 ω1 + ε := by
    intro ω0 ω1
    by_cases e0 : E0 ω0
    · by_cases e1 : E1 ω0 ω1
      · have : pProb (CoverStep.unifPerm (T2' ω0 ω1) n) (Bad ω0 ω1) ≤ ε :=
          (pProb_mono (hP _) fun ω2 hb he => hgood ω0 ω1 ω2 e0 e1 he hb).trans (h2 ω0 ω1)
        linarith [hI0n ω0, hI1n ω0 ω1]
      · have : I1 ω0 ω1 = 1 := by simp [hI1, e1]
        linarith [pProb_le_one (hP (T2' ω0 ω1)) (Bad ω0 ω1), hI0n ω0]
    · have : I0 ω0 = 1 := by simp [hI0, e0]
      linarith [pProb_le_one (hP (T2' ω0 ω1)) (Bad ω0 ω1), hI1n ω0 ω1]
  have hpE1 : ∀ ω0, pE (CoverStep.unifPerm (T1 ω0) n) (I1 ω0) ≤ ε := fun ω0 => by
    rw [← pProb_eq_pE (fun ω1 => ¬ E1 ω0 ω1) (I1 ω0) (fun ω1 h => by simp [hI1, h])
      (fun ω1 h => by simp [hI1, not_not.1 h])]
    exact h1 ω0
  have middle : ∀ ω0, pE (CoverStep.unifPerm (T1 ω0) n) (fun ω1 =>
      pProb (CoverStep.unifPerm (T2' ω0 ω1) n) (Bad ω0 ω1)) ≤ I0 ω0 + 2 * ε := by
    intro ω0
    refine (pE_mono (hP _) fun ω1 => inner ω0 ω1).trans ?_
    rw [pE_add, pE_add, pE_const (hP _), pE_const (hP _)]
    linarith [hpE1 ω0]
  have hpE0 : pE (CoverStep.unifPerm T0 n) I0 ≤ ε := by
    rw [← pProb_eq_pE (fun ω0 => ¬ E0 ω0) I0 (fun ω0 h => by simp [hI0, h])
      (fun ω0 h => by simp [hI0, not_not.1 h])]
    exact h0
  refine (pE_mono (hP _) middle).trans ?_
  rw [pE_add, pE_const (hP _)]
  linarith

/-- If an iterated expectation is `< 1`, some outcome has inner value `< 1`. -/
theorem exists_lt_one_of_pE_lt_one {T : ℕ} {f : (Fin T → Perm (Fin n)) → ℝ}
    (h : pE (CoverStep.unifPerm T n) f < 1) : ∃ ω, f ω < 1 := by
  by_contra hc
  push Not at hc
  have := pE_mono (CoverStep.unifPerm_isPMF T n) hc
  rw [pE_const (CoverStep.unifPerm_isPMF T n)] at this
  linarith

end Nested

/-! ### The construction -/

variable {n : ℕ} [NeZero n]

/-- The random integral decomposition `Φ = Φ₀ + Φ₁ + Φ₂`. -/
noncomputable def Phi (S : Finset (Fin n) → ℤ) (ω0 : Fin (3 * m0 S) → Perm (Fin n))
    (ω1 : Fin (2 * m1 (J0 S ω0)) → Perm (Fin n))
    (ω2 : Fin (T2 (J1 (J0 S ω0) ω1)) → Perm (Fin n)) : Finset (Fin n) → ℤ :=
  Phi0 S ω0 + Phi1 (J0 S ω0) ω1 + Phi2 (J1 (J0 S ω0) ω1) ω2

/-- The nonnegative majorant `Ψ = Ψ₀ + Ψ₁⁺ + Ψ₂` of `Φ`. -/
noncomputable def Psi (S : Finset (Fin n) → ℤ) (ω0 : Fin (3 * m0 S) → Perm (Fin n))
    (ω1 : Fin (2 * m1 (J0 S ω0)) → Perm (Fin n))
    (ω2 : Fin (T2 (J1 (J0 S ω0) ω1)) → Perm (Fin n)) : Finset (Fin n) → ℤ :=
  Psi0 S ω0 + PsiP1 (J0 S ω0) ω1 + Psi2 (J1 (J0 S ω0) ω1) ω2

omit [NeZero n] in
/-- The conclusion of Lemma 3.1 for `Φ`: `∂₂ Φ = S` on edges and `∂₂ Φ⁺` is `c`-bounded. -/
def Success (S : Finset (Fin n) → ℤ) (c : ℝ) (Φ : Finset (Fin n) → ℤ) : Prop :=
  (∀ e : Finset (Fin n), e.card = 2 → bd2 Φ e = S e) ∧ IsBoundedZ (bd2 (posPart Φ)) c

/-- The probability that the random construction fails to give `∂₂ Φ = S` with `∂₂ Φ⁺`
`c`-bounded: iterated expectation over the three rounds of uniformly random choices. -/
noncomputable def failProb (S : Finset (Fin n) → ℤ) (c : ℝ) : ℝ :=
  pE (CoverStep.unifPerm (3 * m0 S) n) fun ω0 =>
    pE (CoverStep.unifPerm (2 * m1 (J0 S ω0)) n) fun ω1 =>
      pProb (CoverStep.unifPerm (T2 (J1 (J0 S ω0) ω1)) n) fun ω2 =>
        ¬ Success S c (Phi S ω0 ω1 ω2)

/-- `∂₂ Φ = S` on edges, for every outcome. -/
theorem bd2_Phi (hn : 5 ≤ n) {S : Finset (Fin n) → ℤ} (hS : Tridivisible S)
    (ω0 : Fin (3 * m0 S) → Perm (Fin n)) (ω1 : Fin (2 * m1 (J0 S ω0)) → Perm (Fin n))
    (ω2 : Fin (T2 (J1 (J0 S ω0) ω1)) → Perm (Fin n)) {e : Finset (Fin n)} (he : e.card = 2) :
    bd2 (Phi S ω0 ω1 ω2) e = S e := by
  have hdeg := deg_J1 hn (tridivisible_J0 hS ω0) (total_J0 hn hS ω0) ω1
  unfold Phi
  rw [bd2_add, bd2_add, Pi.add_apply, Pi.add_apply, bd2_Phi2 hn hdeg ω2 he,
    show J1 (J0 S ω0) ω1 e = J0 S ω0 e - bd2 (Phi1 (J0 S ω0) ω1) e from rfl,
    show J0 S ω0 e = S e - bd2 (Phi0 S ω0) e from rfl]
  ring

theorem Phi_le_Psi (S : Finset (Fin n) → ℤ) (ω0 : Fin (3 * m0 S) → Perm (Fin n))
    (ω1 : Fin (2 * m1 (J0 S ω0)) → Perm (Fin n))
    (ω2 : Fin (T2 (J1 (J0 S ω0) ω1)) → Perm (Fin n)) (t : Finset (Fin n)) :
    Phi S ω0 ω1 ω2 t ≤ Psi S ω0 ω1 ω2 t := by
  unfold Phi Psi
  simp only [Pi.add_apply]
  linarith [Phi0_le_Psi0 S ω0 t, Phi1_le_PsiP1 (J0 S ω0) ω1 t,
    Phi2_le_Psi2 (J1 (J0 S ω0) ω1) ω2 t]

theorem Psi_nonneg (S : Finset (Fin n) → ℤ) (ω0 : Fin (3 * m0 S) → Perm (Fin n))
    (ω1 : Fin (2 * m1 (J0 S ω0)) → Perm (Fin n))
    (ω2 : Fin (T2 (J1 (J0 S ω0) ω1)) → Perm (Fin n)) (t : Finset (Fin n)) :
    0 ≤ Psi S ω0 ω1 ω2 t := by
  unfold Psi
  simp only [Pi.add_apply]
  linarith [Psi0_nonneg S ω0 t, PsiP1_nonneg (J0 S ω0) ω1 t,
    Psi2_nonneg (J1 (J0 S ω0) ω1) ω2 t]

/-- **The deterministic part of Lemma 3.1**: if the three loads are below their thresholds,
then `Φ` is a decomposition with `100 c₂`-bounded positive part. -/
theorem success_of_loads (hn : 5 ≤ n) {S : Finset (Fin n) → ℤ} {c : ℝ} (hS : Tridivisible S)
    (hb : IsBoundedZ S c) (ω0 : Fin (3 * m0 S) → Perm (Fin n))
    (ω1 : Fin (2 * m1 (J0 S ω0)) → Perm (Fin n))
    (ω2 : Fin (T2 (J1 (J0 S ω0) ω1)) → Perm (Fin n))
    (h0 : ∀ v, load rule0 (fun _ => 1) ω0 v < 11 / 10 * (505 / 1000 * (c * n)))
    (h1 : ∀ v, load (rule1 (J0 S ω0)) (fun _ => 1) ω1 v < 11 / 10 * (101 / 100 * (c * n)))
    (h2 : ∀ v, load (rule2 (lad (J1 (J0 S ω0) ω1))) (w2 (lad (J1 (J0 S ω0) ω1))) ω2 v <
      11 / 10 * (2424 / 100 * (c * n))) :
    Success S (100 * c) (Phi S ω0 ω1 ω2) := by
  refine ⟨fun e he => bd2_Phi hn hS ω0 ω1 ω2 he,
    isBoundedZ_bd2_posPart (Phi_le_Psi S ω0 ω1 ω2) (Psi_nonneg S ω0 ω1 ω2) fun v => ?_⟩
  have hJt : Tridivisible (J0 S ω0) := tridivisible_J0 hS ω0
  have hJ0 : total (J0 S ω0) = 0 := total_J0 hn hS ω0
  have hD : (0 : ℝ) < c * n := lt_of_le_of_lt (by exact_mod_cast absDeg_nonneg S v) (hb v)
  have eΨ : (triCount (Psi S ω0 ω1 ω2) v : ℝ) = triCount (Psi0 S ω0) v +
      triCount (PsiP1 (J0 S ω0) ω1) v + triCount (Psi2 (J1 (J0 S ω0) ω1) ω2) v := by
    unfold Psi; rw [triCount_add, triCount_add]; push_cast; ring
  have e0 := triCount_Psi0 hn S ω0 v
  have e1 := triCount_PsiP1 hn ω1 v
  have e2 := triCount_Psi2 hn (J1 (J0 S ω0) ω1) ω2 v
  have bS := hb v
  have bJ : (absDeg (J0 S ω0) v : ℝ) ≤ absDeg S v + 2 * triCount (Psi0 S ω0) v := by
    exact_mod_cast absDeg_J0_le S ω0 v
  have bcp : (2 * (xpList (J0 S ω0)).count v : ℝ) ≤ absDeg (J0 S ω0) v := by
    exact_mod_cast two_mul_count_xp_le (J0 S ω0) hJt v
  have bJ1 := absDeg_J1_le' hn hJt hJ0 ω1 v
  have bdeg : ((|deg v (J0 S ω0)| : ℤ) : ℝ) ≤ absDeg (J0 S ω0) v := by
    exact_mod_cast abs_deg_le_absDeg (J0 S ω0) v
  have bfix : ((lad (J1 (J0 S ω0) ω1)).fix v : ℝ) ≤ absDeg (J1 (J0 S ω0) ω1) v := by
    exact_mod_cast fix_le_absDeg (J1 (J0 S ω0) ω1) v
  have l0 := h0 v
  have l1 := h1 v
  have l2 := h2 v
  rw [eΨ, e0, e1, e2]
  rw [e0] at bJ
  linarith

/-- One round fails (some load exceeds `1.1 μ`) with probability `≤ n exp(-D / 500)`. -/
theorem round_fail_le (F : Rule n) (hF : ∀ k h, (F k h).card ≤ 4) (hn : 4 < n) {T : ℕ}
    (w : ℕ → ℝ) (hw0 : ∀ k, 0 ≤ w k) {C μ D : ℝ} (hwC : ∀ k, w k ≤ C) (hC : 0 < C)
    (hμ : ∑ k ∈ range T, w k / ((n : ℝ) - 4) ≤ μ) (hμ0 : 0 < μ)
    (hexp : D / 500 ≤ μ * (1 / 10) ^ 2 / (2 * (1 + 1 / 10) * C)) :
    pProb (CoverStep.unifPerm T n) (fun ω => ¬ ∀ v, load F w ω v < 11 / 10 * μ) ≤
      n * Real.exp (-(D / 500)) := by
  refine le_trans (pProb_mono (CoverStep.unifPerm_isPMF T n) fun ω h => ?_)
    ((exists_load_tail F hF hn w hw0 hwC hC hμ hμ0 (by norm_num : (0 : ℝ) < 1 / 10)).trans ?_)
  · push Not at h
    obtain ⟨v, hv⟩ := h
    exact ⟨v, by linarith⟩
  · gcongr

/-- **Lemma 3.1, explicit form.** For `n ≥ 404`, a tridivisible `c₂`-bounded integer edge vector
`S`: the random `Φ` satisfies `∂₂ Φ = S` and `∂₂ Φ⁺` is `100 c₂`-bounded, except with
probability at most `3 n exp(-c₂ n / 500)`. -/
theorem lemma_3_1_explicit (hn : 404 ≤ n) {S : Finset (Fin n) → ℤ} {c₂ : ℝ}
    (hS : Tridivisible S) (hb : IsBoundedZ S c₂) :
    failProb S (100 * c₂) ≤ 3 * (n * Real.exp (-(c₂ * n / 500))) := by
  have hn5 : 5 ≤ n := by omega
  have hn4 : 4 < n := by omega
  set D := c₂ * n with hDdef
  have hnr : (404 : ℝ) ≤ n := by exact_mod_cast hn
  have hn4r : (0 : ℝ) < n - 4 := by linarith
  have hD : 0 < D := lt_of_le_of_lt (by exact_mod_cast absDeg_nonneg S 0) (hb 0)
  -- the total mass of `S`
  have hA : (∑ v, absDeg S v : ℝ) < n * D := by
    have := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin n)) fun v _ => hb v
    simpa using this
  have hρ : ∀ X : ℝ, X ≤ n * D → X / ((n : ℝ) - 4) ≤ 101 / 100 * D := fun X hX => by
    rw [div_le_iff₀ hn4r]; nlinarith
  have hε : 0 ≤ (n : ℝ) * Real.exp (-(D / 500)) := by positivity
  refine (nested_bound (T1 := fun ω0 => 2 * m1 (J0 S ω0))
    (T2' := fun ω0 ω1 => T2 (J1 (J0 S ω0) ω1))
    (fun ω0 ω1 ω2 => ¬ Success S (100 * c₂) (Phi S ω0 ω1 ω2))
    (fun ω0 => ∀ v, load rule0 (fun _ => 1) ω0 v < 11 / 10 * (505 / 1000 * D))
    (fun ω0 ω1 => ∀ v, load (rule1 (J0 S ω0)) (fun _ => 1) ω1 v < 11 / 10 * (101 / 100 * D))
    (fun ω0 ω1 ω2 => ∀ v, load (rule2 (lad (J1 (J0 S ω0) ω1))) (w2 (lad (J1 (J0 S ω0) ω1))) ω2 v
      < 11 / 10 * (2424 / 100 * D)) hε ?_ ?_ ?_ ?_).trans (le_of_eq (by rw [hDdef]))
  · -- Step 0
    refine round_fail_le rule0 rule0_card hn4 _ (fun _ => zero_le_one) (C := 1)
      (fun _ => le_rfl) one_pos ?_ (by positivity) (by ring_nf; linarith)
    have h3 : ((2 * (3 * m0 S) : ℤ) : ℝ) ≤ ∑ v, (absDeg S v : ℝ) := by
      exact_mod_cast three_m0_le S
    push_cast at h3
    rw [← sum_div, sum_const, card_range, nsmul_eq_mul, mul_one]
    have := hρ (2 * ((3 * m0 S : ℕ) : ℝ)) (by push_cast; linarith)
    rw [mul_div_assoc] at this
    linarith
  · -- Step 1
    intro ω0
    refine round_fail_le (rule1 (J0 S ω0)) (rule1_card _) hn4 _ (fun _ => zero_le_one) (C := 1)
      (fun _ => le_rfl) one_pos ?_ (by positivity) (by ring_nf; linarith)
    have h4 : ((4 * m1 (J0 S ω0) : ℤ) : ℝ) ≤ ∑ v, (absDeg (J0 S ω0) v : ℝ) := by
      exact_mod_cast four_m1_le (tridivisible_J0 hS ω0) (total_J0 hn5 hS ω0)
    have h5 : (∑ v, (absDeg (J0 S ω0) v : ℝ)) ≤ 2 * ∑ v, (absDeg S v : ℝ) := by
      exact_mod_cast sum_absDeg_J0_le hn5 S ω0
    push_cast at h4
    rw [← sum_div, sum_const, card_range, nsmul_eq_mul, mul_one]
    exact hρ _ (by push_cast; linarith)
  · -- Step 2
    intro ω0 ω1
    refine round_fail_le (rule2 (lad (J1 (J0 S ω0) ω1))) (rule2_card _) hn4 _ (w2_nonneg _)
      (C := 8) (w2_le _) (by norm_num) ?_ (by positivity) (by ring_nf; linarith)
    have h4 : ((2 * (lad (J1 (J0 S ω0) ω1)).N : ℤ) : ℝ) ≤
        ∑ v, (absDeg (J1 (J0 S ω0) ω1) v : ℝ) := by
      exact_mod_cast two_N_le (J1 (J0 S ω0) ω1)
    have h5 : (∑ v, (absDeg (J1 (J0 S ω0) ω1) v : ℝ)) ≤ 3 * ∑ v, (absDeg (J0 S ω0) v : ℝ) := by
      exact_mod_cast sum_absDeg_J1_le hn5 (tridivisible_J0 hS ω0) (total_J0 hn5 hS ω0) ω1
    have h6 : (∑ v, (absDeg (J0 S ω0) v : ℝ)) ≤ 2 * ∑ v, (absDeg S v : ℝ) := by
      exact_mod_cast sum_absDeg_J0_le hn5 S ω0
    push_cast at h4
    rw [← sum_div, sum_w2]
    have := hρ ((8 * (lad (J1 (J0 S ω0) ω1)).N : ℝ) / 24) (by linarith)
    have e : 8 * ((lad (J1 (J0 S ω0) ω1)).N : ℝ) / ((n : ℝ) - 4) =
        24 * ((8 * (lad (J1 (J0 S ω0) ω1)).N : ℝ) / 24 / ((n : ℝ) - 4)) := by
      field_simp
    rw [e]
    have h7 : (8 * ((lad (J1 (J0 S ω0) ω1)).N : ℝ) / 24 / ((n : ℝ) - 4)) ≤ 101 / 100 * D :=
      hρ _ (by linarith)
    linarith
  · intro ω0 ω1 ω2 g0 g1 g2
    exact not_not.2 (success_of_loads hn5 hS hb ω0 ω1 ω2 g0 g1 g2)

/-- **Lemma 3.1 of Keevash, "whp" form.** For `a < 1` there are `β > 0` and `n₀` such that for
`n ≥ n₀`, `c₂ ≥ n^{-a}` and every tridivisible `c₂`-bounded integer edge vector `S` on `Fin n`,
the random `Φ` satisfies `∂₂ Φ = S` with `∂₂ Φ⁺` `100 c₂`-bounded with probability
`≥ 1 - exp(-n^β)`. -/
theorem lemma_3_1_whp {a : ℝ} (ha : a < 1) : ∃ β : ℝ, 0 < β ∧ ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n],
    n₀ ≤ n → ∀ (c₂ : ℝ) (S : Finset (Fin n) → ℤ), (n : ℝ) ^ (-a) ≤ c₂ → Tridivisible S →
      IsBoundedZ S c₂ → failProb S (100 * c₂) ≤ Real.exp (-(n : ℝ) ^ β) := by
  set β := (1 - a) / 2 with hβ
  have hβ0 : 0 < β := by rw [hβ]; linarith
  obtain ⟨n₀, hn₀⟩ := eventually_three_mul_exp_le β hβ0
  refine ⟨β, hβ0, max n₀ 404, fun n _ hn c₂ S hpow hS hb => ?_⟩
  have hn1 : 404 ≤ n := le_of_max_le_right hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine (lemma_3_1_explicit hn1 hS hb).trans (le_trans ?_ (hn₀ n (le_of_max_le_left hn)))
  have h2β : (n : ℝ) ^ (2 * β) = (n : ℝ) ^ (-a) * n := by
    rw [show 2 * β = -a + 1 by rw [hβ]; ring, Real.rpow_add_one hnr.ne']
  rw [h2β, ← mul_assoc]
  gcongr

/-- **Lemma 3.1 of Keevash, existence form** (what the hole-filling argument uses): for every
`c₂ > 0` and all large `n`, every tridivisible `c₂`-bounded integer edge vector `S` on `Fin n`
is `∂₂ Φ` (on edges) for an integer vector `Φ` of triangles whose positive part has
`100 c₂`-bounded edge shadow `∂₂ Φ⁺`. -/
theorem exists_bounded_integral_decomposition {c₂ : ℝ} (hc₂ : 0 < c₂) : ∃ n₀ : ℕ,
    ∀ n : ℕ, n₀ ≤ n → ∀ S : Finset (Fin n) → ℤ, Tridivisible S → IsBoundedZ S c₂ →
      ∃ Φ : Finset (Fin n) → ℤ, (∀ e : Finset (Fin n), e.card = 2 → bd2 Φ e = S e) ∧
        IsBoundedZ (bd2 (posPart Φ)) (100 * c₂) := by
  obtain ⟨β, hβ, n₁, hn₁⟩ := lemma_3_1_whp (a := 1 / 2) (by norm_num)
  have hev : ∀ᶠ x : ℝ in atTop, x ^ (-(1 / 2 : ℝ)) ≤ c₂ :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually (ge_mem_nhds hc₂)
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hev)
  refine ⟨max (max n₁ n₂) 1, fun n hn S hS hb => ?_⟩
  have hn0 : 1 ≤ n := le_of_max_le_right hn
  have : NeZero n := ⟨by omega⟩
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hfail := hn₁ n (le_trans (le_max_left _ _) (le_of_max_le_left hn)) c₂ S
    (hn₂ n (le_trans (le_max_right _ _) (le_of_max_le_left hn))) hS hb
  have hlt : failProb S (100 * c₂) < 1 := by
    refine hfail.trans_lt ?_
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (neg_lt_zero.2 (Real.rpow_pos_of_pos hnr β))
  obtain ⟨ω0, h0⟩ := exists_lt_one_of_pE_lt_one hlt
  obtain ⟨ω1, h1⟩ := exists_lt_one_of_pE_lt_one h0
  obtain ⟨ω2, -, h2⟩ := exists_of_pProb_lt_one (CoverStep.unifPerm_isPMF _ n) h1
  exact ⟨Phi S ω0 ω1 ω2, not_not.1 h2⟩

end Hole

end Keevash
