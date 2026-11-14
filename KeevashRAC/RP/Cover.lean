/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.CoverProb
public import PseudorandomLib.Asymptotics

/-! # Keevash, *Counting Steiner triple systems*, Lemma 2.9 (Cover)

Setting of §2.5: `G*` (here `Gs`) with `(G, G*)` `(6c, 16)`-typical and
`d(G*) = (1 ± 3c) γ d(G)³` with `γ > 1/4` (the conclusion of Lemma 2.4, taken as hypotheses),
`L` a `c₁`-bounded graph edge-disjoint from `G*`, its edges ordered as `e₁, …, e_t`
(`IsEdgeOrdering`), and `c₂ = 10² c₁ d(G)⁻⁶`.

* `lemma_2_9_explicit`: for one `n`, the probability that the random greedy algorithm aborts or
  that `S = G* ∩ ⋃ M^c` is not `c₂`-bounded is at most `n exp(-c₂ n / 16)`.
* `lemma_2_9`: the "whp" form: for every `a < 1` there are `β > 0` and `n₀` such that for
  `n ≥ n₀` and `c₂ ≥ n^{-a}` this probability is at most `exp(-n^β)`.
* `coverTriangles_spec` (in `CoverAlgo.lean`) describes the output when the algorithm does not
  abort: edge-disjoint triangles, each an edge of `L` plus two edges of `G*`, covering `L`.

Parameter relations (explicit hypotheses replacing the paper's `c ≪ c₁ ≪ d(G)`):
`c ≤ 1/100` and `c₁ ≤ d(G)¹² / 10⁴`.  These make `4 c₂ n ≤ (1 - 12c) d(G*)² n`, i.e. fewer than
half of the candidate triangles of any `e_i` are excluded while `S_i` is `c₂`-bounded, and make
the domination bound `μ ≤ c₂ n / 2` hold.

## Deviations from the paper

1. *Randomness.*  "Uniformly at random among the available triangles" is encoded by one
   independent uniformly random permutation `ω k` of the vertices per step, taking the first
   available apex in that order (`pickFirst`); `card_pickFirst_eq` proves that this apex is
   uniform among the available ones.  The probability space is the finite product space
   `Fin t → Perm (Fin n)` with `unifPerm`, so Lemma 2.8 (`dominated_upper_tail`) applies.
2. *"whp".*  Made explicit: failure probability `≤ n exp(-c₂ n / 16)` for each `n`, and
   `≤ exp(-n^β)` with `β = (1 - a)/2` once `c₂ ≥ n^{-a}` (`a < 1`) and `n` is large.
3. *Stopping time.*  We stop the increments at the first time `S_i` is not `c₂`-bounded (or the
   algorithm aborts) and apply Lemma 2.8 once per vertex to the whole stopped sum, so the
   paper's union bound over `t₀` is not needed; we use the one-sided form of Lemma 2.8
   (`P(∑ |Y_i| ≥ 2μ) ≤ exp(-μ/8)` with `μ = c₂ n / 2`, `C = 2`), giving `exp(-c₂ n/16)` per vertex
   instead of the paper's `2 exp(-c₂ n/24)`.
4. *Excluded choices.*  The paper bounds the excluded apexes for `e_i = v_i v_i'` by `c₂ n`;
   the correct bound is `< 2 c₂ n` (one `c₂ n` per endpoint).  We need
   `4 c₂ n ≤ (1 - 12c) d(G*)² n`, which follows from `c ≤ 1/100` and `c₁ ≤ d(G)¹² / 10⁴`.
5. *Parameters.*  `c₁` is a free parameter: Lemma 2.9 only uses that `L` is `c₁`-bounded, so the
   relation `c₁ = (50c)^{1/4}` (really `(114c)^{1/4}`, by the erratum in §2.4) plays no role.
   The paper's `c ≪ c₁ ≪ d(G)` is replaced by the explicit `c ≤ 1/100`, `c₁ ≤ d(G)¹² / 10⁴`;
   `c₂ = 10² c₁ d(G)⁻⁶` exactly as in the paper.  With these, the paper's estimate
   `E_e < 4 c₁ d(G*)⁻² < c₂ / 4` is replaced by the per-vertex bound
   `∑_i μ_i ≤ c₁ n + 2 c₁ n / ((1 - 12c) d(G*)²) ≤ 41 c₁ n / d(G)⁶ ≤ c₂ n / 2`.
6. *Hypotheses dropped.*  `G* ⊆ G`, `L ⊆ G` and `γ < 1/2` are not needed; of `L ⊆ G \ G*` only
   `L ∩ G* = ∅` is used.  Of the `(6c, 16)`-typicality of `(G, G*)` (kept as a hypothesis) only
   the case `S* = S = e_i` is used; of Lemma 2.4 only `d(G*) ≥ (1 - 3c) γ d(G)³` with `γ > 1/4`.
7. *Lemma 2.10* (counting extensions) is not needed for Lemma 2.9 and is not formalized here.
8. The ordering `e₁, …, e_t` is an arbitrary fixed listing of `E(L)` (`IsEdgeOrdering`); the
   bounds are uniform in it.
-/

@[expose] public section

namespace Keevash

namespace CoverStep

open Finset Pseudorandom Pseudorandom.Keevash Equiv Filter

variable {n : ℕ}

/-- The algorithm succeeds: it does not abort, and `S = G* ∩ ⋃ M^c` is `c₂`-bounded. -/
def CoverSucceeds (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] {t : ℕ}
    (ends : Fin t → Fin n × Fin n) (c₂ : ℝ) (ω : Fin t → Perm (Fin n)) : Prop :=
  ¬ Aborts Gs ends ω ∧ IsBounded (coveredPart Gs (coverTriangles Gs ends ω)) c₂

/-- `(6c, 16)`-typicality of `(G, G*)` with `S* = S = {u, v}` gives
`|G*(u) ∩ G*(v)| ≥ (1 - 12 c) d(G*)² n`. -/
theorem card_candidates_ge {G Gs : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [DecidableRel Gs.Adj] {c : ℝ} (hty : IsPairTypical G Gs (6 * c) 16) {u v : Fin n}
    (huv : u ≠ v) :
    (1 - 12 * c) * density Gs ^ 2 * n ≤ ((candidates Gs (u, v)).card : ℝ) := by
  have h := hty {u, v} {u, v} subset_rfl (by rw [card_pair huv]; norm_num)
  rw [card_pair huv, sdiff_self, bot_eq_empty] at h
  have hset : (univ.filter fun y => (∀ x ∈ ({u, v} : Finset (Fin n)), Gs.Adj x y) ∧
      ∀ x ∈ (∅ : Finset (Fin n)), G.Adj x y) = candidates Gs (u, v) := by
    ext y; simp [candidates]
  rw [hset] at h
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_ofNat] at h
  linarith [(abs_le.1 h).1]

/-- Each vertex lies in at most `deg_L(v)` of the listed edges. -/
theorem card_ends_le {L : SimpleGraph (Fin n)} [DecidableRel L.Adj] {t : ℕ}
    {ends : Fin t → Fin n × Fin n} (hord : IsEdgeOrdering L ends) (v : Fin n) :
    (univ.filter fun k => v = (ends k).1 ∨ v = (ends k).2).card ≤ nbrCount L v := by
  classical
  unfold nbrCount
  refine card_le_card_of_injOn
    (fun k => if v = (ends k).1 then (ends k).2 else (ends k).1) ?_ ?_
  · intro k hk
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hk ⊢
    have hadj := hord.adj k
    split_ifs with h
    · rw [h]; exact hadj
    · rw [hk.resolve_left h]; exact hadj.symm
  · have key : ∀ k, v = (ends k).1 ∨ v = (ends k).2 →
        s((ends k).1, (ends k).2) =
          s(v, if v = (ends k).1 then (ends k).2 else (ends k).1) := by
      intro k hk
      split_ifs with h
      · rw [h]
      · rw [hk.resolve_left h, Sym2.eq_swap]
    intro k hk k' hk' heq
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hk hk'
    apply hord.inj
    rw [key k hk, key k' hk']
    simp only at heq
    rw [heq]

/-- `2 t ≤ ∑_v deg_L(v)`. -/
theorem two_mul_le_sum_nbrCount {L : SimpleGraph (Fin n)} [DecidableRel L.Adj] {t : ℕ}
    {ends : Fin t → Fin n × Fin n} (hord : IsEdgeOrdering L ends) :
    2 * t ≤ ∑ v, nbrCount L v := by
  classical
  have hk : ∀ k : Fin t,
      (univ.filter fun v : Fin n => v = (ends k).1 ∨ v = (ends k).2).card = 2 := by
    intro k
    have hne := L.ne_of_adj (hord.adj k)
    have : (univ.filter fun v : Fin n => v = (ends k).1 ∨ v = (ends k).2) =
        {(ends k).1, (ends k).2} := by
      ext v; simp
    rw [this, card_pair hne]
  calc 2 * t = ∑ k : Fin t,
        (univ.filter fun v : Fin n => v = (ends k).1 ∨ v = (ends k).2).card := by
        rw [sum_congr rfl fun k _ => hk k]; simp [mul_comm]
    _ = ∑ v : Fin n, (univ.filter fun k : Fin t => v = (ends k).1 ∨ v = (ends k).2).card := by
        simp only [card_filter]
        exact sum_comm
    _ ≤ ∑ v, nbrCount L v := sum_le_sum fun v _ => card_ends_le hord v

theorem density_nonneg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : 0 ≤ density G := by
  unfold density; positivity

theorem density_le_one (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : density G ≤ 1 := by
  unfold density
  apply div_le_one_of_le₀ _ (by positivity)
  have := G.card_edgeFinset_le_card_choose_two
  rw [Fintype.card_fin] at this
  exact_mod_cast this

/-- **Lemma 2.9, explicit form.** -/
theorem lemma_2_9_explicit {G Gs L : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [DecidableRel Gs.Adj] [DecidableRel L.Adj] {t : ℕ} {ends : Fin t → Fin n × Fin n}
    {c c₁ c₂ γ : ℝ} (hty : IsPairTypical G Gs (6 * c) 16)
    (hds : |density Gs - γ * density G ^ 3| ≤ 3 * c * (γ * density G ^ 3)) (hγ : 1 / 4 < γ)
    (hLGs : ∀ x y, L.Adj x y → ¬ Gs.Adj x y) (hL : IsBounded L c₁)
    (hord : IsEdgeOrdering L ends) (hc : c ≤ 1 / 100) (hc₁ : c₁ ≤ density G ^ 12 / 10 ^ 4)
    (hc₂ : c₂ = 10 ^ 2 * c₁ / density G ^ 6) (hc₂pos : 0 < c₂) (hn : 0 < n) :
    pProb (unifPerm t n) (fun ω => ¬ CoverSucceeds Gs ends c₂ ω) ≤
      n * Real.exp (-(c₂ * n / 16)) := by
  classical
  set d := density G with hd
  set ds := density Gs with hdsdef
  -- positivity of the parameters
  have hd0 : 0 < d := by
    rcases (density_nonneg G).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [hc₂, hd, ← h] at hc₂pos
      simp at hc₂pos
  have hd1 : d ≤ 1 := density_le_one G
  set e := d ^ 6 with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := pow_le_one₀ hd0.le hd1
  have hd12 : d ^ 12 = e ^ 2 := by rw [he, ← pow_mul]
  have hc₂e : c₂ * e = 100 * c₁ := by
    rw [hc₂, div_mul_cancel₀ _ he0.ne']; norm_num
  have hc₁0 : 0 < c₁ := by
    have := mul_pos hc₂pos he0
    linarith
  have hγd : 0 < γ * d ^ 3 := by positivity
  have hc0 : 0 ≤ c := by
    by_contra hneg
    push Not at hneg
    have : 3 * c * (γ * d ^ 3) < 0 := by
      have := mul_neg_of_neg_of_pos (by linarith : 3 * c < 0) hγd
      linarith
    linarith [abs_nonneg (ds - γ * d ^ 3)]
  have hds1 : (1 - 3 * c) * (γ * d ^ 3) ≤ ds := by
    linarith [(abs_le.1 hds).1]
  have hγc : 97 / 400 ≤ (1 - 3 * c) * γ := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 3 * c) (by linarith : (0 : ℝ) ≤ γ - 1 / 4)
    linarith
  have hds2 : 97 / 400 * d ^ 3 ≤ ds := by
    have := mul_le_mul_of_nonneg_right hγc (by positivity : (0 : ℝ) ≤ d ^ 3)
    linarith
  have hdsq : (97 / 400) ^ 2 * e ≤ ds ^ 2 := by
    have h0 : 0 ≤ 97 / 400 * d ^ 3 := by positivity
    have := mul_le_mul hds2 hds2 h0 (h0.trans hds2)
    calc (97 / 400) ^ 2 * e = (97 / 400 * d ^ 3) * (97 / 400 * d ^ 3) := by rw [he]; ring
      _ ≤ ds * ds := this
      _ = ds ^ 2 := by ring
  set q := (1 - 12 * c) * ds ^ 2 with hq
  have hqe : e / 20 ≤ q := by
    rw [hq]
    have h12 : 88 / 100 ≤ 1 - 12 * c := by linarith
    have := mul_le_mul h12 hdsq (by positivity) (by linarith)
    linarith
  have hq0 : 0 < q := by linarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  -- the hypotheses of `cover_fail_prob_le`, with `D = q n`
  have hD : ∀ k, q * n ≤ ((candidates Gs (ends k)).card : ℝ) := fun k =>
    card_candidates_ge (u := (ends k).1) (v := (ends k).2) hty (L.ne_of_adj (hord.adj k))
  have hc₂le : c₂ ≤ e / 100 := by
    have h1 : c₂ * e ≤ e ^ 2 / 100 := by rw [hc₂e]; rw [hd12] at hc₁; linarith
    by_contra hlt
    push Not at hlt
    have := mul_lt_mul_of_pos_right hlt he0
    linarith
  have hexcl : 4 * c₂ * n ≤ q * n := by
    apply mul_le_mul_of_nonneg_right _ hnr.le
    linarith
  have hμ : ∀ v, ∑ k, stepBound Gs ends (q * n) v k ≤ c₂ * n / 2 := by
    intro v
    have hsplit : ∑ k, stepBound Gs ends (q * n) v k =
        ((univ.filter fun k => v = (ends k).1 ∨ v = (ends k).2).card : ℝ) +
          4 / (q * n) * ((univ.filter fun k => v ∈ candidates Gs (ends k)).card : ℝ) := by
      simp only [stepBound, sum_add_distrib, sum_boole]
      congr 1
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
    rw [hsplit]
    have hA : ((univ.filter fun k => v = (ends k).1 ∨ v = (ends k).2).card : ℝ) ≤ c₁ * n :=
      le_trans (by exact_mod_cast card_ends_le hord v) (hL v).le
    have hB : ((univ.filter fun k => v ∈ candidates Gs (ends k)).card : ℝ) ≤ t := by
      have := card_filter_le (univ : Finset (Fin t)) fun k => v ∈ candidates Gs (ends k)
      rw [card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have ht : (2 * t : ℝ) ≤ c₁ * n * n := by
      have h1 : ((2 * t : ℕ) : ℝ) ≤ ∑ v, (nbrCount L v : ℝ) := by
        exact_mod_cast two_mul_le_sum_nbrCount hord
      have h2 : ∑ v, (nbrCount L v : ℝ) ≤ ∑ _v : Fin n, c₁ * n :=
        sum_le_sum fun v _ => (hL v).le
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      push_cast at h1
      linarith
    have hB' : 4 / (q * n) * ((univ.filter fun k => v ∈ candidates Gs (ends k)).card : ℝ) ≤
        2 * c₁ * n / q := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hq0]
      have h4 : 4 * ((univ.filter fun k => v ∈ candidates Gs (ends k)).card : ℝ) ≤
          2 * c₁ * n * n := by linarith
      have := mul_le_mul_of_nonneg_right h4 hq0.le
      linarith
    have hq' : 2 * c₁ * n / q ≤ 40 * c₁ * n / e := by
      rw [div_le_div_iff₀ hq0 he0]
      have := mul_le_mul_of_nonneg_left hqe (by positivity : (0 : ℝ) ≤ 40 * c₁ * n)
      linarith
    have he' : c₁ * n ≤ c₁ * n / e := by
      rw [le_div_iff₀ he0]
      have := mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ c₁ * n)
      linarith
    have hfin : c₂ * n / 2 = 50 * c₁ * n / e := by
      rw [hc₂]; ring
    rw [hfin]
    have : 40 * c₁ * n / e + c₁ * n / e ≤ 50 * c₁ * n / e := by
      rw [← add_div]
      gcongr
      have : 0 ≤ c₁ * n := by positivity
      linarith
    linarith
  -- success follows from `Good t`
  have hsucc : ∀ ω, Good Gs ends c₂ t ω → CoverSucceeds Gs ends c₂ ω := by
    rintro ω ⟨U, hU, hb⟩
    have hna : ¬ Aborts Gs ends ω := by
      unfold Aborts; rw [hU]; simp
    refine ⟨hna, fun x => ?_⟩
    obtain ⟨Uf, hUf, -, -, -, hadj⟩ := coverTriangles_spec L hord hLGs hna
    rw [hU] at hUf
    cases hUf
    have : nbrCount (coveredPart Gs (coverTriangles Gs ends ω)) x = degIn U x := by
      unfold nbrCount degIn
      congr 1
      ext w
      simp only [mem_filter, mem_univ, true_and]
      exact hadj x w
    rw [this]
    exact hb x
  calc pProb (unifPerm t n) (fun ω => ¬ CoverSucceeds Gs ends c₂ ω)
      ≤ pProb (unifPerm t n) (fun ω => ¬ Good Gs ends c₂ t ω) :=
        pProb_mono (unifPerm_isPMF t n) fun ω h hg => h (hsucc ω hg)
    _ ≤ _ := cover_fail_prob_le hn hc₂pos hD hexcl hμ

/-- Asymptotics: `x exp(-x^{2b} / 16) ≤ exp(-x^b)` for all large `x`. -/
theorem eventually_mul_exp_le (b : ℝ) (hb : 0 < b) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    (n : ℝ) * Real.exp (-((n : ℝ) ^ (2 * b) / 16)) ≤ Real.exp (-(n : ℝ) ^ b) := by
  have h1 := eventually_mul_log_le_rpow (c := 2 * b) (by positivity) 32
  have h2 := eventually_rpow_le_mul_rpow (σ := b) (γ := 2 * b) (c := 1 / 32) (by linarith)
    (by norm_num)
  have h3 : ∀ᶠ x : ℝ in atTop, x * Real.exp (-(x ^ (2 * b) / 16)) ≤ Real.exp (-x ^ b) := by
    filter_upwards [h1, h2, eventually_ge_atTop 1] with x hx1 hx2 hx3
    have hx0 : 0 < x := by linarith
    calc x * Real.exp (-(x ^ (2 * b) / 16)) = Real.exp (Real.log x + -(x ^ (2 * b) / 16)) := by
          rw [Real.exp_add, Real.exp_log hx0]
      _ ≤ Real.exp (-x ^ b) := Real.exp_le_exp.2 (by linarith)
  exact eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually h3)

/-- **Lemma 2.9** (Keevash, *Counting Steiner triple systems*), "whp" form. -/
theorem lemma_2_9 {a : ℝ} (ha : a < 1) : ∃ β : ℝ, 0 < β ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (G Gs L : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel Gs.Adj]
      [DecidableRel L.Adj] {t : ℕ} (ends : Fin t → Fin n × Fin n) (c c₁ c₂ γ : ℝ),
      IsPairTypical G Gs (6 * c) 16 →
      |density Gs - γ * density G ^ 3| ≤ 3 * c * (γ * density G ^ 3) → 1 / 4 < γ →
      (∀ x y, L.Adj x y → ¬ Gs.Adj x y) → IsBounded L c₁ → IsEdgeOrdering L ends →
      c ≤ 1 / 100 → c₁ ≤ density G ^ 12 / 10 ^ 4 → c₂ = 10 ^ 2 * c₁ / density G ^ 6 →
      (n : ℝ) ^ (-a) ≤ c₂ →
      pProb (unifPerm t n) (fun ω => ¬ CoverSucceeds Gs ends c₂ ω) ≤
        Real.exp (-(n : ℝ) ^ β) := by
  set β := (1 - a) / 2 with hβ
  have hβ0 : 0 < β := by rw [hβ]; linarith
  obtain ⟨n₀, hn₀⟩ := eventually_mul_exp_le β hβ0
  refine ⟨β, hβ0, max n₀ 1, fun n hn G Gs L _ _ _ t ends c c₁ c₂ γ hty hds hγ hLGs hL hord hc
    hc₁ hc₂ hpow => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
  have hc₂pos : 0 < c₂ := lt_of_lt_of_le (Real.rpow_pos_of_pos hnr _) hpow
  have hmain := lemma_2_9_explicit hty hds hγ hLGs hL hord hc hc₁ hc₂ hc₂pos hn1
  refine hmain.trans (le_trans ?_ (hn₀ n (le_of_max_le_left hn)))
  gcongr
  have h2β : (n : ℝ) ^ (2 * β) = (n : ℝ) ^ (-a) * n := by
    rw [show 2 * β = -a + 1 by rw [hβ]; ring, Real.rpow_add_one hnr.ne']
  rw [h2β]
  gcongr

end CoverStep

end Keevash
