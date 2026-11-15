/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.Main
public import KeevashRAC.PL.Nibble
public import KeevashRAC.PL.Domination
public import KeevashRAC.PL.Permutation
public import KeevashRAC.RP.Cover
public import KeevashRAC.RP.Template
public import KeevashRAC.RP.RemovalCounting
public import KeevashRAC.RP.RemovalSanity
public import KeevashRAC.RP.Unify
public import KeevashRAC.RP.HoleMain
public import KeevashRAC.RP.HoleSanity
public import KeevashRAC.RP.Octahedral
public import KeevashRAC.RP.OctahedralSanity
public import KeevashRAC.RP.CompletionLemma41
public import KeevashRAC.RP.CompletionSanity

/-!
# Bridge between `RequestProject/Keevash` and `PseudorandomLib/Keevash`

The probabilistic ingredients of Keevash's *Counting Steiner triple systems* proved in
`PseudorandomLib/Keevash/` are re-exported here, next to the ported files:

* `Keevash.theorem_2_7` : Theorem 2.7 (the nibble), `Pseudorandom.Keevash.keevash_nibble`;
* `Keevash.lemma_2_8` : Lemma 2.8 (dominated sums), `Pseudorandom.Keevash.keevash_lemma_2_8`;
* `Keevash.lemma_2_6` : Lemma 2.6 (Azuma for random permutations),
  `Pseudorandom.Keevash.keevash_lemma_2_6`.

The two libraries do not define the same notion twice (typicality and boundedness of graphs
only exist in `PseudorandomLib`; `RequestProject/Keevash/Typical.lean` contains only the
arithmetic of §2.4).  They do, however, express edge-disjointness of a family of triangles in
two different ways: `PseudorandomLib` by "distinct members share at most one vertex" (the
conclusion of `keevash_nibble`), `RequestProject/Keevash/Strategy.lean` by edge multiplicities
`Keevash.cover`.  We prove that these agree (`pairwise_inter_le_one_iff_cover_le_one`) and that the
leave `Pseudorandom.Keevash.leave G N` consists of the edges of `G` of multiplicity `0`
(`leave_adj_iff_cover_eq_zero`).
-/

@[expose] public section

open Finset

namespace Keevash

/-- **Theorem 2.7** (nibble), re-exported from `PseudorandomLib`. -/
theorem theorem_2_7 : ∃ b₀ : ℝ, 0 < b₀ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n → ∀ b : ℝ,
    (n : ℝ) ^ (-(1 / 1000 : ℝ)) < b → b < b₀ → ∀ G : SimpleGraph (Fin n), [DecidableRel G.Adj] →
    Pseudorandom.Keevash.IsTypical G b → b < Pseudorandom.Keevash.density G →
    ∃ N : Finset (Finset (Fin n)), (∀ t ∈ N, t ∈ G.cliqueFinset 3) ∧
      (∀ s ∈ N, ∀ t ∈ N, s ≠ t → (s ∩ t).card ≤ 1) ∧
      Pseudorandom.Keevash.IsBounded (Pseudorandom.Keevash.leave G N) (b ^ (1 / 4 : ℝ)) :=
  Pseudorandom.Keevash.keevash_nibble

/-- **Lemma 2.8** (dominated sums), re-exported from `PseudorandomLib`. -/
theorem lemma_2_8 {α : Type*} [Fintype α] {m : ℕ} {P : Fin m → α → ℝ}
    (hP : Pseudorandom.IsPMF P) {Y : Fin m → (Fin m → α) → ℝ} {C μ c : ℝ}
    (hdom : Pseudorandom.Keevash.IsDominated P Y C μ) (hc : 0 < c) (hC : 0 < C) (hμ0 : 0 < μ) :
    Pseudorandom.pProb P (fun ω => (1 + c) * μ < |∑ i, Y i ω|) ≤
      2 * Real.exp (-(μ * c ^ 2 / (2 * (1 + 2 * c) * C))) :=
  Pseudorandom.Keevash.keevash_lemma_2_8 hP hdom hc hC hμ0

/-- **Lemma 2.6** (Azuma's inequality for uniformly random permutations), re-exported from
`PseudorandomLib`. -/
theorem lemma_2_6 {n : ℕ} (f : Equiv.Perm (Fin n) → ℝ) {b : ℝ} (hb : 0 < b)
    (hf : Pseudorandom.Keevash.IsLipschitzPerm f b) (t : ℝ) (ht : 0 < t) :
    Pseudorandom.Keevash.permProb (fun σ => t < |f σ - Pseudorandom.Keevash.permMean f|) ≤
      2 * Real.exp (-(t ^ 2 / (2 * n * b ^ 2))) :=
  Pseudorandom.Keevash.keevash_lemma_2_6 f hb hf t ht

/-- **Lemma 2.9** (Cover), re-exported from `RequestProject/Keevash/Cover.lean`: for every
`a < 1` there are `β > 0` and `n₀` such that, for `n ≥ n₀`, whenever `(G, G*)` is
`(6c, 16)`-typical, `d(G*) = (1 ± 3c) γ d(G)³` with `γ > 1/4`, `L` is `c₁`-bounded and
edge-disjoint from `G*` with its edges listed by `ends`, `c ≤ 1/100`, `c₁ ≤ d(G)¹² / 10⁴`,
`c₂ = 10² c₁ d(G)⁻⁶ ≥ n^{-a}`, the random greedy cover algorithm (driven by independent
uniformly random permutations) aborts or produces a non-`c₂`-bounded `S = G* ∩ ⋃ M^c` with
probability at most `exp(-n^β)`. -/
theorem lemma_2_9 {a : ℝ} (ha : a < 1) : ∃ β : ℝ, 0 < β ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (G Gs L : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel Gs.Adj]
      [DecidableRel L.Adj] {t : ℕ} (ends : Fin t → Fin n × Fin n) (c c₁ c₂ γ : ℝ),
      CoverStep.IsPairTypical G Gs (6 * c) 16 →
      |Pseudorandom.Keevash.density Gs - γ * Pseudorandom.Keevash.density G ^ 3| ≤
        3 * c * (γ * Pseudorandom.Keevash.density G ^ 3) → 1 / 4 < γ →
      (∀ x y, L.Adj x y → ¬ Gs.Adj x y) → Pseudorandom.Keevash.IsBounded L c₁ →
      CoverStep.IsEdgeOrdering L ends →
      c ≤ 1 / 100 → c₁ ≤ Pseudorandom.Keevash.density G ^ 12 / 10 ^ 4 →
      c₂ = 10 ^ 2 * c₁ / Pseudorandom.Keevash.density G ^ 6 →
      (n : ℝ) ^ (-a) ≤ c₂ →
      Pseudorandom.pProb (CoverStep.unifPerm t n)
          (fun ω => ¬ CoverStep.CoverSucceeds Gs ends c₂ ω) ≤
        Real.exp (-(n : ℝ) ^ β) :=
  CoverStep.lemma_2_9 ha

/-- **Lemma 2.9**, explicit form for a fixed `n`: failure probability at most
`n exp(-c₂ n / 16)`. -/
theorem lemma_2_9_explicit {n : ℕ} {G Gs L : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [DecidableRel Gs.Adj] [DecidableRel L.Adj] {t : ℕ} {ends : Fin t → Fin n × Fin n}
    {c c₁ c₂ γ : ℝ} (hty : CoverStep.IsPairTypical G Gs (6 * c) 16)
    (hds : |Pseudorandom.Keevash.density Gs - γ * Pseudorandom.Keevash.density G ^ 3| ≤
      3 * c * (γ * Pseudorandom.Keevash.density G ^ 3)) (hγ : 1 / 4 < γ)
    (hLGs : ∀ x y, L.Adj x y → ¬ Gs.Adj x y) (hL : Pseudorandom.Keevash.IsBounded L c₁)
    (hord : CoverStep.IsEdgeOrdering L ends) (hc : c ≤ 1 / 100)
    (hc₁ : c₁ ≤ Pseudorandom.Keevash.density G ^ 12 / 10 ^ 4)
    (hc₂ : c₂ = 10 ^ 2 * c₁ / Pseudorandom.Keevash.density G ^ 6) (hc₂pos : 0 < c₂)
    (hn : 0 < n) :
    Pseudorandom.pProb (CoverStep.unifPerm t n)
        (fun ω => ¬ CoverStep.CoverSucceeds Gs ends c₂ ω) ≤
      n * Real.exp (-(c₂ * n / 16)) :=
  CoverStep.lemma_2_9_explicit hty hds hγ hLGs hL hord hc hc₁ hc₂ hc₂pos hn

variable {V : Type*} [DecidableEq V]

/-- The two formulations of edge-disjointness agree: distinct members of `N` share at most one
point iff every pair `e` of points is covered by at most one member of `N`. -/
theorem pairwise_inter_le_one_iff_cover_le_one (N : Finset (Finset V)) :
    (∀ s ∈ N, ∀ t ∈ N, s ≠ t → (s ∩ t).card ≤ 1) ↔
      ∀ e : Finset V, e.card = 2 → cover N e ≤ 1 := by
  constructor
  · intro h e he
    unfold cover
    rw [card_le_one]
    intro s hs t ht
    rw [mem_filter] at hs ht
    by_contra hst
    have := card_le_card (subset_inter hs.2 ht.2)
    have := h s hs.1 t ht.1 hst
    omega
  · intro h s hs t ht hst
    by_contra hlt
    push Not at hlt
    obtain ⟨e, he, hec⟩ := exists_subset_card_eq (show 2 ≤ (s ∩ t).card by omega)
    have h1 := h e hec
    unfold cover at h1
    rw [card_le_one] at h1
    exact hst (h1 s (mem_filter.2 ⟨hs, he.trans inter_subset_left⟩)
      t (mem_filter.2 ⟨ht, he.trans inter_subset_right⟩))

/-- The leave `G \ ⋃ N` of `PseudorandomLib` consists exactly of the edges `xy` of `G` with
multiplicity `cover N {x, y} = 0`. -/
theorem leave_adj_iff_cover_eq_zero {n : ℕ} (G : SimpleGraph (Fin n))
    (N : Finset (Finset (Fin n))) (x y : Fin n) :
    (Pseudorandom.Keevash.leave G N).Adj x y ↔ G.Adj x y ∧ cover N {x, y} = 0 := by
  unfold cover
  rw [card_eq_zero, filter_eq_empty_iff]
  simp only [Pseudorandom.Keevash.leave, insert_subset_iff, singleton_subset_iff]

/-- **Lemma 2.4** (typicality of the template), re-exported from
`RequestProject/Keevash/Template.lean` (`Keevash.template_lemma_2_4`): for a `(c, 16)`-typical `G`
on `n` vertices, `2^{a-2} < n ≤ 2^{a-1}`, `|F| = 2^a`, `γ = n / 2^a` and a uniformly random
injection `φ : Fin n ↪ F \ {0}`, with probability at least `1 - exp(-n^{1/2})` we have
`d(G*) = (1 ± 3c) γ d(G)³` and `(G, G*)` is `(6c, 16)`-typical. -/
theorem lemma_2_4 : ∃ β : ℝ, 0 < β ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (F : Type*) [Fintype F] [DecidableEq F] [AddCommGroup F] [Module (ZMod 2) F] (a : ℕ),
      Fintype.card F = 2 ^ a → 2 ^ (a - 2) < n → n ≤ 2 ^ (a - 1) →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ),
      c ≤ 1 / 100000 → (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ c * Pseudorandom.Keevash.density G ^ 48 →
      Pseudorandom.Keevash.IsCHTypical G c 16 →
      injProb (fun φ : Fin n ↪ {v : F // v ≠ 0} =>
        ¬ (|Pseudorandom.Keevash.density (templateGraph G (fun v => (φ v : F))) -
              (n / 2 ^ a : ℝ) * Pseudorandom.Keevash.density G ^ 3| ≤
            3 * c * ((n / 2 ^ a : ℝ) * Pseudorandom.Keevash.density G ^ 3) ∧
          Pseudorandom.Keevash.IsPairTypical G (templateGraph G (fun v => (φ v : F))) (6 * c) 16)) ≤
        Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ)) :=
  template_lemma_2_4

open Classical in
/-- **Trajectory of the triangle removal process** (§2.1, from Bohman–Frieze–Lubetzky, with the
weaker errors that suffice for the counting argument), re-exported from
`Keevash.Removal.trajectory`: with `δ = 1/10`, `κ = 1/400`, `β = 1/4`, for all large `n` and every
number of steps `N`, with probability at least `1 - exp(-n^β)`, at every step `k ≤ N` with
`p(k) ≥ n^{-κ}` the current graph has `(1 ± n^{-δ}) (p(k) n)³/6` triangles, degrees
`(1 ± n^{-δ}) p(k) n`, codegrees `(1 ± n^{-δ}) p(k)² n`, and is `n^{-δ}`-typical. -/
theorem removal_trajectory : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ N : ℕ,
    Pseudorandom.pProb (Removal.unif n N) (fun ω => ∃ k ≤ N,
      (n : ℝ) ^ (-(1 / 400 : ℝ)) ≤ pFrac n k ∧
      ¬ (|(((Removal.graph N ω k).cliqueFinset 3).card : ℝ) - (pFrac n k * n) ^ 3 / 6| ≤
            (n : ℝ) ^ (-(1 / 10 : ℝ)) * ((pFrac n k * n) ^ 3 / 6) ∧
          (∀ v, |(Pseudorandom.Keevash.nbrCount (Removal.graph N ω k) v : ℝ) - pFrac n k * n| ≤
            (n : ℝ) ^ (-(1 / 10 : ℝ)) * (pFrac n k * n)) ∧
          (∀ u v, u ≠ v →
            |(Pseudorandom.Keevash.commonNbrCount (Removal.graph N ω k) u v : ℝ) -
              pFrac n k ^ 2 * n| ≤ (n : ℝ) ^ (-(1 / 10 : ℝ)) * (pFrac n k ^ 2 * n)) ∧
          Pseudorandom.Keevash.IsTypical (Removal.graph N ω k) ((n : ℝ) ^ (-(1 / 10 : ℝ))))) ≤
      Real.exp (-(n : ℝ) ^ (1 / 4 : ℝ)) :=
  Removal.trajectory

open Classical in
/-- **Counting runs of the triangle removal process** (the half of `RemovalHypothesis` that does
not involve completing the runs to Steiner triple systems), re-exported from
`Keevash.Removal.card_runs_ge`: for every `ε > 0` and all large `n`, if `p(m) ≥ n^{-1/400}` then
there are at least `exp(∑_{i<m} log(p(i)³ n³/6) - ε n²)` runs of length `m`. -/
theorem removal_runs_count (ε : ℝ) (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℕ,
    (n : ℝ) ^ (-(1 / 400 : ℝ)) ≤ pFrac n m →
    Real.exp (∑ i ∈ range m, Real.log (pFrac n i ^ 3 * (n : ℝ) ^ 3 / 6) - ε * (n : ℝ) ^ 2) ≤
      ((univ.filter (Removal.IsRemovalRun n m)).card : ℝ) :=
  Removal.card_runs_ge ε hε

/-- The two formalizations of the `(c, h)`-typicality of a pair `(G, G*)` coincide
(re-exported from `RequestProject/Keevash/Unify.lean`). -/
theorem isPairTypical_iff {n : ℕ} (G Gs : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel Gs.Adj] (c : ℝ) (h : ℕ) :
    Pseudorandom.Keevash.IsPairTypical G Gs c h ↔ CoverStep.IsPairTypical G Gs c h :=
  Unify.isPairTypical_iff G Gs c h

/-- The two formalizations of the `(c, h)`-typicality of a single graph coincide
(re-exported from `RequestProject/Keevash/Unify.lean`). -/
theorem isCHTypical_iff_isTypicalH {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : ℝ) (h : ℕ) :
    Pseudorandom.Keevash.IsCHTypical G c h ↔ CoverStep.IsTypicalH G c h :=
  Unify.isCHTypical_iff_isTypicalH G c h

/-- **Lemma 3.1** (integral decomposition with bounded positive part), existence form,
re-exported from `RequestProject/Keevash/HoleMain.lean`: for every `c₂ > 0` and all large `n`,
every tridivisible `c₂`-bounded integer edge vector `S` on `Fin n` satisfies `S = ∂₂ Φ` (on
edges) for some `Φ ∈ ℤ^{K₃(K_n)}` such that `∂₂ Φ⁺` is `100 c₂`-bounded. -/
theorem lemma_3_1 {c₂ : ℝ} (hc₂ : 0 < c₂) : ∃ n₀ : ℕ,
    ∀ n : ℕ, n₀ ≤ n → ∀ S : Finset (Fin n) → ℤ, Tridivisible S → Hole.IsBoundedZ S c₂ →
      ∃ Φ : Finset (Fin n) → ℤ, (∀ e : Finset (Fin n), e.card = 2 → bd2 Φ e = S e) ∧
        Hole.IsBoundedZ (bd2 (Hole.posPart Φ)) (100 * c₂) :=
  Hole.exists_bounded_integral_decomposition hc₂

/-- **Lemma 3.1**, "whp" form, re-exported from `RequestProject/Keevash/HoleMain.lean`: the
random construction of the paper (Steps 0–2) fails with probability `≤ exp(-n^β)` once
`c₂ ≥ n^{-a}`, `a < 1`, and `n` is large. -/
theorem lemma_3_1_whp {a : ℝ} (ha : a < 1) : ∃ β : ℝ, 0 < β ∧ ∃ n₀ : ℕ,
    ∀ (n : ℕ) [NeZero n], n₀ ≤ n → ∀ (c₂ : ℝ) (S : Finset (Fin n) → ℤ),
      (n : ℝ) ^ (-a) ≤ c₂ → Tridivisible S → Hole.IsBoundedZ S c₂ →
        Hole.failProb S (100 * c₂) ≤ Real.exp (-(n : ℝ) ^ β) :=
  Hole.lemma_3_1_whp ha

/-- **Lemma 3.1**, explicit form, re-exported from `RequestProject/Keevash/HoleMain.lean`: for
`n ≥ 404` the random construction fails with probability `≤ 3 n exp(-c₂ n / 500)`. -/
theorem lemma_3_1_explicit {n : ℕ} [NeZero n] (hn : 404 ≤ n) {S : Finset (Fin n) → ℤ}
    {c₂ : ℝ} (hS : Tridivisible S) (hb : Hole.IsBoundedZ S c₂) :
    Hole.failProb S (100 * c₂) ≤ 3 * (n * Real.exp (-(c₂ * n / 500))) :=
  Hole.lemma_3_1_explicit hn hS hb

open Pseudorandom Pseudorandom.Keevash Octa in
/-- **Lemma 3.2** (Octahedral Elimination Algorithm), re-exported from `Keevash.Octa.lemma_3_2`:
whp (failure probability `≤ exp(-n^β)`) the algorithm does not abort and its output `Ψ` satisfies
`∂₂ Ψ = S`, `Ψ = 0` off `K₃(G*)`, `Ψ ∈ {-1, 0, 1}` and `Ψ⁺ = M^o` is `c₃`-bounded,
`c₃ = 10²⁰ c₂ d(G)⁻⁵⁰`. -/
theorem lemma_3_2 {a : ℝ} (ha : a < 1) : ∃ β : ℝ, 0 < β ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (G Gs S : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel Gs.Adj]
      [DecidableRel S.Adj] (Φ : Finset (Fin n) → ℤ) {t r : ℕ} (tri : Fin t → Fin 3 → Fin n)
      (sg : Fin t → ℤ) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)) (c c₂ γ : ℝ),
      IsPairTypical G Gs (6 * c) 16 →
      |density Gs - γ * density G ^ 3| ≤ 3 * c * (γ * density G ^ 3) → 1 / 4 < γ →
      c ≤ 1 / 200 → S ≤ Gs → IsBounded S c₂ →
      (∀ u v : Fin n, u ≠ v → bd2 Φ {u, v} = if S.Adj u v then 1 else 0) →
      IsMultiBounded (bd2 (Octa.posPart Φ)) (100 * c₂) →
      IsSignedListing Φ tri sg → IsPairing tri sg S pr →
      c₂ ≤ density G ^ 54 / 10 ^ 18 → (n : ℝ) ^ (-a) ≤ c₂ →
      pProb (unifP (t + r) (Cfg n))
          (fun ω => ¬ Succeeds Gs (fun _ _ _ => True) tri pr Φ sg S (10 ^ 20 * c₂ / density G ^ 50) ω) ≤
        Real.exp (-(n : ℝ) ^ β) :=
  Octa.lemma_3_2 ha

open Pseudorandom Pseudorandom.Keevash Octa in
/-- **The Hole step of Strategy 2.2**, re-exported from `Keevash.Octa.hole_step`: the
deterministic consequence of Lemma 3.2 (existence of `M^o`, `M^i`). -/
theorem hole_step {a : ℝ} (ha : a < 1) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (G Gs S : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel Gs.Adj]
      [DecidableRel S.Adj] (Φ : Finset (Fin n) → ℤ) (c c₂ γ : ℝ),
      IsPairTypical G Gs (6 * c) 16 →
      |density Gs - γ * density G ^ 3| ≤ 3 * c * (γ * density G ^ 3) → 1 / 4 < γ →
      c ≤ 1 / 200 → S ≤ Gs → IsBounded S c₂ →
      (∀ f, f.card ≠ 3 → Φ f = 0) →
      (∀ u v : Fin n, u ≠ v → bd2 Φ {u, v} = if S.Adj u v then 1 else 0) →
      IsMultiBounded (bd2 (Octa.posPart Φ)) (100 * c₂) →
      c₂ ≤ density G ^ 54 / 10 ^ 18 → (n : ℝ) ^ (-a) ≤ c₂ →
      ∃ Mo Mi : Finset (Finset (Fin n)),
        IsHoleOutput Gs S (10 ^ 20 * c₂ / density G ^ 50) Mo Mi :=
  Octa.hole_step ha

open Classical in
/-- **Lemma 4.1** (shuffle counts), re-exported from `RequestProject/Keevash/CompletionLemma41.lean`
(`Keevash.Completion.completion_lemma_4_1`): for a `(c, 16)`-typical `G` on `n` vertices with
`c ≤ 10⁻⁸` and `n^{-1/8} ≤ c d(G)^{180}`, `2^{a-2} < n ≤ 2^{a-1}`, `|F| = 2^a`, `γ = n / 2^a` and a
uniformly random injection `φ : Fin n ↪ F \ {0}`, with probability at least `1 - exp(-n^{1/2})`,
for every octahedral `z₁z₂z₃` the number of shuffles `S_{xt} ⊆ G*` with `tᵢ + xᵢ = zᵢ` is
`(1 ± 200c) d(G)^{180} γ^{18} 2^{2a}`. -/
theorem lemma_4_1 : ∃ β : ℝ, 0 < β ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (F : Type*) [Fintype F] [DecidableEq F] [AddCommGroup F] [Module (ZMod 2) F] (a : ℕ),
      Fintype.card F = 2 ^ a → 2 ^ (a - 2) < n → n ≤ 2 ^ (a - 1) →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ),
      c ≤ 1 / 10 ^ 8 → (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ c * Pseudorandom.Keevash.density G ^ 180 →
      Pseudorandom.Keevash.IsCHTypical G c 16 →
      injProb (fun φ : Fin n ↪ {v : F // v ≠ 0} =>
        ∃ z : Fin 3 → F, Completion.IsOctahedral G (fun v => (φ v : F)) z ∧
          ¬ |(Completion.shuffleCount (templateGraph G (fun v => (φ v : F))) (fun v => (φ v : F))
                z : ℝ) -
              Pseudorandom.Keevash.density G ^ 180 * ((n : ℝ) / 2 ^ a) ^ 18 * ((2 : ℝ) ^ a) ^ 2| ≤
            200 * c * (Pseudorandom.Keevash.density G ^ 180 * ((n : ℝ) / 2 ^ a) ^ 18 *
              ((2 : ℝ) ^ a) ^ 2)) ≤
        Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ)) :=
  Completion.completion_lemma_4_1

open Classical in
/-- **Lemma 4.2** (linear extensions), re-exported from
`RequestProject/Keevash/CompletionLemma42.lean` (`Keevash.Completion.completion_lemma_4_2`): for a
`(c, 16)`-typical `G` with `c ≤ 10⁻⁸` and `n^{-1/8} ≤ c d(G)^{500}`, with probability at least
`1 - exp(-n^{1/2})` over the random injection, every linear extension `E = (L, H)` with
`|V(H)| ≤ 1000`, `1 ≤ |H| ≤ 500`, distinct forms, `16`-degenerate, with a triangle decomposition
`M` such that `L_x + L_y = L_z` for `xyz ∈ M`, whose incidence matrix has full column rank
`g ≥ 1` and whose base spans a copy of `H[F]` in `G`, has
`X_E(G*) = (1 ± 1.1 |H| c) d(G)^{|H \ H[F]|} γ^{|V(H) \ F|} 2^{g a}`. -/
theorem lemma_4_2 : ∃ β : ℝ, 0 < β ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (F : Type*) [Fintype F] [DecidableEq F] [AddCommGroup F] [Module (ZMod 2) F] (a : ℕ),
      Fintype.card F = 2 ^ a → 2 ^ (a - 2) < n → n ≤ 2 ^ (a - 1) →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ),
      c ≤ 1 / 10 ^ 8 → (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ c * Pseudorandom.Keevash.density G ^ 500 →
      Pseudorandom.Keevash.IsCHTypical G c 16 →
      injProb (fun φ : Fin n ↪ {v : F // v ≠ 0} =>
        ∃ k ≤ 1000, ∃ g : ℕ, ∃ (H : SimpleGraph (Fin k)) (cst : Fin k → F)
          (S : Fin k → Finset (Fin g)),
          Completion.DistinctForms cst S ∧
          Completion.IsDegenerateExt H (Completion.baseSet S) 16 ∧
          1 ≤ Completion.numEdges H ∧ Completion.numEdges H ≤ 500 ∧
          (∃ M, Completion.IsLinTriangleDecomp H (Completion.linForm cst S) M) ∧
          Completion.HasFullColumnRank S ∧ 1 ≤ g ∧
          Completion.BaseEmbedded G (fun v => (φ v : F)) H cst (Completion.baseSet S) ∧
          ¬ |(Completion.extCount (templateGraph G (fun v => (φ v : F))) (fun v => (φ v : F)) H
                (Completion.linForm cst S) : ℝ) -
              Pseudorandom.Keevash.density G ^ Completion.newEdges H (Completion.baseSet S) *
                ((n : ℝ) / 2 ^ a) ^ (k - (Completion.baseSet S).card) * ((2 : ℝ) ^ a) ^ g| ≤
            11 / 10 * Completion.numEdges H * c *
              (Pseudorandom.Keevash.density G ^ Completion.newEdges H (Completion.baseSet S) *
                ((n : ℝ) / 2 ^ a) ^ (k - (Completion.baseSet S).card) * ((2 : ℝ) ^ a) ^ g)) ≤
        Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ)) :=
  Completion.completion_lemma_4_2

end Keevash
