/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.CompletionAsymp

/-!
# Keevash, Lemma 4.2 (linear extensions)

**Lemma 4.2** (`completion_lemma_4_2`).  There are `β > 0` and `n₀` such that for `n ≥ n₀`, every
`𝔽₂`-vector space `F` with `|F| = 2^a`, `2^{a-2} < n ≤ 2^{a-1}`, and every `(c, 16)`-typical graph
`G` on `n` vertices with `c ≤ 10⁻⁸` and `n^{-1/8} ≤ c d(G)^{500}`: with probability at least
`1 - exp(-n^{1/2})` over the uniformly random injection `π : V(G) ↪ F \ {0}`, **for every** linear
extension `E = (L, H)` with `|V(H)| ≤ 1000`, `1 ≤ |H| ≤ 500`, distinct forms, `16`-degenerate,
with a triangle decomposition `M` such that `L_x + L_y = L_z` for `xyz ∈ M`, whose incidence
matrix has full column rank `g ≥ 1`, and whose base values span a copy of `H[F]` in `G`,
`X_E(G*) = (1 ± 1.1 |H| c) d(G)^{|H \ H[F]|} γ^{|V(H) \ F|} 2^{g a}` with `γ = n / 2^a`.

The proof is a union bound over all such `E` (at most `C · |F|^{1000}` of them, `C` a constant)
of the single-extension tail bound `perm_tail_le'`, whose deviation `(e + 1/10) c T` is at most
`1.1 |H| c T`.
-/

@[expose] public section

namespace Keevash.Completion

open Finset Equiv Pseudorandom.Keevash Real

lemma density_nonneg' {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    0 ≤ density G := by
  unfold density; positivity

lemma newEdges_le_numEdges {κ : Type*} [Fintype κ] [DecidableEq κ] (H : SimpleGraph κ)
    (B : Finset κ) :
    newEdges H B ≤ numEdges H := by
  classical
  unfold newEdges numEdges
  exact card_filter_le _ _

lemma permProb_false {m : ℕ} : permProb (fun _ : Perm (Fin m) => False) = 0 := by
  classical
  unfold permProb; simp

/-- The model of a uniformly random injection `Fin n ↪ F \ {0}` by a uniformly random
permutation. -/
lemma model_setup (F : Type*) [Fintype F] [DecidableEq F] [AddCommGroup F] {a n : ℕ}
    (hF : Fintype.card F = 2 ^ a) (h1 : 2 ^ (a - 2) < n) (h2 : n ≤ 2 ^ (a - 1)) :
    ∃ (m : ℕ) (e : Fin m ≃ {v : F // v ≠ 0}) (ι : Fin n ↪ Fin m),
      m + 1 = Fintype.card F ∧ 2 * n ≤ 2 ^ a ∧ 2 ^ a ≤ 4 * n ∧
      ∀ P : (Fin n ↪ {v : F // v ≠ 0}) → Prop,
        injProb P = permProb (fun σ => P (ι.trans (σ.toEmbedding.trans e.toEmbedding))) := by
  have ha : 2 ≤ a := by
    by_contra h
    push Not at h
    interval_cases a <;> simp at h1 h2 <;> omega
  set m := Fintype.card {v : F // v ≠ 0} with hm
  have hmF : m + 1 = Fintype.card F := by
    rw [hm, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have : 1 ≤ Fintype.card F := Fintype.card_pos_iff.2 ⟨0⟩
    omega
  have h2n : 2 * n ≤ 2 ^ a := by
    have : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have h4n : 2 ^ a ≤ 4 * n := by
    have : 2 ^ a = 4 * 2 ^ (a - 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    omega
  have hnm : n ≤ m := by omega
  exact ⟨m, (Fintype.equivFin _).symm, Fin.castLEEmb hnm, hmF, h2n, h4n,
    fun P => injProb_eq_permProb _ _ P⟩

/-- `n^{-1/8} · n = n^{7/8}`. -/
lemma rpow_neg_eighth_mul {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (-(1 / 8 : ℝ)) * n = (n : ℝ) ^ (7 / 8 : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  calc (n : ℝ) ^ (-(1 / 8 : ℝ)) * n = (n : ℝ) ^ (-(1 / 8 : ℝ)) * (n : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
    _ = (n : ℝ) ^ (-(1 / 8 : ℝ) + 1) := (Real.rpow_add hn0 _ _).symm
    _ = (n : ℝ) ^ (7 / 8 : ℝ) := by norm_num

variable {n m a k g : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F]

/-- The single-extension bound in the regime of Lemma 4.2. -/
theorem perE_bound (e : Fin m ≃ {v : F // v ≠ 0}) (ι : Fin n ↪ Fin m)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : SimpleGraph (Fin k)) (cst : Fin k → F)
    (S : Fin k → Finset (Fin g)) {c : ℝ}
    (hm : m + 1 = Fintype.card F) (hF : Fintype.card F = 2 ^ a) (h2n : 2 * n ≤ 2 ^ a)
    (h4n : 2 ^ a ≤ 4 * n) (hn : 1 ≤ n) (h78 : (10 : ℝ) ^ 10 ≤ (n : ℝ) ^ (7 / 8 : ℝ))
    (hc : c ≤ 1 / 10 ^ 8) (hcn : (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ c * density G ^ 500)
    (htyp : IsCHTypical G c 16) (hk : k ≤ 1000)
    (hdist : DistinctForms cst S) (hdeg : IsDegenerateExt H (baseSet S) 16)
    (hH1 : 1 ≤ numEdges H) (hH : numEdges H ≤ 500)
    (hM : ∃ M, IsLinTriangleDecomp H (linForm cst S) M) (hS : HasFullColumnRank S) (hg : 1 ≤ g) :
    permProb (fun σ => BaseEmbedded G (piOf e ι σ) H cst (baseSet S) ∧
      ¬ |(extCount (templateGraph G (piOf e ι σ)) (piOf e ι σ) H (linForm cst S) : ℝ) -
          density G ^ newEdges H (baseSet S) * ((n : ℝ) / 2 ^ a) ^ (k - (baseSet S).card) *
            ((2 : ℝ) ^ a) ^ g| ≤
        11 / 10 * numEdges H * c * (density G ^ newEdges H (baseSet S) *
          ((n : ℝ) / 2 ^ a) ^ (k - (baseSet S).card) * ((2 : ℝ) ^ a) ^ g)) ≤
      2 * exp (-((n : ℝ) ^ (3 / 4 : ℝ) / (1600 * (1000 : ℝ) ^ 2 * 16 ^ 1000))) := by
  classical
  set d := density G with hd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) ^ (-(1 / 8 : ℝ)) := by positivity
  have hd0' : 0 ≤ d := density_nonneg' G
  have hd1 : d ≤ 1 := Keevash.density_le_one G
  have hd0 : 0 < d := by
    rcases hd0'.lt_or_eq with h | h
    · exact h
    · have : c * d ^ 500 = 0 := by rw [← h]; ring
      linarith
  have hd500 : 0 < d ^ 500 := by positivity
  have hc0 : 0 < c := by
    have : 0 < c * d ^ 500 := lt_of_lt_of_le hpos hcn
    exact pos_of_mul_pos_left this hd500.le
  have hc1 : c ≤ 1 / 100 := by linarith [show (1 : ℝ) / 10 ^ 8 ≤ 1 / 100 by norm_num]
  have hE : newEdges H (baseSet S) ≤ 500 := (newEdges_le_numEdges H _).trans hH
  have hE' : (newEdges H (baseSet S) : ℝ) ≤ 500 := by exact_mod_cast hE
  have hEc : (newEdges H (baseSet S) : ℝ) ^ 2 * c ≤ 1 / 100 := by
    have : (newEdges H (baseSet S) : ℝ) ^ 2 ≤ 500 ^ 2 := by
      gcongr
    nlinarith
  have hk' : (k : ℝ) ≤ 1000 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsq : ((k : ℝ) + 1) ^ 2 ≤ 1001 ^ 2 := by gcongr; linarith
  have h78' := rpow_neg_eighth_mul hn
  have hcd16 : c * d ^ 500 ≤ c * d ^ 16 := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd0.le hd1 (by norm_num)) hc0.le
  have hcge : c * d ^ 500 ≤ c := by
    have : d ^ 500 ≤ 1 := pow_le_one₀ hd0.le hd1
    nlinarith
  have hkn : 100 * (((Fintype.card (Fin k)) : ℝ) + 1) ^ 2 ≤ c * d ^ 16 * n := by
    rw [Fintype.card_fin]
    have : (n : ℝ) ^ (7 / 8 : ℝ) ≤ c * d ^ 16 * n := by
      rw [← h78']; exact mul_le_mul_of_nonneg_right (hcn.trans hcd16) hn0.le
    nlinarith
  have hkP : 1000 * (((Fintype.card (Fin k)) : ℝ) + 1) ^ 2 ≤ c * 2 ^ a := by
    rw [Fintype.card_fin]
    have h2a : (2 : ℝ) * n ≤ 2 ^ a := by exact_mod_cast h2n
    have : (n : ℝ) ^ (7 / 8 : ℝ) ≤ c * n := by
      rw [← h78']; exact mul_le_mul_of_nonneg_right (hcn.trans hcge) hn0.le
    nlinarith
  obtain ⟨M, hMd⟩ := hM
  have htri := cover_of_decomp hMd
  have h := perm_tail_le' e ι G H cst S hm hF (by omega) htyp hc0 hc1 hd0 hdist hdeg hg hS htri
    hEc hkn hkP
  simp only [Fintype.card_fin] at h
  have hk1 : 1 ≤ k := by
    have := le_card_of_fullRank hS
    rw [Fintype.card_fin] at this
    omega
  have hexp := tail_exp_le (n := n) (m := m) (a := a) (g := g) (k := k)
    (k' := k - (baseSet S).card) (E := newEdges H (baseSet S)) (K := 1000) (D := 500) (c := c)
    (d := d) hg hk1 hk (by omega) hE hd0 hd1 hn hcn (by rw [hm, hF]) h2n h4n
  have hFr : ((Fintype.card F : ℕ) : ℝ) = (2 : ℝ) ^ a := by rw [hF]; push_cast; rfl
  rw [hFr] at h
  refine le_trans (permProb_mono fun σ hσ => ⟨hσ.1, ?_⟩) (h.trans hexp)
  have hlt := not_le.1 hσ.2
  set T := d ^ newEdges H (baseSet S) * ((n : ℝ) / 2 ^ a) ^ (k - (baseSet S).card) *
    ((2 : ℝ) ^ a) ^ g
  have hT0 : 0 ≤ T := by positivity
  have hH1' : (1 : ℝ) ≤ numEdges H := by exact_mod_cast hH1
  have hEH : (newEdges H (baseSet S) : ℝ) ≤ numEdges H := by
    exact_mod_cast newEdges_le_numEdges H _
  have : (newEdges H (baseSet S) + 1 / 10) * c * T ≤ 11 / 10 * numEdges H * c * T := by
    have hcT : 0 ≤ c * T := by positivity
    nlinarith
  linarith

/-- The number of pairs `(H, S)` with `H` a graph on `Fin k`, `k ≤ 1000`, and
`S : Fin k → Finset (Fin g)`, `g ≤ k` (a constant). -/
noncomputable def extFamilyConst : ℕ :=
  ∑ k ∈ range 1001, ∑ g ∈ range (k + 1),
    Fintype.card (SimpleGraph (Fin k)) * Fintype.card (Fin k → Finset (Fin g))

open Classical in
/-- The bad event of Lemma 4.2 for one linear extension. -/
def BadExt (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (pv : Fin n → F) (a : ℕ) (c : ℝ)
    (k g : ℕ) (H : SimpleGraph (Fin k)) (cst : Fin k → F) (S : Fin k → Finset (Fin g)) : Prop :=
  DistinctForms cst S ∧ IsDegenerateExt H (baseSet S) 16 ∧
    1 ≤ numEdges H ∧ numEdges H ≤ 500 ∧
    (∃ M, IsLinTriangleDecomp H (linForm cst S) M) ∧ HasFullColumnRank S ∧ 1 ≤ g ∧
    BaseEmbedded G pv H cst (baseSet S) ∧
    ¬ |(extCount (templateGraph G pv) pv H (linForm cst S) : ℝ) -
        density G ^ newEdges H (baseSet S) * ((n : ℝ) / 2 ^ a) ^ (k - (baseSet S).card) *
          ((2 : ℝ) ^ a) ^ g| ≤
      11 / 10 * numEdges H * c * (density G ^ newEdges H (baseSet S) *
        ((n : ℝ) / 2 ^ a) ^ (k - (baseSet S).card) * ((2 : ℝ) ^ a) ^ g)

open Classical in
/-- **Keevash, Lemma 4.2** (linear extensions), explicit "whp" form.

For `n ≥ n₀`: let `F` be an `𝔽₂`-vector space with `|F| = 2^a`, `2^{a-2} < n ≤ 2^{a-1}`,
`γ = n / 2^a`, let `G` be a `(c, 16)`-typical graph on `Fin n` with `c ≤ 10⁻⁸` and
`n^{-1/8} ≤ c d(G)^{500}`, and let `π : Fin n ↪ F \ {0}` be a uniformly random injection, with
template graph `G* = templateGraph G π`.  Then with probability at least `1 - exp(-n^{1/2})`, for
every linear extension `E = (L, H)` (`H` a graph on `Fin k`, `L_v(y) = c_v + ∑_{i ∈ S_v} yᵢ`,
base `F_E = {v : S_v = ∅}`) with
* `k ≤ 1000`, `1 ≤ |H| ≤ 500`, pairwise distinct forms, `16`-degenerate,
* a triangle decomposition `M` of `H` with `L_x + L_y = L_z` for all `xyz ∈ M`,
* incidence matrix of `{S_v}` of full column rank `g ≥ 1`,
* base values `c_v` (`v ∈ F_E`) that are the images of a copy of `H[F_E]` in `G`,

we have `X_E(G*) = (1 ± 1.1 |H| c) d(G)^{|H \ H[F_E]|} γ^{|V(H) \ F_E|} 2^{g a}`. -/
theorem completion_lemma_4_2 : ∃ β : ℝ, 0 < β ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (F : Type*) [Fintype F] [DecidableEq F] [AddCommGroup F] [Module (ZMod 2) F] (a : ℕ),
      Fintype.card F = 2 ^ a → 2 ^ (a - 2) < n → n ≤ 2 ^ (a - 1) →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ),
      c ≤ 1 / 10 ^ 8 → (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ c * density G ^ 500 → IsCHTypical G c 16 →
      injProb (fun φ : Fin n ↪ {v : F // v ≠ 0} =>
        ∃ k ≤ 1000, ∃ g : ℕ, ∃ (H : SimpleGraph (Fin k)) (cst : Fin k → F)
          (S : Fin k → Finset (Fin g)),
          DistinctForms cst S ∧ IsDegenerateExt H (baseSet S) 16 ∧
          1 ≤ numEdges H ∧ numEdges H ≤ 500 ∧
          (∃ M, IsLinTriangleDecomp H (linForm cst S) M) ∧ HasFullColumnRank S ∧ 1 ≤ g ∧
          BaseEmbedded G (fun v => (φ v : F)) H cst (baseSet S) ∧
          ¬ |(extCount (templateGraph G (fun v => (φ v : F))) (fun v => (φ v : F)) H
                (linForm cst S) : ℝ) -
              density G ^ newEdges H (baseSet S) * ((n : ℝ) / 2 ^ a) ^ (k - (baseSet S).card) *
                ((2 : ℝ) ^ a) ^ g| ≤
            11 / 10 * numEdges H * c * (density G ^ newEdges H (baseSet S) *
              ((n : ℝ) / 2 ^ a) ^ (k - (baseSet S).card) * ((2 : ℝ) ^ a) ^ g)) ≤
        Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ)) := by
  set Kc : ℝ := 1600 * (1000 : ℝ) ^ 2 * 16 ^ 1000 with hKc
  obtain ⟨n₁, hn₁⟩ := eventually_tail_le_pow (C := (extFamilyConst : ℝ) * 4 ^ 1000) (K := Kc)
    1000 (by positivity) (by positivity)
  obtain ⟨n₂, hn₂⟩ : ∃ n₂ : ℕ, ∀ n : ℕ, n₂ ≤ n → (10 : ℝ) ^ 10 ≤ (n : ℝ) ^ (7 / 8 : ℝ) := by
    have h := Pseudorandom.eventually_const_le_rpow (c := (7 / 8 : ℝ)) (by norm_num) (10 ^ 10)
    obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually h)
    exact ⟨n₂, hn₂⟩
  refine ⟨1 / 2, by norm_num, max (max n₁ n₂) 1,
    fun n hn F _ _ _ _ a hF h1 h2 G _ c hc hcn htyp => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn2 : n₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn0 : 1 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨m, e, ι, hm, h2n, h4n, hinj⟩ := model_setup F hF h1 h2
  rw [hinj]
  set τ : ℝ := 2 * exp (-((n : ℝ) ^ (3 / 4 : ℝ) / Kc)) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hper : ∀ (k g : ℕ) (H : SimpleGraph (Fin k)) (cst : Fin k → F)
      (S : Fin k → Finset (Fin g)), k ≤ 1000 →
      permProb (fun σ => BadExt G (piOf e ι σ) a c k g H cst S) ≤ τ := by
    intro k g H cst S hk
    by_cases hyp : DistinctForms cst S ∧ IsDegenerateExt H (baseSet S) 16 ∧
        1 ≤ numEdges H ∧ numEdges H ≤ 500 ∧
        (∃ M, IsLinTriangleDecomp H (linForm cst S) M) ∧ HasFullColumnRank S ∧ 1 ≤ g
    · obtain ⟨hdist, hdeg, hH1, hH, hM, hS, hg⟩ := hyp
      refine (permProb_mono ?_).trans (perE_bound e ι G H cst S hm hF h2n h4n hn0 (hn₂ n hn2) hc
        hcn htyp hk hdist hdeg hH1 hH hM hS hg)
      intro σ hσ
      exact ⟨hσ.2.2.2.2.2.2.2.1, hσ.2.2.2.2.2.2.2.2⟩
    · refine le_trans (permProb_mono fun σ hσ => hyp ⟨hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2.1,
        hσ.2.2.2.2.1, hσ.2.2.2.2.2.1, hσ.2.2.2.2.2.2.1⟩) ?_
      rw [permProb_false]; exact hτ0
  calc permProb _
      ≤ permProb (fun σ => ∃ k ∈ range 1001, ∃ g ∈ range (k + 1),
          ∃ H ∈ (univ : Finset (SimpleGraph (Fin k))), ∃ cst ∈ (univ : Finset (Fin k → F)),
          ∃ S ∈ (univ : Finset (Fin k → Finset (Fin g))),
            BadExt G (piOf e ι σ) a c k g H cst S) := by
        refine permProb_mono fun σ hσ => ?_
        obtain ⟨k, hk, g, H, cst, S, hb⟩ := hσ
        have hgk : g ≤ k := by
          have := le_card_of_fullRank hb.2.2.2.2.2.1
          rwa [Fintype.card_fin] at this
        exact ⟨k, mem_range.2 (by omega), g, mem_range.2 (by omega), H, mem_univ _, cst,
          mem_univ _, S, mem_univ _, hb⟩
    _ ≤ ∑ k ∈ range 1001, ∑ g ∈ range (k + 1), ∑ H : SimpleGraph (Fin k), ∑ cst : Fin k → F,
          ∑ S : Fin k → Finset (Fin g),
            permProb (fun σ => BadExt G (piOf e ι σ) a c k g H cst S) := by
        refine (permProb_exists_le _ _).trans (sum_le_sum fun k _ => ?_)
        refine (permProb_exists_le _ _).trans (sum_le_sum fun g _ => ?_)
        refine (permProb_exists_le _ _).trans (sum_le_sum fun H _ => ?_)
        refine (permProb_exists_le _ _).trans (sum_le_sum fun cst _ => ?_)
        exact permProb_exists_le _ _
    _ ≤ ∑ k ∈ range 1001, ∑ g ∈ range (k + 1), ∑ _H : SimpleGraph (Fin k), ∑ _cst : Fin k → F,
          ∑ _S : Fin k → Finset (Fin g), τ := by
        refine sum_le_sum fun k hk => sum_le_sum fun g _ => sum_le_sum fun H _ =>
          sum_le_sum fun cst _ => sum_le_sum fun S _ => hper k g H cst S ?_
        have := mem_range.1 hk; omega
    _ ≤ ∑ k ∈ range 1001, ∑ g ∈ range (k + 1), (Fintype.card (SimpleGraph (Fin k)) *
          Fintype.card (Fin k → Finset (Fin g)) : ℝ) * ((4 * n : ℝ) ^ 1000 * τ) := by
        refine sum_le_sum fun k hk => sum_le_sum fun g _ => ?_
        simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
        push_cast
        have hk' : k ≤ 1000 := by have := mem_range.1 hk; omega
        have hFn : (Fintype.card F : ℝ) ≤ 4 * n := by
          rw [hF]; push_cast; exact_mod_cast h4n
        have hF1 : (1 : ℝ) ≤ Fintype.card F := by
          have : 1 ≤ Fintype.card F := Fintype.card_pos_iff.2 ⟨0⟩
          exact_mod_cast this
        have hpow : (Fintype.card F : ℝ) ^ k ≤ (4 * n : ℝ) ^ 1000 :=
          calc (Fintype.card F : ℝ) ^ k ≤ (Fintype.card F : ℝ) ^ 1000 :=
                pow_le_pow_right₀ hF1 hk'
            _ ≤ (4 * n : ℝ) ^ 1000 := pow_le_pow_left₀ (by positivity) hFn _
        have h0 : (0 : ℝ) ≤ (Fintype.card (SimpleGraph (Fin k)) : ℝ) *
            (Fintype.card (Finset (Fin g)) : ℝ) ^ k := by positivity
        calc (Fintype.card (SimpleGraph (Fin k)) : ℝ) * ((Fintype.card F : ℝ) ^ k *
              ((Fintype.card (Finset (Fin g)) : ℝ) ^ k * τ))
            = ((Fintype.card (SimpleGraph (Fin k)) : ℝ) *
              (Fintype.card (Finset (Fin g)) : ℝ) ^ k) * ((Fintype.card F : ℝ) ^ k * τ) := by
              ring
          _ ≤ ((Fintype.card (SimpleGraph (Fin k)) : ℝ) *
              (Fintype.card (Finset (Fin g)) : ℝ) ^ k) * ((4 * n : ℝ) ^ 1000 * τ) := by
              gcongr
    _ = (extFamilyConst : ℝ) * ((4 * n : ℝ) ^ 1000 * τ) := by
        rw [extFamilyConst]
        push_cast
        simp only [Finset.sum_mul]
    _ ≤ 2 * (1 + (extFamilyConst : ℝ) * 4 ^ 1000 * (n : ℝ) ^ 1000) *
          exp (-((n : ℝ) ^ (3 / 4 : ℝ) / Kc)) := by
        rw [hτ]
        have : (0 : ℝ) ≤ exp (-((n : ℝ) ^ (3 / 4 : ℝ) / Kc)) := (exp_pos _).le
        nlinarith [mul_pow (4 : ℝ) n 1000]
    _ ≤ exp (-(n : ℝ) ^ (1 / 2 : ℝ)) := by
        exact hn₁ n hn1

end Keevash.Completion
