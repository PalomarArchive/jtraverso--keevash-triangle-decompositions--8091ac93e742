/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.TemplateProb

/-!
# Keevash, Lemma 2.4: typicality of the template

**Setting (Construction 2.3).** `F` is an `𝔽₂`-vector space with `|F| = 2^a`
(e.g. `F = Fin a → ZMod 2` or `F = GaloisField 2 a`), `2^{a-2} < n ≤ 2^{a-1}`,
`γ = 2^{-a} n`, `φ : V(G) = Fin n ↪ F \ {0}` is a uniformly random injection, and
`G* = ⋃ T` with `T = {xyz ∈ K₃(G) : φ x + φ y + φ z = 0}` (`templateGraph`).

**Lemma 2.4** (`template_lemma_2_4`). There are `β > 0` and `n₀` such that for `n ≥ n₀`, every
`(c, 16)`-typical graph `G` on `n` vertices with `c ≤ 10⁻⁵` and `n^{-1/8} ≤ c d(G)^{48}` satisfies,
with probability at least `1 - exp(-n^β)` (we get `β = 1/2`),
`d(G*) = (1 ± 3c) γ d(G)³` and `(G, G*)` is `(6c, 16)`-typical.

## Proof

We model `φ` as `e ∘ σ ∘ ι` with `σ` a uniformly random permutation of the `m = 2^a - 1` nonzero
vectors (`injProb_eq_permProb`: the induced injection is uniform), and follow the paper:
expectations are computed exactly by `𝔽₂`-linear algebra and counting permutations with prescribed
values (`TemplateMean.lean`, `TemplateDensity.lean`); concentration is Lemma 2.6, conditionally on
the values on `S` for the sets `Y` (`TemplateProb.lean`); a union bound over the at most
`17 · 2^16 n^16` pairs `S* ⊆ S` finishes the proof.

## Deviations from the paper

* "whp" is the explicit bound `P(failure) ≤ exp(-n^{1/2})` for `n ≥ n₀`.
* The parameter relations are explicit hypotheses: `c ≤ 10⁻⁵` ("`c` small") and
  `n^{-1/8} ≤ c d(G)^{48}`.  The latter is a *lower* bound on `c`, which the paper uses implicitly
  (its error terms `O(1/n)` and the Azuma deviations must be `o(c)` relative to the main terms).
  It is harmless: `(c, 16)`-typicality is monotone in `c`, so one may always replace `c` by
  `max(c, n^{-1/8} d(G)^{-48})`, which is still `< c₀ d(G)^{10^6}` in the regime of Theorem 2.1
  (`d(G) > n^{-10^{-7}}`).
* The paper's final step `(1 ± (3|S| + 1)c) d^{|S|} (γ d²)^{|S*|} n = (1 ± 6|S|c) d(G*)^{|S*|} …`
  does not follow from `d(G*) = (1 ± 3c) γ d(G)³` when `|S*| = |S|` (it would need
  `(6|S| + 1)c ≤ 6|S|c`).  As the paper does in passing ("`d(G*) = (1 ± 2.1c) γ d(G)³`"), we use
  the sharper density estimate `d(G*) = (1 ± 5c/2) γ d(G)³` and the sharper count
  `|Y| = (1 ± ((|S| + 2|S*|) c + c/5)) d^{|S|} (γ d²)^{|S*|} n`; with these the stated conclusion
  (constants `3c` and `6c`) holds exactly as in the paper.
* The pair typicality is stated with `d(G*)` (as in the paper), not with `γ d(G)³`.
-/

@[expose] public section

namespace Keevash

open Finset Equiv Pseudorandom.Keevash

/-! ### Uniformly random injections -/

open Classical in
/-- Probability of an event under a uniformly random injection `φ : Fin n ↪ F \ {0}`. -/
noncomputable def injProb {n : ℕ} {F : Type*} [Fintype F] [DecidableEq F] [Zero F]
    (P : (Fin n ↪ {v : F // v ≠ 0}) → Prop) : ℝ :=
  ((univ.filter P).card : ℝ) / (Fintype.card (Fin n ↪ {v : F // v ≠ 0}) : ℝ)

/-- **A uniformly random injection is a uniformly random permutation restricted to `ι`**: for
`e : Fin m ≃ F \ {0}` and `ι : Fin n ↪ Fin m`, the injection `e ∘ σ ∘ ι` induced by a uniformly
random permutation `σ` of `Fin m` is uniformly distributed. -/
theorem injProb_eq_permProb {n m : ℕ} {F : Type*} [Fintype F] [DecidableEq F] [Zero F]
    (e : Fin m ≃ {v : F // v ≠ 0}) (ι : Fin n ↪ Fin m) (P : (Fin n ↪ {v : F // v ≠ 0}) → Prop) :
    injProb P = permProb (fun σ => P (ι.trans (σ.toEmbedding.trans e.toEmbedding))) := by
  classical
  have hnm : n ≤ m := by simpa using Fintype.card_le_of_embedding ι
  set emb : Perm (Fin m) → (Fin n ↪ {v : F // v ≠ 0}) :=
    fun σ => ι.trans (σ.toEmbedding.trans e.toEmbedding) with hemb
  have hfib : ∀ φ : Fin n ↪ {v : F // v ≠ 0},
      ((univ.filter (fun σ => P (emb σ))).filter (fun σ => emb σ = φ)).card =
        if P φ then (m - n).factorial else 0 := by
    intro φ
    split_ifs with hP
    · have := card_perm_prescribed ι (φ.trans e.symm.toEmbedding)
      rw [Fintype.card_fin, Fintype.card_fin] at this
      rw [← this]
      congr 1
      ext σ
      simp only [mem_filter, mem_univ, true_and, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨_, rfl⟩ i; simp [emb]
      · intro h
        have : emb σ = φ := by
          ext i; simp [emb, h i]
        exact ⟨this ▸ hP, this⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro σ hσ hσφ
      simp only [mem_filter, mem_univ, true_and] at hσ
      exact hP (hσφ ▸ hσ)
  have hcount : ((univ.filter (fun σ => P (emb σ))).card : ℝ) =
      (univ.filter P).card * (m - n).factorial := by
    rw [card_eq_sum_card_fiberwise (f := emb) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
    simp only [hfib]
    push_cast
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  have hemb_card : (Fintype.card (Fin n ↪ {v : F // v ≠ 0}) : ℝ) * (m - n).factorial =
      m.factorial := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_congr e.symm,
      Fintype.card_fin]
    rw [← Nat.factorial_mul_descFactorial hnm]
    push_cast; ring
  unfold injProb permProb
  rw [hcount, ← hemb_card]
  have h1 : (0 : ℝ) < (m - n).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [mul_div_mul_right _ _ h1.ne']

/-! ### Auxiliary estimates -/

/-- `X = d^s (γ d²)^r n ≥ d^{48} 4^{-16} n`. -/
lemma X_lower {d γ : ℝ} {n : ℝ} {s r : ℕ} (hd0 : 0 < d) (hd1 : d ≤ 1) (hγ : 1 / 4 ≤ γ)
    (hn : 0 ≤ n) (hs : s + 2 * r ≤ 48) (hr : r ≤ 16) :
    d ^ 48 * (1 / 4) ^ 16 * n ≤ d ^ s * (γ * d ^ 2) ^ r * n := by
  have h1 : d ^ s * (γ * d ^ 2) ^ r = d ^ (s + 2 * r) * γ ^ r := by
    rw [mul_pow, ← pow_mul, pow_add]; ring
  rw [h1]
  have h2 : d ^ 48 ≤ d ^ (s + 2 * r) := pow_le_pow_of_le_one hd0.le hd1 hs
  have h3 : ((1 : ℝ) / 4) ^ 16 ≤ γ ^ r :=
    calc ((1 : ℝ) / 4) ^ 16 ≤ ((1 : ℝ) / 4) ^ r :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
      _ ≤ γ ^ r := pow_le_pow_left₀ (by norm_num) hγ r
  gcongr

/-- `exp(-t² / B') ≤ exp(-a² / B)` when `0 < a ≤ t` and `0 < B' ≤ B`. -/
lemma exp_neg_sq_div_le {t a B B' : ℝ} (ha : 0 < a) (hat : a ≤ t) (hB' : 0 < B') (hBB : B' ≤ B) :
    Real.exp (-(t ^ 2 / B')) ≤ Real.exp (-(a ^ 2 / B)) := by
  apply Real.exp_le_exp.2
  apply neg_le_neg
  have hB : 0 < B := lt_of_lt_of_le hB' hBB
  calc a ^ 2 / B ≤ t ^ 2 / B := by gcongr
    _ ≤ t ^ 2 / B' := div_le_div_of_nonneg_left (by positivity) hB' hBB

/-- The number of sets `S ⊆ Fin n` with `|S| ≤ 16` is at most `17 n^{16}`. -/
lemma card_small_sets_le (n : ℕ) (hn : 1 ≤ n) :
    ((univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ 16)).card ≤ 17 * n ^ 16 := by
  have hsub : (univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ 16) ⊆
      (range 17).biUnion (fun j => powersetCard j univ) := by
    intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    simp only [mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and]
    exact ⟨S.card, by omega, rfl⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ j ∈ range 17, (powersetCard j (univ : Finset (Fin n))).card
      ≤ ∑ _j ∈ range 17, n ^ 16 := by
        refine sum_le_sum fun j hj => ?_
        rw [card_powersetCard, card_univ, Fintype.card_fin]
        exact (Nat.choose_le_pow n j).trans
          (Nat.pow_le_pow_right hn (by simp at hj; omega))
    _ = 17 * n ^ 16 := by simp

/-! ### Lemma 2.4 for a uniformly random permutation -/

/-- **Lemma 2.4, permutation form, on a family `P` of good sets.** Here `π_σ = e ∘ σ ∘ ι` with
`σ` a uniformly random
permutation of `Fin m`, `2n ≤ m + 1 ≤ 4n`, and `γ = n / (m + 1)`. -/
theorem lemma_2_4_perm_on : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ m : ℕ, 2 * n ≤ m + 1 → m + 1 ≤ 4 * n →
    ∀ (F : Type*) [AddCommGroup F] [Module (ZMod 2) F] [DecidableEq F]
      (e : Fin m ≃ {v : F // v ≠ 0}) (ι : Fin n ↪ Fin m)
      (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ) (P : Finset (Fin n) → Prop)
      [DecidablePred P],
      c ≤ 1 / 100000 → (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ c * density G ^ 48 → IsCHTypical G c 2 →
      (∀ S, P S → S.card ≤ 16 → GoodSet G c S) →
      permProb (fun σ =>
        ¬ (|density (templateGraph G (piOf e ι σ)) - (n / (m + 1) : ℝ) * density G ^ 3| ≤
            3 * c * ((n / (m + 1) : ℝ) * density G ^ 3) ∧
          IsPairTypicalOn G (templateGraph G (piOf e ι σ)) (6 * c) 16 P)) ≤
        Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ)) := by
  set K : ℝ := 924800 * 4 ^ 32 with hK
  set C : ℝ := 17 * 2 ^ 16 with hC
  obtain ⟨n₁, hn₁⟩ := eventually_tail_le (C := C) (K := K) (by positivity) (by positivity)
  obtain ⟨n₂, hn₂⟩ : ∃ n₂ : ℕ, ∀ n : ℕ, n₂ ≤ n → (10 : ℝ) ^ 15 ≤ (n : ℝ) ^ (7 / 8 : ℝ) := by
    have h := Pseudorandom.eventually_const_le_rpow (c := (7 / 8 : ℝ)) (by norm_num) (10 ^ 15)
    obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually h)
    exact ⟨n₂, hn₂⟩
  refine ⟨max (max n₁ n₂) 300, fun n hn m hm1 hm2 F _ _ _ e ι G _ c P _ hc hcn htyp hP => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn2 : n₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn300 : 300 ≤ n := le_trans (le_max_right _ _) hn
  have hn' : (300 : ℝ) ≤ n := by exact_mod_cast hn300
  have hx0 : (0 : ℝ) < n := by linarith
  set d := density G with hd
  -- `u = n^{1/8}`
  set u : ℝ := (n : ℝ) ^ (1 / 8 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hx0 _
  have hpow : ∀ k : ℕ, u ^ k = (n : ℝ) ^ ((k : ℝ) / 8) := by
    intro k
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; ring_nf
  have hu8 : u ^ 8 = n := by rw [hpow]; norm_num
  have hu6 : u ^ 6 = (n : ℝ) ^ (3 / 4 : ℝ) := by rw [hpow]; norm_num
  have hu7 : u ^ 7 = (n : ℝ) ^ (7 / 8 : ℝ) := by rw [hpow]; norm_num
  have hinv : (n : ℝ) ^ (-(1 / 8 : ℝ)) = 1 / u := by
    rw [Real.rpow_neg hx0.le, hu, one_div]; norm_num
  rw [hinv] at hcn
  have hcdu : 1 ≤ c * d ^ 48 * u := by
    rw [div_le_iff₀ hu0] at hcn; linarith
  have hdnn : 0 ≤ d := by rw [hd]; unfold density; positivity
  have hd1 : d ≤ 1 := density_le_one G
  have hd0 : 0 < d := by
    rcases hdnn.lt_or_eq with h | h
    · exact h
    · rw [← h] at hcdu; norm_num at hcdu
  have hc0 : 0 < c := by
    by_contra h; push Not at h
    have : c * d ^ 48 * u ≤ 0 := by
      have : 0 ≤ d ^ 48 * u := by positivity
      nlinarith
    linarith
  have hcd : (10 : ℝ) ^ 15 ≤ c * d ^ 48 * n := by
    have h1 := hn₂ n hn2
    rw [← hu7] at h1
    calc (10 : ℝ) ^ 15 ≤ u ^ 7 := h1
      _ = 1 * u ^ 7 := by ring
      _ ≤ c * d ^ 48 * u * u ^ 7 := by gcongr
      _ = c * d ^ 48 * n := by rw [← hu8]; ring
  have hm1' : (2 : ℝ) * n ≤ m + 1 := by exact_mod_cast hm1
  have hm2' : (m : ℝ) + 1 ≤ 4 * n := by exact_mod_cast hm2
  have hM0 : (0 : ℝ) < m + 1 := by linarith
  set γ : ℝ := n / (m + 1) with hγ
  have hγ0 : 0 < γ := by positivity
  have hγ4 : 1 / 4 ≤ γ := by rw [hγ, div_le_div_iff₀ (by norm_num) hM0]; linarith
  -- the bad events
  set 𝒮 := (univ : Finset (Finset (Fin n))).filter (fun S => 1 ≤ S.card ∧ S.card ≤ 16 ∧ P S)
  set bad1 : Perm (Fin m) → Prop := fun σ => 5 / 2 * c * (γ * d ^ 3) <
    |density (templateGraph G (piOf e ι σ)) - γ * d ^ 3|
  set bad2 : Finset (Fin n) → Finset (Fin n) → Perm (Fin m) → Prop := fun S Ss σ =>
    ((S.card + 2 * Ss.card) * c + c / 5) * (d ^ S.card * (γ * d ^ 2) ^ Ss.card * n) <
      |((pairNbhd G (templateGraph G (piOf e ι σ)) S Ss).card : ℝ) -
        d ^ S.card * (γ * d ^ 2) ^ Ss.card * n|
  have hsub : ∀ σ, ¬ (|density (templateGraph G (piOf e ι σ)) - γ * d ^ 3| ≤
        3 * c * (γ * d ^ 3) ∧ IsPairTypicalOn G (templateGraph G (piOf e ι σ)) (6 * c) 16 P) →
      bad1 σ ∨ ∃ S ∈ 𝒮, ∃ Ss ∈ S.powerset, bad2 S Ss σ := by
    intro σ hσ
    by_contra hcon
    push Not at hcon
    apply hσ
    refine pairTypicalOn_of_good G _ P hc0.le hc hγ0 hd0 (not_lt.1 hcon.1) ?_
    intro S Ss hSs h1 h16 hPS
    exact not_lt.1 (hcon.2 S (mem_filter.2 ⟨mem_univ _, h1, h16, hPS⟩) Ss (mem_powerset.2 hSs))
  -- probability bounds
  have hexp1 : permProb bad1 ≤ 2 * Real.exp (-(u ^ 6 / K)) := by
    refine (permProb_density_bad_le G e ι hm1 hm2 hn300 hc0.le hc hd0 hcd htyp).trans ?_
    gcongr 2 * ?_
    have hcd3 : 1 / u ≤ c * d ^ 3 := by
      rw [div_le_iff₀ hu0]
      have : d ^ 48 ≤ d ^ 3 := pow_le_pow_of_le_one hd0.le hd1 (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ c * u)
      linarith [show c * u * d ^ 48 = c * d ^ 48 * u by ring,
        show c * u * d ^ 3 = c * d ^ 3 * u by ring]
    have hlo : (n : ℝ) ^ 2 / (20 * u) ≤ 2 / 5 * c * (γ * d ^ 3) * (n * (n - 1)) := by
      have h1 : (n : ℝ) ^ 2 / 2 ≤ n * (n - 1) := by nlinarith
      calc (n : ℝ) ^ 2 / (20 * u) = 2 / 5 * (1 / u) * (1 / 4) * ((n : ℝ) ^ 2 / 2) := by
            field_simp; ring
        _ ≤ 2 / 5 * (c * d ^ 3) * γ * (n * (n - 1)) := by gcongr
        _ = _ := by ring
    have hden : 2 * (m : ℝ) * (6 * n) ^ 2 ≤ 288 * (n : ℝ) ^ 3 := by nlinarith
    calc Real.exp (-((2 / 5 * c * (γ * d ^ 3) * (n * (n - 1))) ^ 2 / (2 * m * (6 * n) ^ 2)))
        ≤ Real.exp (-(((n : ℝ) ^ 2 / (20 * u)) ^ 2 / (288 * (n : ℝ) ^ 3))) :=
          exp_neg_sq_div_le (by positivity) hlo (by
            have : (0 : ℝ) < m := by linarith
            positivity) hden
      _ ≤ Real.exp (-(u ^ 6 / K)) := by
          apply Real.exp_le_exp.2; apply neg_le_neg
          have : ((n : ℝ) ^ 2 / (20 * u)) ^ 2 / (288 * (n : ℝ) ^ 3) = u ^ 6 / 115200 := by
            rw [← hu8]; field_simp; ring
          rw [this]
          apply div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num [hK])
  have hexp2 : ∀ S ∈ 𝒮, ∀ Ss ∈ S.powerset, permProb (bad2 S Ss) ≤ 2 * Real.exp (-(u ^ 6 / K)) := by
    intro S hS Ss hSs
    simp only [𝒮, mem_filter, mem_univ, true_and] at hS
    rw [mem_powerset] at hSs
    have hrs : Ss.card ≤ S.card := card_le_card hSs
    refine (permProb_pair_bad_le G e ι S Ss hSs hS.2.1 hm1 hm2 hn300 hc0.le hc hd0 hcd
      htyp (hP S hS.2.2 hS.2.1)).trans ?_
    gcongr 2 * ?_
    set X := d ^ S.card * (γ * d ^ 2) ^ Ss.card * n with hX
    have hXlo := X_lower (s := S.card) (r := Ss.card) hd0 hd1 hγ4 hx0.le (by omega) (by omega)
    have hlo : (n : ℝ) / (10 * 4 ^ 16 * u) ≤ c * X / 10 := by
      calc (n : ℝ) / (10 * 4 ^ 16 * u) = (1 / u) * ((1 / 4) ^ 16 * n) / 10 := by
            field_simp
        _ ≤ (c * d ^ 48) * ((1 / 4) ^ 16 * n) / 10 := by gcongr
        _ = c * (d ^ 48 * (1 / 4) ^ 16 * n) / 10 := by ring
        _ ≤ c * X / 10 := by gcongr
    have hr' : (Ss.card : ℝ) ≤ 16 := by exact_mod_cast (hrs.trans hS.2.1)
    have hden : 2 * (m : ℝ) * (2 + 2 * Ss.card) ^ 2 ≤ 9248 * n := by
      have h1 : (2 + 2 * (Ss.card : ℝ)) ^ 2 ≤ 34 ^ 2 := by
        have : 0 ≤ (Ss.card : ℝ) := Nat.cast_nonneg _
        gcongr; linarith
      have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      nlinarith
    calc Real.exp (-((c * X / 10) ^ 2 / (2 * m * (2 + 2 * Ss.card) ^ 2)))
        ≤ Real.exp (-(((n : ℝ) / (10 * 4 ^ 16 * u)) ^ 2 / (9248 * n))) :=
          exp_neg_sq_div_le (by positivity) hlo (by
            have : (0 : ℝ) < m := by linarith
            positivity) hden
      _ = Real.exp (-(u ^ 6 / K)) := by
          congr 2
          rw [hK, ← hu8]; field_simp; ring
  -- union bound
  have hcount : (∑ S ∈ 𝒮, ∑ _Ss ∈ S.powerset, (1 : ℝ)) ≤ C * (n : ℝ) ^ 16 := by
    have h1 : ∀ S ∈ 𝒮, ∑ _Ss ∈ S.powerset, (1 : ℝ) ≤ 2 ^ 16 := by
      intro S hS
      simp only [𝒮, mem_filter, mem_univ, true_and] at hS
      rw [sum_const, card_powerset, nsmul_eq_mul, mul_one]
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hS.2.1
    have h2 : (𝒮.card : ℝ) ≤ 17 * (n : ℝ) ^ 16 := by
      have : 𝒮 ⊆ (univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ 16) := by
        intro S hS; simp only [𝒮, mem_filter, mem_univ, true_and] at hS ⊢; exact hS.2.1
      have h3 := (card_le_card this).trans (card_small_sets_le n (by omega))
      exact_mod_cast h3
    calc (∑ S ∈ 𝒮, ∑ _Ss ∈ S.powerset, (1 : ℝ)) ≤ ∑ _S ∈ 𝒮, (2 : ℝ) ^ 16 := sum_le_sum h1
      _ = 𝒮.card * 2 ^ 16 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 17 * (n : ℝ) ^ 16 * 2 ^ 16 := by gcongr
      _ = C * (n : ℝ) ^ 16 := by rw [hC]; ring
  calc permProb _ ≤ permProb (fun σ => bad1 σ ∨ ∃ S ∈ 𝒮, ∃ Ss ∈ S.powerset, bad2 S Ss σ) :=
        permProb_mono hsub
    _ ≤ permProb bad1 + permProb (fun σ => ∃ S ∈ 𝒮, ∃ Ss ∈ S.powerset, bad2 S Ss σ) :=
        permProb_or_le _ _
    _ ≤ permProb bad1 + ∑ S ∈ 𝒮, ∑ Ss ∈ S.powerset, permProb (bad2 S Ss) := by
        gcongr
        refine (permProb_exists_le 𝒮 _).trans (sum_le_sum fun S _ => ?_)
        exact permProb_exists_le _ _
    _ ≤ 2 * Real.exp (-(u ^ 6 / K)) +
          ∑ S ∈ 𝒮, ∑ _Ss ∈ S.powerset, 2 * Real.exp (-(u ^ 6 / K)) := by
        exact add_le_add hexp1
          (sum_le_sum fun S hS => sum_le_sum fun Ss hSs => hexp2 S hS Ss hSs)
    _ = 2 * Real.exp (-(u ^ 6 / K)) * (1 + ∑ S ∈ 𝒮, ∑ _Ss ∈ S.powerset, (1 : ℝ)) := by
        rw [mul_add, mul_one, mul_sum]
        congr 1
        refine sum_congr rfl fun S _ => ?_
        rw [mul_sum]; simp
    _ ≤ 2 * Real.exp (-(u ^ 6 / K)) * (1 + C * (n : ℝ) ^ 16) := by gcongr
    _ = 2 * (1 + C * (n : ℝ) ^ 16) * Real.exp (-((n : ℝ) ^ (3 / 4 : ℝ) / K)) := by
        rw [hu6]; ring
    _ ≤ Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ)) := hn₁ n hn1


/-- **Lemma 2.4, permutation form.** Here `π_σ = e ∘ σ ∘ ι` with `σ` a uniformly random
permutation of `Fin m`, `2n ≤ m + 1 ≤ 4n`, and `γ = n / (m + 1)`. -/
theorem lemma_2_4_perm : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ m : ℕ, 2 * n ≤ m + 1 → m + 1 ≤ 4 * n →
    ∀ (F : Type*) [AddCommGroup F] [Module (ZMod 2) F] [DecidableEq F]
      (e : Fin m ≃ {v : F // v ≠ 0}) (ι : Fin n ↪ Fin m)
      (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ),
      c ≤ 1 / 100000 → (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ c * density G ^ 48 → IsCHTypical G c 16 →
      permProb (fun σ =>
        ¬ (|density (templateGraph G (piOf e ι σ)) - (n / (m + 1) : ℝ) * density G ^ 3| ≤
            3 * c * ((n / (m + 1) : ℝ) * density G ^ 3) ∧
          IsPairTypical G (templateGraph G (piOf e ι σ)) (6 * c) 16)) ≤
        Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ)) := by
  obtain ⟨n₀, h⟩ := lemma_2_4_perm_on
  refine ⟨n₀, fun n hn m hm1 hm2 F _ _ _ e ι G _ c hc hcn htyp => ?_⟩
  have := h n hn m hm1 hm2 F e ι G c (fun _ => True) hc hcn (htyp.mono_h (by norm_num))
    (fun S _ hS => htyp.goodSet hS)
  simpa only [← isPairTypical_iff_on] using this

/-! ### Lemma 2.4 -/

/-- **Keevash, Lemma 2.4** (typicality of the template).

Let `F` be an `𝔽₂`-vector space with `|F| = 2^a` (e.g. `Fin a → ZMod 2` or `GaloisField 2 a`), let
`2^{a-2} < n ≤ 2^{a-1}` and `γ = 2^{-a} n`.  Let `G` be a `(c, 16)`-typical graph on `Fin n` with
`c ≤ 10⁻⁵` and `n^{-1/8} ≤ c d(G)^{48}`, let `φ : Fin n ↪ F \ {0}` be a uniformly random injection,
and let `G* = ⋃ {xyz ∈ K₃(G) : φ x + φ y + φ z = 0}` (`templateGraph`).  Then, for `n ≥ n₀`, with
probability at least `1 - exp(-n^{1/2})`:
`d(G*) = (1 ± 3c) γ d(G)³` and `(G, G*)` is `(6c, 16)`-typical. -/
theorem template_lemma_2_4 : ∃ β : ℝ, 0 < β ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (F : Type*) [Fintype F] [DecidableEq F] [AddCommGroup F] [Module (ZMod 2) F] (a : ℕ),
      Fintype.card F = 2 ^ a → 2 ^ (a - 2) < n → n ≤ 2 ^ (a - 1) →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ),
      c ≤ 1 / 100000 → (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ c * density G ^ 48 → IsCHTypical G c 16 →
      injProb (fun φ : Fin n ↪ {v : F // v ≠ 0} =>
        ¬ (|density (templateGraph G (fun v => (φ v : F))) - (n / 2 ^ a : ℝ) * density G ^ 3| ≤
            3 * c * ((n / 2 ^ a : ℝ) * density G ^ 3) ∧
          IsPairTypical G (templateGraph G (fun v => (φ v : F))) (6 * c) 16)) ≤
        Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ)) := by
  obtain ⟨n₀, hn₀⟩ := lemma_2_4_perm
  refine ⟨1 / 2, by norm_num, n₀, fun n hn F _ _ _ _ a hF h1 h2 G _ c hc hcn htyp => ?_⟩
  have ha : 2 ≤ a := by
    by_contra h
    push Not at h
    interval_cases a <;> simp at h1 h2 <;> omega
  set m := Fintype.card {v : F // v ≠ 0} with hm
  have hmF : m + 1 = 2 ^ a := by
    rw [hm, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hF]
    have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    omega
  have hm1 : 2 * n ≤ m + 1 := by
    rw [hmF]
    have : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have hm2 : m + 1 ≤ 4 * n := by
    rw [hmF]
    have : 2 ^ a = 4 * 2 ^ (a - 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    omega
  have hnm : n ≤ m := by omega
  let e : Fin m ≃ {v : F // v ≠ 0} := (Fintype.equivFin _).symm
  let ι : Fin n ↪ Fin m := Fin.castLEEmb hnm
  rw [injProb_eq_permProb e ι]
  have hγ : ((n : ℝ) / 2 ^ a) = (n / (m + 1) : ℝ) := by
    rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, hmF]; push_cast; ring
  rw [hγ]
  exact hn₀ n hn m hm1 hm2 F e ι G c hc hcn htyp

end Keevash
