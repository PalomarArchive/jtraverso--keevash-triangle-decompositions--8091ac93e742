/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.TemplateDensity

/-!
# Keevash, Lemma 2.4: the probabilistic estimates

For `σ` a uniformly random permutation of `Fin m` (`permProb`):

* `permProb_density_bad_le`: `P(|d(G*) - γ d³| > (5/2) c γ d³) ≤ 2 exp(-t² / (2 m (6n)²))` with
  `t = (2/5) c γ d³ n (n - 1)` (Lemma 2.6 applied to `2|G*|`, which is `6n`-Lipschitz);
* `permProb_pair_bad_le`: for `S* ⊆ S`, `|S| ≤ 16`,
  `P(||Y| - X| > ((s + 2r) c + c/5) X) ≤ 2 exp(-(c X / 10)² / (2 m (2 + 2r)²))`, where
  `X = d^s (γ d²)^r n` (Lemma 2.6 applied conditionally on the values `π(x)`, `x ∈ S`);
* `pairTypical_of_good`: the deterministic final step — on the intersection of all the good events,
  `d(G*) = (1 ± 3c) γ d³` and `(G, G*)` is `(6c, 16)`-typical.
-/

@[expose] public section

namespace Keevash

open Finset Equiv Pseudorandom.Keevash

section PermProb

variable {m : ℕ}

lemma permProb_mono {A B : Perm (Fin m) → Prop} (h : ∀ σ, A σ → B σ) :
    permProb A ≤ permProb B := by
  classical
  unfold permProb
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card fun σ hσ => by
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢; exact h σ hσ

lemma permProb_or_le (A B : Perm (Fin m) → Prop) :
    permProb (fun σ => A σ ∨ B σ) ≤ permProb A + permProb B := by
  classical
  unfold permProb
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : univ.filter (fun σ => A σ ∨ B σ) ⊆ univ.filter A ∪ univ.filter B := by
    intro σ hσ
    simp only [mem_filter, mem_univ, true_and, mem_union] at hσ ⊢
    exact hσ
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 : ((univ.filter (fun σ => A σ ∨ B σ)).card : ℝ) ≤
      (univ.filter A).card + (univ.filter B).card := by exact_mod_cast h2
  convert h3 using 3
  ext σ; simp

lemma permProb_exists_le {ι : Type*} (s : Finset ι) (B : ι → Perm (Fin m) → Prop) :
    permProb (fun σ => ∃ i ∈ s, B i σ) ≤ ∑ i ∈ s, permProb (B i) := by
  classical
  unfold permProb
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : univ.filter (fun σ => ∃ i ∈ s, B i σ) ⊆ s.biUnion (fun i => univ.filter (B i)) := by
    intro σ hσ
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hσ ⊢
    exact hσ
  have h2 := (card_le_card h1).trans card_biUnion_le
  have h3 : ((univ.filter (fun σ => ∃ i ∈ s, B i σ)).card : ℝ) ≤
      ∑ i ∈ s, ((univ.filter (B i)).card : ℝ) := by exact_mod_cast h2
  convert h3 using 3
  ext σ; simp

end PermProb

variable {n m : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [DecidableEq F]
variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
variable (e : Fin m ≃ {v : F // v ≠ 0}) (ι : Fin n ↪ Fin m)

/-- **The density of `G*` is concentrated.** -/
theorem permProb_density_bad_le {c : ℝ} (hm1 : 2 * n ≤ m + 1) (hm2 : m + 1 ≤ 4 * n)
    (hn : 300 ≤ n) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 100000) (hd0 : 0 < density G)
    (hcd : 10 ^ 15 ≤ c * density G ^ 48 * n) (htyp : IsCHTypical G c 2) :
    permProb (fun σ => 5 / 2 * c * ((n / (m + 1) : ℝ) * density G ^ 3) <
        |density (templateGraph G (piOf e ι σ)) - (n / (m + 1) : ℝ) * density G ^ 3|) ≤
      2 * Real.exp (-((2 / 5 * c * ((n / (m + 1) : ℝ) * density G ^ 3) * (n * (n - 1))) ^ 2 /
        (2 * m * (6 * n) ^ 2))) := by
  set D := (n / (m + 1) : ℝ) * density G ^ 3 with hD
  set Dn : ℝ := n * (n - 1) with hDn
  have hn' : (300 : ℝ) ≤ n := by exact_mod_cast hn
  have hc0' : 0 < c := by
    by_contra h; push Not at h
    have : c * density G ^ 48 * n ≤ 0 := by
      have : c = 0 := le_antisymm h hc0
      rw [this]; ring_nf; exact le_rfl
    linarith
  have hD0 : 0 < D := by
    have : (0 : ℝ) < m + 1 := by positivity
    positivity
  have hDn0 : 0 < Dn := by rw [hDn]; nlinarith
  have hmean := permMean_twice_edges_near G e ι hm1 hm2 hn hc0 hc hd0 hcd htyp
  rw [← hD, ← hDn] at hmean
  have hL : ∀ (σ : Perm (Fin m)) (i j : Fin m),
      |twiceEdges G e ι (σ * swap i j) - twiceEdges G e ι σ| ≤ 6 * n :=
    twice_edges_lipschitz G e ι
  have ht : 0 < 2 / 5 * c * D * Dn := by positivity
  have h26 := keevash_lemma_2_6_right (twiceEdges G e ι) (b := 6 * n) (by positivity) hL _ ht
  refine (permProb_mono ?_).trans h26
  intro σ hσ
  have hdens : density (templateGraph G (piOf e ι σ)) = twiceEdges G e ι σ / Dn :=
    density_eq_sum G _
  rw [hdens] at hσ
  have h1 : 5 / 2 * c * D * Dn < |twiceEdges G e ι σ - D * Dn| := by
    have : twiceEdges G e ι σ / Dn - D = (twiceEdges G e ι σ - D * Dn) / Dn := by
      field_simp
    rw [this, abs_div, abs_of_pos hDn0, lt_div_iff₀ hDn0] at hσ
    linarith
  have h2 : |twiceEdges G e ι σ - D * Dn| ≤
      |twiceEdges G e ι σ - permMean (twiceEdges G e ι)| +
        |permMean (twiceEdges G e ι) - D * Dn| := by
    have := abs_add_le (twiceEdges G e ι σ - permMean (twiceEdges G e ι))
      (permMean (twiceEdges G e ι) - D * Dn)
    simpa using this
  have h3 : (2 * c + c / 10) * (D * Dn) = 21 / 10 * c * D * Dn := by ring
  linarith

/-- **`|Y|` is concentrated** (conditional Lemma 2.6). -/
theorem permProb_pair_bad_le {c : ℝ} (S Ss : Finset (Fin n)) (hSs : Ss ⊆ S) (hs : S.card ≤ 16)
    (hm1 : 2 * n ≤ m + 1) (hm2 : m + 1 ≤ 4 * n) (hn : 300 ≤ n) (hc0 : 0 ≤ c)
    (hc : c ≤ 1 / 100000) (hd0 : 0 < density G) (hcd : 10 ^ 15 ≤ c * density G ^ 48 * n)
    (htyp : IsCHTypical G c 2) (hgood : GoodSet G c S) :
    permProb (fun σ => ((S.card + 2 * Ss.card) * c + c / 5) *
        (density G ^ S.card * ((n / (m + 1) : ℝ) * density G ^ 2) ^ Ss.card * n) <
        |((pairNbhd G (templateGraph G (piOf e ι σ)) S Ss).card : ℝ) -
          density G ^ S.card * ((n / (m + 1) : ℝ) * density G ^ 2) ^ Ss.card * n|) ≤
      2 * Real.exp (-((c * (density G ^ S.card * ((n / (m + 1) : ℝ) * density G ^ 2) ^ Ss.card *
        n) / 10) ^ 2 / (2 * m * (2 + 2 * Ss.card) ^ 2))) := by
  classical
  set X := density G ^ S.card * ((n / (m + 1) : ℝ) * density G ^ 2) ^ Ss.card * n with hX
  have hn' : (300 : ℝ) ≤ n := by exact_mod_cast hn
  have hc0' : 0 < c := by
    by_contra h; push Not at h
    have : c = 0 := le_antisymm h hc0
    rw [this] at hcd; norm_num at hcd
  have hX0 : 0 < X := by
    have : (0 : ℝ) < m + 1 := by positivity
    positivity
  set f : Perm (Fin m) → ℝ := fun σ => ((pairNbhd G (templateGraph G (piOf e ι σ)) S Ss).card : ℝ)
  have hf : ∀ (σ : Perm (Fin m)) (i j : Fin m), i ∉ S.map ι → j ∉ S.map ι →
      |f (σ * swap i j) - f σ| ≤ 2 + 2 * Ss.card :=
    fun σ i j hi hj => card_pairNbhd_lipschitz G e ι hSs σ hi hj
  have hmean : ∀ σ, |classMean (S.map ι) f σ - X| ≤ ((S.card + 2 * Ss.card) * c + c / 10) * X :=
    fun σ => classMean_pair_near G e ι S Ss hSs hs hm1 hm2 hn hc0 hc hd0 hcd htyp hgood σ
  have ht : 0 < c * X / 10 := by positivity
  have h := card_tail_le_of_classMean (S.map ι) f (b := 2 + 2 * Ss.card) (by positivity) hf
    hmean ht
  rw [Fintype.card_fin] at h
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  calc permProb (fun σ => ((S.card + 2 * Ss.card) * c + c / 5) * X < |f σ - X|)
      ≤ permProb (fun σ => ((S.card + 2 * Ss.card) * c + c / 10) * X + c * X / 10 <
          |f σ - X|) := permProb_mono fun σ hσ => by linarith
    _ ≤ _ := by
      unfold permProb
      rw [div_le_iff₀ hfac]
      refine le_trans (le_of_eq ?_) (h.trans_eq (by ring))
      congr 2

/-- **Final deterministic step.** If `d(G*) = (1 ± 5c/2) γ d³` and every `|Y|` with `1 ≤ |S| ≤ 16`
is `(1 ± ((s + 2r) c + c/5)) X`, then `d(G*) = (1 ± 3c) γ d³` and `(G, G*)` is
`(6c, 16)`-typical. -/
theorem pairTypicalOn_of_good (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] {c γ : ℝ}
    (P : Finset (Fin n) → Prop)
    (hc0 : 0 ≤ c) (hc : c ≤ 1 / 100000) (hγ : 0 < γ) (hd0 : 0 < density G)
    (h1 : |density Gs - γ * density G ^ 3| ≤ 5 / 2 * c * (γ * density G ^ 3))
    (h2 : ∀ S Ss : Finset (Fin n), Ss ⊆ S → 1 ≤ S.card → S.card ≤ 16 → P S →
      |((pairNbhd G Gs S Ss).card : ℝ) - density G ^ S.card * (γ * density G ^ 2) ^ Ss.card * n|
        ≤ ((S.card + 2 * Ss.card) * c + c / 5) *
          (density G ^ S.card * (γ * density G ^ 2) ^ Ss.card * n)) :
    |density Gs - γ * density G ^ 3| ≤ 3 * c * (γ * density G ^ 3) ∧
      IsPairTypicalOn G Gs (6 * c) 16 P := by
  set d := density G with hd
  set D := γ * d ^ 3 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨h1.trans (by nlinarith), ?_⟩
  intro S Ss hSs hS hPS
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · have hS0 : S = ∅ := card_eq_zero.1 h0
    have hSs0 : Ss = ∅ := subset_empty.1 (hS0 ▸ hSs)
    subst hS0 hSs0
    have : pairNbhd G Gs ∅ ∅ = univ := by ext; simp [pairNbhd]
    simp [this]
  · have hrs : Ss.card ≤ S.card := card_le_card hSs
    set ρ := density Gs / D with hρ
    have hρ1 : |ρ - 1| ≤ 5 / 2 * c := by
      have : ρ - 1 = (density Gs - D) / D := by rw [hρ]; field_simp
      rw [this, abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
      linarith
    have hX0 : 0 < d ^ S.card * (γ * d ^ 2) ^ Ss.card * n := by
      have : (0 : ℝ) < n := by
        have : 0 < n := by
          rcases Nat.eq_zero_or_pos n with h | h
          · subst h; obtain ⟨x, _⟩ := card_pos.1 hpos; exact x.elim0
          · exact h
        exact_mod_cast this
      positivity
    have key := pair_bound_of_bounds hpos hS hrs hc0 hc hX0 hρ1 (h2 S Ss hSs hpos hS hPS)
    have heq : ρ ^ Ss.card * (d ^ S.card * (γ * d ^ 2) ^ Ss.card * n) =
        density Gs ^ Ss.card * d ^ (S.card - Ss.card) * n := by
      rw [hρ, hD, div_pow, mul_pow, mul_pow, ← pow_mul,
        show d ^ S.card = d ^ (S.card - Ss.card) * d ^ Ss.card by
          rw [← pow_add, Nat.sub_add_cancel hrs]]
      have hd0' : d ≠ 0 := hd0.ne'
      have hγ0 : γ ≠ 0 := hγ.ne'
      field_simp
      ring
    rw [heq] at key
    have : (S.card : ℝ) * (6 * c) = S.card * (6 * c) := rfl
    exact key

theorem pairTypical_of_good (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] {c γ : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ 1 / 100000) (hγ : 0 < γ) (hd0 : 0 < density G)
    (h1 : |density Gs - γ * density G ^ 3| ≤ 5 / 2 * c * (γ * density G ^ 3))
    (h2 : ∀ S Ss : Finset (Fin n), Ss ⊆ S → 1 ≤ S.card → S.card ≤ 16 →
      |((pairNbhd G Gs S Ss).card : ℝ) - density G ^ S.card * (γ * density G ^ 2) ^ Ss.card * n|
        ≤ ((S.card + 2 * Ss.card) * c + c / 5) *
          (density G ^ S.card * (γ * density G ^ 2) ^ Ss.card * n)) :
    |density Gs - γ * density G ^ 3| ≤ 3 * c * (γ * density G ^ 3) ∧
      IsPairTypical G Gs (6 * c) 16 := by
  obtain ⟨h, h'⟩ := pairTypicalOn_of_good G Gs (fun _ => True) hc0 hc hγ hd0 h1
    (fun S Ss a b c' _ => h2 S Ss a b c')
  exact ⟨h, (isPairTypical_iff_on G Gs _ _).2 h'⟩

end Keevash
