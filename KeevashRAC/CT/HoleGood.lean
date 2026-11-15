/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.CT.OctaGood

/-!
# Lemma 3.2 (Hole) without `(c, 16)`-typicality

`lemma_3_2G` and `hole_stepG` are `lemma_3_2` and `hole_step` for the Octahedral Elimination
Algorithm with the filter `QG` (good configurations). The pair `(G, G*)` is only assumed
`(6c, 16)`-typical on `c`-good sets, pairs are good, every good set with at most `15` vertices has at
most `η` bad one-vertex extensions with `16·6^15 η + 32·4^15 η ≤ d(G*)^4 n / 16`, and
`16 ≤ d(G*)^4 n`.
-/

@[expose] public section

namespace KeevashRAC.CT

open Finset Pseudorandom Pseudorandom.Keevash Keevash Keevash.Octa Equiv

variable {n t r : ℕ} {Gs : SimpleGraph (Fin n)} [DecidableRel Gs.Adj]
  {tri : Fin t → Fin 3 → Fin n} {pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)}

/-- **Lemma 3.2 of Keevash, explicit form.**  For any signed listing of `Φ` and any pairing, the
probability that the Octahedral Elimination Algorithm aborts or that its output `Ψ` fails one of
the conclusions (`∂₂ Ψ = S`, `Ψ = 0` off `K₃(G*)`, `Ψ ∈ {-1, 0, 1}`, `M^o, M^i` as in Hole with
`⋃ M^o` `c₃`-bounded, `c₃ = 10²⁰ c₂ d(G)⁻⁵⁰`) is at most `n exp(-c₂ n / 16)`. -/
theorem lemma_3_2G_explicit {G S : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel S.Adj]
    {c c₂ γ : ℝ} (hty : IsPairTypicalOn G Gs (6 * c) 16 (GoodSet G c))
    (hpair : ∀ S : Finset (Fin n), S.card ≤ 2 → GoodSet G c S) {η : ℝ} (hη : 0 ≤ η)
    (hbadη : ∀ T : Finset (Fin n), GoodSet G c T → T.card ≤ 15 →
      ((univ.filter fun x => ¬ GoodSet G c (insert x T)).card : ℝ) ≤ η)
    (hηδ : 16 * 6 ^ 15 * η + 32 * 4 ^ 15 * η ≤ density Gs ^ 4 * n / 16)
    (h16 : 16 ≤ density Gs ^ 4 * n)
    (hds : |density Gs - γ * density G ^ 3| ≤ 3 * c * (γ * density G ^ 3)) (hγ : 1 / 4 < γ)
    (hc : c ≤ 1 / 200) (hSG : S ≤ Gs) (hS : IsBounded S c₂) {Φ : Finset (Fin n) → ℤ}
    (hbd : ∀ u v : Fin n, u ≠ v → bd2 Φ {u, v} = if S.Adj u v then 1 else 0)
    (hpos : IsMultiBounded (bd2 (Octa.posPart Φ)) (100 * c₂)) {sg : Fin t → ℤ}
    (hL : IsSignedListing Φ tri sg) (hP : IsPairing tri sg S pr)
    (hc₂ : c₂ ≤ density G ^ 54 / 10 ^ 18) (hc₂pos : 0 < c₂) (hc₂n : 1 ≤ c₂ * n) :
    pProb (unifP (t + r) (Cfg n))
        (fun ω => ¬ Succeeds Gs (QG G c tri pr) tri pr Φ sg S (10 ^ 20 * c₂ / density G ^ 50) ω) ≤
      n * Real.exp (-(c₂ * n / 16)) := by
  classical
  have hd0' : 0 ≤ density G := dens_nonneg G
  have hd1 : density G ≤ 1 := dens_le_one G
  have hδ1 : density Gs ≤ 1 := dens_le_one Gs
  have hn0 : (0 : ℝ) < n := by
    rcases (Nat.cast_nonneg n : (0 : ℝ) ≤ n).lt_or_eq with h | h
    · exact h
    · rw [← h] at hc₂n; norm_num at hc₂n
  have hd54 : 0 < density G ^ 54 := by
    have := lt_of_lt_of_le hc₂pos hc₂
    rwa [div_pos_iff_of_pos_right (by norm_num)] at this
  have hd0 : 0 < density G := by
    rcases hd0'.lt_or_eq with h | h
    · exact h
    · rw [← h] at hd54; norm_num at hd54
  have hδd : 6 / 25 * density G ^ 3 ≤ density Gs := by
    have h1 := (abs_le.1 hds).1
    have h3 : 0 ≤ density G ^ 3 := by positivity
    have h2 : 0 ≤ (γ - 1 / 4) * density G ^ 3 * (1 - 3 * c) :=
      mul_nonneg (mul_nonneg (by linarith) h3) (by linarith)
    have h4 : 0 ≤ density G ^ 3 * (1 / 200 - c) := mul_nonneg h3 (by linarith)
    nlinarith
  have hδ0 : 0 < density Gs := lt_of_lt_of_le (by positivity) hδd
  have hc₂e := arith_c₂_le hd0' hδd hc₂
  obtain ⟨hK1, hK2, hδ4n⟩ := arith_avail hδ0 hδ1 hn0 hc₂e hc₂n
  -- the listing degrees
  have hℓ0 : 0 < 100 * c₂ := by positivity
  have hℓ : ∀ v, (listDeg tri v : ℝ) ≤ 100 * c₂ * n := fun v => (listDeg_lt hL hbd hpos v).le
  have ht : (t : ℝ) ≤ 100 * c₂ * n ^ 2 / 3 := by
    have h := three_mul_card_eq hL.inj
    have h' : ((3 * t : ℕ) : ℝ) ≤ ∑ _v : Fin n, 100 * c₂ * n := by
      rw [h]; push_cast; exact sum_le_sum fun v _ => hℓ v
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h'
    push_cast at h'
    linarith
  have hr : (r : ℝ) ≤ 100 * c₂ * n ^ 2 := by
    have h := Fintype.card_le_of_injective _ hP.injn
    simp only [Fintype.card_fin, Fintype.card_prod] at h
    have : (r : ℝ) ≤ t * 3 := by exact_mod_cast h
    linarith
  have hε : 6 * c ≤ 1 / 32 := by linarith
  have hηδ5 : 16 * 5 ^ 15 * η ≤ density Gs ^ 4 * n / 16 := by
    have : (16 : ℝ) * 5 ^ 15 * η ≤ 16 * 6 ^ 15 * η + 32 * 4 ^ 15 * η := by
      have h1 : (16 : ℝ) * 5 ^ 15 * η ≤ 16 * 6 ^ 15 * η := by gcongr; norm_num
      have h2 : (0 : ℝ) ≤ 32 * 4 ^ 15 * η := by positivity
      linarith
    linarith
  have hKdeg : ∀ s : St n t,
      GoodSt (80 * (100 * c₂) / density Gs ^ 9)
        (2 * (100 * c₂) + 138 * (100 * c₂) / density Gs ^ 9) s →
      ∀ v, (degX (forb tri s) v : ℝ) ≤ 222 * (100 * c₂) / density Gs ^ 9 * n :=
    fun s hg v => (degX_forb_le tri hg hℓ v).trans
      (mul_le_mul_of_nonneg_right (arith_sum hδ0 hδ1 hc₂pos) hn0.le)
  have hK0 : 0 ≤ 222 * (100 * c₂) / density Gs ^ 9 * n := by positivity
  have hav1 : ∀ k : Fin (t + r), (k : ℕ) < t → ∀ (ω : Fin (t + r) → Perm (Cfg n)) (s : St n t),
      run Gs (QG G c tri pr) tri pr k ω = some s →
      GoodSt (80 * (100 * c₂) / density Gs ^ 9)
        (2 * (100 * c₂) + 138 * (100 * c₂) / density Gs ^ 9) s →
      27 / 64 * density Gs ^ 9 * n ^ 3 / 2 < (avail Gs (QG G c tri pr) tri pr k s).card := by
    intro k hk ω s _ hg
    have h := card_avail1G_ge hty hε h16 hpair hη hbadη hηδ tri pr hP.injp hP.injn hL.inj hk s hK0
      (hKdeg s hg)
    have h3 := mul_lt_mul_of_pos_right hK1 (pow_pos hn0 3)
    have : 18 * (222 * (100 * c₂) / density Gs ^ 9 * n * n ^ 2) =
        18 * (222 * (100 * c₂) / density Gs ^ 9) * n ^ 3 := by ring
    linarith
  have hav2 : ∀ k : Fin (t + r), ¬ (k : ℕ) < t → ∀ (ω : Fin (t + r) → Perm (Cfg n))
      (s : St n t), run Gs (QG G c tri pr) tri pr k ω = some s →
      GoodSt (80 * (100 * c₂) / density Gs ^ 9)
        (2 * (100 * c₂) + 138 * (100 * c₂) / density Gs ^ 9) s →
        9 / 16 * density Gs ^ 7 * n ^ 2 / 2 < (avail Gs (QG G c tri pr) tri pr k s).card := by
    intro k hk ω s hs hg
    have h := card_avail2G_ge hty hε h16 hpair hη hbadη hηδ5 tri pr hL.inj hP hk hs hK0
      (hKdeg s hg)
    have h3 := mul_lt_mul_of_pos_right hK2 (pow_pos hn0 2)
    have : 14 * (222 * (100 * c₂) / density Gs ^ 9 * n * n) =
        14 * (222 * (100 * c₂) / density Gs ^ 9) * n ^ 2 := by ring
    linarith
  have hfail := octa_fail_prob_le (Gs := Gs) (D₁ := 27 / 64 * density Gs ^ 9 * n ^ 3)
    (D₂ := 9 / 16 * density Gs ^ 7 * n ^ 2) (M₁ := 40 * (100 * c₂) * n / density Gs ^ 9)
    (M₂ := 29 * (100 * c₂) * n / density Gs ^ 9) (by positivity) (by positivity) (by positivity)
    (by positivity) hL.inj hP.injp hP.injn hℓ hav1 hav2
    (arith_mu₁ hδ0 hδ1 hc₂pos hn0 ht) (arith_mu₂ hδ0 hδ1 hc₂pos hn0 hr)
    (le_of_eq (by ring)) (le_of_eq (by ring)) hℓ0.le
  have hc₃ := arith_c₃ hd0 hd1 hδ0 hδ1 hδd hc₂pos
  calc pProb (unifP (t + r) (Cfg n))
        (fun ω => ¬ Succeeds Gs (QG G c tri pr) tri pr Φ sg S (10 ^ 20 * c₂ / density G ^ 50) ω)
      ≤ pProb (unifP (t + r) (Cfg n)) (fun ω => ¬ Good Gs (QG G c tri pr) tri pr
          (80 * (100 * c₂) / density Gs ^ 9)
          (2 * (100 * c₂) + 138 * (100 * c₂) / density Gs ^ 9) (t + r) ω) :=
        pProb_mono (unifP_isPMF _) fun ω h hg => h (succeeds_of_good hL hP hSG hbd hS hc₃ hg)
    _ ≤ _ := hfail
    _ ≤ n * Real.exp (-(c₂ * n / 16)) := arith_exp hδ0 hδ1 hc₂pos hn0 hc₂n

/-- **Lemma 3.2 of Keevash** (*Counting Steiner triple systems*), "whp" form: for every `a < 1`
there are `β > 0` and `n₀` such that for `n ≥ n₀` and `c₂ ≥ n^{-a}`, the Octahedral Elimination
Algorithm (for any signed listing of `Φ` and any pairing) fails (aborts, or its output `Ψ` violates
one of `∂₂ Ψ = S`, `Ψ = 0` off `K₃(G*)`, `Ψ ∈ {-1, 0, 1}`, `Ψ⁺ = M^o` `c₃`-bounded with
`c₃ = 10²⁰ c₂ d(G)⁻⁵⁰`) with probability at most `exp(-n^β)`. -/
theorem lemma_3_2G {a : ℝ} (ha : a < 1) : ∃ β : ℝ, 0 < β ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (G Gs S : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel Gs.Adj]
      [DecidableRel S.Adj] (Φ : Finset (Fin n) → ℤ) {t r : ℕ} (tri : Fin t → Fin 3 → Fin n)
      (sg : Fin t → ℤ) (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3)) (c c₂ γ η : ℝ),
      IsPairTypicalOn G Gs (6 * c) 16 (GoodSet G c) →
      (∀ S : Finset (Fin n), S.card ≤ 2 → GoodSet G c S) → 0 ≤ η →
      (∀ T : Finset (Fin n), GoodSet G c T → T.card ≤ 15 →
        ((univ.filter fun x => ¬ GoodSet G c (insert x T)).card : ℝ) ≤ η) →
      16 * 6 ^ 15 * η + 32 * 4 ^ 15 * η ≤ density Gs ^ 4 * n / 16 → 16 ≤ density Gs ^ 4 * n →
      |density Gs - γ * density G ^ 3| ≤ 3 * c * (γ * density G ^ 3) → 1 / 4 < γ →
      c ≤ 1 / 200 → S ≤ Gs → IsBounded S c₂ →
      (∀ u v : Fin n, u ≠ v → bd2 Φ {u, v} = if S.Adj u v then 1 else 0) →
      IsMultiBounded (bd2 (Octa.posPart Φ)) (100 * c₂) →
      IsSignedListing Φ tri sg → IsPairing tri sg S pr →
      c₂ ≤ density G ^ 54 / 10 ^ 18 → (n : ℝ) ^ (-a) ≤ c₂ →
      pProb (unifP (t + r) (Cfg n))
          (fun ω => ¬ Succeeds Gs (QG G c tri pr) tri pr Φ sg S
            (10 ^ 20 * c₂ / density G ^ 50) ω) ≤
        Real.exp (-(n : ℝ) ^ β) := by
  set β := (1 - a) / 2 with hβ
  have hβ0 : 0 < β := by rw [hβ]; linarith
  obtain ⟨n₀, hn₀⟩ := CoverStep.eventually_mul_exp_le β hβ0
  refine ⟨β, hβ0, max n₀ 1, fun n hn G Gs S _ _ _ Φ t r tri sg pr c c₂ γ η hty hpair hη hbadη hηδ
    h16 hds hγ hc hSG hS hbd hpos hL hP hc₂ hpow => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnr1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hc₂pos : 0 < c₂ := lt_of_lt_of_le (Real.rpow_pos_of_pos hnr _) hpow
  have h2β : (n : ℝ) ^ (2 * β) = (n : ℝ) ^ (-a) * n := by
    rw [show 2 * β = -a + 1 by rw [hβ]; ring, Real.rpow_add_one hnr.ne']
  have hc₂n : 1 ≤ c₂ * n := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 * β) := Real.one_le_rpow hnr1 (by positivity)
    rw [h2β] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hpow hnr.le)
  have hmain := lemma_3_2G_explicit hty hpair hη hbadη hηδ h16 hds hγ hc hSG hS hbd hpos hL hP hc₂
    hc₂pos hc₂n
  refine hmain.trans (le_trans ?_ (hn₀ n (le_of_max_le_left hn)))
  gcongr
  rw [h2β]
  gcongr

/-- **The Hole step of Strategy 2.2** (deterministic consequence of Lemma 3.2): for every `a < 1`
there is `n₀` such that for `n ≥ n₀`, given the output `Φ` of Lemma 3.1 (supported on 3-sets,
`∂₂ Φ = S`, `∂₂ Φ⁺` `100 c₂`-bounded) for a `c₂`-bounded `S ⊆ G*` with `n^{-a} ≤ c₂`, there are
triangle sets `M^o, M^i ⊆ K₃(G*)` of edge-disjoint triangles with `∂ M^o = S + ∂ M^i` and
`⋃ M^o` `c₃`-bounded, `c₃ = 10²⁰ c₂ d(G)⁻⁵⁰`. -/
theorem hole_stepG {a : ℝ} (ha : a < 1) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (G Gs S : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel Gs.Adj]
      [DecidableRel S.Adj] (Φ : Finset (Fin n) → ℤ) (c c₂ γ η : ℝ),
      IsPairTypicalOn G Gs (6 * c) 16 (GoodSet G c) →
      (∀ S : Finset (Fin n), S.card ≤ 2 → GoodSet G c S) → 0 ≤ η →
      (∀ T : Finset (Fin n), GoodSet G c T → T.card ≤ 15 →
        ((univ.filter fun x => ¬ GoodSet G c (insert x T)).card : ℝ) ≤ η) →
      16 * 6 ^ 15 * η + 32 * 4 ^ 15 * η ≤ density Gs ^ 4 * n / 16 → 16 ≤ density Gs ^ 4 * n →
      |density Gs - γ * density G ^ 3| ≤ 3 * c * (γ * density G ^ 3) → 1 / 4 < γ →
      c ≤ 1 / 200 → S ≤ Gs → IsBounded S c₂ →
      (∀ f, f.card ≠ 3 → Φ f = 0) →
      (∀ u v : Fin n, u ≠ v → bd2 Φ {u, v} = if S.Adj u v then 1 else 0) →
      IsMultiBounded (bd2 (Octa.posPart Φ)) (100 * c₂) →
      c₂ ≤ density G ^ 54 / 10 ^ 18 → (n : ℝ) ^ (-a) ≤ c₂ →
      ∃ Mo Mi : Finset (Finset (Fin n)),
        IsHoleOutput Gs S (10 ^ 20 * c₂ / density G ^ 50) Mo Mi := by
  obtain ⟨β, hβ0, n₀, hn₀⟩ := lemma_3_2G ha
  refine ⟨max n₀ 1, fun n hn G Gs S _ _ _ Φ c c₂ γ η hty hpair hη hbadη hηδ h16 hds hγ hc hSG hS
    hΦ3 hbd hpos hc₂ hpow => ?_⟩
  classical
  obtain ⟨t, tri, sg, hL⟩ := exists_listing Φ hΦ3
  obtain ⟨r, pr, hP⟩ := exists_pairing hL hbd
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hprob := hn₀ n (le_of_max_le_left hn) G Gs S Φ tri sg pr c c₂ γ η hty hpair hη hbadη hηδ h16
    hds hγ hc hSG hS hbd hpos hL hP hc₂ hpow
  have hlt : Real.exp (-(n : ℝ) ^ β) < 1 := by
    have h := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < n) β
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  obtain ⟨ω, -, hω⟩ := exists_of_pProb_lt_one (unifP_isPMF _) (hprob.trans_lt hlt)
  exact ⟨_, _, (not_not.1 hω).2.2.2.2⟩

end KeevashRAC.CT
