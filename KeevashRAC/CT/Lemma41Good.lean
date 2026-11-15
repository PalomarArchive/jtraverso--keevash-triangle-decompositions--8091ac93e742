/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.CompletionLemma41
public import KeevashRAC.CT.Lemma42Good

/-!
# Keevash, Lemma 4.1 for good octahedra

`completion_lemma_4_1G`: with probability at least `1 - exp(-n^{1/2})`, for every triple `z`
that is octahedral through an octahedron with `HG16` vertex set (`IsOctahedralG`), the number of
shuffles at `z` whose `24` vertices form an `HG16` set (`extCountG` of the shuffle extension) is
`(1 ± 200c) d(G)^{180} γ^{18} 2^{2a}`.  As in `completion_lemma_4_2G`, no typicality is assumed,
only the bad-extension bound `η` of `c`-good sets.
-/

@[expose] public section

namespace KeevashRAC.CT

open Finset Equiv Pseudorandom.Keevash Real Keevash Keevash.Completion

variable {n m a : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F]

/-- `z` is octahedral through an octahedron `K` whose vertex set is `HG16`. -/
def IsOctahedralG (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ) (pv : Fin n → F)
    (z : Fin 3 → F) : Prop :=
  z 0 + z 1 + z 2 ≠ 0 ∧ ∃ K : Fin 3 × Fin 2 → Fin n, Function.Injective K ∧
    (∀ j : Fin 3, pv (K (j, 0)) = z j ∧ pv (K (j, 1)) = z (j + 1) + z (j + 2)) ∧
    (∀ p q : Fin 3 × Fin 2, p.1 ≠ q.1 → G.Adj (K p) (K q)) ∧ HG16 G c (univ.image K)

theorem isOctahedral_of_G {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c : ℝ}
    {pv : Fin n → F} {z : Fin 3 → F} (h : IsOctahedralG G c pv z) : IsOctahedral G pv z := by
  obtain ⟨h0, K, h1, h2, h3, -⟩ := h
  exact ⟨h0, K, h1, h2, h3⟩

theorem baseGood_of_octahedralG {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c : ℝ}
    {pv : Fin n → F} {z : Fin 3 → F} (hz : IsOctahedralG G c pv z) :
    BaseGood G c pv shufH (shufCst z) (baseSet shufS) := by
  classical
  obtain ⟨-, K, -, hK, hKG, hgood⟩ := hz
  refine ⟨fun v => K (v.1, if v.2 = Pi.single v.1 1 then 0 else 1), fun v hv => ?_,
    fun a _ b _ hab => hKG _ _ hab, fun v _ => hgood _ (fun x hx => ?_) ?_⟩
  · rw [mem_baseSet_shufS] at hv
    rcases shuf_base_cases v hv with h | ⟨hne, h⟩
    · beta_reduce
      split_ifs
      simp only [shufCst, h]
      rw [sum_single_smul]; exact (hK v.1).1
    · beta_reduce
      split_ifs with h'
      · exact absurd h' hne
      · simp only [shufCst, h, Pi.add_apply, add_smul, sum_add_distrib, sum_single_smul]
        exact (hK v.1).2
  · obtain ⟨u, -, rfl⟩ := mem_image.1 hx
    exact mem_image_of_mem _ (mem_univ _)
  · calc _ ≤ (univ.image K).card := card_le_card (fun x hx => by
          obtain ⟨u, -, rfl⟩ := mem_image.1 hx
          exact mem_image_of_mem _ (mem_univ _))
      _ ≤ (univ : Finset (Fin 3 × Fin 2)).card := card_image_le
      _ ≤ 16 := by simp

/-- The bound of Lemma 4.1 for one triple `z`. -/
theorem perZ_boundG (e : Fin m ≃ {v : F // v ≠ 0}) (ι : Fin n ↪ Fin m)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {c : ℝ} (z : Fin 3 → F)
    (hm : m + 1 = Fintype.card F) (hF : Fintype.card F = 2 ^ a) (h2n : 2 * n ≤ 2 ^ a)
    (h4n : 2 ^ a ≤ 4 * n) (hn : 1 ≤ n) (h78 : (10 : ℝ) ^ 10 ≤ (n : ℝ) ^ (7 / 8 : ℝ))
    (hc : c ≤ 1 / 10 ^ 8) (hcn : (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ c * density G ^ 180)
    {η : ℝ} (hη : 0 ≤ η)
    (hbad : ∀ T : Finset (Fin n), GoodSet G c T → T.card ≤ 15 →
      ((univ.filter fun x => ¬ GoodSet G c (insert x T)).card : ℝ) ≤ η)
    (hkn' : 100 * 1001 * (1000 + 16 * 1001 ^ 15 * η) ≤ c * density G ^ 16 * n) :
    permProb (fun σ => IsOctahedralG G c (piOf e ι σ) z ∧
      ¬ |(extCountG G (templateGraph G (piOf e ι σ)) c (piOf e ι σ) shufH
          (linForm (shufCst z) shufS) (baseSet shufS) : ℝ) - shuffleMain G a| ≤
        200 * c * shuffleMain G a) ≤
      2 * exp (-((n : ℝ) ^ (3 / 4 : ℝ) / (1600 * (24 : ℝ) ^ 2 * 16 ^ 24))) := by
  classical
  by_cases hz : ZIndep z
  swap
  · refine le_trans (permProb_mono fun σ hσ =>
      hz (zIndep_of_octahedral (piOf_ne_zero e ι σ) (isOctahedral_of_G hσ.1))) ?_
    rw [permProb_false]; positivity
  set d := density G with hd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) ^ (-(1 / 8 : ℝ)) := by positivity
  have hd0' : 0 ≤ d := density_nonneg' G
  have hd1 : d ≤ 1 := Keevash.density_le_one G
  have hd0 : 0 < d := by
    rcases hd0'.lt_or_eq with h | h
    · exact h
    · have : c * d ^ 180 = 0 := by rw [← h]; ring
      linarith
  have hd180 : 0 < d ^ 180 := by positivity
  have hc0 : 0 < c := by
    have : 0 < c * d ^ 180 := lt_of_lt_of_le hpos hcn
    exact pos_of_mul_pos_left this hd180.le
  have hc1 : c ≤ 1 / 100 := by linarith [show (1 : ℝ) / 10 ^ 8 ≤ 1 / 100 by norm_num]
  have hEc : (newEdges shufH (baseSet shufS) : ℝ) ^ 2 * c ≤ 1 / 100 := by
    rw [newEdges_shufH]; push_cast; nlinarith
  have h78' := rpow_neg_eighth_mul hn
  have hcd16 : c * d ^ 180 ≤ c * d ^ 16 := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd0.le hd1 (by norm_num)) hc0.le
  have hcge : c * d ^ 180 ≤ c := by
    have : d ^ 180 ≤ 1 := pow_le_one₀ hd0.le hd1
    nlinarith
  have hkn : 100 * (((Fintype.card shufκ) : ℝ) + 1) *
      (((Fintype.card shufκ) : ℝ) + 16 * (((Fintype.card shufκ) : ℝ) + 1) ^ 15 * η) ≤
        c * d ^ 16 * n := by
    rw [card_shufκ]
    push_cast
    calc 100 * ((24 : ℝ) + 1) * (24 + 16 * ((24 : ℝ) + 1) ^ 15 * η)
        ≤ 100 * 1001 * (1000 + 16 * 1001 ^ 15 * η) := by gcongr <;> norm_num
      _ ≤ c * d ^ 16 * n := hkn'
  have hkP : 1000 * (((Fintype.card shufκ) : ℝ) + 1) ^ 2 ≤ c * 2 ^ a := by
    rw [card_shufκ]
    have h2a : (2 : ℝ) * n ≤ 2 ^ a := by exact_mod_cast h2n
    have : (n : ℝ) ^ (7 / 8 : ℝ) ≤ c * n := by
      rw [← h78']; exact mul_le_mul_of_nonneg_right (hcn.trans hcge) hn0.le
    push_cast; nlinarith
  have h := perm_tailG_le' e ι G shufH (shufCst z) shufS hm hF (by omega) hc0 hc1 hd0
    (shuf_distinct hz) shufH_degenerate (by norm_num) shufS_fullRank (shuf_tri z) hEc hη hbad hkn
    hkP
  rw [card_shufκ, card_baseSet_shufS, newEdges_shufH] at h
  have hexp := tail_exp_le (n := n) (m := m) (a := a) (g := 2) (k := 24)
    (k' := 18) (E := 180) (K := 24) (D := 180) (c := c)
    (d := d) (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl hd0 hd1 hn hcn
    (by rw [hm, hF]) h2n h4n
  have hFr : ((Fintype.card F : ℕ) : ℝ) = (2 : ℝ) ^ a := by rw [hF]; push_cast; rfl
  rw [hFr] at h
  refine le_trans (permProb_mono fun σ hσ => ⟨baseGood_of_octahedralG hσ.1, ?_⟩) (h.trans hexp)
  have hlt := not_le.1 hσ.2
  have hT0 : 0 ≤ shuffleMain G a := by unfold shuffleMain; positivity
  have hcT : 0 ≤ c * shuffleMain G a := mul_nonneg hc0.le hT0
  have key : (((180 : ℕ) : ℝ) + 1 / 10) * c * shuffleMain G a <
      |(extCountG G (templateGraph G (piOf e ι σ)) c (piOf e ι σ) shufH
          (linForm (shufCst z) shufS) (baseSet shufS) : ℝ) - shuffleMain G a| := by
    refine lt_of_le_of_lt ?_ hlt
    push_cast; nlinarith
  exact key

open Classical in
/-- **Keevash, Lemma 4.1** (shuffle counts), explicit "whp" form.

For `n ≥ n₀`: let `F` be an `𝔽₂`-vector space with `|F| = 2^a`, `2^{a-2} < n ≤ 2^{a-1}`,
`γ = n / 2^a`, let `G` be a `(c, 16)`-typical graph on `Fin n` with `c ≤ 10⁻⁸` and
`n^{-1/8} ≤ c d(G)^{180}`, and let `π : Fin n ↪ F \ {0}` be a uniformly random injection, with
template graph `G* = templateGraph G π`.  Then with probability at least `1 - exp(-n^{1/2})`, for
every octahedral `z = (z₁, z₂, z₃)` the number of shuffles `S_{xt} ⊆ G*` with `tᵢ + xᵢ = zᵢ`
(`shuffleCount`) is `(1 ± 200c) d(G)^{180} γ^{18} 2^{2a}`. -/
theorem completion_lemma_4_1G : ∃ β : ℝ, 0 < β ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (F : Type*) [Fintype F] [DecidableEq F] [AddCommGroup F] [Module (ZMod 2) F] (a : ℕ),
      Fintype.card F = 2 ^ a → 2 ^ (a - 2) < n → n ≤ 2 ^ (a - 1) →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ),
      c ≤ 1 / 10 ^ 8 → (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ c * density G ^ 180 → ∀ η : ℝ, 0 ≤ η →
      (∀ T : Finset (Fin n), GoodSet G c T → T.card ≤ 15 →
        ((univ.filter fun x => ¬ GoodSet G c (insert x T)).card : ℝ) ≤ η) →
      100 * 1001 * (1000 + 16 * 1001 ^ 15 * η) ≤ c * density G ^ 16 * n →
      injProb (fun φ : Fin n ↪ {v : F // v ≠ 0} =>
        ∃ z : Fin 3 → F, IsOctahedralG G c (fun v => (φ v : F)) z ∧
          ¬ |(extCountG G (templateGraph G (fun v => (φ v : F))) c (fun v => (φ v : F)) shufH
                (linForm (shufCst z) shufS) (baseSet shufS) : ℝ) -
              density G ^ 180 * ((n : ℝ) / 2 ^ a) ^ 18 * ((2 : ℝ) ^ a) ^ 2| ≤
            200 * c * (density G ^ 180 * ((n : ℝ) / 2 ^ a) ^ 18 * ((2 : ℝ) ^ a) ^ 2)) ≤
        Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ)) := by
  set Kc : ℝ := 1600 * (24 : ℝ) ^ 2 * 16 ^ 24 with hKc
  obtain ⟨n₁, hn₁⟩ := eventually_tail_le_pow (C := (64 : ℝ)) (K := Kc) 3 (by norm_num)
    (by positivity)
  obtain ⟨n₂, hn₂⟩ : ∃ n₂ : ℕ, ∀ n : ℕ, n₂ ≤ n → (10 : ℝ) ^ 10 ≤ (n : ℝ) ^ (7 / 8 : ℝ) := by
    have h := Pseudorandom.eventually_const_le_rpow (c := (7 / 8 : ℝ)) (by norm_num) (10 ^ 10)
    obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually h)
    exact ⟨n₂, hn₂⟩
  refine ⟨1 / 2, by norm_num, max (max n₁ n₂) 1,
    fun n hn F _ _ _ _ a hF h1 h2 G _ c hc hcn η hη hbad hkn' => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn2 : n₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn0 : 1 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨m, e, ι, hm, h2n, h4n, hinj⟩ := model_setup F hF h1 h2
  rw [hinj]
  set τ : ℝ := 2 * exp (-((n : ℝ) ^ (3 / 4 : ℝ) / Kc)) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hper := fun z => perZ_boundG e ι G z hm hF h2n h4n hn0 (hn₂ n hn2) hc hcn hη hbad hkn'
  calc permProb _
      ≤ permProb (fun σ => ∃ z ∈ (univ : Finset (Fin 3 → F)),
          IsOctahedralG G c (piOf e ι σ) z ∧
            ¬ |(extCountG G (templateGraph G (piOf e ι σ)) c (piOf e ι σ) shufH
                (linForm (shufCst z) shufS) (baseSet shufS) : ℝ) -
              shuffleMain G a| ≤ 200 * c * shuffleMain G a) := by
        refine permProb_mono fun σ hσ => ?_
        obtain ⟨z, hz⟩ := hσ
        exact ⟨z, mem_univ _, hz⟩
    _ ≤ ∑ z : Fin 3 → F, permProb (fun σ => IsOctahedralG G c (piOf e ι σ) z ∧
            ¬ |(extCountG G (templateGraph G (piOf e ι σ)) c (piOf e ι σ) shufH
                (linForm (shufCst z) shufS) (baseSet shufS) : ℝ) -
              shuffleMain G a| ≤ 200 * c * shuffleMain G a) := permProb_exists_le _ _
    _ ≤ ∑ _z : Fin 3 → F, τ := sum_le_sum fun z _ => hper z
    _ ≤ (4 * n : ℝ) ^ 3 * τ := by
        simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
        push_cast
        have hFn : (Fintype.card F : ℝ) ≤ 4 * n := by
          rw [hF]; push_cast; exact_mod_cast h4n
        have : (Fintype.card F : ℝ) ^ 3 ≤ (4 * n : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hFn _
        exact mul_le_mul_of_nonneg_right this hτ0
    _ ≤ 2 * (1 + 64 * (n : ℝ) ^ 3) * exp (-((n : ℝ) ^ (3 / 4 : ℝ) / Kc)) := by
        rw [hτ]
        have : (0 : ℝ) ≤ exp (-((n : ℝ) ^ (3 / 4 : ℝ) / Kc)) := (exp_pos _).le
        nlinarith [mul_pow (4 : ℝ) n 3]
    _ ≤ exp (-(n : ℝ) ^ (1 / 2 : ℝ)) := hn₁ n hn1

end KeevashRAC.CT
