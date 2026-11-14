/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.Bridge
public import KeevashRAC.LinExt

/-!
# Choice of the template

By a union bound over the uniformly random injection `φ : Fin n ↪ F \ {0}`, the three
"whp" lemmas about the template (Lemma 2.4: typicality and density of `G*`; Lemma 4.1: shuffle
counts; Lemma 4.2: counts of linear extensions, `LinExtOK`) hold simultaneously for some `φ`
(`exists_good_template`).
-/

@[expose] public section

namespace KeevashRAC

open Finset Keevash Keevash.Completion

namespace Tmpl

variable {n : ℕ} {F : Type*} [Fintype F] [DecidableEq F]

theorem injProb_or_le [Zero F] (P Q : (Fin n ↪ {v : F // v ≠ 0}) → Prop) :
    injProb (fun φ => P φ ∨ Q φ) ≤ injProb P + injProb Q := by
  classical
  unfold injProb
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : univ.filter (fun φ => P φ ∨ Q φ) ⊆ univ.filter P ∪ univ.filter Q := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, mem_union] at hx ⊢
    exact hx
  have h := (card_le_card hsub).trans (card_union_le _ _)
  have h' : ((univ.filter (fun φ => P φ ∨ Q φ)).card : ℝ) ≤
      (univ.filter P).card + (univ.filter Q).card := by exact_mod_cast h
  convert h' using 3
  ext x
  simp

theorem exists_not_of_injProb_lt_one [Zero F] (hne : Nonempty (Fin n ↪ {v : F // v ≠ 0}))
    {P : (Fin n ↪ {v : F // v ≠ 0}) → Prop} (h : injProb P < 1) : ∃ φ, ¬ P φ := by
  classical
  by_contra hall
  push Not at hall
  apply (lt_irrefl (1 : ℝ))
  calc (1 : ℝ) = injProb P := by
        unfold injProb
        rw [filter_true_of_mem fun φ _ => hall φ, card_univ]
        have : (0 : ℝ) < Fintype.card (Fin n ↪ {v : F // v ≠ 0}) := by
          exact_mod_cast Fintype.card_pos
        field_simp
    _ < 1 := h

theorem three_exp_lt_one {n : ℕ} (hn : 2 ≤ n) :
    3 * Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ)) < 1 := by
  have h1 : (1.2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : (1.44 : ℝ) ^ (1 / 2 : ℝ) = 1.2 := by
      rw [show (1.44 : ℝ) = 1.2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← this]
    exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have h2 : Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ)) ≤ Real.exp (-1.2) := Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp (-1.2 : ℝ) < 1 / 3 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp (1.2 : ℝ)
    have h4 : (3 : ℝ) < Real.exp 1.2 := by
      have := Real.exp_one_gt_d9
      have h5 : Real.exp 1 ≤ Real.exp 1.2 := Real.exp_le_exp.2 (by norm_num)
      have h6 : Real.exp 1.2 = Real.exp 1 * Real.exp 0.2 := by rw [← Real.exp_add]; norm_num
      have h7 := Real.add_one_le_exp (0.2 : ℝ)
      rw [h6]; nlinarith
    linarith
  linarith

/-- **A good template exists.** -/
theorem exists_good_template : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (F : Type*) [Fintype F] [DecidableEq F] [AddCommGroup F] [Module (ZMod 2) F] (a : ℕ),
      Fintype.card F = 2 ^ a → 2 ^ (a - 2) < n → n ≤ 2 ^ (a - 1) →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ),
      c ≤ 1 / 10 ^ 8 → (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ c * Pseudorandom.Keevash.density G ^ 500 →
      Pseudorandom.Keevash.density G ≤ 1 →
      Pseudorandom.Keevash.IsCHTypical G c 16 →
      ∃ φ : Fin n ↪ {v : F // v ≠ 0},
        (|Pseudorandom.Keevash.density (templateGraph G (fun v => (φ v : F))) -
              (n / 2 ^ a : ℝ) * Pseudorandom.Keevash.density G ^ 3| ≤
            3 * c * ((n / 2 ^ a : ℝ) * Pseudorandom.Keevash.density G ^ 3) ∧
          Pseudorandom.Keevash.IsPairTypical G (templateGraph G (fun v => (φ v : F))) (6 * c) 16) ∧
        LinExtOK G (fun v => (φ v : F)) a c ∧
        ∀ z : Fin 3 → F, IsOctahedral G (fun v => (φ v : F)) z →
          |(shuffleCount (templateGraph G (fun v => (φ v : F))) (fun v => (φ v : F)) z : ℝ) -
              Pseudorandom.Keevash.density G ^ 180 * ((n : ℝ) / 2 ^ a) ^ 18 * ((2 : ℝ) ^ a) ^ 2| ≤
            200 * c * (Pseudorandom.Keevash.density G ^ 180 * ((n : ℝ) / 2 ^ a) ^ 18 *
              ((2 : ℝ) ^ a) ^ 2) := by
  obtain ⟨-, -, n₁, h24⟩ := lemma_2_4
  obtain ⟨-, -, n₂, h41⟩ := lemma_4_1
  obtain ⟨-, -, n₃, h42⟩ := lemma_4_2
  refine ⟨max (max n₁ n₂) (max n₃ 2), fun n hn F _ _ _ _ a hF ha1 ha2 G _ c hc hcd hd1 hty => ?_⟩
  classical
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : n₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hd0 : 0 ≤ Pseudorandom.Keevash.density G := by
    unfold Pseudorandom.Keevash.density; positivity
  have hc0 : 0 ≤ c := by
    have : 0 < (n : ℝ) ^ (-(1 / 8 : ℝ)) := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
    by_contra h; push Not at h
    have : c * Pseudorandom.Keevash.density G ^ 500 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h.le (pow_nonneg hd0 _)
    linarith
  have hdp : ∀ k ≤ 500, c * Pseudorandom.Keevash.density G ^ 500 ≤
      c * Pseudorandom.Keevash.density G ^ k := fun k hk =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd0 hd1 hk) hc0
  have e24 := h24 n hn1 F a hF ha1 ha2 G c (by linarith [show (1 : ℝ) / 10 ^ 8 ≤ 1 / 100000 by norm_num])
    (hcd.trans (hdp 48 (by norm_num))) hty
  have e41 := h41 n hn2 F a hF ha1 ha2 G c hc (hcd.trans (hdp 180 (by norm_num))) hty
  have e42 := h42 n hn3 F a hF ha1 ha2 G c hc hcd hty
  have hsum := (injProb_or_le _ _).trans (add_le_add_right ((injProb_or_le _ _).trans
    (add_le_add e24 e41)) _ |>.trans (add_le_add_left e42 _))
  have hne : Nonempty (Fin n ↪ {v : F // v ≠ 0}) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hF]
    have : n ≤ 2 ^ (a - 1) := ha2
    have h2 : 2 ^ (a - 1) < 2 ^ a := by
      have ha : 1 ≤ a := by
        by_contra h0; push Not at h0
        interval_cases a; simp at ha1; omega
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨φ, hφ⟩ := exists_not_of_injProb_lt_one hne (hsum.trans_lt (by
    have := three_exp_lt_one hn4; linarith))
  simp only [not_or, and_assoc] at hφ
  obtain ⟨x1, x2, x3⟩ := hφ
  refine ⟨φ, ?_, ?_, ?_⟩
  · first | exact not_not.1 x1 | exact not_not.1 x2 | exact not_not.1 x3
  · intro k hk g H cst S hd hdeg hne1 hne2 hM hrk hg hbase
    unfold mainTerm
    by_contra hbad
    first
    | exact x1 ⟨k, hk, g, H, cst, S, hd, hdeg, hne1, hne2, hM, hrk, hg, hbase, hbad⟩
    | exact x2 ⟨k, hk, g, H, cst, S, hd, hdeg, hne1, hne2, hM, hrk, hg, hbase, hbad⟩
    | exact x3 ⟨k, hk, g, H, cst, S, hd, hdeg, hne1, hne2, hM, hrk, hg, hbase, hbad⟩
  · intro z hz
    by_contra hbad
    first
    | exact x1 ⟨z, hz, hbad⟩
    | exact x2 ⟨z, hz, hbad⟩
    | exact x3 ⟨z, hz, hbad⟩

end Tmpl

end KeevashRAC
