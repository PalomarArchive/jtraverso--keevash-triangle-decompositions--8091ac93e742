/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.TemplateChoice
public import KeevashRAC.CT.LinExtG
public import KeevashRAC.CT.Lemma41Good
public import KeevashRAC.CT.Lemma42Good
public import KeevashRAC.RP.CompletionShuffleCount

/-!
# Choice of the template for `(c, 2)`-typical graphs

* `template_lemma_2_4G`: Lemma 2.4 on `c`-good sets (from `lemma_2_4_perm_on`), for a uniformly
  random injection: whp `d(G*) = (1 ± 3c) γ d(G)³` and `(G, G*)` is `(6c, 16)`-typical on `c`-good
  sets.
* `exists_good_templateG`: by a union bound with Lemmas 4.1 and 4.2 for good configurations
  (`completion_lemma_4_1G`, `completion_lemma_4_2G`), some injection satisfies all three
  conclusions; Lemma 4.2 in the form `LinExtOKG`.
* `extCountG_shuffle_le`: the good shuffle count is at most `shuffleCount`.
-/

@[expose] public section

namespace KeevashRAC.CT

open Finset Equiv Pseudorandom.Keevash Keevash Keevash.Completion

open Classical in
/-- **Lemma 2.4 on good sets** (typicality of the template), for a uniformly random injection. -/
theorem template_lemma_2_4G : ∃ β : ℝ, 0 < β ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (F : Type*) [Fintype F] [DecidableEq F] [AddCommGroup F] [Module (ZMod 2) F] (a : ℕ),
      Fintype.card F = 2 ^ a → 2 ^ (a - 2) < n → n ≤ 2 ^ (a - 1) →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ),
      c ≤ 1 / 100000 → (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ c * density G ^ 48 → IsCHTypical G c 2 →
      injProb (fun φ : Fin n ↪ {v : F // v ≠ 0} =>
        ¬ (|density (templateGraph G (fun v => (φ v : F))) - (n / 2 ^ a : ℝ) * density G ^ 3| ≤
            3 * c * ((n / 2 ^ a : ℝ) * density G ^ 3) ∧
          IsPairTypicalOn G (templateGraph G (fun v => (φ v : F))) (6 * c) 16 (GoodSet G c))) ≤
        Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ)) := by
  obtain ⟨n₀, hn₀⟩ := lemma_2_4_perm_on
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
  exact hn₀ n hn m hm1 hm2 F e ι G c (GoodSet G c) hc hcn htyp (fun S hS _ => hS)

/-- The number of good shuffles is at most the number of shuffles. -/
theorem extCountG_shuffle_le {n : ℕ} {F : Type*} [Fintype F] [AddCommGroup F]
    [Module (ZMod 2) F] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ) {π : Fin n → F}
    (hπ : Function.Injective π) (z : Fin 3 → F) :
    extCountG G (templateGraph G π) c π shufH (linForm (shufCst z) shufS) (baseSet shufS) ≤
      shuffleCount (templateGraph G π) π z := by
  classical
  rw [shuffleCount_eq_extCount G hπ z]
  exact extCountG_le_extCount _ _ _ _ _ _ _

/-- **A good template exists** (for good configurations). -/
theorem exists_good_templateG : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (F : Type*) [Fintype F] [DecidableEq F] [AddCommGroup F] [Module (ZMod 2) F] (a : ℕ),
      Fintype.card F = 2 ^ a → 2 ^ (a - 2) < n → n ≤ 2 ^ (a - 1) →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c η : ℝ),
      c ≤ 1 / 10 ^ 8 → (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ c * density G ^ 500 →
      density G ≤ 1 → IsCHTypical G c 2 → 0 ≤ η →
      (∀ T : Finset (Fin n), GoodSet G c T → T.card ≤ 15 →
        ((univ.filter fun x => ¬ GoodSet G c (insert x T)).card : ℝ) ≤ η) →
      100 * 1001 * (1000 + 16 * 1001 ^ 15 * η) ≤ c * density G ^ 16 * n →
      ∃ φ : Fin n ↪ {v : F // v ≠ 0},
        (|density (templateGraph G (fun v => (φ v : F))) -
              (n / 2 ^ a : ℝ) * density G ^ 3| ≤
            3 * c * ((n / 2 ^ a : ℝ) * density G ^ 3) ∧
          IsPairTypicalOn G (templateGraph G (fun v => (φ v : F))) (6 * c) 16 (GoodSet G c)) ∧
        LinExtOKG G c (fun v => (φ v : F)) a c ∧
        ∀ z : Fin 3 → F, IsOctahedralG G c (fun v => (φ v : F)) z →
          |(extCountG G (templateGraph G (fun v => (φ v : F))) c (fun v => (φ v : F)) shufH
                (linForm (shufCst z) shufS) (baseSet shufS) : ℝ) -
              density G ^ 180 * ((n : ℝ) / 2 ^ a) ^ 18 * ((2 : ℝ) ^ a) ^ 2| ≤
            200 * c * (density G ^ 180 * ((n : ℝ) / 2 ^ a) ^ 18 * ((2 : ℝ) ^ a) ^ 2) := by
  obtain ⟨-, -, n₁, h24⟩ := template_lemma_2_4G
  obtain ⟨-, -, n₂, h41⟩ := completion_lemma_4_1G
  obtain ⟨-, -, n₃, h42⟩ := completion_lemma_4_2G
  refine ⟨max (max n₁ n₂) (max n₃ 2), fun n hn F _ _ _ _ a hF ha1 ha2 G _ c η hc hcd hd1 hty hη
    hbad hkn => ?_⟩
  classical
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : n₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hd0 : 0 ≤ density G := by
    unfold density; positivity
  have hc0 : 0 ≤ c := by
    have : 0 < (n : ℝ) ^ (-(1 / 8 : ℝ)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
    by_contra h; push Not at h
    have : c * density G ^ 500 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le (pow_nonneg hd0 _)
    linarith
  have hdp : ∀ k ≤ 500, c * density G ^ 500 ≤ c * density G ^ k := fun k hk =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd0 hd1 hk) hc0
  have e24 := h24 n hn1 F a hF ha1 ha2 G c
    (by linarith [show (1 : ℝ) / 10 ^ 8 ≤ 1 / 100000 by norm_num])
    (hcd.trans (hdp 48 (by norm_num))) hty
  have e41 := h41 n hn2 F a hF ha1 ha2 G c hc (hcd.trans (hdp 180 (by norm_num))) η hη hbad hkn
  have e42 := h42 n hn3 F a hF ha1 ha2 G c hc hcd η hη hbad hkn
  have hsum := (Tmpl.injProb_or_le _ _).trans (add_le_add_right ((Tmpl.injProb_or_le _ _).trans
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
  obtain ⟨φ, hφ⟩ := Tmpl.exists_not_of_injProb_lt_one hne (hsum.trans_lt (by
    have := Tmpl.three_exp_lt_one hn4; linarith))
  simp only [not_or] at hφ
  obtain ⟨x1, x2, x3⟩ := hφ
  refine ⟨φ, ?_, ?_, ?_⟩
  · first | exact not_not.1 x1 | exact not_not.1 x2 | exact not_not.1 x3
  · intro k hk g H _ cst S hd hdeg hne1 hne2 hM hrk hg hbase
    unfold mainTerm
    by_contra hbad'
    have hb' : @BaseGood n F (Fin k) G _ c (fun v => (φ v : F)) H
        (fun a b => Classical.propDecidable (H.Adj a b)) cst (baseSet S) := by convert hbase
    first
    | exact x3 ⟨k, hk, g, H, cst, S, hd, hdeg, hne1, hne2, hM, hrk, hg, hb', hbad'⟩
    | exact x2 ⟨k, hk, g, H, cst, S, hd, hdeg, hne1, hne2, hM, hrk, hg, hb', hbad'⟩
    | exact x1 ⟨k, hk, g, H, cst, S, hd, hdeg, hne1, hne2, hM, hrk, hg, hb', hbad'⟩
  · intro z hz
    by_contra hbad'
    first
    | exact x2 ⟨z, hz, hbad'⟩
    | exact x3 ⟨z, hz, hbad'⟩
    | exact x1 ⟨z, hz, hbad'⟩

end KeevashRAC.CT
