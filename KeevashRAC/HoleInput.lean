/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.HoleMain

/-!
# Lemma 3.1, uniformly in `c₂ ≥ n^{-1/2}`

The existence form of Lemma 3.1 in the project fixes `c₂` before `n₀`; in the assembly `c₂`
depends on `n`. From the "whp" form we get, for all large `n` and every `c₂ ≥ n^{-1/2}`, a
decomposition `S = ∂₂ Φ` with `∂₂ Φ⁺` `100 c₂`-bounded, and we may take `Φ` supported on `3`-sets
(`exists_phi_uniform`).
-/

@[expose] public section

open Finset Pseudorandom

namespace Keevash

namespace Hole

variable {n : ℕ}

/-- Restricting `Φ` to `3`-sets does not change `∂₂ Φ` or `∂₂ Φ⁺`. -/
theorem bd2_restrict3 (Φ : Finset (Fin n) → ℤ) :
    bd2 (fun f => if f.card = 3 then Φ f else 0) = bd2 Φ ∧
    bd2 (posPart fun f => if f.card = 3 then Φ f else 0) = bd2 (posPart Φ) := by
  constructor <;> (funext e; unfold bd2; refine sum_congr rfl fun f hf => ?_)
  · have : f.card = 3 := (mem_powersetCard.1 (mem_filter.1 hf).1).2
    simp [this]
  · have : f.card = 3 := (mem_powersetCard.1 (mem_filter.1 hf).1).2
    simp [posPart, this]

/-- **Lemma 3.1, uniformly in `c₂ ≥ n^{-1/2}`.** -/
theorem exists_phi_uniform : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ c₂ : ℝ,
    (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ c₂ → ∀ S : Finset (Fin n) → ℤ, Tridivisible S → IsBoundedZ S c₂ →
      ∃ Φ : Finset (Fin n) → ℤ, (∀ f, f.card ≠ 3 → Φ f = 0) ∧
        (∀ e : Finset (Fin n), e.card = 2 → bd2 Φ e = S e) ∧
        IsBoundedZ (bd2 (posPart Φ)) (100 * c₂) := by
  obtain ⟨β, hβ, n₁, hn₁⟩ := lemma_3_1_whp (a := 1 / 2) (by norm_num)
  refine ⟨max n₁ 1, fun n hn c₂ hc S hS hb => ?_⟩
  have hn0 : 1 ≤ n := le_of_max_le_right hn
  have : NeZero n := ⟨by omega⟩
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hfail := hn₁ n (le_of_max_le_left hn) c₂ S hc hS hb
  have hlt : failProb S (100 * c₂) < 1 := by
    refine hfail.trans_lt ?_
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (neg_lt_zero.2 (Real.rpow_pos_of_pos hnr β))
  obtain ⟨ω0, h0⟩ := exists_lt_one_of_pE_lt_one hlt
  obtain ⟨ω1, h1⟩ := exists_lt_one_of_pE_lt_one h0
  obtain ⟨ω2, -, h2⟩ := exists_of_pProb_lt_one (CoverStep.unifPerm_isPMF _ n) h1
  obtain ⟨hbd, hpos⟩ := not_not.1 h2
  obtain ⟨e1, e2⟩ := bd2_restrict3 (Phi S ω0 ω1 ω2)
  refine ⟨fun f => if f.card = 3 then Phi S ω0 ω1 ω2 f else 0, fun f hf => if_neg hf, ?_, ?_⟩
  · intro e he; rw [e1]; exact hbd e he
  · rw [e2]; exact hpos

end Hole

end Keevash
