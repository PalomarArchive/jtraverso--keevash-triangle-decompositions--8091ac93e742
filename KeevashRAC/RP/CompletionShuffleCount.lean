/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.CompletionShuffle
public import KeevashRAC.RP.CompletionTail

/-!
# Keevash, §4.1: shuffle counts are extension counts

* `shuffleCount_eq_extCount`: for an injective `π`, the number of shuffles `S_{xt} ⊆ G*` with
  `tᵢ + xᵢ = zᵢ` equals the number `X_{E_z}(G*)` of `L`-embeddings of the linear extension `E_z`
  of `CompletionShuffle.lean` (the copies `(K, ℓ)` of `K_{8,8,8}` of the paper).  Here the linear
  independence of `{x₁, x₂, x₃, t₁, t₂}` corresponds exactly to the injectivity of the embedding.
* `zIndep_of_octahedral`, `baseEmbedded_of_octahedral`: an octahedral triangle `z₁z₂z₃` (for an
  injective nonzero-valued `π`) has linearly independent `z₁, z₂, z₃`, and the base of `E_z` (the
  octahedron) is embedded in `G`.
-/

@[expose] public section

namespace Keevash.Completion

open Finset

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F]

lemma shuffleT_add_eq (t₁ t₂ : F) {x z : Fin 3 → F} (h : ∀ i, shuffleT t₁ t₂ i + x i = z i) :
    x = fun j => z j + shuffleT t₁ t₂ j := by
  funext j
  rw [← h j, add_comm (shuffleT t₁ t₂ j), add_assoc, add_self_eq_zero', add_zero]

open Classical in
/-- **The shuffle count is an extension count.** -/
theorem shuffleCount_eq_extCount [Fintype F] (G : SimpleGraph (Fin n))
    {π : Fin n → F} (hπ : Function.Injective π) (z : Fin 3 → F) :
    shuffleCount (templateGraph G π) π z =
      extCount (templateGraph G π) π shufH (linForm (shufCst z) shufS) := by
  rw [extCount_eq_card G shufH _ _ hπ shufS_fullRank (shuf_tri z), shuffleCount]
  refine card_nbij' (fun p => ![p.2.1, p.2.2])
    (fun y => (fun j => z j + shuffleT (y 0) (y 1) j, (y 0, y 1))) ?_ ?_ ?_ ?_
  · rintro ⟨x, t₁, t₂⟩ hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨hli, hz, hS⟩ := hp
    have hx := shuffleT_add_eq t₁ t₂ hz
    have hL : ∀ v, linForm (shufCst z) shufS v ![t₁, t₂] = shufVal x t₁ t₂ v := by
      intro v; rw [linForm_shuf_eq_shufVal, hx]; rfl
    have hex : ∀ v : shufκ, ∃ a, π a = shufVal x t₁ t₂ v := by
      intro v
      obtain ⟨a, b, ha, -, -⟩ := hS v.1 (v.1 + 1) (by fin_cases v <;> simp_all)
        _ ((mem_shufflePart_iff _ _ _ _ _).2 ⟨v.2, rfl⟩) _
        ((mem_shufflePart_iff _ _ _ _ _).2 ⟨0, rfl⟩)
      exact ⟨a, ha⟩
    choose φ hφ using hex
    refine ⟨φ, fun v w h => ?_, fun a b hab => ?_, fun v => by rw [hφ, hL]⟩
    · have hinj := comb_injective_of_linIndep hli shufWt_injective
      apply hinj
      simp only
      rw [← shufVal_eq_comb, ← shufVal_eq_comb, ← hφ, ← hφ, h]
    · obtain ⟨a', b', ha', hb', hadj⟩ := hS a.1 b.1 hab _
        ((mem_shufflePart_iff _ _ _ _ _).2 ⟨a.2, rfl⟩) _
        ((mem_shufflePart_iff _ _ _ _ _).2 ⟨b.2, rfl⟩)
      have e1 : a' = φ a := hπ (by rw [ha', hφ])
      have e2 : b' = φ b := hπ (by rw [hb', hφ])
      rw [← e1, ← e2]; exact hadj.1
  · intro y hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    obtain ⟨φ, hφi, hφG, hφL⟩ := hy
    set x : Fin 3 → F := fun j => z j + shuffleT (y 0) (y 1) j with hx
    have hval : ∀ v, π (φ v) = shufVal x (y 0) (y 1) v := fun v => by
      rw [hφL, linForm_shuf_eq_shufVal]
    refine ⟨?_, fun i => ?_, ?_⟩
    · refine linIndep_of_comb_injective (W := shufWt) (fun v w h => ?_) shufWt_cover
      have h' : shufVal x (y 0) (y 1) v = shufVal x (y 0) (y 1) w := by
        rw [shufVal_eq_comb, shufVal_eq_comb]; exact h
      rw [← hval, ← hval] at h'
      exact hφi (hπ h')
    · show shuffleT (y 0) (y 1) i + (z i + shuffleT (y 0) (y 1) i) = z i
      rw [add_comm (z i), ← add_assoc, add_self_eq_zero', zero_add]
    · intro i j hij u hu w hw
      obtain ⟨b, rfl⟩ := (mem_shufflePart_iff _ _ _ _ _).1 hu
      obtain ⟨b', rfl⟩ := (mem_shufflePart_iff _ _ _ _ _).1 hw
      refine ⟨φ (i, b), φ (j, b'), hval _, hval _, hφG _ _ hij, ?_⟩
      obtain ⟨c, hac, hbc, hsum⟩ := shuf_tri z (i, b) (j, b') hij
      refine ⟨φ c, hφG _ _ hac, hφG _ _ hbc, ?_⟩
      rw [hφL, hφL, hφL]; exact hsum y
  · rintro ⟨x, t₁, t₂⟩ hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
    have hx := shuffleT_add_eq t₁ t₂ hp.2.1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq, and_true]
    exact hx.symm
  · intro y _
    funext l; fin_cases l <;> rfl

/-- An octahedral triangle has linearly independent `z₁, z₂, z₃` (for a nonzero-valued `π`). -/
theorem zIndep_of_octahedral {G : SimpleGraph (Fin n)} {π : Fin n → F} (hπ0 : ∀ a, π a ≠ 0)
    {z : Fin 3 → F} (hz : IsOctahedral G π z) : ZIndep z := by
  obtain ⟨h012, K, -, hK, -⟩ := hz
  have n0 : z 0 ≠ 0 := by rw [← (hK 0).1]; exact hπ0 _
  have n1 : z 1 ≠ 0 := by rw [← (hK 1).1]; exact hπ0 _
  have n2 : z 2 ≠ 0 := by rw [← (hK 2).1]; exact hπ0 _
  have n12 : z 1 + z 2 ≠ 0 := by
    have := (hK 0).2; simp only [show (0 : Fin 3) + 1 = 1 by decide,
      show (0 : Fin 3) + 2 = 2 by decide] at this
    rw [← this]; exact hπ0 _
  have n02 : z 0 + z 2 ≠ 0 := by
    have := (hK 1).2; simp only [show (1 : Fin 3) + 1 = 2 by decide,
      show (1 : Fin 3) + 2 = 0 by decide] at this
    rw [add_comm, ← this]; exact hπ0 _
  have n01 : z 0 + z 1 ≠ 0 := by
    have := (hK 2).2; simp only [show (2 : Fin 3) + 1 = 0 by decide,
      show (2 : Fin 3) + 2 = 1 by decide] at this
    rw [← this]; exact hπ0 _
  have key : ∀ c0 c1 c2 : ZMod 2, c0 • z 0 + c1 • z 1 + c2 • z 2 = 0 →
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
    intro c0 c1 c2
    obtain rfl | rfl : c0 = 0 ∨ c0 = 1 := by revert c0; decide
    all_goals obtain rfl | rfl : c1 = 0 ∨ c1 = 1 := by revert c1; decide
    all_goals obtain rfl | rfl : c2 = 0 ∨ c2 = 1 := by revert c2; decide
    all_goals simp only [zero_smul, one_smul, add_zero, zero_add]
    all_goals intro h
    all_goals trivial
  intro c hc
  rw [Fin.sum_univ_three] at hc
  obtain ⟨h0, h1, h2⟩ := key _ _ _ hc
  funext j; fin_cases j
  · exact h0
  · exact h1
  · exact h2

set_option maxRecDepth 100000 in
lemma shuf_base_cases : ∀ v : shufκ, shufCoef 0 v = 0 ∧ shufCoef 1 v = 0 →
    v.2 = Pi.single v.1 1 ∨
      (v.2 ≠ Pi.single v.1 1 ∧ v.2 = Pi.single (v.1 + 1) 1 + Pi.single (v.1 + 2) 1) := by
  decide

lemma sum_single_smul (z : Fin 3 → F) (i : Fin 3) :
    ∑ j, (Pi.single i (1 : ZMod 2) : Fin 3 → ZMod 2) j • z j = z i := by
  simp [Pi.single_apply]

/-- The base of `E_z` (the associated octahedron) is embedded in `G` when `z` is octahedral. -/
theorem baseEmbedded_of_octahedral {G : SimpleGraph (Fin n)} {π : Fin n → F} {z : Fin 3 → F}
    (hz : IsOctahedral G π z) : BaseEmbedded G π shufH (shufCst z) (baseSet shufS) := by
  classical
  obtain ⟨-, K, -, hK, hKG⟩ := hz
  refine ⟨fun v => K (v.1, if v.2 = Pi.single v.1 1 then 0 else 1), fun v hv => ?_,
    fun a _ b _ hab => hKG _ _ hab⟩
  rw [mem_baseSet_shufS] at hv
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

end Keevash.Completion
