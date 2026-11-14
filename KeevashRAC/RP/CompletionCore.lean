/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.CompletionMean

/-!
# Keevash, Lemma 4.2: the tail bound for a single linear extension

Fix a linear extension `E = (L, H)` (forms `L_v(y) = c_v + ∑_{i ∈ S_v} yᵢ`, base `B`), write
`P = |F| = 2^a`, `k = |V(H)|`, `k' = |V(H) \ B|`, `e = |H \ H[B]|` and
`T = d(G)^e (n / 2^a)^{k'} (2^a)^g`.

* `classMean_Ycount_near`: conditionally on the vertices carrying the base values (when they span
  a copy of `H[B]` in `G`), the expectation of `Y` is `(1 ± (e + 1/20) c) T`.  This is the exact
  formula `#nondeg · #ext · (m - k)! / (m - |B|)!` of `sum_class_Ycount` combined with
  `card_degenerate_le` (`#nondeg = (1 - O(k²/P)) P^g`), `card_ext_bounds`
  (`#ext = (1 ± e c ± c/100) d^e n^{k'}`) and `(m - k)!/(m - |B|)! = (1 + O(k²/P)) P^{-k'}`.
* `extCount_eq_card`: under full column rank and the triangle condition, `X_E(G*)` equals the
  number of `y` whose values span a copy of `H` in `G` (`y` is determined by the embedding, and
  every edge of `H` lies in a triangle of `H` whose forms sum to `0`, which is mapped to a template
  triangle).
* `perm_tail_le`: conditional Azuma (`card_tail_le_of_classMean`, i.e. Lemma 2.6 applied on the
  complement of the base positions) gives
  `P(base embedded ∧ |Y - T| > (e + 1/10) c T) ≤ 2 exp(-(c T / 20)² / (2 m b²))` with
  `b = 2 k P^{g-1}`.
-/

@[expose] public section

namespace Keevash.Completion

open Finset Equiv Pseudorandom.Keevash

/-! ### Numerical lemmas -/

lemma mean_factor_bounds {c E α : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 100) (hE0 : 0 ≤ E)
    (hEE : E ≤ E ^ 2) (hEc : E ^ 2 * c ≤ 1 / 100) (hα0 : 0 ≤ α) (hα : α ≤ c / 100) :
    1 - (E + 1 / 20) * c ≤ (1 - α) * (1 - E * c - c / 100) ∧
      Real.exp (E * c) * (1 + c / 100) ≤ 1 + (E + 1 / 20) * c := by
  have hEc1 : E * c ≤ 1 / 100 := by nlinarith
  constructor
  · nlinarith [mul_nonneg hα0 (by nlinarith : (0 : ℝ) ≤ E * c + c / 100)]
  · have h1 := Keevash.exp_le_one_add_add_sq (mul_nonneg hE0 hc0) (by linarith)
    have h2 : (E * c) ^ 2 ≤ c / 100 := by nlinarith
    have h3 : 0 ≤ 1 + c / 100 := by linarith
    calc Real.exp (E * c) * (1 + c / 100) ≤ (1 + E * c + (E * c) ^ 2) * (1 + c / 100) :=
          mul_le_mul_of_nonneg_right h1 h3
      _ ≤ (1 + E * c + c / 100) * (1 + c / 100) := by gcongr
      _ ≤ 1 + (E + 1 / 20) * c := by nlinarith

/-- `(m - k)! / (m - b)! = 1 / (m - b)^{\underline{k - b}}` lies in `[P^{-k'}, (P - k)^{-k'}]`. -/
lemma factorial_ratio_bounds {m k b : ℕ} (hbk : b ≤ k) (hkm : k ≤ m) :
    ((1 : ℝ) / (m + 1)) ^ (k - b) ≤ ((m - k).factorial : ℝ) / (m - b).factorial ∧
      ((m - k).factorial : ℝ) / (m - b).factorial ≤ ((1 : ℝ) / (m + 1 - k)) ^ (k - b) := by
  have hdf := Nat.factorial_mul_descFactorial (n := m - b) (k := k - b) (by omega)
  have hmk : m - b - (k - b) = m - k := by omega
  rw [hmk] at hdf
  have hD0 : 0 < (m - b).descFactorial (k - b) := Nat.descFactorial_pos.2 (by omega)
  have hratio : ((m - k).factorial : ℝ) / (m - b).factorial =
      1 / ((m - b).descFactorial (k - b) : ℝ) := by
    rw [← hdf]; push_cast
    have : ((m - k).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hratio, one_div_pow, one_div_pow]
  have hup := Nat.descFactorial_le_pow (m - b) (k - b)
  have hlo := Nat.pow_sub_le_descFactorial (m - b) (k - b)
  have h1 : m - b + 1 - (k - b) = m + 1 - k := by omega
  rw [h1] at hlo
  have hD : (0 : ℝ) < (m - b).descFactorial (k - b) := by exact_mod_cast hD0
  constructor
  · apply one_div_le_one_div_of_le hD
    have : ((m - b).descFactorial (k - b) : ℝ) ≤ ((m - b : ℕ) : ℝ) ^ (k - b) := by
      exact_mod_cast hup
    refine this.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    have : ((m - b : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m b
    linarith
  · have hpos : (0 : ℝ) < ((m + 1 - k : ℕ) : ℝ) := by
      have : 0 < m + 1 - k := by omega
      exact_mod_cast this
    have hcast : ((m : ℝ) + 1 - k) = ((m + 1 - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast hlo

/-- `(P / (P - k))^{k'} ≤ 1 + c / 100` when `200 k² ≤ c P`. -/
lemma pow_ratio_le {P c : ℝ} {k k' : ℕ} (hk' : k' ≤ k) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hP : 200 * (k : ℝ) ^ 2 ≤ c * P) (hPk : (k : ℝ) < P) :
    (1 / (P - k)) ^ k' ≤ (1 + c / 100) * (1 / P) ^ k' := by
  have hP0 : 0 < P := lt_of_le_of_lt (Nat.cast_nonneg k) hPk
  set z := (k : ℝ) / P with hz
  have hz0 : 0 ≤ z := by positivity
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkk : (k' : ℝ) ≤ k := by exact_mod_cast hk'
  have hzk : (k' : ℝ) * z ≤ c / 200 := by
    rw [hz, ← mul_div_assoc, div_le_div_iff₀ hP0 (by norm_num)]
    nlinarith
  have hz1 : z < 1 := by rw [hz, div_lt_one hP0]; exact hPk
  have heq : (1 / (P - k)) ^ k' = (1 / P) ^ k' * (1 / (1 - z)) ^ k' := by
    rw [← mul_pow]; congr 1
    rw [hz]; field_simp
  rw [heq, mul_comm (1 + c / 100)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [one_div_pow]
  have hb := one_add_mul_le_pow (a := -z) (by linarith) k'
  have hpos : 0 < 1 - (k' : ℝ) * z := by nlinarith
  have hb' : 1 - (k' : ℝ) * z ≤ (1 - z) ^ k' := by
    have : (1 + -z) = 1 - z := by ring
    rw [this] at hb; linarith
  rw [div_le_iff₀ (pow_pos (by linarith) k')]
  calc (1 : ℝ) ≤ (1 + c / 100) * (1 - k' * z) := by nlinarith
    _ ≤ (1 + c / 100) * (1 - z) ^ k' := by gcongr

variable {n m g a : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F]
  [DecidableEq F]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (e : Fin m ≃ {v : F // v ≠ 0}) (ι : Fin n ↪ Fin m)
  (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : SimpleGraph κ) [DecidableRel H.Adj]
  (cst : κ → F) (S : κ → Finset (Fin g))

/-! ### The base positions -/

/-- The base is embedded for `ρ` iff it is for any `ρ'` agreeing with `ρ` on the base positions. -/
lemma baseEmbedded_class {ρ ρ' : Perm (Fin m)}
    (h : ρ' ∈ permClass (basePos e cst (baseSet S)) ρ) :
    BaseEmbedded G (piOf e ι ρ'⁻¹) H cst (baseSet S) ↔
      BaseEmbedded G (piOf e ι ρ⁻¹) H cst (baseSet S) := by
  rw [mem_permClass] at h
  have key : ∀ (σ τ : Perm (Fin m)), (∀ j ∈ basePos e cst (baseSet S), σ j = τ j) →
      BaseEmbedded G (piOf e ι τ⁻¹) H cst (baseSet S) →
        BaseEmbedded G (piOf e ι σ⁻¹) H cst (baseSet S) := by
    rintro σ τ hστ ⟨φ₀, h1, h2⟩
    refine ⟨φ₀, fun v hv => ?_, h2⟩
    obtain ⟨j, hj, hτ⟩ := (piOf_inv_eq_iff e ι τ (φ₀ v) (cst v)).1 (h1 v hv)
    refine (piOf_inv_eq_iff e ι σ (φ₀ v) (cst v)).2 ⟨j, hj, ?_⟩
    rw [hστ j (by simp [basePos, hj]; exact ⟨v, hv, rfl⟩), hτ]
  exact ⟨key ρ ρ' fun j hj => (h j hj).symm, key ρ' ρ h⟩

lemma card_basePos (hdist : DistinctForms cst S) (h0 : ∀ v ∈ baseSet S, cst v ≠ 0) :
    (basePos e cst (baseSet S)).card = (baseSet S).card := by
  have hinj : Set.InjOn cst (baseSet S) := by
    intro u hu v hv huv
    have hu' : S u = ∅ := by simpa [baseSet] using hu
    have hv' : S v = ∅ := by simpa [baseSet] using hv
    exact hdist (Prod.ext huv (show S u = S v by rw [hu', hv']))
  rw [← card_image_of_injOn hinj]
  refine card_bij (fun j _ => (e j : F)) (fun j hj => ?_) (fun j _ j' _ h =>
    e.injective (Subtype.ext h)) (fun x hx => ?_)
  · simpa [basePos] using hj
  · obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
    exact ⟨e.symm ⟨cst v, h0 v hv⟩, by simp [basePos]; exact ⟨v, hv, rfl⟩, by simp⟩

/-! ### The conditional expectation -/

set_option maxHeartbeats 1000000 in
/-- **The conditional expectation of `Y`** is `(1 ± (e + 1/20) c) T`, for every `ρ` for which the
base is embedded. -/
theorem classMean_YcountR_near (R : (κ → Fin n) → Prop) (hm : m + 1 = Fintype.card F) (hFa : Fintype.card F = 2 ^ a)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 100)
    (hdist : DistinctForms cst S)
    (hg : 1 ≤ g)
    (hEc : (newEdges H (baseSet S) : ℝ) ^ 2 * c ≤ 1 / 100)
    (hkP : 1000 * ((Fintype.card κ : ℝ) + 1) ^ 2 ≤ c * 2 ^ a)
    (ρ : Perm (Fin m)) (hbase : ∃ φ₀ : κ → Fin n,
      (∀ v ∈ baseSet S, piOf e ι ρ⁻¹ (φ₀ v) = cst v) ∧
      (1 - newEdges H (baseSet S) * c - c / 100) * (density G ^ newEdges H (baseSet S) *
        (n : ℝ) ^ (Fintype.card κ - (baseSet S).card)) ≤ (extSetR R S φ₀).card ∧
      ((extSetR R S φ₀).card : ℝ) ≤ Real.exp (newEdges H (baseSet S) * c) *
        (density G ^ newEdges H (baseSet S) * (n : ℝ) ^ (Fintype.card κ - (baseSet S).card))) :
    |classMean (basePos e cst (baseSet S)) (fun ρ' => (YcountR e ι R cst S ρ' : ℝ)) ρ -
        density G ^ newEdges H (baseSet S) * ((n : ℝ) / 2 ^ a) ^ (Fintype.card κ -
          (baseSet S).card) * ((2 : ℝ) ^ a) ^ g| ≤
      (newEdges H (baseSet S) + 1 / 20) * c *
        (density G ^ newEdges H (baseSet S) * ((n : ℝ) / 2 ^ a) ^ (Fintype.card κ -
          (baseSet S).card) * ((2 : ℝ) ^ a) ^ g) := by
  classical
  obtain ⟨φ₀, hφ₀, hNlo', hNhi⟩ := hbase
  set B := baseSet S with hB
  set k := Fintype.card κ with hk
  set k' := k - B.card with hk'
  set E := newEdges H B with hE
  set P : ℝ := (2 : ℝ) ^ a with hP
  set d := density G with hd
  have hP0 : 0 < P := by positivity
  have hPF : (Fintype.card F : ℝ) = P := by rw [hFa]; push_cast; rfl
  have hmP : (m : ℝ) + 1 = P := by rw [← hPF]; exact_mod_cast hm
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkP' : (k : ℝ) ^ 2 * 1000 ≤ c * P := by nlinarith
  have hcP : c * P ≤ P / 100 := by nlinarith
  have hkltP : (k : ℝ) + 1 < P := by nlinarith
  have hkm : k ≤ m := by
    have : (k : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hBk : B.card ≤ k := card_le_univ B
  -- base constants
  have h0 : ∀ v ∈ B, cst v ≠ 0 := fun v hv h => piOf_ne_zero e ι ρ⁻¹ (φ₀ v) (by rw [hφ₀ v hv, h])
  -- the exact formula
  have hsum := sum_class_YcountR e ι R cst S ρ φ₀ hφ₀
  have hA := card_basePos e cst S hdist h0
  have hmean : classMean (basePos e cst B) (fun ρ' => (YcountR e ι R cst S ρ' : ℝ)) ρ =
      (nondegSet cst S).card * (extSetR R S φ₀).card *
        (((m - k).factorial : ℝ) / (m - B.card).factorial) := by
    rw [classMean, ← Nat.cast_sum, hsum, Fintype.card_fin, hA]
    push_cast; ring
  rw [hmean]
  -- bounds on the three factors
  set D := ((nondegSet cst S).card : ℝ)
  set N := ((extSetR R S φ₀).card : ℝ)
  set R := ((m - k).factorial : ℝ) / (m - B.card).factorial
  set X := d ^ E * (n : ℝ) ^ k'
  have hX0 : 0 ≤ X := by
    have : 0 ≤ d := by rw [hd]; unfold density; positivity
    positivity
  -- `D`
  have hDtot : (nondegSet cst S).card + (univ.filter (IsDegenerate cst S)).card =
      Fintype.card F ^ g := by
    rw [nondegSet, add_comm, card_filter_add_card_filter_not, card_univ,
      Fintype.card_fun, Fintype.card_fin]
  have hdegc := card_degenerate_le cst S hdist h0
  have hPg' : (Fintype.card F : ℝ) ^ g =
      (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (g - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hPg : (Fintype.card F : ℝ) ^ g = P * (Fintype.card F : ℝ) ^ (g - 1) := by
    rw [hPg', hPF]
  set α : ℝ := ((k : ℝ) + k ^ 2) / P
  have hα0 : 0 ≤ α := by positivity
  have hα : α ≤ c / 100 := by
    rw [div_le_iff₀ hP0]; nlinarith
  have hDlo : (1 - α) * P ^ g ≤ D := by
    have h1 : (D : ℝ) + (univ.filter (IsDegenerate cst S)).card = P ^ g := by
      simp only [D]; rw [← hPF]; exact_mod_cast hDtot
    have h2 : ((univ.filter (IsDegenerate cst S)).card : ℝ) ≤
        ((k : ℝ) + k ^ 2) * (Fintype.card F : ℝ) ^ (g - 1) := by exact_mod_cast hdegc
    have h3 : α * P ^ g = ((k : ℝ) + k ^ 2) * (Fintype.card F : ℝ) ^ (g - 1) := by
      rw [← hPF, hPg', hPF]; simp only [α]; field_simp
    nlinarith
  have hDhi : D ≤ P ^ g := by
    have h1 : (D : ℝ) + (univ.filter (IsDegenerate cst S)).card = P ^ g := by
      simp only [D]; rw [← hPF]; exact_mod_cast hDtot
    have : (0 : ℝ) ≤ (univ.filter (IsDegenerate cst S)).card := Nat.cast_nonneg _
    linarith
  -- `R`
  obtain ⟨hRlo, hRhi⟩ := factorial_ratio_bounds (m := m) hBk hkm
  rw [hmP] at hRlo hRhi
  have hRhi' : R ≤ (1 + c / 100) * (1 / P) ^ k' := by
    exact hRhi.trans (pow_ratio_le (P := P) (c := c) (k := k) (k' := k') (Nat.sub_le _ _) hc0
      (by linarith) (by nlinarith [sq_nonneg (k : ℝ)]) (by linarith))
  -- the target
  have hT : d ^ E * ((n : ℝ) / P) ^ k' * P ^ g = X * P ^ g * (1 / P) ^ k' := by
    rw [div_pow, one_div_pow]; simp only [X]; ring
  rw [hT]
  set T := X * P ^ g * (1 / P) ^ k'
  have hT0 : 0 ≤ T := by positivity
  have hEE : (E : ℝ) ≤ (E : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos E with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ E := by exact_mod_cast h
      nlinarith
  obtain ⟨hf1, hf2⟩ := mean_factor_bounds hc0 hc1 (Nat.cast_nonneg E) hEE hEc hα0 hα
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hR0 : 0 ≤ R := by positivity
  have hlow : (1 - (E + 1 / 20) * c) * T ≤ D * N * R := by
    have hfac0 : 0 ≤ 1 - (E : ℝ) * c - c / 100 := by nlinarith
    have hα1 : 0 ≤ 1 - α := by linarith
    calc (1 - (E + 1 / 20) * c) * T ≤ ((1 - α) * (1 - E * c - c / 100)) * T :=
          mul_le_mul_of_nonneg_right hf1 hT0
      _ = ((1 - α) * P ^ g) * ((1 - E * c - c / 100) * X) * (1 / P) ^ k' := by
          simp only [T]; ring
      _ ≤ D * N * R := by
          gcongr
  have hup : D * N * R ≤ (1 + (E + 1 / 20) * c) * T := by
    calc D * N * R ≤ P ^ g * (Real.exp (E * c) * X) * ((1 + c / 100) * (1 / P) ^ k') := by
          gcongr
      _ = (Real.exp (E * c) * (1 + c / 100)) * T := by simp only [T]; ring
      _ ≤ (1 + (E + 1 / 20) * c) * T := mul_le_mul_of_nonneg_right hf2 hT0
  rw [abs_le]
  constructor <;> nlinarith

/-- If the base is embedded (`φ₀`), the extensions of `φ₀` number
`(1 ± e c ± c/100) d^e n^{k'}` (`card_ext_bounds` with `δ = c / (100 (k + 1))`). -/
theorem extBounds_of_baseEmbedded (hn : 0 < n) {c : ℝ} (htyp : IsCHTypical G c 16) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1 / 100) (hd0 : 0 < density G) (hdist : DistinctForms cst S)
    (hdeg : IsDegenerateExt H (baseSet S) 16)
    (hkn : 100 * ((Fintype.card κ : ℝ) + 1) ^ 2 ≤ c * density G ^ 16 * n)
    (ρ : Perm (Fin m)) (hbase : BaseEmbedded G (piOf e ι ρ⁻¹) H cst (baseSet S)) :
    ∃ φ₀ : κ → Fin n, (∀ v ∈ baseSet S, piOf e ι ρ⁻¹ (φ₀ v) = cst v) ∧
      (1 - newEdges H (baseSet S) * c - c / 100) * (density G ^ newEdges H (baseSet S) *
        (n : ℝ) ^ (Fintype.card κ - (baseSet S).card)) ≤ (extSetR (adjR G H) S φ₀).card ∧
      ((extSetR (adjR G H) S φ₀).card : ℝ) ≤ Real.exp (newEdges H (baseSet S) * c) *
        (density G ^ newEdges H (baseSet S) * (n : ℝ) ^ (Fintype.card κ - (baseSet S).card)) := by
  classical
  obtain ⟨φ₀, hφ₀, hadj⟩ := hbase
  set B := baseSet S with hB
  set k := Fintype.card κ with hk
  set k' := k - B.card with hk'
  set E := newEdges H B with hE
  set d := density G with hd
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hinj : Set.InjOn φ₀ B := by
    intro u hu v hv huv
    have hu' : S u = ∅ := by simpa [hB, baseSet] using hu
    have hv' : S v = ∅ := by simpa [hB, baseSet] using hv
    have : cst u = cst v := by rw [← hφ₀ u hu, ← hφ₀ v hv, huv]
    exact hdist (Prod.ext this (show S u = S v by rw [hu', hv']))
  set δ : ℝ := c / (100 * ((k : ℝ) + 1)) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hkδ : (k : ℝ) ≤ δ * d ^ 16 * n := by
    rw [hδ, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hcδ : 16 * c + δ ≤ 1 := by
    have : δ ≤ c := by
      rw [hδ, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hN := card_ext_bounds G H B φ₀ htyp hc0 hδ0 hd0 hkδ hcδ hinj hadj hdeg hn
  have hext : extSet G H S φ₀ = univ.filter (fun φ : κ → Fin n => (∀ v ∈ B, φ v = φ₀ v) ∧
      Function.Injective φ ∧ ∀ a b, H.Adj a b → G.Adj (φ a) (φ b)) := by
    ext φ; simp only [extSet, extSetR, adjR, mem_filter, mem_univ, true_and, hB]
  rw [← hext] at hN
  obtain ⟨hNlo, hNhi⟩ := hN
  have hk'δ : (k' : ℝ) * δ ≤ c / 100 := by
    have : (k' : ℝ) ≤ k + 1 := by
      have : k' ≤ k := Nat.sub_le _ _
      have : (k' : ℝ) ≤ k := by exact_mod_cast this
      linarith
    have hδk : ((k : ℝ) + 1) * δ = c / 100 := by
      rw [hδ]; field_simp
    calc (k' : ℝ) * δ ≤ ((k : ℝ) + 1) * δ := mul_le_mul_of_nonneg_right this hδ0
      _ = c / 100 := hδk
  have hX0 : 0 ≤ d ^ E * (n : ℝ) ^ k' := by positivity
  refine ⟨φ₀, hφ₀, ?_, hNhi⟩
  refine le_trans ?_ hNlo
  exact mul_le_mul_of_nonneg_right (by linarith) hX0

set_option maxHeartbeats 1000000 in
/-- **The conditional expectation of `Y`** is `(1 ± (e + 1/20) c) T`, for every `ρ` for which the
base is embedded. -/
theorem classMean_Ycount_near (hm : m + 1 = Fintype.card F) (hFa : Fintype.card F = 2 ^ a)
    (hn : 0 < n) {c : ℝ} (htyp : IsCHTypical G c 16) (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 100)
    (hd0 : 0 < density G) (hdist : DistinctForms cst S) (hdeg : IsDegenerateExt H (baseSet S) 16)
    (hg : 1 ≤ g)
    (hEc : (newEdges H (baseSet S) : ℝ) ^ 2 * c ≤ 1 / 100)
    (hkn : 100 * ((Fintype.card κ : ℝ) + 1) ^ 2 ≤ c * density G ^ 16 * n)
    (hkP : 1000 * ((Fintype.card κ : ℝ) + 1) ^ 2 ≤ c * 2 ^ a)
    (ρ : Perm (Fin m)) (hbase : BaseEmbedded G (piOf e ι ρ⁻¹) H cst (baseSet S)) :
    |classMean (basePos e cst (baseSet S)) (fun ρ' => (Ycount e ι G H cst S ρ' : ℝ)) ρ -
        density G ^ newEdges H (baseSet S) * ((n : ℝ) / 2 ^ a) ^ (Fintype.card κ -
          (baseSet S).card) * ((2 : ℝ) ^ a) ^ g| ≤
      (newEdges H (baseSet S) + 1 / 20) * c *
        (density G ^ newEdges H (baseSet S) * ((n : ℝ) / 2 ^ a) ^ (Fintype.card κ -
          (baseSet S).card) * ((2 : ℝ) ^ a) ^ g) := by
  exact classMean_YcountR_near e ι G H cst S (adjR G H) hm hFa hc0 hc1 hdist hg hEc hkP ρ
    (extBounds_of_baseEmbedded e ι G H cst S hn htyp hc0 hc1 hd0 hdist hdeg hkn ρ hbase)

end Keevash.Completion
