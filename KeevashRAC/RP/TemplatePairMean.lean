/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.TemplateMean
public import KeevashRAC.RP.TemplateNumeric

/-!
# Keevash, Lemma 2.4: the conditional expectation of `|Y|`

For `S* ⊆ S` with `|S| ≤ 16`, every class mean (conditional expectation given the values
`π(x)`, `x ∈ S`) of `|Y| = |⋂_{x ∈ S*} G*(x) ∩ ⋂_{x ∈ S \ S*} G(x)|` is
`(1 ± ((s + 2r) c + c/10)) X` with `X = d(G)^s (γ d(G)²)^r n`, `s = |S|`, `r = |S*|`,
`γ = n / (m + 1)` (`classMean_pair_near`).  This is the paper's computation
`E|Y| = O(1) + (1 ± |S|c) d^{|S|} n · ((1 ± 2c) d² n)^{|S*|} · (1 + O(1/n)) 2^{-a|S*|}`, with all
the `O(·)` terms made explicit.

Standing assumptions: `2n ≤ m + 1 ≤ 4n` (`m + 1 = 2^a`), `n ≥ 300`, `0 ≤ c ≤ 10⁻⁵`,
`0 < d(G) ≤ 1`, `10¹⁵ ≤ c d(G)^{48} n`, and `G` is `(c, 16)`-typical.
-/

@[expose] public section

namespace Keevash

open Finset Equiv Pseudorandom.Keevash

variable {n m : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [DecidableEq F]
variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
variable (e : Fin m ≃ {v : F // v ≠ 0}) (ι : Fin n ↪ Fin m)

omit [Module (ZMod 2) F] [DecidableEq F] in
/-- From `(c, 16)`-typicality: `|⋂_{x ∈ S} G(x)| = (1 ± s c) d^s n`. -/
lemma commonNbhd_bounds {c : ℝ} {S : Finset (Fin n)} (htyp : GoodSet G c S) :
    (1 - S.card * c) * (density G ^ S.card * n) ≤ (commonNbhd G S).card ∧
      ((commonNbhd G S).card : ℝ) ≤ (1 + S.card * c) * (density G ^ S.card * n) := by
  have h := abs_le.1 htyp
  constructor <;> nlinarith [h.1, h.2]

omit [Module (ZMod 2) F] [DecidableEq F] in
/-- From `(c, 16)`-typicality: `|G(x) ∩ G(y)| = (1 ± 2c) d² n` for `x ≠ y`. -/
lemma codeg_bounds {c : ℝ} (htyp : IsCHTypical G c 2) {x y : Fin n} (hxy : x ≠ y) :
    (1 - 2 * c) * (density G ^ 2 * n) ≤ (commonNbhd G {x, y}).card ∧
      ((commonNbhd G {x, y}).card : ℝ) ≤ (1 + 2 * c) * (density G ^ 2 * n) := by
  have h := commonNbhd_bounds G (S := {x, y}) (htyp {x, y} (by rw [card_pair hxy]))
  rw [card_pair hxy] at h
  push_cast at h
  exact h

omit [Module (ZMod 2) F] [DecidableEq F] in
lemma density_le_one (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : density G ≤ 1 := by
  unfold density
  rcases Nat.eq_zero_or_pos (n.choose 2) with h | h
  · rw [h, Nat.cast_zero, div_zero]; norm_num
  · rw [div_le_one (by exact_mod_cast h)]
    have := G.card_edgeFinset_le_card_choose_two
    rw [Fintype.card_fin] at this
    exact_mod_cast this

/-- `K = g (m - s - r - 1)! / (m - s)! = g / (m - s)^{\underline{r+1}}`. -/
lemma factorial_ratio_eq {g m s r : ℕ} (h : r + 1 ≤ m - s) :
    (g : ℝ) * ((m - (s + (r + 1))).factorial : ℝ) / ((m - s).factorial : ℝ) =
      g / ((m - s).descFactorial (r + 1) : ℝ) := by
  have h1 := Nat.factorial_mul_descFactorial h
  have h2 : m - (s + (r + 1)) = m - s - (r + 1) := by omega
  rw [h2, ← h1]
  have : (0 : ℝ) < ((m - s - (r + 1)).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have : (0 : ℝ) < ((m - s).descFactorial (r + 1) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.2 h
  push_cast
  field_simp

/-- The real-number core of `classMean_pair_near`. -/
theorem pair_mean_core {c ε X P Q I CM K M1 err : ℝ} {s r : ℕ} (hc0 : 0 ≤ c)
    (hc : c ≤ 1 / 100000) (hε0 : 0 ≤ ε) (hεc : 10 ^ 15 * ε ≤ c) (hs : s ≤ 16) (hr : r ≤ 16)
    (hM10 : 0 < M1) (hP0 : 0 < P) (hX : X = P / M1 ^ r) (hXlo : 1 ≤ 4 ^ 16 * ε * X)
    (hlo : K * I ≤ CM) (hhi : CM ≤ K * I + s * r)
    (hKhi : K ≤ (1 + 34 * ε) ^ (r + 1) / M1 ^ r) (hKlo : (1 - 256 * ε) / M1 ^ r ≤ K)
    (hI0 : 0 ≤ I) (hIQ : I ≤ Q) (hQI : Q - err ≤ I) (herr : err ≤ 1024 * ε * P)
    (hQhi : Q ≤ (1 + s * c) * (1 + 2 * c) ^ r * P)
    (hQlo : (1 - s * c) * (1 - 2 * c) ^ r * P ≤ Q) :
    |CM - X| ≤ ((s + 2 * r) * c + c / 10) * X := by
  have hs' : (s : ℝ) ≤ 16 := by exact_mod_cast hs
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr' : (r : ℝ) ≤ 16 := by exact_mod_cast hr
  have hM0 : 0 < M1 ^ r := pow_pos hM10 r
  have hX0 : 0 < X := by rw [hX]; positivity
  have hεs : ε ≤ c / 10 ^ 15 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have hsc : s * c ≤ 1 := by nlinarith
  have hfac_hi := upper_factor_le hc0 hc hε0 hεc hs hr
  have hfac_lo := lower_factor_ge (s := s) (r := r) hc0 (by linarith) hsc
  set A' := (1 - s * c) * (1 - 2 * c) ^ r with hA'
  set F' := (1 + s * c) * (1 + 2 * c) ^ r * (1 + 34 * ε) ^ (r + 1) with hF'
  have hAlo1 : A' ≤ 1 := by
    have h1 : (1 - 2 * c) ^ r ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h2 : 0 ≤ (1 - 2 * c) ^ r := pow_nonneg (by linarith) r
    have h3 : 0 ≤ s * c := by positivity
    calc A' ≤ 1 * (1 - 2 * c) ^ r := by rw [hA']; gcongr; linarith
      _ ≤ 1 := by linarith
  have h256 : 0 ≤ 1 - 256 * ε := by linarith
  have hXc : 0 ≤ X * c := by positivity
  rw [abs_le]
  constructor
  · -- lower bound
    have h1 : (1 - 256 * ε) / M1 ^ r * (Q - err) ≤ CM := by
      calc _ ≤ (1 - 256 * ε) / M1 ^ r * I :=
            mul_le_mul_of_nonneg_left hQI (div_nonneg h256 hM0.le)
        _ ≤ K * I := mul_le_mul_of_nonneg_right hKlo hI0
        _ ≤ CM := hlo
    have hq : P * (A' - 1024 * ε) ≤ Q - err := by
      have : P * (A' - 1024 * ε) = A' * P - 1024 * ε * P := by ring
      rw [this]; linarith
    have h2 : X * ((1 - 256 * ε) * (A' - 1024 * ε)) ≤ (1 - 256 * ε) / M1 ^ r * (Q - err) := by
      have : X * ((1 - 256 * ε) * (A' - 1024 * ε)) =
          (1 - 256 * ε) / M1 ^ r * (P * (A' - 1024 * ε)) := by rw [hX]; ring
      rw [this]; exact mul_le_mul_of_nonneg_left hq (div_nonneg h256 hM0.le)
    have h3 : 1 - (s + 2 * r) * c - c / 20 ≤ (1 - 256 * ε) * (A' - 1024 * ε) := by
      have hp : 256 * ε * A' ≤ 256 * ε := mul_le_of_le_one_right (by positivity) hAlo1
      have : (1 - 256 * ε) * (A' - 1024 * ε) = A' - 1024 * ε - 256 * ε * A' +
          262144 * ε ^ 2 := by ring
      rw [this]
      have : 0 ≤ 262144 * ε ^ 2 := by positivity
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hX0.le
    have : X * (1 - (s + 2 * r) * c - c / 20) = X - (s + 2 * r) * c * X - X * c / 20 := by ring
    linarith
  · -- upper bound
    have hK0 : 0 ≤ K := le_trans (div_nonneg h256 hM0.le) hKlo
    have h1 : CM ≤ (1 + 34 * ε) ^ (r + 1) / M1 ^ r * ((1 + s * c) * (1 + 2 * c) ^ r * P) +
        s * r := by
      calc CM ≤ K * I + s * r := hhi
        _ ≤ (1 + 34 * ε) ^ (r + 1) / M1 ^ r * ((1 + s * c) * (1 + 2 * c) ^ r * P) + s * r := by
          have := mul_le_mul hKhi (hIQ.trans hQhi) hI0 (le_trans hK0 hKhi)
          linarith
    have h2 : (1 + 34 * ε) ^ (r + 1) / M1 ^ r * ((1 + s * c) * (1 + 2 * c) ^ r * P) =
        X * F' := by
      rw [hX, hF']; ring
    have h3 : (s : ℝ) * r ≤ c / 20 * X := by
      have h5 : (s : ℝ) * r ≤ 256 := by
        calc (s : ℝ) * r ≤ 16 * 16 := mul_le_mul hs' hr' hr0 (by norm_num)
          _ = 256 := by norm_num
      have h6 : 256 * 4 ^ 16 * ε ≤ c / 20 := by
        have : (256 : ℝ) * 4 ^ 16 ≤ 10 ^ 15 / 20 := by norm_num
        have h7 : 256 * 4 ^ 16 * ε ≤ 10 ^ 15 / 20 * ε := by gcongr
        linarith
      have h8 := mul_le_mul_of_nonneg_right h6 hX0.le
      have h9 : (256 : ℝ) ≤ 256 * 4 ^ 16 * ε * X := by linarith
      linarith
    have h4 := mul_le_mul_of_nonneg_left hfac_hi hX0.le
    rw [h2] at h1
    have : X * (1 + (s + 2 * r) * c + c / 20) = X + (s + 2 * r) * c * X + X * c / 20 := by ring
    linarith

/-- The parameter bounds on `K = g / (m - s)^{\underline{r+1}}`. -/
theorem K_bounds {n m s r g : ℕ} {ε : ℝ} (hrs : r ≤ s) (hs : s ≤ 16) (hm1 : 2 * n ≤ m + 1)
    (hn : 300 ≤ n) (hεn' : 1 ≤ ε * n) (hg1 : g + s ≤ m) (hg2 : m ≤ g + s + s * r) :
    (g : ℝ) / ((m - s).descFactorial (r + 1) : ℝ) ≤ (1 + 34 * ε) ^ (r + 1) / ((m : ℝ) + 1) ^ r ∧
      (1 - 256 * ε) / ((m : ℝ) + 1) ^ r ≤ (g : ℝ) / ((m - s).descFactorial (r + 1) : ℝ) := by
  have hn' : (300 : ℝ) ≤ n := by exact_mod_cast hn
  have hm1' : (2 : ℝ) * n ≤ m + 1 := by exact_mod_cast hm1
  have hs' : (s : ℝ) ≤ 16 := by exact_mod_cast hs
  have hrs' : (r : ℝ) ≤ s := by exact_mod_cast hrs
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  set A : ℝ := ((m - s : ℕ) : ℝ) with hA
  set B : ℝ := ((m - s - r : ℕ) : ℝ) with hB
  set Dsc : ℝ := (((m - s).descFactorial (r + 1) : ℕ) : ℝ) with hDsc
  have hAeq : A = m - s := by rw [hA, Nat.cast_sub (by omega)]
  have hBeq : B = m - s - r := by rw [hB, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have hBn : (n : ℝ) ≤ B := by rw [hBeq]; linarith
  have hB0 : 0 < B := by linarith
  have hA0 : 0 < A := by rw [hAeq]; linarith
  have hAm : A ≤ m + 1 := by rw [hAeq]; linarith
  have hDlo : B ^ (r + 1) ≤ Dsc := by
    have := Nat.pow_sub_le_descFactorial (m - s) (r + 1)
    rw [show m - s + 1 - (r + 1) = m - s - r by omega] at this
    rw [hB, hDsc]; exact_mod_cast this
  have hDhi : Dsc ≤ A ^ (r + 1) := by
    rw [hA, hDsc]; exact_mod_cast Nat.descFactorial_le_pow (m - s) (r + 1)
  have hD0 : 0 < Dsc := lt_of_lt_of_le (pow_pos hB0 _) hDlo
  have hM10 : (0 : ℝ) < m + 1 := by linarith
  have hgA : (g : ℝ) ≤ A := by
    rw [hAeq]; have : ((g + s : ℕ) : ℝ) ≤ m := by exact_mod_cast hg1
    push_cast at this; linarith
  have hgA' : A - 256 ≤ g := by
    rw [hAeq]; have : (m : ℝ) ≤ ((g + s + s * r : ℕ) : ℝ) := by exact_mod_cast hg2
    push_cast at this
    have : (s : ℝ) * r ≤ 256 := by nlinarith
    linarith
  have hε0 : 0 < ε := by
    by_contra h; push Not at h; nlinarith
  constructor
  · have hMB : (m : ℝ) + 1 ≤ B * (1 + 34 * ε) := by
      rw [hBeq] at hBn ⊢
      have h1 : (34 : ℝ) ≤ 34 * (ε * n) := by linarith
      have h2 : 34 * (ε * n) ≤ 34 * (ε * (m - s - r)) := by gcongr
      nlinarith
    rw [div_le_div_iff₀ hD0 (by positivity)]
    calc (g : ℝ) * ((m : ℝ) + 1) ^ r ≤ ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ r := by
          gcongr; linarith
      _ = ((m : ℝ) + 1) ^ (r + 1) := by ring
      _ ≤ (B * (1 + 34 * ε)) ^ (r + 1) := pow_le_pow_left₀ hM10.le hMB _
      _ = (1 + 34 * ε) ^ (r + 1) * B ^ (r + 1) := by rw [mul_pow, mul_comm]
      _ ≤ (1 + 34 * ε) ^ (r + 1) * Dsc := by gcongr
  · have hnA : (n : ℝ) ≤ A := by rw [hAeq]; linarith
    have h256 : 256 / A ≤ 256 * ε := by
      rw [div_le_iff₀ hA0]; nlinarith
    have h256' : 256 / A ≤ 1 := by rw [div_le_one hA0]; linarith
    calc (1 - 256 * ε) / ((m : ℝ) + 1) ^ r ≤ (1 - 256 / A) / A ^ r :=
          div_le_div₀ (by linarith) (by linarith) (by positivity)
            (pow_le_pow_left₀ hA0.le hAm r)
      _ = (A - 256) / A ^ (r + 1) := by rw [pow_succ]; field_simp
      _ ≤ (g : ℝ) / A ^ (r + 1) := by gcongr
      _ ≤ (g : ℝ) / Dsc := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hD0 hDhi

omit [Module (ZMod 2) F] [DecidableEq F] in
/-- `(1 ± s c)(1 ± 2c)^r d^{s+2r} n^{r+1}` bounds on
`Q = Σ_{y ∈ ⋂_S G} ∏_{x ∈ S*} |G(x) ∩ G(y)|`. -/
theorem Q_bounds {c : ℝ} (htyp : IsCHTypical G c 2) (S Ss : Finset (Fin n)) (hSs : Ss ⊆ S)
    (_hs : S.card ≤ 16) (hgood : GoodSet G c S) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 100000) :
    (1 - S.card * c) * (1 - 2 * c) ^ Ss.card *
        (density G ^ (S.card + 2 * Ss.card) * (n : ℝ) ^ (Ss.card + 1)) ≤
      ∑ y ∈ commonNbhd G S, ∏ x ∈ Ss, ((commonNbhd G {x, y}).card : ℝ) ∧
    ∑ y ∈ commonNbhd G S, ∏ x ∈ Ss, ((commonNbhd G {x, y}).card : ℝ) ≤
      (1 + S.card * c) * (1 + 2 * c) ^ Ss.card *
        (density G ^ (S.card + 2 * Ss.card) * (n : ℝ) ^ (Ss.card + 1)) := by
  set d := density G
  obtain ⟨hN1, hN2⟩ := commonNbhd_bounds G hgood
  have hd0 : 0 ≤ d := by
    unfold d density; positivity
  have hprod : ∀ y ∈ commonNbhd G S, ((1 - 2 * c) * (d ^ 2 * n)) ^ Ss.card ≤
      ∏ x ∈ Ss, ((commonNbhd G {x, y}).card : ℝ) ∧
      ∏ x ∈ Ss, ((commonNbhd G {x, y}).card : ℝ) ≤ ((1 + 2 * c) * (d ^ 2 * n)) ^ Ss.card := by
    intro y hy
    have hyS := not_mem_of_mem_commonNbhd G S hy
    have hb : ∀ x ∈ Ss, (1 - 2 * c) * (d ^ 2 * n) ≤ ((commonNbhd G {x, y}).card : ℝ) ∧
        ((commonNbhd G {x, y}).card : ℝ) ≤ (1 + 2 * c) * (d ^ 2 * n) := by
      intro x hx
      exact codeg_bounds G htyp (fun h => hyS (h ▸ hSs hx))
    have hpos : 0 ≤ (1 - 2 * c) * (d ^ 2 * n) := mul_nonneg (by linarith) (by positivity)
    constructor
    · rw [← prod_const]
      exact prod_le_prod₀ (fun _ _ => hpos) fun x hx => (hb x hx).1
    · rw [← prod_const]
      exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun x hx => (hb x hx).2
  have hs0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  constructor
  · calc (1 - S.card * c) * (1 - 2 * c) ^ Ss.card * (d ^ (S.card + 2 * Ss.card) *
          (n : ℝ) ^ (Ss.card + 1)) =
          (1 - S.card * c) * (d ^ S.card * n) * ((1 - 2 * c) * (d ^ 2 * n)) ^ Ss.card := by
          rw [mul_pow, mul_pow, ← pow_mul]; ring
      _ ≤ ((commonNbhd G S).card : ℝ) * ((1 - 2 * c) * (d ^ 2 * n)) ^ Ss.card := by
          gcongr
          have : 0 ≤ 1 - 2 * c := by linarith
          positivity
      _ = ∑ _y ∈ commonNbhd G S, ((1 - 2 * c) * (d ^ 2 * n)) ^ Ss.card := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun y hy => (hprod y hy).1
  · calc _ ≤ ∑ _y ∈ commonNbhd G S, ((1 + 2 * c) * (d ^ 2 * n)) ^ Ss.card :=
          sum_le_sum fun y hy => (hprod y hy).2
      _ = ((commonNbhd G S).card : ℝ) * ((1 + 2 * c) * (d ^ 2 * n)) ^ Ss.card := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (1 + S.card * c) * (d ^ S.card * n) * ((1 + 2 * c) * (d ^ 2 * n)) ^ Ss.card := by
          gcongr
      _ = _ := by rw [mul_pow, mul_pow, ← pow_mul]; ring

/-- **Conditional expectation of `|Y|`.** Every class mean of `|Y|` is
`(1 ± ((s + 2r) c + c/10)) d^s (γ d²)^r n`. -/
theorem classMean_pair_near {c : ℝ} (S Ss : Finset (Fin n)) (hSs : Ss ⊆ S) (hs : S.card ≤ 16)
    (hm1 : 2 * n ≤ m + 1) (hm2 : m + 1 ≤ 4 * n) (hn : 300 ≤ n) (hc0 : 0 ≤ c)
    (hc : c ≤ 1 / 100000) (hd0 : 0 < density G) (hcd : 10 ^ 15 ≤ c * density G ^ 48 * n)
    (htyp : IsCHTypical G c 2) (hgood : GoodSet G c S) (σ : Perm (Fin m)) :
    |classMean (S.map ι)
        (fun σ' => ((pairNbhd G (templateGraph G (piOf e ι σ')) S Ss).card : ℝ)) σ -
        density G ^ S.card * ((n / (m + 1) : ℝ) * density G ^ 2) ^ Ss.card * n| ≤
      ((S.card + 2 * Ss.card) * c + c / 10) *
        (density G ^ S.card * ((n / (m + 1) : ℝ) * density G ^ 2) ^ Ss.card * n) := by
  set d := density G with hd
  set s := S.card with hsdef
  set r := Ss.card with hrdef
  have hrs : r ≤ s := card_le_card hSs
  have hr : r ≤ 16 := hrs.trans hs
  have hd1 : d ≤ 1 := density_le_one G
  have hn' : (300 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hm1' : (2 : ℝ) * n ≤ m + 1 := by exact_mod_cast hm1
  have hm2' : (m : ℝ) + 1 ≤ 4 * n := by exact_mod_cast hm2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  -- the error parameter `ε = 1 / (d^48 n)`
  set ε : ℝ := 1 / (d ^ 48 * n) with hε
  have hd48 : 0 < d ^ 48 := pow_pos hd0 48
  have hε0 : 0 < ε := by positivity
  have hεc : 10 ^ 15 * ε ≤ c := by
    rw [hε, mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hεn' : 1 ≤ ε * n := by
    rw [hε, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), one_mul]
    have : d ^ 48 ≤ 1 := pow_le_one₀ hd0.le hd1
    nlinarith
  -- the class mean bounds
  obtain ⟨hlo, hhi⟩ := classMean_card_pairNbhd_bounds G e ι S Ss σ hSs
  have hmsr : r + 1 ≤ m - s := by omega
  rw [factorial_ratio_eq hmsr] at hlo hhi
  obtain ⟨hg1, hg2⟩ := card_goodVals_bounds e ι S Ss σ
  obtain ⟨hKhi, hKlo⟩ := K_bounds hrs hs hm1 hn hεn' hg1 hg2
  obtain ⟨hQlo, hQhi⟩ := Q_bounds G htyp S Ss hSs hs hgood hc0 hc
  set P : ℝ := d ^ (s + 2 * r) * (n : ℝ) ^ (r + 1) with hP
  have hP0 : 0 < P := by positivity
  set N := commonNbhd G S with hN
  have hIQ : ∑ y ∈ N, ((injTup G S Ss y).card : ℝ) ≤
      ∑ y ∈ N, ∏ x ∈ Ss, ((commonNbhd G {x, y}).card : ℝ) := by
    refine sum_le_sum fun y _ => ?_
    exact_mod_cast (card_injTup_bounds G S Ss y).1
  have hQI : ∑ y ∈ N, ∏ x ∈ Ss, ((commonNbhd G {x, y}).card : ℝ) -
      N.card * (512 * (n : ℝ) ^ r / n) ≤ ∑ y ∈ N, ((injTup G S Ss y).card : ℝ) := by
    have hpow : ((r ^ 2 + r * s : ℕ) : ℝ) * (n : ℝ) ^ (r - 1) ≤ 512 * (n : ℝ) ^ r / n := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · rw [h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
          add_zero, Nat.cast_zero]; positivity
      · have h2 : ((r ^ 2 + r * s : ℕ) : ℝ) ≤ 512 := by
          have : r ^ 2 + r * s ≤ 512 := by nlinarith
          exact_mod_cast this
        have h3 : (n : ℝ) ^ r / n = (n : ℝ) ^ (r - 1) := by
          rw [div_eq_iff hn0.ne', ← pow_succ, Nat.sub_add_cancel h0]
        rw [mul_div_assoc, h3]
        gcongr
    have : ∑ y ∈ N, ∏ x ∈ Ss, ((commonNbhd G {x, y}).card : ℝ) ≤
        ∑ y ∈ N, (((injTup G S Ss y).card : ℝ) + 512 * (n : ℝ) ^ r / n) := by
      refine sum_le_sum fun y _ => ?_
      have h := (card_injTup_bounds G S Ss y).2
      have h' : (∏ x ∈ Ss, (commonNbhd G {x, y}).card : ℝ) ≤
          ((injTup G S Ss y).card : ℝ) + ((r ^ 2 + r * s : ℕ) : ℝ) * (n : ℝ) ^ (r - 1) := by
        exact_mod_cast h
      linarith
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at this
    linarith
  have herr : (N.card : ℝ) * (512 * (n : ℝ) ^ r / n) ≤ 1024 * ε * P := by
    obtain ⟨_, hN2⟩ := commonNbhd_bounds G hgood
    have hsc : (s : ℝ) * c ≤ 1 := by
      have : (s : ℝ) ≤ 16 := by exact_mod_cast hs
      nlinarith
    have h1 : (N.card : ℝ) ≤ 2 * (d ^ s * n) := by
      have : 0 ≤ d ^ s * n := by positivity
      nlinarith
    have hd2r : d ^ 48 ≤ d ^ (2 * r) := pow_le_pow_of_le_one hd0.le hd1 (by omega)
    have hεP : ε * P = d ^ (s + 2 * r) * (n : ℝ) ^ r / d ^ 48 := by
      rw [hε, hP]; field_simp; ring
    rw [mul_assoc, hεP]
    have : (N.card : ℝ) * (512 * (n : ℝ) ^ r / n) ≤ 1024 * (d ^ s * (n : ℝ) ^ r) := by
      calc _ ≤ 2 * (d ^ s * n) * (512 * (n : ℝ) ^ r / n) := by gcongr
        _ = 1024 * (d ^ s * (n : ℝ) ^ r) := by field_simp; ring
    refine this.trans ?_
    have h5 : d ^ s * (n : ℝ) ^ r ≤ d ^ (s + 2 * r) * (n : ℝ) ^ r / d ^ 48 := by
      rw [le_div_iff₀ hd48, pow_add]
      have : 0 ≤ d ^ s * (n : ℝ) ^ r := by positivity
      have := mul_le_mul_of_nonneg_left hd2r this
      linarith
    linarith
  -- the target
  have hX : d ^ s * ((n / (m + 1) : ℝ) * d ^ 2) ^ r * n = P / ((m : ℝ) + 1) ^ r := by
    rw [hP, mul_pow, div_pow, ← pow_mul]; ring
  rw [hX]
  set M1 : ℝ := (m : ℝ) + 1 with hM1
  have hM10 : 0 < M1 := by linarith
  have hXlo : 1 ≤ 4 ^ 16 * ε * (P / M1 ^ r) := by
    have hγ : (1 : ℝ) / 4 ≤ n / M1 := by rw [div_le_div_iff₀ (by norm_num) hM10]; linarith
    have h1 : P / M1 ^ r = d ^ (s + 2 * r) * (n / M1) ^ r * n := by
      rw [hP, div_pow]; ring
    have h2 : d ^ 48 ≤ d ^ (s + 2 * r) := pow_le_pow_of_le_one hd0.le hd1 (by omega)
    have h3 : ((1 : ℝ) / 4) ^ 16 ≤ (n / M1) ^ r := by
      calc ((1 : ℝ) / 4) ^ 16 ≤ ((1 : ℝ) / 4) ^ r := pow_le_pow_of_le_one (by norm_num)
            (by norm_num) hr
        _ ≤ (n / M1) ^ r := pow_le_pow_left₀ (by norm_num) hγ r
    have h4 : d ^ 48 * ((1 : ℝ) / 4) ^ 16 * n ≤ P / M1 ^ r := by
      rw [h1]; gcongr
    have h5 : 4 ^ 16 * ε * (d ^ 48 * ((1 : ℝ) / 4) ^ 16 * n) = 1 := by
      rw [hε]; field_simp
    have h6 : 0 ≤ 4 ^ 16 * ε := by positivity
    calc (1 : ℝ) = 4 ^ 16 * ε * (d ^ 48 * ((1 : ℝ) / 4) ^ 16 * n) := h5.symm
      _ ≤ 4 ^ 16 * ε * (P / M1 ^ r) := mul_le_mul_of_nonneg_left h4 h6
  exact pair_mean_core hc0 hc hε0.le hεc hs hr hM10 hP0 rfl hXlo hlo hhi hKhi hKlo
    (sum_nonneg fun _ _ => Nat.cast_nonneg _) hIQ hQI herr hQhi hQlo

end Keevash
