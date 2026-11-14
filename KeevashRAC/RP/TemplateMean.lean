/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.TemplateCount

/-!
# Keevash, Lemma 2.4: exact conditional expectations

Fix `S* ⊆ S`, a permutation `σ` and the class of permutations `σ'` agreeing with `σ` on the
positions `ι(S)` (i.e. we condition on the values `π(x)`, `x ∈ S`, as in the paper).  Write
`Y = ⋂_{x ∈ S*} G*(x) ∩ ⋂_{x ∈ S \ S*} G(x)`, `s = |S|`, `r = |S*|`, and
`W₂ = {π u + π x : u ∈ S, x ∈ S*}`.

* At most `s r` vertices `y` have `π y ∈ W₂`; the others (`Y'`) have all their witnesses
  `z_x` outside `S`.
* For `y ∈ ⋂_{x ∈ S} G(x)`, membership `y ∈ Y'` is witnessed by a **unique** tuple
  `(z_x)_{x ∈ S*}` with `z_x ∈ G(x) ∩ G(y)`, and that tuple is injective and avoids `S`
  (`card_filter_pairNbhd_eq_sum`): the paper's "`F_{2^a}`-linear algebra" step.
* For such a tuple, the number of `σ'` in the class realising it is exactly
  `g · (m - s - r - 1)!`, where `g` is the number of admissible values `π y` (`card_class_event`).
* Consequently the class mean of `|Y|` is `K · Σ_y I(y)` up to an additive error `s r`, where
  `K = g (m - s - r - 1)! / (m - s)!` and `I(y)` is the number of injective tuples avoiding `S`
  (`classMean_card_pairNbhd_bounds`), with `m - s - s r ≤ g ≤ m - s` (`card_goodVals_bounds`) and
  `∏_x |G(x) ∩ G(y)| - (r² + r s) n^{r-1} ≤ I(y) ≤ ∏_x |G(x) ∩ G(y)|` (`card_injTup_bounds`).
-/

@[expose] public section

namespace Keevash

open Finset Equiv Pseudorandom.Keevash

variable {n m : ℕ} {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [DecidableEq F]
variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
variable (e : Fin m ≃ {v : F // v ≠ 0}) (ι : Fin n ↪ Fin m) (S Ss : Finset (Fin n))

/-- `W₂ = {π u + π x : u ∈ S, x ∈ S*}`. -/
def W2 (σ : Perm (Fin m)) : Finset F :=
  (S ×ˢ Ss).image (fun p => piOf e ι σ p.1 + piOf e ι σ p.2)

/-- The admissible values for `π y`: outside `π(S)` and outside `W₂`. -/
def goodVals (σ : Perm (Fin m)) : Finset (Fin m) :=
  univ.filter (fun v => (e v : F) ∉ S.image (piOf e ι σ) ∧ (e v : F) ∉ W2 e ι S Ss σ)

/-- The tuples `(z_x)_{x ∈ S*}` with `z_x ∈ G(x) ∩ G(y)`, injective and avoiding `S`. -/
def injTup (y : Fin n) : Finset (Ss → Fin n) :=
  (Fintype.piFinset (fun x : Ss => commonNbhd G {x.1, y})).filter
    (fun z => Function.Injective z ∧ ∀ x, z x ∉ S)

lemma not_mem_of_mem_commonNbhd {y : Fin n} (hy : y ∈ commonNbhd G S) : y ∉ S := by
  intro hyS
  simp only [commonNbhd, mem_filter, mem_univ, true_and] at hy
  exact G.loopless.irrefl y (hy y hyS)

lemma mem_commonNbhd_pair {x y w : Fin n} :
    w ∈ commonNbhd G {x, y} ↔ G.Adj x w ∧ G.Adj y w := by
  simp [commonNbhd]

omit [Module (ZMod 2) F] in
lemma card_W2_le (σ : Perm (Fin m)) : (W2 e ι S Ss σ).card ≤ S.card * Ss.card := by
  rw [W2, ← card_product]; exact card_image_le

/-- **Unique witnesses.** For `y ∈ ⋂_{x ∈ S} G(x)` with `π y ∉ W ⊇ W₂`, `y ∈ Y` iff there is
exactly one tuple of witnesses, and it is injective and avoids `S`. -/
theorem card_filter_pairNbhd_eq_sum (π : Fin n → F) (hπ : Function.Injective π)
    (hSs : Ss ⊆ S) (W : Finset F) (hW : ∀ u ∈ S, ∀ x ∈ Ss, π u + π x ∈ W) :
    ((pairNbhd G (templateGraph G π) S Ss).filter (fun y => π y ∉ W)).card =
      ∑ y ∈ commonNbhd G S, ((injTup G S Ss y).filter
        (fun z => π y ∉ W ∧ ∀ x : Ss, π (z x) = π y + π x)).card := by
  have hset : (pairNbhd G (templateGraph G π) S Ss).filter (fun y => π y ∉ W) =
      (commonNbhd G S).filter (fun y => y ∈ pairNbhd G (templateGraph G π) S Ss ∧ π y ∉ W) := by
    ext y
    simp only [mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨((mem_pairNbhd_template G π hSs y).1 h1).1, h1, h2⟩
    · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  rw [hset, card_filter]
  refine sum_congr rfl fun y hy => ?_
  split_ifs with hY
  · obtain ⟨hY1, hyW⟩ := hY
    have hw := ((mem_pairNbhd_template G π hSs y).1 hY1).2
    choose z0 hz0 using fun x : Ss => hw x.1 x.2
    rw [eq_comm, card_eq_one]
    refine ⟨z0, ?_⟩
    ext z
    simp only [mem_filter, mem_singleton, injTup, Fintype.mem_piFinset, mem_commonNbhd_pair]
    constructor
    · rintro ⟨_, _, hz⟩
      funext x
      exact hπ ((hz x).trans (hz0 x).2.2.symm)
    · intro hz; rw [hz]
      refine ⟨⟨fun x => ⟨(hz0 x).1, (hz0 x).2.1⟩, ?_, ?_⟩, hyW, fun x => (hz0 x).2.2⟩
      · intro x x' hxx'
        have h1 := (hz0 x).2.2
        have h2 := (hz0 x').2.2
        rw [hxx', h2] at h1
        exact Subtype.ext (hπ (add_left_cancel h1).symm)
      · intro x hxS
        apply hyW
        have h1 := (hz0 x).2.2
        have : π y = π (z0 x) + π x := by
          rw [h1, add_assoc, add_self_eq_zero', add_zero]
        rw [this]
        exact hW _ hxS _ x.2
  · rw [eq_comm, card_eq_zero, filter_eq_empty_iff]
    rintro z hz ⟨hyW, hzz⟩
    apply hY
    refine ⟨(mem_pairNbhd_template G π hSs y).2 ⟨hy, fun x hx => ?_⟩, hyW⟩
    simp only [injTup, mem_filter, Fintype.mem_piFinset, mem_commonNbhd_pair] at hz
    exact ⟨z ⟨x, hx⟩, (hz.1 ⟨x, hx⟩).1, (hz.1 ⟨x, hx⟩).2, hzz ⟨x, hx⟩⟩

omit [Module (ZMod 2) F] [DecidableEq F] in
lemma piOf_eq_of_mem_permClass {σ σ' : Perm (Fin m)} (h : σ' ∈ permClass (S.map ι) σ)
    {u : Fin n} (hu : u ∈ S) : piOf e ι σ' u = piOf e ι σ u := by
  rw [mem_permClass] at h
  simp [piOf, h (ι u) (mem_map_of_mem ι hu)]

/-- The target position for `z_x` once `π y = e v` is fixed. -/
noncomputable def tgtPos (σ : Perm (Fin m)) (v : Fin m) (x : Fin n) : Fin m :=
  if h : (e v : F) + piOf e ι σ x ≠ 0 then e.symm ⟨_, h⟩ else v

omit [Module (ZMod 2) F] in
lemma e_tgtPos (σ : Perm (Fin m)) (v : Fin m) (x : Fin n)
    (h : (e v : F) + piOf e ι σ x ≠ 0) :
    (e (tgtPos e ι σ v x) : F) = e v + piOf e ι σ x := by
  simp [tgtPos, h]

/-- **Exact count.** For `y ∈ ⋂_{x ∈ S} G(x)` and an injective tuple `z` avoiding `S`, exactly
`g (m - s - r - 1)!` permutations of the class of `σ` realise `π z_x = π y + π x` for all
`x ∈ S*` with `π y ∉ W₂`. -/
theorem card_class_event (σ : Perm (Fin m)) (hSs : Ss ⊆ S) {y : Fin n}
    (hy : y ∈ commonNbhd G S) {z : Ss → Fin n} (hz : z ∈ injTup G S Ss y) :
    ((permClass (S.map ι) σ).filter (fun σ' => piOf e ι σ' y ∉ W2 e ι S Ss σ ∧
        ∀ x : Ss, piOf e ι σ' (z x) = piOf e ι σ' y + piOf e ι σ' x)).card =
      (goodVals e ι S Ss σ).card * (m - (S.card + (Ss.card + 1))).factorial := by
  set P : Perm (Fin m) → Prop := fun σ' => piOf e ι σ' y ∉ W2 e ι S Ss σ ∧
    ∀ x : Ss, piOf e ι σ' (z x) = piOf e ι σ' y + piOf e ι σ' x with hP
  have hyS := not_mem_of_mem_commonNbhd G S hy
  simp only [injTup, mem_filter, Fintype.mem_piFinset, mem_commonNbhd_pair] at hz
  obtain ⟨hzN, hzinj, hzS⟩ := hz
  rw [card_eq_sum_card_fiberwise (f := fun σ' => σ' (ι y)) (t := univ)
    (fun _ _ => mem_coe.2 (mem_univ _))]
  rw [← sum_filter_add_sum_filter_not univ (· ∈ goodVals e ι S Ss σ)]
  have hbad : ∀ v ∈ univ.filter (· ∉ goodVals e ι S Ss σ),
      (((permClass (S.map ι) σ).filter P).filter (fun σ' => σ' (ι y) = v)).card = 0 := by
    intro v hv
    simp only [mem_filter, mem_univ, true_and, goodVals, not_and_or, not_not] at hv
    rw [card_eq_zero, filter_eq_empty_iff]
    intro σ' hσ' hσ'v
    rw [mem_filter] at hσ'
    obtain ⟨hcl, hPσ'⟩ := hσ'
    rcases hv with hv | hv
    · obtain ⟨u, hu, hue⟩ := mem_image.1 hv
      have h1 : σ' (ι u) = σ (ι u) := (mem_permClass.1 hcl) _ (mem_map_of_mem ι hu)
      have h2 : σ (ι u) = v := by
        apply e.injective; apply Subtype.ext; simpa [piOf] using hue
      have : ι y = ι u := σ'.injective (by rw [hσ'v, h1, h2])
      exact hyS (ι.injective this ▸ hu)
    · apply hPσ'.1
      simpa [piOf, hσ'v] using hv
  rw [sum_eq_zero hbad, add_zero]
  have hgood : ∀ v ∈ univ.filter (· ∈ goodVals e ι S Ss σ),
      (((permClass (S.map ι) σ).filter P).filter (fun σ' => σ' (ι y) = v)).card =
        (m - (S.card + (Ss.card + 1))).factorial := by
    intro v hv
    simp only [mem_filter, mem_univ, true_and, goodVals] at hv
    obtain ⟨hvS, hvW⟩ := hv
    have hne : ∀ x ∈ S, (e v : F) + piOf e ι σ x ≠ 0 := by
      intro x hx h0
      exact hvS (mem_image.2 ⟨x, hx, (char2_eq h0).symm⟩)
    -- the points
    let p0 : S ⊕ Option Ss → Fin n := fun b => match b with
      | .inl u => u.1
      | .inr none => y
      | .inr (some x) => z x
    have hp0 : Function.Injective p0 := by
      rintro (u | _ | x) (u' | _ | x') h <;> simp only [p0] at h
      · exact congrArg _ (Subtype.ext h)
      · exact absurd (h ▸ u.2) hyS
      · exact absurd (h ▸ u.2) (hzS x')
      · exact absurd (h ▸ u'.2) hyS
      · rfl
      · exact absurd h (G.ne_of_adj (hzN x').2)
      · exact absurd (h ▸ u'.2) (hzS x)
      · exact absurd h.symm (G.ne_of_adj (hzN x).2)
      · rw [hzinj h]
    let p : S ⊕ Option Ss ↪ Fin m := ⟨fun b => ι (p0 b), ι.injective.comp hp0⟩
    -- the targets, as values in `F`
    let q0 : S ⊕ Option Ss → F := fun b => match b with
      | .inl u => piOf e ι σ u.1
      | .inr none => (e v : F)
      | .inr (some x) => (e v : F) + piOf e ι σ x.1
    have hq0 : Function.Injective q0 := by
      have hπ := piOf_injective e ι σ
      have hW2 : ∀ u ∈ S, ∀ x ∈ Ss, piOf e ι σ u + piOf e ι σ x ∈ W2 e ι S Ss σ :=
        fun u hu x hx => mem_image.2 ⟨(u, x), mem_product.2 ⟨hu, hx⟩, rfl⟩
      rintro (u | _ | x) (u' | _ | x') h <;> simp only [q0] at h
      · exact congrArg _ (Subtype.ext (hπ h))
      · exact absurd (mem_image.2 ⟨u.1, u.2, h⟩) hvS
      · exfalso; apply hvW
        have : (e v : F) = piOf e ι σ u + piOf e ι σ x' := by
          rw [h, add_assoc, add_self_eq_zero', add_zero]
        rw [this]; exact hW2 _ u.2 _ x'.2
      · exact absurd (mem_image.2 ⟨u'.1, u'.2, h.symm⟩) hvS
      · rfl
      · exfalso; exact piOf_ne_zero e ι σ x' (by simpa using h)
      · exfalso; apply hvW
        have : (e v : F) = piOf e ι σ u' + piOf e ι σ x := by
          rw [← h, add_assoc, add_self_eq_zero', add_zero]
        rw [this]; exact hW2 _ u'.2 _ x.2
      · exfalso; exact piOf_ne_zero e ι σ x (by simpa using h)
      · rw [Subtype.ext (hπ (add_left_cancel h))]
    have hq0ne : ∀ b, q0 b ≠ 0 := by
      rintro (u | _ | x)
      · exact piOf_ne_zero e ι σ u.1
      · exact (e v).2
      · exact hne x.1 (hSs x.2)
    let q : S ⊕ Option Ss ↪ Fin m :=
      ⟨fun b => e.symm ⟨q0 b, hq0ne b⟩, fun b b' h => hq0 (by
        have := congrArg (fun j => (e j : F)) h
        simp only [apply_symm_apply] at this
        exact this)⟩
    have hqval : ∀ b, (e (q b) : F) = q0 b := by
      intro b
      change (e (e.symm ⟨q0 b, hq0ne b⟩) : F) = q0 b
      rw [apply_symm_apply]
    have hset : ((permClass (S.map ι) σ).filter P).filter (fun σ' => σ' (ι y) = v) =
        univ.filter (fun τ : Perm (Fin m) => ∀ b, τ (p b) = q b) := by
      ext σ'
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨hcl, hP1, hP2⟩, hσ'v⟩
        rintro (u | _ | x)
        · apply e.injective; apply Subtype.ext
          rw [hqval]
          exact piOf_eq_of_mem_permClass e ι S hcl u.2
        · apply e.injective; apply Subtype.ext
          rw [hqval]
          change (e (σ' (ι y)) : F) = e v
          rw [hσ'v]
        · apply e.injective; apply Subtype.ext
          rw [hqval]
          change (e (σ' (ι (z x))) : F) = e v + piOf e ι σ x.1
          have := hP2 x
          simp only [piOf] at this
          rw [this, hσ'v, show ((e (σ' (ι x.1))) : F) = piOf e ι σ' x.1 from rfl,
            piOf_eq_of_mem_permClass e ι S hcl (hSs x.2)]
      · intro h
        have hval : ∀ b, (e (σ' (p b)) : F) = q0 b := by
          intro b; rw [h b, hqval]
        have hcl : σ' ∈ permClass (S.map ι) σ := by
          rw [mem_permClass]
          intro a ha
          obtain ⟨u, hu, rfl⟩ := mem_map.1 ha
          have := hval (.inl ⟨u, hu⟩)
          simp only [p, q0, p0, Function.Embedding.coeFn_mk] at this
          exact e.injective (Subtype.ext this)
        have hy' : σ' (ι y) = v := by
          have := hval (.inr none)
          simp only [p, q0, p0, Function.Embedding.coeFn_mk] at this
          exact e.injective (Subtype.ext this)
        refine ⟨⟨hcl, ?_, ?_⟩, hy'⟩
        · simp only [piOf]; rw [hy']; exact hvW
        · intro x
          have := hval (.inr (some x))
          simp only [p, q0, p0, Function.Embedding.coeFn_mk] at this
          rw [show piOf e ι σ' (z x) = (e (σ' (ι (z x))) : F) from rfl, this,
            piOf_eq_of_mem_permClass e ι S hcl (hSs x.2)]
          simp only [piOf]; rw [hy']
    rw [hset, card_perm_prescribed p q]
    simp [Fintype.card_sum, Fintype.card_option]
  rw [sum_congr rfl hgood, sum_const, smul_eq_mul]
  congr 1
  rw [filter_mem_eq_inter, univ_inter]

/-- The vertices of `Y` with `π y ∉ W₂`. -/
def Yprime (σ σ' : Perm (Fin m)) : Finset (Fin n) :=
  (pairNbhd G (templateGraph G (piOf e ι σ')) S Ss).filter
    (fun y => piOf e ι σ' y ∉ W2 e ι S Ss σ)

/-- **Class sum of `|Y'|`.** -/
theorem sum_class_card_Yprime (σ : Perm (Fin m)) (hSs : Ss ⊆ S) :
    ∑ σ' ∈ permClass (S.map ι) σ, (Yprime G e ι S Ss σ σ').card =
      (goodVals e ι S Ss σ).card * (m - (S.card + (Ss.card + 1))).factorial *
        ∑ y ∈ commonNbhd G S, (injTup G S Ss y).card := by
  have h1 : ∀ σ' ∈ permClass (S.map ι) σ, (Yprime G e ι S Ss σ σ').card =
      ∑ y ∈ commonNbhd G S, ∑ z ∈ injTup G S Ss y,
        if (piOf e ι σ' y ∉ W2 e ι S Ss σ ∧
          ∀ x : Ss, piOf e ι σ' (z x) = piOf e ι σ' y + piOf e ι σ' x) then 1 else 0 := by
    intro σ' hσ'
    rw [Yprime, card_filter_pairNbhd_eq_sum G S Ss _ (piOf_injective e ι σ') hSs]
    · simp only [card_filter]
    · intro u hu x hx
      rw [piOf_eq_of_mem_permClass e ι S hσ' hu, piOf_eq_of_mem_permClass e ι S hσ' (hSs hx)]
      exact mem_image.2 ⟨(u, x), mem_product.2 ⟨hu, hx⟩, rfl⟩
  rw [sum_congr rfl h1, sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [sum_comm, card_eq_sum_ones (injTup G S Ss y), mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [← card_filter, card_class_event G e ι S Ss σ hSs hy hz, mul_one]

omit [Module (ZMod 2) F] in
lemma card_Yprime_le (σ σ' : Perm (Fin m)) :
    (Yprime G e ι S Ss σ σ').card ≤ (pairNbhd G (templateGraph G (piOf e ι σ')) S Ss).card :=
  card_filter_le _ _

omit [Module (ZMod 2) F] in
lemma card_pairNbhd_le_Yprime (σ σ' : Perm (Fin m)) :
    (pairNbhd G (templateGraph G (piOf e ι σ')) S Ss).card ≤
      (Yprime G e ι S Ss σ σ').card + S.card * Ss.card := by
  refine (card_le_card_sdiff_add_card (t := Yprime G e ι S Ss σ σ')).trans ?_
  rw [add_comm]
  gcongr
  refine le_trans ?_ (card_W2_le e ι S Ss σ)
  refine card_le_card_of_injOn (piOf e ι σ') (fun y hy => ?_)
    (fun a _ b _ h => piOf_injective e ι σ' h)
  simp only [Yprime, mem_coe, mem_sdiff, mem_filter, not_and, not_not] at hy
  exact hy.2 hy.1

/-- **Class mean of `|Y|`.** With `K = g (m - s - r - 1)! / (m - s)!` and
`I = Σ_{y ∈ ⋂_{x ∈ S} G(x)} I(y)`, the class mean of `|Y|` lies in `[K I, K I + s r]`. -/
theorem classMean_card_pairNbhd_bounds (σ : Perm (Fin m)) (hSs : Ss ⊆ S) :
    (goodVals e ι S Ss σ).card * ((m - (S.card + (Ss.card + 1))).factorial : ℝ) /
        (m - S.card).factorial * ∑ y ∈ commonNbhd G S, ((injTup G S Ss y).card : ℝ) ≤
      classMean (S.map ι)
        (fun σ' => ((pairNbhd G (templateGraph G (piOf e ι σ')) S Ss).card : ℝ)) σ ∧
    classMean (S.map ι)
        (fun σ' => ((pairNbhd G (templateGraph G (piOf e ι σ')) S Ss).card : ℝ)) σ ≤
      (goodVals e ι S Ss σ).card * ((m - (S.card + (Ss.card + 1))).factorial : ℝ) /
        (m - S.card).factorial * ∑ y ∈ commonNbhd G S, ((injTup G S Ss y).card : ℝ) +
          S.card * Ss.card := by
  have hsum := sum_class_card_Yprime G e ι S Ss σ hSs
  have hsumR : ∑ σ' ∈ permClass (S.map ι) σ, ((Yprime G e ι S Ss σ σ').card : ℝ) =
      (goodVals e ι S Ss σ).card * ((m - (S.card + (Ss.card + 1))).factorial : ℝ) *
        ∑ y ∈ commonNbhd G S, ((injTup G S Ss y).card : ℝ) := by
    exact_mod_cast hsum
  have hfac : (0 : ℝ) < (m - S.card).factorial := by exact_mod_cast Nat.factorial_pos _
  have hcard : ((permClass (S.map ι) σ).card : ℝ) = (m - S.card).factorial := by
    rw [card_permClass, card_map, Fintype.card_fin]
  unfold classMean
  rw [card_map, Fintype.card_fin]
  constructor
  · rw [le_div_iff₀ hfac]
    calc _ = ∑ σ' ∈ permClass (S.map ι) σ, ((Yprime G e ι S Ss σ σ').card : ℝ) := by
          rw [hsumR]; field_simp
      _ ≤ _ := sum_le_sum fun σ' _ => by exact_mod_cast card_Yprime_le G e ι S Ss σ σ'
  · rw [div_le_iff₀ hfac]
    have : ∑ σ' ∈ permClass (S.map ι) σ,
        ((pairNbhd G (templateGraph G (piOf e ι σ')) S Ss).card : ℝ) ≤
        ∑ σ' ∈ permClass (S.map ι) σ, (((Yprime G e ι S Ss σ σ').card : ℝ) +
          S.card * Ss.card) :=
      sum_le_sum fun σ' _ => by exact_mod_cast card_pairNbhd_le_Yprime G e ι S Ss σ σ'
    rw [sum_add_distrib, hsumR, sum_const, nsmul_eq_mul, hcard] at this
    calc _ ≤ _ := this
      _ = _ := by field_simp

omit [Module (ZMod 2) F] in
/-- `m - s - s r ≤ g ≤ m - s`. -/
theorem card_goodVals_bounds (σ : Perm (Fin m)) :
    (goodVals e ι S Ss σ).card + S.card ≤ m ∧
      m ≤ (goodVals e ι S Ss σ).card + S.card + S.card * Ss.card := by
  have hπS : (S.map (ι.trans σ.toEmbedding)).card = S.card := card_map _
  have hdisj : Disjoint (goodVals e ι S Ss σ) (S.map (ι.trans σ.toEmbedding)) := by
    rw [disjoint_left]
    intro v hv hv'
    simp only [goodVals, mem_filter, mem_univ, true_and] at hv
    obtain ⟨u, hu, rfl⟩ := mem_map.1 hv'
    exact hv.1 (mem_image.2 ⟨u, hu, rfl⟩)
  constructor
  · have := card_union_of_disjoint hdisj
    have h2 := card_le_univ (goodVals e ι S Ss σ ∪ S.map (ι.trans σ.toEmbedding))
    rw [Fintype.card_fin] at h2
    omega
  · have hsub : (univ : Finset (Fin m)) ⊆ goodVals e ι S Ss σ ∪
        S.map (ι.trans σ.toEmbedding) ∪ univ.filter (fun v => (e v : F) ∈ W2 e ι S Ss σ) := by
      intro v _
      by_cases h1 : (e v : F) ∈ S.image (piOf e ι σ)
      · obtain ⟨u, hu, hue⟩ := mem_image.1 h1
        refine mem_union_left _ (mem_union_right _ (mem_map.2 ⟨u, hu, ?_⟩))
        apply e.injective; apply Subtype.ext; simpa [piOf] using hue
      by_cases h2 : (e v : F) ∈ W2 e ι S Ss σ
      · exact mem_union_right _ (by simp [h2])
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1, h2⟩))
    have hW : (univ.filter (fun v => (e v : F) ∈ W2 e ι S Ss σ)).card ≤ S.card * Ss.card := by
      refine le_trans ?_ (card_W2_le e ι S Ss σ)
      refine card_le_card_of_injOn (fun v => (e v : F)) (fun v hv => ?_)
        (fun a _ b _ h => e.injective (Subtype.ext h))
      simpa using hv
    have h1 := card_le_card hsub
    rw [card_univ, Fintype.card_fin] at h1
    have h2 := card_union_le (goodVals e ι S Ss σ ∪ S.map (ι.trans σ.toEmbedding))
      (univ.filter (fun v => (e v : F) ∈ W2 e ι S Ss σ))
    have h3 := card_union_le (goodVals e ι S Ss σ) (S.map (ι.trans σ.toEmbedding))
    omega

omit [Module (ZMod 2) F] [DecidableEq F] in
/-- Functions with one coordinate determined by the others: at most `n^{r-1}` of them. -/
lemma card_filter_le_pow {T : Finset (Ss → Fin n)} (x : Ss)
    (hT : ∀ z ∈ T, ∀ z' ∈ T, (∀ y, y ≠ x → z y = z' y) → z = z') :
    T.card ≤ n ^ (Ss.card - 1) := by
  classical
  let ρ : (Ss → Fin n) → ({y : Ss // y ≠ x} → Fin n) := fun z y => z y.1
  have h := card_le_card_of_injOn ρ (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))
    (fun z hz z' hz' h => hT z hz z' hz' (fun y hy => congrFun h ⟨y, hy⟩))
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at h
  have : Fintype.card {y : Ss // y ≠ x} = Ss.card - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_unique]
  rwa [this] at h

omit [Module (ZMod 2) F] [DecidableEq F] in
/-- `∏_x |G(x) ∩ G(y)| - (r² + r s) n^{r-1} ≤ I(y) ≤ ∏_x |G(x) ∩ G(y)|`. -/
theorem card_injTup_bounds (y : Fin n) :
    (injTup G S Ss y).card ≤ ∏ x ∈ Ss, (commonNbhd G {x, y}).card ∧
      ∏ x ∈ Ss, (commonNbhd G {x, y}).card ≤
        (injTup G S Ss y).card + (Ss.card ^ 2 + Ss.card * S.card) * n ^ (Ss.card - 1) := by
  classical
  set P := Fintype.piFinset (fun x : Ss => commonNbhd G {x.1, y})
  have hP : P.card = ∏ x ∈ Ss, (commonNbhd G {x, y}).card := by
    rw [Fintype.card_piFinset]
    exact prod_coe_sort Ss (fun x => (commonNbhd G {x, y}).card)
  rw [← hP]
  refine ⟨card_filter_le _ _, ?_⟩
  -- bad tuples: non-injective, or hitting `S`
  set B1 := (univ : Finset (Ss × Ss)).filter (fun p => p.1 ≠ p.2) |>.biUnion
    (fun p => (univ : Finset (Ss → Fin n)).filter (fun z => z p.1 = z p.2))
  set B2 := (univ : Finset Ss) ×ˢ S |>.biUnion
    (fun p => (univ : Finset (Ss → Fin n)).filter (fun z => z p.1 = p.2))
  have hsub : P ⊆ injTup G S Ss y ∪ (B1 ∪ B2) := by
    intro z hz
    by_cases hinj : Function.Injective z
    · by_cases hS : ∀ x, z x ∉ S
      · exact mem_union_left _ (mem_filter.2 ⟨hz, hinj, hS⟩)
      · push Not at hS
        obtain ⟨x, hx⟩ := hS
        refine mem_union_right _ (mem_union_right _ ?_)
        simp only [B2, mem_biUnion, mem_product, mem_univ, true_and, mem_filter]
        exact ⟨(x, z x), hx, rfl⟩
    · refine mem_union_right _ (mem_union_left _ ?_)
      simp only [Function.Injective, not_forall] at hinj
      obtain ⟨a, b, hab, hne⟩ := hinj
      simp only [B1, mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨(a, b), hne, hab⟩
  have hB1 : B1.card ≤ Ss.card ^ 2 * n ^ (Ss.card - 1) := by
    refine card_biUnion_le.trans ?_
    calc _ ≤ ∑ _p ∈ (univ : Finset (Ss × Ss)).filter (fun p => p.1 ≠ p.2),
          n ^ (Ss.card - 1) := by
          refine sum_le_sum fun p hp => ?_
          simp only [mem_filter, mem_univ, true_and] at hp
          refine card_filter_le_pow Ss p.1 (fun z hz z' hz' h => ?_)
          simp only [mem_filter, mem_univ, true_and] at hz hz'
          funext w
          by_cases hw : w = p.1
          · rw [hw, hz, hz', h p.2 (Ne.symm hp)]
          · exact h w hw
      _ ≤ (univ : Finset (Ss × Ss)).card * n ^ (Ss.card - 1) := by
          rw [sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (card_filter_le _ _)
      _ = Ss.card ^ 2 * n ^ (Ss.card - 1) := by
          rw [card_univ, Fintype.card_prod, Fintype.card_coe, sq]
  have hB2 : B2.card ≤ Ss.card * S.card * n ^ (Ss.card - 1) := by
    refine card_biUnion_le.trans ?_
    calc _ ≤ ∑ _p ∈ (univ : Finset Ss) ×ˢ S, n ^ (Ss.card - 1) := by
          refine sum_le_sum fun p _ => ?_
          refine card_filter_le_pow Ss p.1 (fun z hz z' hz' h => ?_)
          simp only [mem_filter, mem_univ, true_and] at hz hz'
          funext w
          by_cases hw : w = p.1
          · rw [hw, hz, hz']
          · exact h w hw
      _ = Ss.card * S.card * n ^ (Ss.card - 1) := by
          rw [sum_const, smul_eq_mul, card_product, card_univ, Fintype.card_coe]
  calc P.card ≤ (injTup G S Ss y ∪ (B1 ∪ B2)).card := card_le_card hsub
    _ ≤ (injTup G S Ss y).card + (B1.card + B2.card) :=
        (card_union_le _ _).trans (by gcongr; exact card_union_le _ _)
    _ ≤ _ := by rw [add_mul]; gcongr

end Keevash
