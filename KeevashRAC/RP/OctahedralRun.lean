/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.RP.OctahedralCore

/-! # Deterministic properties of the random greedy Octahedral Elimination Algorithm

* `run_adapted`, `chosen_adapted`: the state after `k` steps only depends on the first `k`
  random permutations (and the choice at step `k` on the first `k + 1`).
* `run_succ_eq_some_iff`, `exists_step_of_not_aborts`: one step of the algorithm.
* `run_le`: the sets of new edges and the recorded Phase I choices only grow.
* `top_of_run`: after step `m` of Phase I, the state records the top row chosen at step `m`.
* `run_valid`: if the algorithm does not abort, the chosen configurations `Y₁, Y₂` satisfy the
  validity conditions `Valid`, the output `psi` is `psiAbs Φ … Y₁ Y₂`, and the graphs `Γ`, `Γ'`
  of new edges are contained in the final sets `U₁`, `U₂`.
-/

@[expose] public section

namespace Keevash

namespace Octa

open Finset Pseudorandom Equiv

variable {n t r : ℕ} (Gs : SimpleGraph (Fin n)) [DecidableRel Gs.Adj]
  (Q : Fin (t + r) → St n t → Cfg n → Prop) (tri : Fin t → Fin 3 → Fin n)
  (pr : Fin r → (Fin t × Fin 3) × (Fin t × Fin 3))

theorem run_succ_of_lt (k : Fin (t + r)) (ω : Fin (t + r) → Perm (Cfg n)) :
    run Gs Q tri pr ((k : ℕ) + 1) ω = (run Gs Q tri pr k ω).bind fun s =>
      (pick (avail Gs Q tri pr k s) (ω k)).map (nextSt tri pr k s) := by
  rw [run, dif_pos k.2]

theorem run_succ_of_ge {k : ℕ} (hk : t + r ≤ k) (ω : Fin (t + r) → Perm (Cfg n)) :
    run Gs Q tri pr (k + 1) ω = run Gs Q tri pr k ω := by
  rw [run, dif_neg (by omega)]

theorem chosen_eq_pick {k : Fin (t + r)} {ω : Fin (t + r) → Perm (Cfg n)} {s : St n t}
    (h : run Gs Q tri pr k ω = some s) : chosen Gs Q tri pr k ω = pick (avail Gs Q tri pr k s) (ω k) := by
  rw [chosen, h, Option.bind_some]

theorem chosen_mem_avail {k : Fin (t + r)} {ω : Fin (t + r) → Perm (Cfg n)} {s : St n t}
    {y : Cfg n} (h : run Gs Q tri pr k ω = some s) (hy : chosen Gs Q tri pr k ω = some y) :
    y ∈ avail Gs Q tri pr k s := by
  rw [chosen_eq_pick Gs Q tri pr h] at hy
  exact pick_mem hy

/-- One step of the algorithm. -/
theorem run_succ_eq_some_iff (k : Fin (t + r)) (ω : Fin (t + r) → Perm (Cfg n)) (s' : St n t) :
    run Gs Q tri pr ((k : ℕ) + 1) ω = some s' ↔
      ∃ s y, run Gs Q tri pr k ω = some s ∧ chosen Gs Q tri pr k ω = some y ∧
        s' = nextSt tri pr k s y := by
  rw [run_succ_of_lt, chosen]
  constructor
  · intro h
    obtain ⟨s, hs, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h2
    exact ⟨s, y, hs, by rw [hs]; exact hy, rfl⟩
  · rintro ⟨s, y, hs, hy, rfl⟩
    rw [hs] at hy ⊢
    simp only [Option.bind_some] at hy ⊢
    rw [hy]
    rfl

/-- The state after `k` steps depends only on the first `k` coordinates. -/
theorem run_adapted : ∀ k : ℕ, Adapted k (run Gs Q tri pr k)
  | 0 => fun _ _ _ => rfl
  | k + 1 => by
    intro ω ω' h
    by_cases hk : k < t + r
    · rw [run, dif_pos hk, run, dif_pos hk,
        run_adapted k ω ω' (fun i hi => h i (by omega)), h ⟨k, hk⟩ (by simp)]
    · rw [run, dif_neg hk, run, dif_neg hk]
      exact run_adapted k ω ω' (fun i hi => h i (by omega))

theorem chosen_adapted (k : Fin (t + r)) : Adapted ((k : ℕ) + 1) (chosen Gs Q tri pr k) := by
  intro ω ω' h
  rw [chosen, chosen, run_adapted Gs Q tri pr k ω ω' (fun i hi => h i (by omega)), h k (by omega)]

/-- Aborting is permanent. -/
theorem run_none_mono {ω : Fin (t + r) → Perm (Cfg n)} {k : ℕ} (h : run Gs Q tri pr k ω = none) :
    ∀ j, k ≤ j → run Gs Q tri pr j ω = none := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    by_cases hjt : j < t + r
    · have e := run_succ_of_lt Gs Q tri pr ⟨j, hjt⟩ ω
      simp only at e
      rw [e, ih]; rfl
    · rw [run_succ_of_ge Gs Q tri pr (by omega), ih]

theorem exists_run_of_not_aborts {ω : Fin (t + r) → Perm (Cfg n)} (h : ¬ Aborts Gs Q tri pr ω)
    (k : ℕ) (hk : k ≤ t + r) : ∃ s, run Gs Q tri pr k ω = some s := by
  by_contra hc
  push Not at hc
  exact h (run_none_mono Gs Q tri pr (Option.eq_none_iff_forall_ne_some.2 hc) _ hk)

theorem exists_step_of_run {ω : Fin (t + r) → Perm (Cfg n)} {k : Fin (t + r)} {s' : St n t}
    (h : run Gs Q tri pr ((k : ℕ) + 1) ω = some s') :
    ∃ s y, run Gs Q tri pr k ω = some s ∧ chosen Gs Q tri pr k ω = some y ∧
      s' = nextSt tri pr k s y :=
  (run_succ_eq_some_iff Gs Q tri pr k ω s').1 h

/-! ### Available configurations and the next state -/

theorem mem_avail {k : Fin (t + r)} {s : St n t} {y : Cfg n} :
    y ∈ avail Gs Q tri pr k s ↔ (((k : ℕ) < t ∨ y 2 = y 0) ∧ ∃ φ, stepEmb tri pr k s y = some φ ∧
      Function.Injective φ ∧ ∀ e ∈ newEdges φ (fixedAt k), e ∈ Gs.edgeSet ∧ e ∉ forb tri s) ∧
      Q k s y := by
  classical
  simp [avail]

variable {tri pr}

theorem stepEmb_of_lt {k : Fin (t + r)} (hk : (k : ℕ) < t) (s : St n t) (y : Cfg n) :
    stepEmb tri pr k s y = some (emb (tri ⟨k, hk⟩) y) := by
  simp [stepEmb, hk]

theorem stepEmb_castAdd (k : Fin t) (s : St n t) (y : Cfg n) :
    stepEmb (r := r) tri pr (Fin.castAdd r k) s y = some (emb (tri k) y) := by
  simp [stepEmb]

theorem stepEmb_natAdd (i : Fin r) {s : St n t} (y : Cfg n) {w w' : Cfg n}
    (hw : s.top (pr i).1.1 = some w) (hw' : s.top (pr i).2.1 = some w') :
    stepEmb tri pr (Fin.natAdd t i) s y =
      some (emb (base2 (tri (pr i).1.1) (pr i).1.2 (w (pr i).1.2)) (top2 y (w' (pr i).2.2))) := by
  simp [stepEmb, hw, hw']

theorem nextSt_of_lt {k : Fin (t + r)} (hk : (k : ℕ) < t) {s : St n t} {y : Cfg n}
    {φ : Pos → Fin n} (h : stepEmb tri pr k s y = some φ) :
    nextSt tri pr k s y = ⟨s.U₁ ∪ newEdges φ fixed1, s.U₂, Function.update s.top ⟨k, hk⟩ (some y)⟩ := by
  simp [nextSt, h, hk]

theorem nextSt_of_ge {k : Fin (t + r)} (hk : ¬ (k : ℕ) < t) {s : St n t} {y : Cfg n}
    {φ : Pos → Fin n} (h : stepEmb tri pr k s y = some φ) :
    nextSt tri pr k s y = ⟨s.U₁, s.U₂ ∪ newEdges φ fixed2, s.top⟩ := by
  simp [nextSt, h, hk]

theorem nextSt_of_none {k : Fin (t + r)} {s : St n t} {y : Cfg n}
    (h : stepEmb tri pr k s y = none) : nextSt tri pr k s y = s := by
  simp [nextSt, h]

theorem fixedAt_of_lt {k : Fin (t + r)} (hk : (k : ℕ) < t) : fixedAt k = fixed1 := by
  simp [fixedAt, hk]

theorem fixedAt_of_ge {k : Fin (t + r)} (hk : ¬ (k : ℕ) < t) : fixedAt k = fixed2 := by
  simp [fixedAt, hk]

/-! ### Invariants of the states -/

/-- `s ≤ s'`: the new edges and the recorded choices only grow. -/
def StLe (s s' : St n t) : Prop :=
  s.U₁ ⊆ s'.U₁ ∧ s.U₂ ⊆ s'.U₂ ∧ ∀ m w, s.top m = some w → s'.top m = some w

theorem StLe.refl (s : St n t) : StLe s s := ⟨subset_rfl, subset_rfl, fun _ _ h => h⟩

theorem StLe.trans {s s' s'' : St n t} (h : StLe s s') (h' : StLe s' s'') : StLe s s'' :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, fun m w hm => h'.2.2 m w (h.2.2 m w hm)⟩

/-- Before step `m` of Phase I, no top row is recorded at `m`. -/
theorem top_none {ω : Fin (t + r) → Perm (Cfg n)} :
    ∀ k : ℕ, ∀ s, run Gs Q tri pr k ω = some s → ∀ m : Fin t, k ≤ (m : ℕ) → s.top m = none
  | 0, s, h, m, _ => by
    simp only [run, Option.some.injEq] at h
    subst h; rfl
  | k + 1, s', h, m, hm => by
    have hk : k < t + r := by have := m.2; omega
    obtain ⟨s, y, hs, -, rfl⟩ := exists_step_of_run Gs Q tri pr (k := ⟨k, hk⟩) h
    have ih := top_none k s hs m (by omega)
    cases hφ : stepEmb tri pr ⟨k, hk⟩ s y with
    | none => rw [nextSt_of_none hφ]; exact ih
    | some φ =>
      by_cases hkt : (k : ℕ) < t
      · rw [nextSt_of_lt hkt hφ]
        simp only
        rw [Function.update_of_ne (by intro h; rw [Fin.ext_iff] at h; simp at h; omega)]
        exact ih
      · rw [nextSt_of_ge hkt hφ]; exact ih

theorem stLe_nextSt {ω : Fin (t + r) → Perm (Cfg n)} {k : Fin (t + r)} {s : St n t}
    (hs : run Gs Q tri pr k ω = some s) (y : Cfg n) : StLe s (nextSt tri pr k s y) := by
  cases hφ : stepEmb tri pr k s y with
  | none => rw [nextSt_of_none hφ]; exact StLe.refl s
  | some φ =>
    by_cases hkt : (k : ℕ) < t
    · rw [nextSt_of_lt hkt hφ]
      refine ⟨subset_union_left, subset_rfl, fun m w hm => ?_⟩
      simp only
      rw [Function.update_of_ne]
      · exact hm
      · rintro rfl
        rw [top_none Gs Q _ _ hs ⟨k, hkt⟩ le_rfl] at hm
        exact absurd hm (by simp)
    · rw [nextSt_of_ge hkt hφ]
      exact ⟨subset_rfl, subset_union_left, fun _ _ h => h⟩

/-- Monotonicity of the states along a run. -/
theorem run_le {ω : Fin (t + r) → Perm (Cfg n)} {j k : ℕ} (hjk : j ≤ k) {s' : St n t}
    (hk : run Gs Q tri pr k ω = some s') : ∃ s, run Gs Q tri pr j ω = some s ∧ StLe s s' := by
  induction k, hjk using Nat.le_induction generalizing s' with
  | base => exact ⟨s', hk, StLe.refl s'⟩
  | succ k _ ih =>
    by_cases hkt : k < t + r
    · obtain ⟨s, y, hs, -, rfl⟩ := exists_step_of_run Gs Q tri pr (k := ⟨k, hkt⟩) hk
      obtain ⟨s₀, h₀, hle⟩ := ih hs
      exact ⟨s₀, h₀, hle.trans (stLe_nextSt Gs Q hs y)⟩
    · rw [run_succ_of_ge Gs Q tri pr (by omega)] at hk
      exact ih hk

/-- After step `m` of Phase I the chosen top row is recorded. -/
theorem top_of_run {ω : Fin (t + r) → Perm (Cfg n)} (m : Fin t) {k : ℕ} (hmk : (m : ℕ) < k)
    {s : St n t} (hs : run Gs Q tri pr k ω = some s) :
    ∃ y, chosen Gs Q tri pr (Fin.castAdd r m) ω = some y ∧ s.top m = some y := by
  obtain ⟨s₁, h₁, hle⟩ := run_le Gs Q (show (m : ℕ) + 1 ≤ k by omega) hs
  obtain ⟨s₀, y, h₀, hy, rfl⟩ := exists_step_of_run Gs Q tri pr (k := Fin.castAdd r m) h₁
  refine ⟨y, hy, hle.2.2 m y ?_⟩
  rw [nextSt_of_lt (by simp) (stepEmb_castAdd m s₀ y)]
  simp

variable (tri pr) in
/-- The new edges of step `k` (empty if the algorithm has aborted). -/
noncomputable def newAt (k : Fin (t + r)) (ω : Fin (t + r) → Perm (Cfg n)) :
    Finset (Sym2 (Fin n)) :=
  ((embAt Gs Q tri pr k ω).map fun φ => newEdges φ (fixedAt k)).getD ∅

theorem embAt_eq {k : Fin (t + r)} {ω : Fin (t + r) → Perm (Cfg n)} {s : St n t} {y : Cfg n}
    (hs : run Gs Q tri pr k ω = some s) (hy : chosen Gs Q tri pr k ω = some y) :
    embAt Gs Q tri pr k ω = stepEmb tri pr k s y := by
  rw [embAt, hs, Option.bind_some, hy, Option.bind_some]

/-- The new edges of step `k` are in the state after step `k`. -/
theorem newAt_subset {ω : Fin (t + r) → Perm (Cfg n)} {k : Fin (t + r)} {s' : St n t}
    (h : run Gs Q tri pr ((k : ℕ) + 1) ω = some s') : newAt Gs Q tri pr k ω ⊆ s'.U₁ ∪ s'.U₂ := by
  obtain ⟨s, y, hs, hy, rfl⟩ := exists_step_of_run Gs Q tri pr h
  rw [newAt, embAt_eq Gs Q hs hy]
  cases hφ : stepEmb tri pr k s y with
  | none => simp
  | some φ =>
    by_cases hkt : (k : ℕ) < t
    · rw [nextSt_of_lt hkt hφ, fixedAt_of_lt hkt]
      simp only [Option.map_some, Option.getD_some]
      exact subset_union_right.trans subset_union_left
    · rw [nextSt_of_ge hkt hφ, fixedAt_of_ge hkt]
      simp only [Option.map_some, Option.getD_some]
      exact subset_union_right.trans subset_union_right

theorem newAt_forb {ω : Fin (t + r) → Perm (Cfg n)} {k : Fin (t + r)} {s : St n t}
    (hs : run Gs Q tri pr k ω = some s) {e : Sym2 (Fin n)} (he : e ∈ newAt Gs Q tri pr k ω) :
    e ∉ forb tri s := by
  rw [newAt] at he
  cases hc : chosen Gs Q tri pr k ω with
  | none => rw [embAt, hs, Option.bind_some, hc] at he; simp at he
  | some y =>
    rw [embAt_eq Gs Q hs hc] at he
    obtain ⟨⟨-, φ, hφ, -, hφe⟩, -⟩ := (mem_avail Gs Q tri pr).1 (chosen_mem_avail Gs Q tri pr hs hc)
    rw [hφ] at he
    exact (hφe e he).2

/-- New edges of distinct steps are distinct. -/
theorem newAt_disjoint {ω : Fin (t + r) → Perm (Cfg n)} (hna : ¬ Aborts Gs Q tri pr ω)
    {j k : Fin (t + r)} (hjk : j ≠ k) {e : Sym2 (Fin n)} (hj : e ∈ newAt Gs Q tri pr j ω)
    (hk : e ∈ newAt Gs Q tri pr k ω) : False := by
  have key : ∀ j k : Fin (t + r), (j : ℕ) < k → e ∈ newAt Gs Q tri pr j ω →
      e ∈ newAt Gs Q tri pr k ω → False := by
    intro j k hlt hj hk
    obtain ⟨s, hs⟩ := exists_run_of_not_aborts Gs Q tri pr hna k (by omega)
    obtain ⟨s₁, h₁, hle⟩ := run_le Gs Q (show (j : ℕ) + 1 ≤ k by omega) hs
    have h1 := newAt_subset Gs Q h₁ hj
    apply newAt_forb Gs Q hs hk
    simp only [forb, mem_union]
    rcases mem_union.1 h1 with h | h
    · exact Or.inl (Or.inr (hle.1 h))
    · exact Or.inr (hle.2.1 h)
  rcases lt_or_gt_of_ne (fun h : (j : ℕ) = k => hjk (Fin.ext h)) with h | h
  · exact key j k h hj hk
  · exact key k j h hk hj

/-! ### The output of a run that does not abort -/

/-- **A run that does not abort is valid.** -/
theorem run_valid (Φ : Finset (Fin n) → ℤ) (sg : Fin t → ℤ) {ω : Fin (t + r) → Perm (Cfg n)}
    (hna : ¬ Aborts Gs Q tri pr ω) {sf : St n t} (hsf : run Gs Q tri pr (t + r) ω = some sf) :
    ∃ Y₁ : Fin t → Cfg n, ∃ Y₂ : Fin r → Cfg n,
      (∀ k, chosen Gs Q tri pr (Fin.castAdd r k) ω = some (Y₁ k)) ∧
      (∀ i, chosen Gs Q tri pr (Fin.natAdd t i) ω = some (Y₂ i)) ∧
      Valid tri pr Y₁ Y₂ Gs ∧ psi Gs Q tri pr Φ sg ω = psiAbs tri pr Y₁ Y₂ Φ sg ∧
      gamma1 tri Y₁ ⊆ sf.U₁ ∧ gamma2 tri pr Y₁ Y₂ ⊆ sf.U₂ := by
  classical
  have hstep : ∀ k : Fin (t + r), ∃ s y, run Gs Q tri pr k ω = some s ∧
      chosen Gs Q tri pr k ω = some y := by
    intro k
    obtain ⟨s', hs'⟩ := exists_run_of_not_aborts Gs Q tri pr hna ((k : ℕ) + 1) (by omega)
    obtain ⟨s, y, hs, hy, -⟩ := exists_step_of_run Gs Q tri pr hs'
    exact ⟨s, y, hs, hy⟩
  choose st Y hst hY using hstep
  set Y₁ : Fin t → Cfg n := fun k => Y (Fin.castAdd r k) with hY₁
  set Y₂ : Fin r → Cfg n := fun i => Y (Fin.natAdd t i) with hY₂
  -- the recorded top rows in Phase II
  have htop : ∀ (i : Fin r) (m : Fin t), (st (Fin.natAdd t i)).top m = some (Y₁ m) := by
    intro i m
    obtain ⟨y, hy, hm⟩ := top_of_run Gs Q m (k := (Fin.natAdd t i : ℕ)) (by simp; omega)
      (hst (Fin.natAdd t i))
    rw [hm, hY₁]
    simp only
    rw [hY (Fin.castAdd r m)] at hy
    exact (Option.some.inj hy).symm ▸ rfl
  have hemb1 : ∀ k, embAt Gs Q tri pr (Fin.castAdd r k) ω = some (E1 tri Y₁ k) := by
    intro k
    rw [embAt_eq Gs Q (hst _) (hY _), stepEmb_castAdd]
    rfl
  have hemb2 : ∀ i, embAt Gs Q tri pr (Fin.natAdd t i) ω = some (E2 tri pr Y₁ Y₂ i) := by
    intro i
    rw [embAt_eq Gs Q (hst _) (hY _), stepEmb_natAdd i _ (htop i _) (htop i _)]
    rfl
  have hnew1 : ∀ k, newAt Gs Q tri pr (Fin.castAdd r k) ω = newEdges (E1 tri Y₁ k) fixed1 := by
    intro k
    rw [newAt, hemb1, fixedAt_of_lt (by simp)]
    rfl
  have hnew2 : ∀ i, newAt Gs Q tri pr (Fin.natAdd t i) ω = newEdges (E2 tri pr Y₁ Y₂ i) fixed2 := by
    intro i
    rw [newAt, hemb2, fixedAt_of_ge (by simp)]
    rfl
  -- the availability conditions
  have havail : ∀ k : Fin (t + r), ∀ φ, embAt Gs Q tri pr k ω = some φ →
      Function.Injective φ ∧ ∀ e ∈ newEdges φ (fixedAt k), e ∈ Gs.edgeSet ∧
        e ∉ oldEdges tri := by
    intro k φ hφ
    obtain ⟨⟨-, ψ, hψ, hinj, hψe⟩, -⟩ := (mem_avail Gs Q tri pr).1
      (chosen_mem_avail Gs Q tri pr (hst k) (hY k))
    rw [embAt_eq Gs Q (hst k) (hY k), hψ] at hφ
    cases hφ
    refine ⟨hinj, fun e he => ⟨(hψe e he).1, fun ho => (hψe e he).2 ?_⟩⟩
    simp [forb, ho]
  have hv1 := fun k => havail (Fin.castAdd r k) _ (hemb1 k)
  have hv2 := fun i => havail (Fin.natAdd t i) _ (hemb2 i)
  simp only [fixedAt_of_lt (show ((Fin.castAdd r _ : Fin (t + r)) : ℕ) < t by simp)] at hv1
  simp only [fixedAt_of_ge (show ¬ ((Fin.natAdd t _ : Fin (t + r)) : ℕ) < t by simp)] at hv2
  refine ⟨Y₁, Y₂, fun k => hY _, fun i => hY _, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun k => (hv1 k).1, fun i => (hv2 i).1, fun k e he => ((hv1 k).2 e he).1,
      fun i e he => ((hv2 i).2 e he).1, fun k e he => ((hv1 k).2 e he).2,
      fun i e he => ((hv2 i).2 e he).2, ?_, ?_, ?_⟩
    · intro k k' hkk' e he he'
      rw [← hnew1] at he he'
      exact newAt_disjoint Gs Q hna (fun h => hkk' (Fin.castAdd_injective _ _ h)) he he'
    · intro i i' hii' e he he'
      rw [← hnew2] at he he'
      exact newAt_disjoint Gs Q hna (fun h => hii' (Fin.natAdd_injective _ _ h)) he he'
    · intro k i e he he'
      rw [← hnew1] at he
      rw [← hnew2] at he'
      refine newAt_disjoint Gs Q hna (fun h => ?_) he he'
      have := congrArg Fin.val h
      simp at this
      omega
  · rw [psi, psiAbs, Fin.sum_univ_add]
    simp only [hemb1, hemb2, Option.map_some, Option.getD_some, eps]
    simp [add_assoc]
  · intro e he
    obtain ⟨k, -, hk⟩ := mem_biUnion.1 he
    rw [← hnew1] at hk
    obtain ⟨s', hs'⟩ := exists_run_of_not_aborts Gs Q tri pr hna ((k : ℕ) + 1) (by omega)
    obtain ⟨s'', h'', hle⟩ := run_le Gs Q (show (k : ℕ) + 1 ≤ t + r by omega) hsf
    rw [hs'] at h''
    cases h''
    have := newAt_subset Gs Q (k := Fin.castAdd r k) hs' hk
    rcases mem_union.1 this with h | h
    · exact hle.1 h
    · exfalso
      -- Phase I new edges go to `U₁`
      obtain ⟨s, y, hs, hy, rfl⟩ := exists_step_of_run Gs Q tri pr (k := Fin.castAdd r k) hs'
      rw [nextSt_of_lt (by simp) (stepEmb_castAdd k s y)] at h
      have h0 : s.U₂ = ∅ := by
        have : ∀ j : ℕ, j ≤ t → ∀ s, run Gs Q tri pr j ω = some s → s.U₂ = ∅ := by
          intro j
          induction j with
          | zero => intro _ s hs; simp only [run, Option.some.injEq] at hs; subst hs; rfl
          | succ j ih =>
            intro hj s hs
            obtain ⟨s₀, y₀, h₀, -, rfl⟩ := exists_step_of_run Gs Q tri pr
              (k := ⟨j, by omega⟩) hs
            cases hφ : stepEmb tri pr ⟨j, by omega⟩ s₀ y₀ with
            | none => rw [nextSt_of_none hφ]; exact ih (by omega) s₀ h₀
            | some φ =>
              rw [nextSt_of_lt (show j < t by omega) hφ]
              exact ih (by omega) s₀ h₀
        exact this k (by omega) s hs
      simp [h0] at h
  · intro e he
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 he
    rw [← hnew2] at hi
    obtain ⟨s', hs'⟩ := exists_run_of_not_aborts Gs Q tri pr hna ((Fin.natAdd t i : ℕ) + 1)
      (by simp only [Fin.val_natAdd]; omega)
    obtain ⟨s'', h'', hle⟩ := run_le Gs Q
      (show (Fin.natAdd t i : ℕ) + 1 ≤ t + r by simp only [Fin.val_natAdd]; omega) hsf
    rw [hs'] at h''
    cases h''
    obtain ⟨s, y, hs, hy, rfl⟩ := exists_step_of_run Gs Q tri pr (k := Fin.natAdd t i) hs'
    have hφ := stepEmb_natAdd (tri := tri) i y (htop i (pr i).1.1) (htop i (pr i).2.1)
    have hsi : st (Fin.natAdd t i) = s := by
      have := hst (Fin.natAdd t i)
      rw [hs] at this
      exact (Option.some.inj this).symm
    rw [hsi] at hφ
    rw [nextSt_of_ge (by simp) hφ] at hle
    rw [hY (Fin.natAdd t i)] at hy
    cases hy
    rw [hnew2] at hi
    exact hle.2.1 (mem_union_right _ hi)

end Octa

end Keevash
