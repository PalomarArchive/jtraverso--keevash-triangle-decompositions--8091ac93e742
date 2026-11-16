# c-typical Theorem 2.1 — PART B (forked subagent)

Files (new, KeevashRAC/CT/):
- `TemplateChoiceG.lean`: `template_lemma_2_4G` (injProb form of `lemma_2_4_perm_on`, P = GoodSet G c),
  `extCountG_shuffle_le`, `exists_good_templateG` (Lemma 2.4 on good sets + 4.1G + 4.2G union bound;
  `LinExtOKG` instance bridge by `convert`).
- `Theorem21GNum.lean` (Mathlib only): `eta_small`, `cond_template`, `ds_ge`, `cond_hole`, `cond_F`,
  `pow_lo`, `pow_lo0`, `pow_dpow_le`.
- `Theorem21G.lean`: `KeevashRAC.Thm21G.theorem_2_1_ctyp` (imports `CT.MasterG`).

Parameters: `ce = max c n^{-1/10}`, `cg = ce^{1/4}` (so `cg^4 = ce`, `ce ≤ cg`),
`κ' = min (1/(120 K^4)) (b₀/240)`, `c₀ = κ'^4` (so `ce ≤ κ'^4 d^8000`, `cg ≤ κ' d^2000`),
`η = 16 cg² n + 4/(cg² d^16)` (bounds `card_bad_insert_le` with `c = ce`, `c' = cg`, `|S| ≤ 15`),
`η ≤ cg d^36 n / 10^60` (`eta_small`), `b = max (120 cg) (2 n^{-1/1000})`,
`Nc₃ = (1 - 400 cg) d^180 γ^18 4^a` (= `master_numeric` with `c := 2 cg`).

Challenge statement (to add to KeevashTriChallenge.lean, same defs):

```lean
/-- **Keevash, *Counting designs*, Theorem 2.1, for `c`-typical graphs** (`(c, 2)`-typicality:
degrees and codegrees). -/
theorem theorem_2_1_ctyp : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ),
      (∀ v, Even (G.degree v)) → 3 ∣ G.edgeFinset.card →
      IsCHTypical G c 2 →
      (n : ℝ) ^ (-(1 / 10 ^ 7 : ℝ)) < density G →
      c ≤ c₀ * density G ^ (10 ^ 6) →
      ∃ D : Finset (Finset (Fin n)), (∀ T ∈ D, T ∈ G.cliqueFinset 3) ∧
        ∀ u v : Fin n, u ≠ v → cover D {u, v} = if G.Adj u v then 1 else 0 := by
  sorry
```
The Solution wrapper is the same bridge as for `theorem_2_1` (KeevashTri defs ↔ Pseudorandom defs),
applied to `Thm21G.theorem_2_1_ctyp`.
