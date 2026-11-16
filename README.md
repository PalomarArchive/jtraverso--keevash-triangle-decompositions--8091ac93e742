# Keevash, *Counting designs*, Theorem 2.1: triangle decompositions of typical graphs

A Lean 4 / Mathlib formalization of Theorem 2.1 of

> P. Keevash, *Counting designs*, J. Eur. Math. Soc. 20 (2018), 903–927,
> [arXiv:1504.02909](https://arxiv.org/abs/1504.02909),

for `c`-typical graphs (v2) and for `(c, 16)`-typical graphs (v1).

**Theorem** (`KeevashTri.theorem_2_1_ctyp`, `KeevashTri.theorem_2_1`). There are `c₀ > 0` and
`n₀` such that every graph `G` on `n ≥ n₀` vertices with all degrees even and `3 ∣ e(G)` which is
`(c, h)`-typical (`h = 2`, resp. `h = 16`), with density `d(G) > n^(-10^-7)` and
`c ≤ c₀ · d(G)^(10^6)`, has a triangle decomposition.

Here `(c, h)`-typical means `|⋂_{x ∈ S} G(x)| = (1 ± |S| c) d(G)^{|S|} n` for every set `S` of at
most `h` vertices, and `d(G) = e(G) / C(n, 2)`. For `h = 2` this is the paper's `c`-typicality
(degrees `(1 ± c) d n`, pair codegrees `(1 ± 2c) d² n`; the paper asks `(1 ± c)` for pairs). The
thresholds `n^(-10^-7)` and `c₀ d^(10^6)` are the paper's; `c₀` and `n₀` are not explicit.

## Contents

* `KeevashTriChallenge.lean`: the self-contained statement (Mathlib only).
* `KeevashTriSolution.lean`: the proofs, from `KeevashRAC.Thm21.theorem_2_1` and
  `KeevashRAC.Thm21G.theorem_2_1_ctyp`.
* `KeevashRAC/CT`: the c-typical case: good sets, bad one-vertex extensions (`BadExt`),
  Lemmas 2.4, 4.1, 4.2 for good configurations, Hole and Completion with goodness filters
  (`OctaGood`, `HoleGood`, `CompPIG`, `CompPIIG`, `CompGoodRun`, `CompOctG`, `CompMainG`),
  `MasterG`, the template choice and the parameters (`TemplateChoiceG`, `Theorem21GNum`,
  `Theorem21G`).
* `KeevashRAC/RP`, `KeevashRAC/PL`: the template, Nibble, Cover, Hole (Lemmas 3.1–3.2) and
  Completion counting lemmas (4.1–4.2).
* `KeevashRAC/*.lean`: the Completion (Phases I/II and the shuffles), carried out with a
  deterministic exponential-potential argument instead of the paper's random greedy algorithms
  (`Greedy.lean`), the parameter choice (`Params*.lean`, `Theorem21Num.lean`) and the assembly
  (`Master.lean`, `Theorem21.lean`).

## Dependencies

* Mathlib (`v4.35.0-rc3`).
* [jtraverso/pseudorandom-hypergraph-matchings](https://github.com/jtraverso/pseudorandom-hypergraph-matchings)
  @ `3957f3c` (PALOMAR-2026-10-17-000004).
* [jtraverso/counting-steiner-triple-systems](https://github.com/jtraverso/counting-steiner-triple-systems)
  @ `52fda83` (PALOMAR-2026-10-22-000017 v2).

## Errata found in the paper

* Completion, Phase I: the octahedra associated with the far triangles `z1z2z3` and `z1z2c`
  share the vertex `z1 + z2` and two edges outside `O_f`, so they do not "share edges only in
  `O_f`". Only the far triangles that end with negative sign need to be octahedral; this is
  what the formalization uses (same in Phase II).
* `G \ G*` is `120c`-typical (not `50c`-typical) under `d(G*) ≤ 0.51 d(G)`.
* The Nibble formalized here needs `b > n^(-1/1000)` (the paper uses `n^(-0.1)`); the parameters
  are enlarged (`c' = max(c, n^(-1/10))`, `b = max(120c', 2n^(-1/1000))`) without changing the
  final thresholds.

* c-typical case (gap in the paper's sketch): in Phase II the triples `{a, x, x'}`, `{b, x, x'}`
  (in the Completion: the base neighbours `{a, c, c'}`, `{b, c, c'}` of `z₁`, `z₂`) must be good;
  the formalization adds a partner condition in Phase I. Base triangles may be bad, so goodness
  is taken relative to the base.

## Building

```
lake build
```

Axioms: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.

## Authorship

Lean development by AI (Aristotle by Harmonic for the probabilistic lemmas; Claude Opus 5.5 for
the Completion, the assembly and the packaging) under the direction of Juan Pablo Traverso
Gianini. The article's author was not involved.

## License

Apache 2.0.
