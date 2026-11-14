/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KeevashRAC.PhaseShapes

/-!
# Shuffles as linear shapes

For a triangle `z = (z₀, z₁, z₂)` to be absorbed, a shuffle `S_{xt}` with `tᵢ + xᵢ = zᵢ` is
determined by `t = (t₀, t₁)` (with `t₂ = t₀ + t₁` and `xᵢ = zᵢ + tᵢ`). Its vertex in part `i` with
label `b ∈ 𝔽₂³` has the value `tᵢ + ∑_{l ∈ b} xₗ = ∑_{l ∈ b} zₗ + (tᵢ + ∑_{l ∈ b} tₗ)`: a symbolic
vertex with base set `b` (base labels `z`) and variable set `T(i) Δ Δ_{l ∈ b} T(l)`, where
`T(0) = {0}`, `T(1) = {1}`, `T(2) = {0, 1}`. Vertex `v : Fin 24` is in part `v / 8` with label the
bits of `v % 8`. The six vertices with `b = eᵢ` or `b = 1 - eᵢ` form the associated octahedron
of `z` (constant labels `zᵢ`, `z_{i+1} + z_{i+2}`); the other `180` edges are new.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace KeevashRAC

open Finset

namespace Shuf

/-- The part of a vertex. -/
def part (v : Fin 24) : Fin 3 := ⟨v / 8, by omega⟩

/-- The label of a vertex, as a set of coordinates. -/
def bits (v : Fin 24) : Finset (Fin 3) :=
  univ.filter fun l : Fin 3 => (v.val % 8) / 2 ^ l.val % 2 = 1

/-- `T(i)`: the variables of `tᵢ`. -/
def tv : Fin 3 → Finset (Fin 2) := ![{0}, {1}, {0, 1}]

/-- The symbolic vertex. -/
def vx (v : Fin 24) : SVtx 3 2 :=
  (bits v, univ.filter fun c : Fin 2 =>
    ((if c ∈ tv (part v) then 1 else 0) + ∑ l ∈ bits v, (if c ∈ tv l then 1 else 0)) % 2 = 1)

/-- The vertices of the associated octahedron. -/
def isK (v : Fin 24) : Bool :=
  decide (bits v = {part v} ∨ bits v = univ \ {part v})

/-- The new edges. -/
def newE : Finset (Fin 24 × Fin 24) :=
  univ.filter fun p => p.1 < p.2 ∧ part p.1 ≠ part p.2 ∧ ¬ (isK p.1 = true ∧ isK p.2 = true)

/-- The shuffle as a linear shape. -/
def shape : LShape 3 2 24 := ⟨vx, newE⟩

theorem card_newE : newE.card = 180 := by decide +kernel

theorem const_iff : ∀ v : Fin 24, (vx v).2 = ∅ ↔ isK v = true := by decide +kernel

theorem newNonconst : ∀ p ∈ newE, (vx p.1).2.Nonempty ∨ (vx p.2).2.Nonempty := by decide +kernel

/-- Constant label sums of new edges are base singletons or pairs. -/
theorem sum_const : ∀ p ∈ newE, (sadd (vx p.1) (vx p.2)).2 = ∅ →
    (sadd (vx p.1) (vx p.2)).1.card = 1 ∨ (sadd (vx p.1) (vx p.2)).1.card = 2 := by
  decide +kernel

/-- Constant vertices are base singletons or pairs. -/
theorem vx_const : ∀ v : Fin 24, (vx v).2 = ∅ → (vx v).1.card = 1 ∨ (vx v).1.card = 2 := by
  decide +kernel

end Shuf

end KeevashRAC
