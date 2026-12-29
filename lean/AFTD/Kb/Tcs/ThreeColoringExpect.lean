import AFTD.Prelude

/-!
# three_coloring_expect

Topic: combinatorics   Node: 93ec61e15e69

Provenance: formalization of a published result. Source: scout/2612-33642-a-nearly-linear-bound-for-the-intersection-spectrum-of-3-ch.md:173

The expectation of a random variable $X : (V \to \{0, 1, 2\}) \to \mathbb{R}$ under the uniform distribution on all $3^{|V|}$ 3-colorings of $V$, defined as the sum of $X(c)$ over all $c : V \to \{0, 1, 2\}$ divided by $3^{|V|}$.
-/

/-- Expectation of a real random variable on 3-colorings under the uniform distribution. -/
noncomputable def three_coloring_expect {V : Type*} [Fintype V] [DecidableEq V] (X : (V → Fin 3) → ℝ) : ℝ := (∑ c : V → Fin 3, X c) / (3 ^ Fintype.card V : ℝ)
