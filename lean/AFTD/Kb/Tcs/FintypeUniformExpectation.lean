import AFTD.Prelude

/-!
# fintype_uniform_expectation

Topic: combinatorics   Node: 1e385f94bb01

Provenance: formalization of a published result. Source: arXiv:2612.03344 Section 1

The uniform expectation of a function $f: G \to \mathbb{R}$ on a finite set $G$ is $\mathbb{E}[f] = \frac{1}{|G|} \sum_{x \in G} f(x)$.
-/

/-- Uniform expectation of a real-valued function on a finite type. -/
noncomputable def fintype_uniform_expectation {G : Type*} [Fintype G] (f : G → ℝ) : ℝ := (∑ x : G, f x) / Fintype.card G
