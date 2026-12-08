import AFTD.Prelude
import AFTD.Kb.Tcs.FintypeUniformExpectation

/-!
# is_prob_density

Topic: combinatorics   Node: 068d7ba32084

Provenance: formalization of a published result. Source: arXiv:2612.03344 Section 1

A function $\varphi: G \to \mathbb{R}$ on a finite set $G$ is a probability density if $\varphi(x) \ge 0$ for all $x \in G$ and $\mathbb{E}[\varphi] = 1$.
-/

/-- Predicate that a real-valued function on a finite type is a probability density under the uniform measure. -/
def is_prob_density {G : Type*} [Fintype G] (φ : G → ℝ) : Prop := (∀ x : G, 0 ≤ φ x) ∧ fintype_uniform_expectation φ = 1
