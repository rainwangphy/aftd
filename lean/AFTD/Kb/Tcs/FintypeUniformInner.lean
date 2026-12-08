import AFTD.Prelude
import AFTD.Kb.Tcs.FintypeUniformExpectation

/-!
# fintype_uniform_inner

Topic: combinatorics   Node: 7a067c25a575

Provenance: formalization of a published result. Source: arXiv:2612.03344 Section 1

The normalized inner product of two functions $f, g: G \to \mathbb{R}$ on a finite set $G$ is $\langle f, g \rangle = \mathbb{E}[f g] = \frac{1}{|G|} \sum_{x \in G} f(x) g(x)$.
-/

/-- Normalized L2 inner product of two real-valued functions on a finite type under the uniform measure. -/
noncomputable def fintype_uniform_inner {G : Type*} [Fintype G] (f g : G → ℝ) : ℝ := fintype_uniform_expectation (fun x => f x * g x)
