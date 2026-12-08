import AFTD.Prelude
import AFTD.Kb.Tcs.FintypeUniformExpectation

/-!
# exp_prob_density

Topic: combinatorics   Node: 4ddc0cdfcb26

Provenance: formalization of a published result. Source: arXiv:2612.03344 Lemma 8

For a function $h: G \to \mathbb{R}$ on a finite set $G$, the associated exponential probability density is $\pi(x) = e^{h(x)} / \mathbb{E}[e^h]$.
-/

/-- The exponential (Gibbs) probability density associated with a function h on a finite type. -/
noncomputable def exp_prob_density {G : Type*} [Fintype G] (h : G → ℝ) : G → ℝ := fun x => Real.exp (h x) / fintype_uniform_expectation (fun y => Real.exp (h y))
