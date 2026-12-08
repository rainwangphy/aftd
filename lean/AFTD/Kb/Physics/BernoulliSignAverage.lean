import AFTD.Prelude

/-!
# bernoulli_sign_average

Topic: condensed_matter   Node: f7851b4ca3cb

Provenance: helper lemma. helper definition for OP-3188 (random caged spin rhombi; proposed here from the uniform caging family of arXiv:2411.35842)

For p : ℝ, N : ℕ and F : (Fin N → Bool) → ℝ, the expectation of F over N independent signs that are true with probability p: the sum over all b : Fin N → Bool of (∏ j, if b j then p else 1 − p) * F b.
-/

noncomputable def bernoulli_sign_average (p : ℝ) (N : ℕ) (F : (Fin N → Bool) → ℝ) : ℝ :=
  ∑ b : Fin N → Bool, (∏ j : Fin N, if b j then p else 1 - p) * F b
