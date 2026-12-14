import AFTD.Prelude

/-!
# tensor_bsc_apply

Topic: information   Node: 0f9882a48119

Provenance: formalization of a published result. Source: arXiv:2612.13851

The output distribution P W of a probability law P on {0,1}^n under an n-fold tensor power of a binary symmetric channel with bit crossover probability e, evaluated at y.
-/

/-- Output distribution under the n-fold tensor BSC with bit crossover probability e. -/
noncomputable def tensor_bsc_apply (n : ℕ) (e : ℝ) (P : (Fin n → Bool) → ℝ) (y : Fin n → Bool) : ℝ :=
  ∑ x : Fin n → Bool, P x * (1 - e) ^ (n - hammingDist x y) * e ^ (hammingDist x y)
