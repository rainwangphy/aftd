import AFTD.Prelude

/-!
# qary_symmetric_channel_apply

Topic: information   Node: 324ad0bd49a7

Provenance: formalization of a published result. Source: arXiv:2612.13851 Def. 1

For a distribution P on {0, ..., q - 1}, the output distribution P W under a q-ary symmetric channel with diagonal transition probability v and off-diagonal transition probability u has components (P W)(y) = ∑_x P(x) * (if x = y then v else u).
-/

/-- Output distribution of a distribution P under a q-ary symmetric channel with transition probabilities v on the diagonal and u off-diagonal. -/
def qary_symmetric_channel_apply (q : ℕ) (v u : ℝ) (P : Fin q → ℝ) (y : Fin q) : ℝ :=
  ∑ x : Fin q, P x * (if x = y then v else u)
