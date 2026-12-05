import AFTD.Prelude

/-!
# endpoint_peel_marginal

Topic: graphs   Node: a6bdaa4d3ecd

Provenance: helper lemma. Fixed-core reconstruction in arXiv:2612.02091v1, Corollary 4.6 and Appendix G.4. The endpoint moment argument is an auxiliary derivation for the reflected-spine case.

For t preceding choices of left or right endpoint, sum over the subset of preceding choices that came from the same end as the current draw. If S has size j, the two possibilities for the current end contribute f(x_j)+f(y_j). This is the unnormalized one-time moment of the value drawn at step t+1.
-/

open Finset in
def endpoint_peel_marginal (f : ℝ → ℝ) (x y : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ S ∈ (range t).powerset, (f (x S.card) + f (y S.card))
