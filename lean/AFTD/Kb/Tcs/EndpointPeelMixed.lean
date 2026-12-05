import AFTD.Prelude
import AFTD.Kb.Tcs.EndpointPeelRead

/-!
# endpoint_peel_mixed

Topic: graphs   Node: daba5b3de7d2

Provenance: helper lemma. Fixed-core reconstruction in arXiv:2612.02091v1, Corollary 4.6 and Appendix G.4. The endpoint moment argument is an auxiliary derivation for the reflected-spine case.

Sum, over all choices of endpoints for t earlier steps and the last step, the product of the readings at times r and t (zero-based, r<t in applications). The two displayed contributions exchange the names of the ends.
-/

open Finset in
def endpoint_peel_mixed (x y : ℕ → ℝ) (r t : ℕ) : ℝ :=
  ∑ S ∈ (range t).powerset, (endpoint_peel_read x y S r * x S.card +
    endpoint_peel_read y x S r * y S.card)
