import AFTD.Prelude

/-!
# condorcet_oblivious_tangent

Topic: social_choice   Node: 21a168e76283

Provenance: helper lemma. IN-2930, OP-4157. The independent sampling argument in https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666 motivates this separate question on fixed recipes. See state/campaigns/condorcet_oblivious_sampling_ceiling/ordered.md for the conditional rank model and experiments 83483 and 83610. The claim concerns inequalities for rank distributions, without deterministic realization.

For positive t with 4t³=1 and any nonnegative a, a≤a⁴+3t/4.
-/

open Finset
set_option maxHeartbeats 3200000

theorem condorcet_oblivious_tangent (t a : ℝ) (ht : 0 < t) (hc : 4*t^3 = 1)
    (ha : 0 ≤ a) : a ≤ a^4 + 3*t/4 := by
  have e := mul_nonneg (sq_nonneg (a-t)) (show 0 ≤ a^2 + 2*a*t + 3*t^2 by positivity)
  linarith only [e,congrArg (fun z => z * a) hc,congrArg (fun z => z * t) hc]
