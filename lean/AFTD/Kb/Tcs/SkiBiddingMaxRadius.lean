import AFTD.Prelude
import AFTD.Kb.Tcs.SkiBiddingMode

/-!
# ski_bidding_max_radius

Topic: online_algorithms   Node: e80e598edf21

Provenance: formalization of a published result. Source: arXiv:2612.13287, Definitions 6.1 and 6.4, Theorem 6.7 and Section 7. The spectral maximum at one fixed table length uses the union of the complex eigenvalue moduli. It excludes shorter lengths from the definition.

For a Boolean ski and a natural number n, take the real supremum of all r for which there exist p,q,z,d,h,A with ski_bidding_mode ski n p q z d h A and r=‖z‖. For n≥1 this takes the maximum spectral radius over the finite predecessor tables of length exactly n, with ski=true selecting C and ski=false selecting B. The real supremum convention gives zero for the empty set at n=0.
-/

noncomputable def ski_bidding_max_radius (ski : Bool) (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ p q z d h A, ski_bidding_mode ski n p q z d h A ∧ r = ‖z‖}
