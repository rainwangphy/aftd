import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindContentionGuarantee

/-!
# prior_blind_uniform_contention_value

Topic: online_algorithms   Node: 69d42b08fae3

Provenance: helper lemma. OP-3053, proposed here following arXiv:2612.01408 and arXiv:2406.15876. The general large-capacity limit with unknown t-wise activation law is not stated in those papers.

The supremum of the constants in [0,1] that an offline selector can guarantee knowing the realized active set and the activation marginals, uniformly across all t-wise-independent priors. The selector may depend on the vector, dimension and capacity.
-/

open Finset Filter

noncomputable def prior_blind_uniform_contention_value (t k : ℕ) : ℝ :=
  sSup {c : ℝ | c ∈ Set.Icc 0 1 ∧ prior_blind_contention_guarantee t k c}
