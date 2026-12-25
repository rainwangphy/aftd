import AFTD.Prelude
import AFTD.Kb.Tcs.IsHypercubeResolvingSet

/-!
# hypercube_metric_dimension

Topic: combinatorics   Node: f7eeecab6d37

Provenance: formalization of a published result. Source: arXiv:2612.39091, Sec. 1

The metric dimension of the n-dimensional binary hypercube is the infimum of cardinalities S.card over all resolving sets S : Finset (Fin n → Bool) satisfying is_hypercube_resolving_set n S.
-/

/-- The metric dimension of the binary hypercube {0, 1}^n is the minimum cardinality of a resolving set. -/
noncomputable def hypercube_metric_dimension (n : ℕ) : ℕ := sInf { k : ℕ | ∃ S : Finset (Fin n → Bool), is_hypercube_resolving_set n S ∧ S.card = k }
