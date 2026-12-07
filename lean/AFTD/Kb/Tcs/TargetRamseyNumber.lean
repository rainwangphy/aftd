import AFTD.Prelude
import AFTD.Kb.Tcs.TargetRamseyProperty

/-!
# target_ramsey_number

Topic: combinatorics   Node: 1c3026245d54

Provenance: formalization of a published result. Source: arXiv:2612.02508 Definition 1.1 (Smallest Counterexamples for Target Ramsey Numbers)

For a simple graph G on vertex type V, the target Ramsey number target_ramsey_number G is the infimum in ℕ of the set of natural numbers n such that target_ramsey_property G n holds.
-/

/-- The target Ramsey number of a simple graph G is the least n such that target_ramsey_property G n holds. -/
noncomputable def target_ramsey_number {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | target_ramsey_property G n}
