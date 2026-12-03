import AFTD.Prelude
import AFTD.Kb.Tcs.IsHittingSet

/-!
# isMinimalHittingSet

Topic: graphs   Node: 9571b13a3d43

Provenance: formalization of a published result. Source: arXiv:2612.00371 Section 2

For a type α with decidable equality, given a finite family ℱ of finite subsets of α and a finite subset T of α, isMinimalHittingSet ℱ T asserts that isHittingSet ℱ T holds and for every S ∈ T.powerset with S ≠ T, ¬ isHittingSet ℱ S.
-/

/-- A minimal hitting set for ℱ is a hitting set no proper subset of which is a hitting set. -/
def isMinimalHittingSet {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) (T : Finset α) : Prop :=
  isHittingSet ℱ T ∧ ∀ S ∈ T.powerset, S ≠ T → ¬ isHittingSet ℱ S
