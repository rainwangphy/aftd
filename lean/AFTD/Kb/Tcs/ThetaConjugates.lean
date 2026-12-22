import AFTD.Prelude

/-!
# theta_conjugates

Topic: combinatorics   Node: ba476be3daf0

Provenance: formalization of a published result. Source: arXiv:2612.29551 Section 2

The set of θ-conjugates of a word w under an antimorphic involution θ is the set of words of the form θ(v)u where w = uv.
-/

/-- The set of theta-conjugates of a word w under an antimorphic involution θ. -/
def theta_conjugates {α : Type*} (θ : List α → List α) (w : List α) : Set (List α) := { c | ∃ u v, w = u ++ v ∧ c = θ v ++ u }
