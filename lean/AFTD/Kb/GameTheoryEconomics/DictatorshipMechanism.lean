import AFTD.Prelude

/-!
# dictatorship_mechanism

Topic: social_choice   Node: 1685c301ac82

Provenance: formalization of a published result. Source: arXiv:2612.38211 Section 3, Mechanism 2

Given types V and S, a dictator d : V, and a strategy profile s : V → S, the dictatorship mechanism dictatorship_mechanism d s selects the ballot s d submitted by voter d.
-/

/-- The dictatorship voting mechanism selects the candidate reported by a fixed dictator d. -/
def dictatorship_mechanism {V S : Type*} (d : V) (s : V → S) : S := s d
