import AFTD.Prelude

/-!
# is_partial_allocation

Topic: fair_division   Node: f10d0d75ea51

Provenance: formalization of a published result. Source: arXiv:2612.42896 Section 2.2, p. 3

A profile of bundles A : N → Finset M is a partial allocation of items M to agents N if distinct agents receive pairwise disjoint sets of items.
-/

/-- A partial allocation assigns pairwise disjoint bundles of items to distinct agents. -/
def is_partial_allocation {M N : Type} (A : N → Finset M) : Prop :=
  ∀ i j, i ≠ j → Disjoint (A i) (A j)
