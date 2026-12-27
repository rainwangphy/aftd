import AFTD.Prelude

/-!
# is_downward_closed_with_singletons

Topic: online_algorithms   Node: 611f8281bff1

Provenance: formalization of a published result. Source: arXiv:2612.39816, Section 2

For an implicit natural number m, a family ℱ : Finset (Finset (Fin m)) is downward-closed and contains all singletons if its coercion to Set (Finset (Fin m)) is an order lower set under inclusion (IsLowerSet) and for every index i : Fin m, the singleton {i} belongs to ℱ.
-/

/-- A family of subsets of Fin m that is downward-closed and contains all singletons. -/
def is_downward_closed_with_singletons {m : ℕ} (ℱ : Finset (Finset (Fin m))) : Prop :=
  IsLowerSet (ℱ : Set (Finset (Fin m))) ∧ ∀ i : Fin m, {i} ∈ ℱ
