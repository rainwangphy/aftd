import AFTD.Prelude

/-!
# pb_is_partition

Topic: fair_division   Node: 500dad4ff0fe

Provenance: formalization of a published result. Source: arXiv:2612.48002 Section 2

Given a finite type G with decidable equality and n agents indexed by Fin n, an allocation X : Fin n → Finset G is a partition if distinct agents receive disjoint bundles and the union of all bundles Finset.univ.biUnion X equals Finset.univ.
-/

/-- A family of bundles partitions all goods G. -/
def pb_is_partition {n : ℕ} {G : Type*} [DecidableEq G] [Fintype G] (X : Fin n → Finset G) : Prop := (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧ Finset.univ.biUnion X = Finset.univ
