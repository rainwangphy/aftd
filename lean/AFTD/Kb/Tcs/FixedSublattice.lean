import AFTD.Prelude

/-!
# fixed_sublattice

Topic: combinatorics   Node: c69ddbc0b82f

Provenance: formalization of a published result. Source: arXiv:2612.45590 Definition 1.3, Eq (1.1)

Given a natural number d, a lattice L, a family of order isomorphisms s : Fin d → L ≃o L, and a finset I : Finset (Fin d), fixed_sublattice s I is the bundled Sublattice L whose carrier is { x : L | ∀ i ∈ I, s i x = x }.
-/

/-- The fixed sublattice of an order isomorphism family at an index finset. -/
def fixed_sublattice {d : ℕ} {L : Type*} [Lattice L] (s : Fin d → L ≃o L) (I : Finset (Fin d)) :
    Sublattice L where
  carrier := { x | ∀ i ∈ I, s i x = x }
  supClosed' := by
    intro a ha b hb i hi
    simp [map_sup, ha i hi, hb i hi]
  infClosed' := by
    intro a ha b hb i hi
    simp [map_inf, ha i hi, hb i hi]
