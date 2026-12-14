import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatibleDecidable

/-!
# two_weakly_compatible_triple_max

Topic: combinatorics   Node: 54affcb904b9

Provenance: formalization of a published result. Source: OP-3552; arXiv:2612.01710

The maximum cardinality M(n) of a 2-weakly compatible family of 3-element subsets on Fin n.
-/

/-- The maximum cardinality M(n) of a 2-weakly compatible family of triples on Fin n. -/
noncomputable def two_weakly_compatible_triple_max (n : ℕ) : ℕ :=
  Finset.sup
    ((Finset.powerset (Finset.powerset (Finset.univ : Finset (Fin n)))).filter fun H =>
      (∀ B ∈ H, B.card = 3) ∧ split_sides_two_weakly_compatible H)
    Finset.card
