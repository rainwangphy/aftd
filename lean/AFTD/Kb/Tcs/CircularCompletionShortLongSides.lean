import AFTD.Prelude
import AFTD.Kb.Tcs.CircularSplitSides

/-!
# circular_completion_short_long_sides

Topic: combinatorics   Node: 6f6d9e165667

Provenance: helper lemma. step towards two_weakly_compatible_circular_completion_exact_maximum

The basic circular completion of Fin n with respect to a label z: all circular split sides (so all cyclic intervals and the empty split), together with all 2-element sets avoiding z and all (n−2)-element sets avoiding z.
-/

/-- Basic part of a circular completion: circular splits plus all 2-sets and co-singletons avoiding the anchor z. -/
def circular_completion_short_long_sides {n : ℕ} (z : Fin n) : Finset (Finset (Fin n)) := (circular_split_sides n ∪ ((Finset.univ : Finset (Fin n)).erase z).powersetCard 2) ∪
    ((Finset.univ : Finset (Fin n)).erase z).powersetCard (n - 2)
