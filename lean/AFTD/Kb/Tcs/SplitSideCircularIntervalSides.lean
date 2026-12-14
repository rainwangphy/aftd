import AFTD.Prelude

/-!
# split_side_circular_interval_sides

Topic: combinatorics   Node: 21301b5a0a5b

Provenance: helper lemma. step towards one_anchor_free_split_system_exact_maximum

For a label z and a list l of labels, the family of sides of all cyclic intervals of l (blocks of consecutive entries, cyclically, including the empty block), each normalised to the side omitting z: an interval containing z is replaced by its complement. Intended for l a permutation of Fin n, it is then the circular split system read in the cyclic order l.
-/

/-- Split sides of all cyclic intervals of the cyclic order l, normalised to omit the label z. -/
def split_side_circular_interval_sides {n : ℕ} (z : Fin n) (l : List (Fin n)) : Finset (Finset (Fin n)) := ((Finset.range (l.length + 1)) ×ˢ (Finset.range (l.length + 1))).image (fun p => let B : Finset (Fin n) := ((l.drop p.1 ++ l).take p.2).toFinset; if z ∈ B then (Finset.univ : Finset (Fin n)) \ B else B)
