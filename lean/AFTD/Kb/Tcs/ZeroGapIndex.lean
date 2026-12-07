import AFTD.Prelude

/-!
# zero_gap_index

Topic: combinatorics   Node: 50db48d50855

Provenance: helper lemma. step towards worst_case_zero_cyclic_insertion_upper_bound

For a binary word l with w ones (w >= 1) and an original position i, the index (mod w) of the cyclic zero-gap that receives a zero inserted after position i: number of ones in positions 0..i (mod w, with the w-1 offset to make it 0-based).
-/

/-- The cyclic zero-gap of a binary word that an insertion after position i falls into (arXiv:2612.05172, gap-index map p_z). -/
def zero_gap_index (l : List Bool) (w i : ℕ) : ℕ := ((l.take (i + 1)).count true + w - 1) % w
