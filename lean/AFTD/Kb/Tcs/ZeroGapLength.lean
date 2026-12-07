import AFTD.Prelude
import AFTD.Kb.Tcs.ZeroGapIndex

/-!
# zero_gap_length

Topic: combinatorics   Node: 756f52e86f64

Provenance: helper lemma. step towards worst_case_zero_cyclic_insertion_upper_bound

The k-th cyclic zero-gap length of a binary word l with w ones is the number of positions i whose gap index is k and which carry a zero.
-/

/-- Length of the k-th cyclic zero-gap of a binary word (arXiv:2612.05172, gamma(z)). -/
def zero_gap_length (l : List Bool) (w k : ℕ) : ℕ := ((Finset.range l.length).filter (fun i => zero_gap_index l w i = k ∧ l.getD i false = false)).card
