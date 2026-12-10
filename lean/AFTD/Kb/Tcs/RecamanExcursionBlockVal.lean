import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanExcursionD
import AFTD.Kb.Tcs.RecamanExcursionM

/-!
# recaman_excursion_block_val

Topic: combinatorics   Node: f2206be1b226

Provenance: helper lemma. step towards recaman_one_height_one_sided_ratio_unbounded

The closed-form walk height at block offset r: -r for r≤d, r-2d for d<r≤2d+1, 1 or 2 by parity in the alternating tail, and 0 at the block end r>2d+1+2m.
-/

/-- Closed-form walk value at block offset r of one block of the Recaman excursion word. -/
def recaman_excursion_block_val (K r : ℕ) : ℤ := if r ≤ recaman_excursion_d K then -(r : ℤ)
  else if r ≤ 2 * recaman_excursion_d K + 1 then (r : ℤ) - 2 * (recaman_excursion_d K : ℤ)
  else if r ≤ 2 * recaman_excursion_d K + 1 + 2 * recaman_excursion_m K then
    (if (r - (2 * recaman_excursion_d K + 1)) % 2 = 0 then (1 : ℤ) else 2)
  else 0
