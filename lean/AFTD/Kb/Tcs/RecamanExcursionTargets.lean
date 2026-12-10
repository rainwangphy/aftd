import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanExcursionN
import AFTD.Kb.Tcs.RecamanExcursionT
import AFTD.Kb.Tcs.RecamanExcursionM
import AFTD.Kb.Tcs.RecamanExcursionP
import AFTD.Kb.Tcs.RecamanExcursionB
import AFTD.Kb.Tcs.RecamanExcursionD

/-!
# recaman_excursion_targets

Topic: combinatorics   Node: 58c2e7598546

Provenance: helper lemma. step towards recaman_one_height_one_sided_ratio_unbounded

The set of target step indices: for each block c<T and tail position ell<m, the index 2p + c*B + 2d + 1 + 2*ell, as a finite set of step indices.
-/

open Classical in
/-- Set of target step indices of the Recaman excursion word. -/
noncomputable def recaman_excursion_targets (K : ℕ) : Finset (Fin (recaman_excursion_N K)) := Finset.univ.filter (fun i : Fin (recaman_excursion_N K) =>
    ∃ c < recaman_excursion_T K, ∃ ell < recaman_excursion_m K,
      (i : ℕ) = 2 * recaman_excursion_p K + c * recaman_excursion_B K
        + 2 * recaman_excursion_d K + 1 + 2 * ell)
