import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NatSubtractionDiff

/-!
# nat_subtraction_defect

Topic: combinatorial_games   Node: c85f627999ea

Provenance: formalization of a published result. Source: arXiv:2612.03786

For subsets W and S of ℕ, nat_subtraction_defect W S is the set of positive positions w ∈ W that can be written as s - m with s ∈ S and m not in the nonnegative difference set of W.
-/

/-- The defect set D(W) of positive P-positions in (S - M) ∩ W. -/
def nat_subtraction_defect (W S : Set ℕ) : Set ℕ := {w ∈ nat_subtraction_diff S (nat_subtraction_diff W W)ᶜ ∩ W | 0 < w}
