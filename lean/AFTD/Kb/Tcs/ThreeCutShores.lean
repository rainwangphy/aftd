import AFTD.Prelude
import AFTD.Kb.Tcs.MultigraphCutSize
import AFTD.Kb.Tcs.Multigraph

/-!
# three_cut_shores

Topic: combinatorics   Node: 2627da94f963

Provenance: formalization of a published result. Source: arXiv:2612.07810, Section 5.1

The family C_3 of 3-edge cut shores of a multigraph G is the set of all nonempty proper subsets S ⊊ V such that |δ(S)| = 3.
-/

/-- The family C_3 of 3-edge global cut shores: nonempty proper subsets with cut size 3. -/
def three_cut_shores {V : Type*} [Fintype V] [DecidableEq V] (G : Multigraph V) : Set (Finset V) := {S : Finset V | S.Nonempty ∧ S ≠ Finset.univ ∧ multigraph_cut_size G S = 3}
