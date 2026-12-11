import AFTD.Prelude
import AFTD.Kb.Tcs.TournamentIsParityColoured
import AFTD.Kb.Tcs.TournamentInDegree
import AFTD.Kb.Tcs.OrientedOverlapMultiplicityBudget

/-!
# tournament_is_parity_coloured_singleton

Topic: combinatorics   Node: 3c5a8440f5d3

Provenance: helper lemma. arXiv:2612.14000 Section 1.1

In any directed graph T on a type V with decidable equality and for any sign assignment σ : V → ℝ, every singleton vertex set {u} is parity-coloured.
-/

/-- Every singleton set is parity-coloured. -/
theorem tournament_is_parity_coloured_singleton {V : Type*} [DecidableEq V] (T : Digraph V) (σ : V → ℝ) (u : V) :
    tournament_is_parity_coloured T σ {u} := by first | exact oriented_overlap_multiplicity_budget | (apply oriented_overlap_multiplicity_budget <;> assumption) | (apply oriented_overlap_multiplicity_budget <;> simp_all) | simpa using oriented_overlap_multiplicity_budget | (simp only [tournament_is_parity_coloured] at *; first | exact oriented_overlap_multiplicity_budget | (apply oriented_overlap_multiplicity_budget <;> assumption) | (apply oriented_overlap_multiplicity_budget <;> simp_all) | simpa using oriented_overlap_multiplicity_budget)
