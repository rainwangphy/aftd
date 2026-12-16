import AFTD.Prelude
import AFTD.Kb.Physics.PerfectCradleSymmetricMinDispersion
import AFTD.Kb.Physics.IsRelaxedSpringChain
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.OddGapSymmetricSpringChainIsRelaxed
import AFTD.Kb.Physics.SpringChainThermodynamicDispersion

/-!
# perfect_cradle_relaxed_min_dispersion_le_symmetric

Topic: classical_mechanics   Node: 5a6e1a9fde61

Provenance: helper lemma. knowledgebase, OP-3735

For natural numbers n and D, if an odd-gap symmetric spring chain exists and the set of relaxed dispersions is bounded below, then the infimum of thermodynamic dispersion over relaxed chains is at most the infimum over odd-gap symmetric chains.
-/

/-- Relaxed minimum dispersion is at most symmetric minimum dispersion when the symmetric chain set is nonempty and relaxed dispersions are bounded below. -/
theorem perfect_cradle_relaxed_min_dispersion_le_symmetric (n D : ℕ)
    (h_nonempty : ∃ m k, is_odd_gap_symmetric_spring_chain n D m k)
    (h_bdd : BddBelow {x | ∃ m k, ∃ (_ : is_relaxed_spring_chain n D m k), spring_chain_thermodynamic_dispersion n m k = x}) :
    sInf {x | ∃ m k, ∃ (_ : is_relaxed_spring_chain n D m k), spring_chain_thermodynamic_dispersion n m k = x} ≤
      perfect_cradle_symmetric_min_dispersion n D := by
  unfold perfect_cradle_symmetric_min_dispersion
  apply csInf_le_csInf h_bdd
  · rcases h_nonempty with ⟨m, k, hmk⟩
    exact ⟨spring_chain_thermodynamic_dispersion n m k, m, k, hmk, rfl⟩
  · rintro x ⟨m, k, hmk, rfl⟩
    exact ⟨m, k, odd_gap_symmetric_spring_chain_is_relaxed n D m k hmk, rfl⟩
