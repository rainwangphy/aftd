import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainThermodynamicDispersion
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain

/-!
# perfect_cradle_symmetric_min_dispersion

Topic: classical_mechanics   Node: 7e83ae9877e0

Provenance: formalization of a published result. Source: knowledgebase, OP-3735

For natural numbers n and D, perfect_cradle_symmetric_min_dispersion n D is defined as the real infimum sInf of the set of all spring_chain_thermodynamic_dispersion n m k for m : Fin (n + 1) → ℝ and k : Fin n → ℝ satisfying is_odd_gap_symmetric_spring_chain n D m k.
-/

/-- Infimum of thermodynamic dispersion F_n over reflection-symmetric odd-gap spring chains. -/
noncomputable def perfect_cradle_symmetric_min_dispersion (n D : ℕ) : ℝ := sInf { spring_chain_thermodynamic_dispersion n m k | (m : Fin (n + 1) → ℝ) (k : Fin n → ℝ) (_ : is_odd_gap_symmetric_spring_chain n D m k) }
