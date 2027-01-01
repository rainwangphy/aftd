import AFTD.Prelude
import AFTD.Kb.Tcs.IsPosetSaturated

/-!
# poset_sat_star

Topic: combinatorics   Node: e23d8a64df86

Provenance: formalization of a published result. Source: arXiv:2612.44961 Sec. 1

The induced saturation number sat*(n, P) of a poset P is the minimum size of a P-saturated family of subsets of {0, ..., n-1}, defined as the infimum of the cardinalities of all P-saturated families in the Boolean lattice of subsets of {0, ..., n-1}.
-/

/-- The induced saturation number sat*(n, P) is the minimum size of a P-saturated family of subsets of Fin n. -/
noncomputable def poset_sat_star (n : ℕ) (P : Type*) [PartialOrder P] : ℕ := sInf {k : ℕ | ∃ F : Finset (Finset (Fin n)), is_poset_saturated P F ∧ F.card = k}
