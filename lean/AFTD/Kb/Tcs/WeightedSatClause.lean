import AFTD.Prelude

/-!
# WeightedSatClause

Topic: approximation   Node: b8b46248f95a

Provenance: formalization of a published result. Source: arXiv:2612.14603, A Self-Contained 4/5-Approximation for General Weighted MAX-SAT, Appendix A.1 (structure WeightedClause)

For n : ℕ, a weighted clause over n Boolean variables is a structure `WeightedSatClause n` with fields: `lits : List (Fin n × Bool)` (the literals, a pair (i, b) standing for the variable x_i if b = true and its negation if b = false), `weight : ℝ`, `weight_nonneg : 0 ≤ weight`, `lits_nonempty : lits ≠ []`, and `nodup_vars : (lits.map Prod.fst).Nodup` (the variables of the literals are pairwise distinct). A formula is a `List (WeightedSatClause n)`.
-/

structure WeightedSatClause (n : ℕ) where
  lits : List (Fin n × Bool)
  weight : ℝ
  weight_nonneg : 0 ≤ weight
  lits_nonempty : lits ≠ []
  nodup_vars : (lits.map Prod.fst).Nodup
