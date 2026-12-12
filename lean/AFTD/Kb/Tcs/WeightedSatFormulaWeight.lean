import AFTD.Prelude
import AFTD.Kb.Tcs.WeightedSatClause

/-!
# weighted_sat_formula_weight

Topic: approximation   Node: d52ccbfb9ea8

Provenance: formalization of a published result. Source: arXiv:2612.14603, A Self-Contained 4/5-Approximation for General Weighted MAX-SAT, Appendix A.1 (satWeight, with evalLit and evalClause unfolded)

With n : ℕ implicit, takes in this order a formula F : List (WeightedSatClause n) and an assignment σ : Fin n → Bool, and returns the real number: the sum over the clauses C of the list F (with multiplicity, as `(F.map ...).sum`) of C.weight if some literal l in C.lits has σ l.1 = l.2 (written `C.lits.any (fun l => σ l.1 == l.2)`), and 0 otherwise. This is the total weight of the clauses satisfied by σ.
-/

noncomputable def weighted_sat_formula_weight {n : ℕ} (F : List (WeightedSatClause n)) (σ : Fin n → Bool) : ℝ :=
  (F.map fun C => if C.lits.any (fun l => σ l.1 == l.2) then C.weight else 0).sum
