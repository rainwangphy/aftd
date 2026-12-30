import AFTD.Prelude
import AFTD.Kb.Optimization.SubmodularWitness23

/-!
# submodular_witness23_triple_A

Topic: submodular   Node: 66d7c26b5f68

Provenance: helper lemma. step towards submodular_sign_sweep_approximation_ratio_upper_bound

For a triple of positions a < b < c, the number of the three A-items at these positions that precede at most 6 B-items, namely 1[a ≤ 6] + 1[b ≤ 7] + 1[c ≤ 8] (and 0 if a < b < c fails).
-/

/-- Closed form for the A-count as a function of the positions of the three A-items. -/
def submodular_witness23_triple_A (a b c : Fin 23) : ℕ := if a < b ∧ b < c then
    (if (a : ℕ) ≤ 6 then 1 else 0) + (if (b : ℕ) ≤ 7 then 1 else 0) +
      (if (c : ℕ) ≤ 8 then 1 else 0)
  else 0
