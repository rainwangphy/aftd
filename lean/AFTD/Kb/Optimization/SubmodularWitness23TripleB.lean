import AFTD.Prelude
import AFTD.Kb.Optimization.SubmodularWitness23

/-!
# submodular_witness23_triple_B

Topic: submodular   Node: 34637873009f

Provenance: helper lemma. step towards submodular_sign_sweep_approximation_ratio_upper_bound

For a triple of positions a < b < c of the three A-items, the number of B-items preceding at most one A-item: positions 0,…,a−1 have 0 A-items before them (a of them), positions a+1,…,b−1 have 1 (b−1−a of them), so the total is b − 1 (and 0 if a < b < c fails).
-/

/-- Closed form for the B-count as a function of the positions of the three A-items. -/
def submodular_witness23_triple_B (a b c : Fin 23) : ℕ := if a < b ∧ b < c then (b : ℕ) - 1 else 0
