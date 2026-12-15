import AFTD.Prelude
import AFTD.Kb.Physics.DvWordMap

/-!
# dv_word_multiplier

Topic: quantum_mechanics   Node: ea42550fc8d4

Provenance: formalization of a published result. Source: arXiv:2612.01750, Example 4.29

For an integer width k and binary word w : List Bool, the geometric multiplier M_k(w) is (deriv (dv_word_map k w) r) ^ (1 / (w.length : ℝ)), where r in (0, 1) is chosen via Classical.epsilon to satisfy dv_word_map k w r = r.
-/

open scoped Classical in
/-- The geometric-mean critical multiplier M_k(w) = (G_w'(r_w))^(1/n) at the interior fixed point. -/
noncomputable def dv_word_multiplier (k : ℕ) (w : List Bool) : ℝ :=
  let r := Classical.epsilon (fun x => x ∈ Set.Ioo (0 : ℝ) 1 ∧ dv_word_map k w x = x)
  (deriv (dv_word_map k w) r) ^ ((1 : ℝ) / (w.length : ℝ))
