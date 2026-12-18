import AFTD.Prelude
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Wt

/-!
# coset_prob

Topic: information   Node: dbf357955cf5

Provenance: formalization of a published result. Source: arXiv:2612.27233 Sec. IV

For a linear code W in the symplectic space V n 2 and noise parameter q, coset_prob q W c is the total probability under the depolarizing Pauli error law of all errors in the coset c.
-/

open scoped BigOperators Real in
/-- Total probability of a coset of a linear code under depolarizing Pauli noise. -/
noncomputable def coset_prob {n : ℕ} (q : ℝ) (W : Submodule (F 2) (V n 2)) (c : V n 2 ⧸ W) : ℝ :=
  open Classical in
  ∑ v : V n 2, if Submodule.Quotient.mk v = c then (1 - q) ^ (n - wt v) * (q / 3) ^ (wt v) else 0
