import AFTD.Prelude
import AFTD.Kb.Tcs.CosetProb
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.F

/-!
# coset_entropy

Topic: information   Node: d35d09bbcb3e

Provenance: formalization of a published result. Source: arXiv:2612.27233 Sec. IV

The Shannon entropy in nats of the coset distribution of Pauli errors modulo a linear code W in V n 2 under the depolarizing channel with parameter q.
-/

open scoped BigOperators Real in
/-- Shannon entropy in nats of the coset distribution of Pauli errors modulo a linear code W. -/
noncomputable def coset_entropy {n : ℕ} (q : ℝ) (W : Submodule (F 2) (V n 2)) : ℝ :=
  open Classical in
  - ∑ c : V n 2 ⧸ W,
    let p := coset_prob q W c
    if p = 0 then 0 else p * Real.log p
