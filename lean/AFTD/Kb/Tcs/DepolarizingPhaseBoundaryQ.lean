import AFTD.Prelude
import AFTD.Kb.Tcs.PlasticConstant

/-!
# depolarizing_phase_boundary_q

Topic: information   Node: cb179fb574aa

Provenance: formalization of a published result. Source: arXiv:2612.27233, Eq. (10)

The depolarizing channel local phase boundary q_b is defined as (3/4) * (2 - plastic_constant^2).
-/

/-- The depolarizing channel local phase boundary q_b in terms of the plastic constant rho. -/
noncomputable def depolarizing_phase_boundary_q : ℝ := (3 / 4) * (2 - plastic_constant ^ 2)
