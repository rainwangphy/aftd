import AFTD.Prelude

/-!
# depolarizing_stabilizer_threshold_q

Topic: information   Node: ef59436be7d6

Provenance: formalization of a published result. Source: arXiv:2612.27233 Thm V.13

The stabilizer code threshold parameter q_s = (2 - Real.sqrt 3) / 4.
-/

/-- The stabilizer code threshold noise parameter q_s = (2 - Real.sqrt 3) / 4. -/
noncomputable def depolarizing_stabilizer_threshold_q : ℝ := (2 - Real.sqrt 3) / 4
