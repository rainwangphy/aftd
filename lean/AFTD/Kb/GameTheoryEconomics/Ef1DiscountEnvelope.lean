import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1RepairCurveBranch

/-!
# ef1_discount_envelope

Topic: fair_division   Node: e84da6c58793

Provenance: formalization of a published result. Source: arXiv:2612.18859, OP-4061

The EF1 discount repair envelope B(d) is the supremum of B_k(d) over all even integers k ≥ 2.
-/

/-- The envelope B(d) = max_{even k >= 2} B_k(d) for the EF1 single discount repair curve. -/
noncomputable def ef1_discount_envelope (d : ℝ) : ℝ :=
  sSup { ef1_repair_curve_branch d k | (k : ℕ) (_ : Even k ∧ 2 ≤ k) }
