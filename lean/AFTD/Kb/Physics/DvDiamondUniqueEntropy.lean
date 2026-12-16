import AFTD.Prelude
import AFTD.Kb.Physics.DvDiamondPrefixCount

/-!
# dv_diamond_unique_entropy

Topic: quantum_mechanics   Node: 24cadbbc5ea8

Provenance: formalization of a published result. Source: OP-3628

For repeater width k : ℕ, dv_diamond_unique_entropy k is defined via Filter.limUnder Filter.atTop as the limit of (fun n : ℕ => Real.log (dv_diamond_prefix_count k n : ℝ) / (n : ℝ)).
-/

/-- Topological entropy h_k of the unique schedule language U_k. -/
noncomputable def dv_diamond_unique_entropy (k : ℕ) : ℝ := Filter.limUnder Filter.atTop (fun n : ℕ => Real.log (dv_diamond_prefix_count k n : ℝ) / (n : ℝ))
