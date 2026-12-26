import AFTD.Prelude
import AFTD.Kb.Tcs.IsDeterministicSymmetricStrongWTTriple

/-!
# det_sym_strong_wt_energy_product_infimum

Topic: combinatorics   Node: c2e2ec1ab540

Provenance: formalization of a published result. Source: arXiv:2612.41028 Sec. 4, Remark 2

The infimum of 2 * Real.sqrt (α * β) over all deterministic atomwise-symmetric strong window-and-table triples (υ, α, β).
-/

/-- Infimum of 2*sqrt(α*β) over all deterministic, atomwise-symmetric, strong WT triples. -/
noncomputable def det_sym_strong_wt_energy_product_infimum : ℝ := sInf { x : ℝ | ∃ υ α β, IsDeterministicSymmetricStrongWTTriple υ α β ∧ x = 2 * Real.sqrt (α * β) }
