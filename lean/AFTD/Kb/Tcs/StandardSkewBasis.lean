import AFTD.Prelude

/-!
# standard_skew_basis

Topic: algebraic_complexity   Node: ac91d690999d

Provenance: formalization of a published result. Source: arXiv:2612.24224, Section 4.1

The standard basis element K_{ij} = E_{ij} - E_{ji} of the Lie algebra so(b) of real skew-symmetric b x b matrices.
-/

/-- Standard basis element K_{ij} = E_{ij} - E_{ji} of the Lie algebra so(b). -/
def standard_skew_basis {b : ℕ} (i j : Fin b) : Matrix (Fin b) (Fin b) ℝ := open Matrix in
  of fun a c => (if a = i ∧ c = j then (1 : ℝ) else 0) - (if a = j ∧ c = i then 1 else 0)
