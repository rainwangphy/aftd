import AFTD.Prelude

/-!
# residue_trap_unsat_le_ten

Topic: elementary_number_theory   Node: 352cdce7e6bd

Provenance: formalization of a published result. Source: arXiv:2612.07791 Remark 8.1

For any real parameters w, β, γ, θ with w ≤ 10 and β > 0, the three core residue-trap inequalities θ ≥ β + 1, γ ≥ 10 * θ + 1, and w * β ≥ γ + 2 cannot hold simultaneously (they imply False).
-/

/-- For width w ≤ 10 (order k ≤ 11), the residue-trap counting inequalities cannot be satisfied by any positive β. -/
theorem residue_trap_unsat_le_ten (w β γ θ : ℝ) (hw : w ≤ 10) (hβ : 0 < β)
    (h1 : θ ≥ β + 1) (h2 : γ ≥ 10 * θ + 1) (h3 : w * β ≥ γ + 2) : False := by
  nlinarith
