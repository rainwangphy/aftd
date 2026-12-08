import AFTD.Prelude

/-!
# residue_trap_chain_bound

Topic: elementary_number_theory   Node: 224e375b0a0e

Provenance: formalization of a published result. Source: arXiv:2612.07791 Remark 8.1

For any real parameters w, β, γ, θ, the three core residue-trap inequalities θ ≥ β + 1, γ ≥ 10 * θ + 1, and w * β ≥ γ + 2 imply β * (w - 10) ≥ 13.
-/

/-- Chaining the three core residue-trap inequalities yields β(w - 10) ≥ 13. -/
theorem residue_trap_chain_bound (w β γ θ : ℝ)
    (h1 : θ ≥ β + 1) (h2 : γ ≥ 10 * θ + 1) (h3 : w * β ≥ γ + 2) :
    β * (w - 10) ≥ 13 := by
  nlinarith
