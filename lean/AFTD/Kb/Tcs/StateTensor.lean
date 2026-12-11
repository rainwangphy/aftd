import AFTD.Prelude

/-!
# stateTensor

Topic: quantum   Node: 9d1b8ba7e389

Provenance: formalization of a published result. Source: arXiv:2612.13839, Appendix B

The tensor product of two single-qubit state vectors |psi> and |phi> represented in the two-qubit computational basis |00>, |01>, |10>, |11>.
-/

/-- The tensor product of two single-qubit state vectors as a 4-vector in the computational basis. -/
noncomputable def stateTensor (ψ ϕ : Fin 2 → ℂ) : Fin 4 → ℂ := ![ψ 0 * ϕ 0, ψ 0 * ϕ 1, ψ 1 * ϕ 0, ψ 1 * ϕ 1]
