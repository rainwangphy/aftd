import AFTD.Prelude

/-!
# pure_qubit_projector

Topic: quantum_mechanics   Node: 99711a17910f

Provenance: formalization of a published result. Source: arXiv:2612.06097

The rank-one density matrix (projection operator) on C^2 corresponding to a qubit state vector psi.
-/

/-- Pure state density matrix projector on a qubit. -/
def pure_qubit_projector (ψ : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => ψ i * star (ψ j)
