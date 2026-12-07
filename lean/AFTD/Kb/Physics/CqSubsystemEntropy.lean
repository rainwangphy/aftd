import AFTD.Prelude
import AFTD.Kb.Physics.PureQubitProjector
import AFTD.Kb.Physics.QubitVonNeumannEntropy

/-!
# cq_subsystem_entropy

Topic: quantum_mechanics   Node: 9d57280a541c

Provenance: formalization of a published result. Source: arXiv:2612.06097, eq. (3.1)-(3.5)

For an ensemble of k classical 4-bit strings and pure qubit states with probabilities p, the von Neumann entropy of the subsystem consisting of classical registers I and the qubit Q.
-/

/-- Subsystem von Neumann entropy S(X_I Q) of a classical-qubit state. -/
noncomputable def cq_subsystem_entropy {k : ℕ} (p : Fin k → ℝ) (w : Fin k → Fin 4 → Bool)
    (ψ : Fin k → Fin 2 → ℂ) (I : Finset (Fin 4)) : ℝ :=
  ∑ z : (j : I) → Bool,
    let block : Matrix (Fin 2) (Fin 2) ℂ :=
      ∑ i : Fin k,
        if (∀ j : I, w i j = z j) then
          (p i : ℂ) • pure_qubit_projector (ψ i)
        else 0
    qubit_von_neumann_entropy block
