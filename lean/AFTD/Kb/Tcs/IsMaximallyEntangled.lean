import AFTD.Prelude

/-!
# is_maximally_entangled

Topic: quantum   Node: 47f46a53b78e

Provenance: formalization of a published result. Source: arXiv:2612.09574 "Maximally entangled states are non-displaceable in prime-power local dimensions", Section 2.2

A bipartite state ψ on d × d is maximally entangled if its reduced density matrix on the first subsystem equals (1 / card d) times the identity matrix.
-/

open Matrix in
/-- A bipartite state is maximally entangled if its reduced density matrix on the first subsystem is maximally mixed. -/
def is_maximally_entangled {d : Type*} [Fintype d] [DecidableEq d] (ψ : d × d → ℂ) : Prop :=
  Matrix.of (fun i i' => ∑ j, ψ (i, j) * star (ψ (i', j))) = ((1 / Fintype.card d : ℂ) • 1 : Matrix d d ℂ)
