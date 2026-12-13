import AFTD.Prelude
import AFTD.Kb.Physics.OddClusterState

/-!
# thermal_cluster_path_state

Topic: statistical_mechanics   Node: 5760d48772ae

Provenance: formalization of a published result. Source: OP-3533; arXiv:1107.4863

For n : ℕ and p : ℝ, thermal_cluster_path_state n p is the matrix of type Matrix (Fin n → Bool) (Fin n → Bool) ℂ given by the sum over S ∈ (Finset.univ : Finset (Fin n)).powerset of ((p ^ S.card * (1 - p) ^ (n - S.card) : ℝ) : ℂ) • (fun x y => pauli_z_cluster S x * star (pauli_z_cluster S y)), where pauli_z_cluster S x = (if (∑ i ∈ S, if x i then 1 else 0) % 2 = 1 then (-1 : ℂ) else 1) * (odd_cluster_state n x : ℂ).
-/

/-- The thermal cluster state on the open path of n qubits subject to independent Pauli Z noise with parameter p. -/
noncomputable def thermal_cluster_path_state (n : ℕ) (p : ℝ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := open scoped BigOperators in
  let pauli_z_cluster : Finset (Fin n) → (Fin n → Bool) → ℂ := fun S x =>
    (if (∑ i ∈ S, if x i then 1 else 0) % 2 = 1 then (-1 : ℂ) else 1) * (odd_cluster_state n x : ℂ)
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
    ((p ^ S.card * (1 - p) ^ (n - S.card) : ℝ) : ℂ) •
    (fun (x y : Fin n → Bool) => pauli_z_cluster S x * star (pauli_z_cluster S y))
