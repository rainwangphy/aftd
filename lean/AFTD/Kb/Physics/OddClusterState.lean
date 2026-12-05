import AFTD.Prelude

/-!
# odd_cluster_state

Topic: quantum_mechanics   Node: 7a42bb3efdaf

Provenance: formalization of a published result. Source: arXiv:2508.09259, Sec. V

The real-valued state vector odd_cluster_state n : (Fin n → Bool) → ℝ of the one-dimensional cluster chain on n qubits in the computational basis, assigning to each Boolean string b : Fin n → Bool the real amplitude (-1)^phase / Real.sqrt (2^n), where phase is the sum over i : Fin (n - 1) of 1 if b(i) and b(i+1) are both true, and 0 otherwise.
-/

/-- The real-valued 1D open-chain cluster state vector on n qubits in the computational basis. -/
noncomputable def odd_cluster_state (n : ℕ) (b : Fin n → Bool) : ℝ :=
  let phase : ℤ := ∑ i : Fin (n - 1),
    if b ⟨i.val, by omega⟩ && b ⟨i.val + 1, by omega⟩ then (1 : ℤ) else 0
  ((-1 : ℝ) ^ phase) / Real.sqrt ((2 : ℝ) ^ n)
