import AFTD.Prelude

/-!
# qrac_parity_operator

Topic: quantum   Node: 18cef60d178a

Provenance: formalization of a published result. Source: arXiv:2612.05055, Appendix F.1: the operator C = Z_1 Z_2 ... Z_n (parity in the computational basis)

With n : ℕ, qrac_parity_operator n is the complex matrix indexed by (Fin n → Bool) × (Fin n → Bool) equal to Matrix.diagonal of the function sending a bit string x : Fin n → Bool to (1 : ℂ) if the number of coordinates k : Fin n with x k = true is even (Even of the card of Finset.univ.filter (fun k => x k = true)), and to -1 otherwise. It is the product Z_1 Z_2 ... Z_n of all Pauli Z operators on n qubits.
-/

noncomputable def qrac_parity_operator (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := Matrix.diagonal (fun x : Fin n → Bool => if Even (Finset.univ.filter (fun k : Fin n => x k = true)).card then (1:ℂ) else -1)
