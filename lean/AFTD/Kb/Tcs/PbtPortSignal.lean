import AFTD.Prelude
import AFTD.Kb.Tcs.BellProj

/-!
# pbt_port_signal

Topic: quantum   Node: fc307969fe28

Provenance: formalization of a published result. Source: arXiv:2612.48981 §II.1 Eq. (1). The register basis consists of a port string and a final input coordinate. A dummy None in the spectator index marks the selected port.

Given natural n,d and a port j : Fin n, on the basis PbtBasis n d of pairs (x,c) with x : Fin n → Fin d and c : Fin d, pbt_port_signal n d j is the complex Bell projector on port j and the input, tensored with the identity on the spectators. Concretely take the Kronecker product of bell_proj d with the identity indexed by Fin n → Option (Fin d) and take its submatrix along the same map on both indices. That map sends (x,c) to ((x j,c), fun k => if k = j then none else some (x k)). PbtOp n d denotes the square complex matrix type on that basis.
-/

open scoped MatrixOrder ComplexOrder Matrix Kronecker
abbrev PbtBasis (n d : ℕ) := (Fin n → Fin d) × Fin d
abbrev PbtOp (n d : ℕ) := Matrix (PbtBasis n d) (PbtBasis n d) ℂ

noncomputable def pbt_port_signal (n d : ℕ) (j : Fin n) : PbtOp n d :=
  let e := fun x : PbtBasis n d =>
    ((x.1 j, x.2), fun k => if k = j then none else some (x.1 k))
  ((bell_proj d) ⊗ₖ (1 : Matrix (Fin n → Option (Fin d)) (Fin n → Option (Fin d)) ℂ)).submatrix e e
