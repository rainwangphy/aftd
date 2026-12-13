import AFTD.Prelude

/-!
# qubit_compression_loss

Topic: quantum   Node: 01734bb8b5e9

Provenance: formalization of a published result. Source: arXiv:2612.14414 (Rank-two scalar compressions and the dimension threshold for a correctable qubit), Eq. (3): the loss f(Q) = sum_j ||tl(Q^dagger A_j Q)||^2 measuring how far the compressions to the two-frame Q are from scalars; the Lean takes arbitrary finite index types and does not require Q to be a frame.

With ι and n arbitrary types carrying Fintype instances (implicit arguments; no DecidableEq is assumed), qubit_compression_loss takes, in this order, a family A : ι → Matrix n n ℂ and a matrix Q : Matrix n (Fin 2) ℂ, and returns the real number ∑ over j : ι of the real part of trace(X_jᴴ * X_j), where M_j = Qᴴ * A j * Q is a 2 by 2 complex matrix (ᴴ is the conjugate transpose) and X_j = M_j − (trace(M_j) / 2) • 1 is its traceless part. No hypothesis on A or Q is built into the definition.
-/

noncomputable def qubit_compression_loss {ι n : Type*} [Fintype ι] [Fintype n]
    (A : ι → Matrix n n ℂ) (Q : Matrix n (Fin 2) ℂ) : ℝ :=
  ∑ j, (((Q.conjTranspose * A j * Q - ((Q.conjTranspose * A j * Q).trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).conjTranspose *
    (Q.conjTranspose * A j * Q - ((Q.conjTranspose * A j * Q).trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace).re
