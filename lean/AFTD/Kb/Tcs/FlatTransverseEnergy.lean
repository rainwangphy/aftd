import AFTD.Prelude

/-!
# flat_transverse_energy

Topic: quantum   Node: d3efff504d79

Provenance: helper lemma. OP-4076, definition of the squared Hilbert–Schmidt norm of the symmetric tensor compression.

For natural r,m and families A,B of m complex r by r matrices, let W be the coordinate swap on the tensor square, P=(I+W)/2 and T=P(∑ᵢ Aᵢ ⊗ Bᵢ)P. Define flat_transverse_energy A B as the real part of trace(Tᴴ T).
-/

noncomputable def flat_transverse_energy {r m : ℕ}
    (A B : Fin m → Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  let W : Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ :=
    Matrix.of fun i j => if i.swap = j then 1 else 0
  let P := (2 : ℂ)⁻¹ • (1 + W)
  let T := P * (∑ i, Matrix.kronecker (A i) (B i)) * P
  (T.conjTranspose * T).trace.re
