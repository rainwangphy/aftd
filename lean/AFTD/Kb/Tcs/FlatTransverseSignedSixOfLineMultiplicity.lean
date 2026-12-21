import AFTD.Prelude
import AFTD.Kb.Tcs.FlatBinaryResidueClose
import AFTD.Kb.Tcs.FlatBinarySixClique
import AFTD.Kb.Tcs.FlatTransverseSixOfNoStar
import AFTD.Kb.Tcs.FlatBinaryFourMeeting
import AFTD.Kb.Tcs.FlatBinarySliceIncompatibility
import AFTD.Kb.Tcs.FlatBinarySixLineCompletion
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.FlatTransverseEnergy
import AFTD.Kb.Tcs.FlatTransversePair

/-!
# flat_transverse_signed_six_of_line_multiplicity

Topic: quantum   Node: 2c9b26d5d878

Provenance: original. Related work: OP-4076. Theorem 2 of arXiv:2610.36076 characterizes flat Pauli selections. The gap for the elliptic family and the signed commuting threshold in higher dimensions are in the knowledge base.

Let r,m be natural numbers, A,B : QUniform.Fam r m and c real. Assume ProbeSpace.Rich A (every selected commuting line in a binary signature chart has a nonzero orthogonal coset with at least two selected labels). Suppose r=64, c*r=7, flat_transverse_pair A B c holds and for all i,j either A i * A j = A j * A i or A i * A j = -(A j * A i). Then 2*c*(∑ i, (B i * B i).trace.re) ≤ 4*flat_transverse_energy A B. Moreover, 4*flat_transverse_energy A B = 2*c*(∑ i, (B i * B i).trace.re) if and only if there exists X : QUniform.Mat r, Hermitian and traceless, with (A i * X).trace = 0 for every i and ((A i * A j + A j * A i) * X).trace = 0 for every i,j and B i = A i * X + X * A i for every i.
-/

open Matrix QUniform in
open scoped Matrix in
theorem flat_transverse_signed_six_of_line_multiplicity {r m : ℕ} {A B : Fam r m} {c : ℝ}
    (rich : ProbeSpace.Rich A) (hr : r=64) (hc : c*r=7) (hab : flat_transverse_pair A B c)
    (hs : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i)) :
    2*c*(∑ i, (B i * B i).trace.re) ≤ 4 * flat_transverse_energy A B ∧
    (4 * flat_transverse_energy A B = 2*c*(∑ i, (B i * B i).trace.re) ↔
      ∃ X : Mat r, X.IsHermitian ∧ X.trace = 0 ∧ (∀ i, (A i * X).trace = 0) ∧
        (∀ i j, ((A i * A j + A j * A i) * X).trace = 0) ∧
        ∀ i, B i = A i * X + X * A i) := by
  exact flat_transverse_six_of_no_star flat_six_qubit_no_star rich hr hc hab hs
