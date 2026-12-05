import AFTD.Prelude
import AFTD.Kb.Tcs.TriangleSupportMomentRowIdentities1
import AFTD.Kb.Tcs.TriangleSupportMomentRowIdentities2
import AFTD.Kb.Tcs.TriangleSupportMomentRowIdentities3

/-!
# triangle_support_moment_residual_columns

Topic: combinatorics   Node: f948925e4abe

Provenance: helper lemma. Minimal-transversal support polynomials in arXiv:2612.00371v1, Theorem 7.11 and Conjecture 8.2.

In each of the sixteen columns of the triangle certificate, the sum of negative residual coefficients is bounded below by its specified integer contribution.
-/

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
namespace TriangleMomentCertificate
open TransversalMoments
def cor : List (Fin 16 → Form) := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24]
def grid := biasRow :: cor
def negatives : Array ℤ := #[(-151),(-95),(-186),(-160),(-115),(-103),(-102),(-69),(-73),(-69),(-21),(-42),(-5),(-21),(-36),0]
def fixed (i : Fin 16) : ℤ := negatives[i.val]!
theorem fixed_sum : ∑ i, fixed i = (-1248) := by decide

end TriangleMomentCertificate
open TransversalMoments TriangleMomentCertificate

theorem triangle_support_moment_residual_columns :
    (fixed 0 ≤ negativeMass (clean (column grid 0))) ∧
    (fixed 1 ≤ negativeMass (clean (column grid 1))) ∧
    (fixed 2 ≤ negativeMass (clean (column grid 2))) ∧
    (fixed 3 ≤ negativeMass (clean (column grid 3))) ∧
    (fixed 4 ≤ negativeMass (clean (column grid 4))) ∧
    (fixed 5 ≤ negativeMass (clean (column grid 5))) ∧
    (fixed 6 ≤ negativeMass (clean (column grid 6))) ∧
    (fixed 7 ≤ negativeMass (clean (column grid 7))) ∧
    (fixed 8 ≤ negativeMass (clean (column grid 8))) ∧
    (fixed 9 ≤ negativeMass (clean (column grid 9))) ∧
    (fixed 10 ≤ negativeMass (clean (column grid 10))) ∧
    (fixed 11 ≤ negativeMass (clean (column grid 11))) ∧
    (fixed 12 ≤ negativeMass (clean (column grid 12))) ∧
    (fixed 13 ≤ negativeMass (clean (column grid 13))) ∧
    (fixed 14 ≤ negativeMass (clean (column grid 14))) ∧
    (fixed 15 ≤ negativeMass (clean (column grid 15))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
