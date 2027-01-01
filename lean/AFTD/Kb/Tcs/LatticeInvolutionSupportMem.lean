import AFTD.Prelude
import AFTD.Kb.Tcs.LatticeInvolutionSupport

/-!
# lattice_involution_support_mem

Topic: combinatorics   Node: 05b32a382788

Provenance: helper lemma. Helper for OP-4707, arXiv:2612.45590, Section 2 and Question 7.2.

A coordinate is in the support exactly when its automorphism moves the element.
-/

theorem lattice_involution_support_mem {d : ℕ} {L : Type*} [PartialOrder L]
    (s : Fin d → L ≃o L) (x : L) (i : Fin d) :
    i ∈ lattice_involution_support s x ↔ s i x ≠ x := by
  classical
  simp [lattice_involution_support]
