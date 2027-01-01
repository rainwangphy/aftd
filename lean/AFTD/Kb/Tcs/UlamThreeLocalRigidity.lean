import AFTD.Prelude
import AFTD.Kb.Tcs.UlamThreeShadowHoles
import AFTD.Kb.Tcs.UlamThreeAnchoredExpansion
import AFTD.Kb.Tcs.UlamThreeRigidityReduction
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_three_local_rigidity

Topic: combinatorics   Node: 250273497e28

Provenance: original. Related work: IN-3880, OP-4544. Related work arXiv:2403.02276 Conjecture 1, arXiv:2612.40620 Section 6 Problem 2 and arXiv:2307.01356 on global hypercontractivity. Proposed small-set argument in state/campaigns/ulam_three_anticode/anchored.md and riffle.md.

There is a positive integer M independent of n such that for any n at least three the following holds. A family F of at least n!/6 permutations satisfies the numerical cap at every split of the labels, meaning that all the interleavings of pairs of restrictions from individual members of F together number at most n!/2 for that split. Let C be the permutations with a,b,c in that order for some three distinct labels. If F misses less than a fraction 1/M of C then F equals C.
-/

theorem ulam_three_local_rigidity :
    ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ) (_ : 3 ≤ n) (F : UBound.Fam n),
      n.descFactorial (n-3) ≤ F.card → UCutRank.Cap F →
      ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
        let C := Finset.univ.filter fun w : UBound.Word n =>
          UBound.pos w a < UBound.pos w b ∧ UBound.pos w b < UBound.pos w c
        M * (C \ F).card < C.card → F = C := by
  exact ulam_three_rigidity_reduction (ulam_three_anchored_expansion 25 (by decide))
