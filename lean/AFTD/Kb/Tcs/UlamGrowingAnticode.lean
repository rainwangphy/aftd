import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamUniformCylinder
import AFTD.Kb.Tcs.UlamUniformSparse

/-!
# ulam_growing_anticode

Topic: combinatorics   Node: 7e947979abf5

Provenance: original. Related work: IN-3847, OP-4544. Absolute common length threshold form of Conjecture 1 in arXiv:2403.02276 with rigidity, related to the threshold question in arXiv:2612.40620 Section 6 Problem 2.

There exists an absolute natural number T such that for all natural numbers n,t,d with n=d+t and T ≤ t, the following holds. Let F be a finite set of permutations of Fin n, viewed as maps from positions to labels. Suppose that every two members have a longest common subsequence of length at least n−d and that |F| is at least the falling factorial n descending d. Then there are a subset Q of Fin n of size d and a permutation z of Fin n such that F is exactly the set of all permutations that agree with z in relative order on the complement of Q, comparing inverse images of labels.
-/

theorem ulam_growing_anticode :
    ∃ T : ℕ, ∀ n t d : ℕ, n = d+t → T ≤ t →
      ∀ F : UBound.Fam n, UBound.Anti F d → n.descFactorial d ≤ F.card →
        ∃ (Q : UBound.Pool n) (z : UBound.Word n), Q.card=d ∧ F=UBound.cylinder z Q := by
  obtain ⟨A,concentration⟩ := ulam_uniform_cylinder
  obtain ⟨B,exclude⟩ := ulam_uniform_sparse
  refine ⟨max A B, fun n t d dn ht F anti big => ?_⟩
  have enough : (2*t+1)*n.descFactorial d ≤ (2*t+2)*F.card :=
    Nat.mul_le_mul (by omega) big
  obtain ⟨V,v,vt,G,gf,pure,_,tiny⟩ :=
    concentration n t d dn (max_le_iff.mp ht).1 F anti enough
  exact exclude n t d dn (max_le_iff.mp ht).2 F anti big V v vt G gf pure
    ((Nat.mul_le_mul_left _ (Nat.sub_le_sub_right big _)).trans tiny)
