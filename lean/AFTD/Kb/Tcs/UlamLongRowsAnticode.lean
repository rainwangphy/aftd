import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamGrowingAnticode

/-!
# ulam_long_rows_anticode

Topic: combinatorics   Node: 2f46b9dd94c3

Provenance: helper lemma. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2, for fixed t and n large. Second line of state/campaigns/ulam_anticode_conjecture.md. Blueprint state/campaigns/ulam_long_rows_anticode.md.

There is an absolute constant T such that for every fixed t ≥ T there is n₀ depending on t with the following property for all n ≥ n₀ and d = n − t. Every family of permutations of n labels in which any two members have a longest common subsequence of length at least t, and which has at least n!/t! members, consists of exactly the permutations that keep one fixed relative order on some t labels.
-/

theorem ulam_long_rows_anticode :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → n = d+t →
      ∀ F : UBound.Fam n, UBound.Anti F d → n.descFactorial d ≤ F.card →
        ∃ (Q : UBound.Pool n) (z : UBound.Word n), Q.card=d ∧ F=UBound.cylinder z Q := by
  obtain ⟨T,hT⟩ := ulam_growing_anticode
  exact ⟨T, fun t ht => ⟨t,fun n d _ dn => hT n t d dn ht⟩⟩
