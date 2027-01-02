import AFTD.Prelude
import AFTD.Kb.Tcs.UlamAdaptiveExtension
import AFTD.Kb.Tcs.UlamPeakPolicy
import AFTD.Kb.Tcs.UlamGapMarkSum
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_marked_cross_extension

Topic: combinatorics   Node: 2b26e5238804

Provenance: original. Related work: OP-4544, IN-4040. arXiv:2403.02276 Conjecture 1 at common length three, arXiv:2612.40620 Section 6. Rank sums in ulam_three_anticode. Extend the insertion-branch and paired-level arguments of ulam_cross_extension_deficit using the level slack of OP-2807. See state/campaigns/ulam_three_anticode/rank-game.md.

For t≥3 fix two prescribed orders on the same set S of labels among n. Suppose their longest common subsequence has length less than t. Take families F and G of permutations extending the first and second orders respectively, with every member of F sharing a subsequence of length t with every member of G. In the first family select any gap i in the induced order on S, and in the second select any gap j, numbered 0 through |S| including the exterior gaps. Weight each permutation by one plus the number of labels outside S in its selected gap. The sums of weights over F and G together are at most (n+1)!/(|S|+1)!.
-/

open Finset UBound UGapMark

theorem ulam_marked_cross_extension {n t : ℕ} (ht : 3 ≤ t)
    (S : Pool n) (a b : Word n) (bad : S.card < UBound.dist a b S + t)
    (F G : Fam n) (af : ∀ f ∈ F, Same f a S) (bg : ∀ g ∈ G, Same g b S)
    (co : ∀ f ∈ F, ∀ g ∈ G, t ≤ ulam_lcs n f g)
    (i j : ℕ) (hi : i ≤ S.card) (hj : j ≤ S.card) :
    (∑ f ∈ F, (1 + ((univ \ S).filter fun z => rk f S z = i).card)) +
    (∑ g ∈ G, (1 + ((univ \ S).filter fun z => rk g S z = j).card)) ≤
      (n+1).descFactorial (n-S.card) := by
  exact (Nat.add_le_add (le_peak F S hi) (le_peak G S hj)).trans
    (ulam_adaptive_extension (p:=1) ht peak (ulam_peak_policy n) S a b bad F G af bg co)
