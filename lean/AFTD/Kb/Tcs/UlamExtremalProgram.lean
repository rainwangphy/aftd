import AFTD.Prelude
import AFTD.Kb.Tcs.UlamMarkKernel
import AFTD.Kb.Tcs.UlamExtremalReplacement
import AFTD.Kb.Tcs.UlamLayoutRateLower
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_extremal_program

Topic: combinatorics   Node: 28fb88d94904

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/extremal-4048.md. Uses the ordered witness reduction of ulam_order_kernel and projection of layouts in ulam_project_layout_link.

Write L(F) for the maximum over sets S of t marks of the number of distinct layouts in F, where two permutations have the same layout if all labels outside S have identical positions. A best family maximizes (t+1)|F|−L(F) among families of permutations on n labels sharing t labels in relative order pairwise. For each k there is B such that for every t≥3 the following two assumptions imply ULayoutRate t t. Assume that for each n≥t some best family F satisfies the following condition. Each a∈F has a subset S of at most t+k labels such that F contains every permutation agreeing with a on the relative order of S. Also assume the inequality (t+1)|J|≤t m!/t!+L(J) for every t-sharing family J on m labels with t≤m≤t+B.
-/

set_option maxHeartbeats 1500000
open UBound Finset UChoice

theorem ulam_extremal_program (k : ℕ) :
    ∃ B : ℕ, ∀ t : ℕ, 3 ≤ t →
      (∀ n, t ≤ n → ∃ F : Fam n, Best t F ∧
        ∀ a ∈ F, ∃ S : Pool n, S.card ≤ t+k ∧ ∀ b : Word n, Same b a S → b ∈ F) →
      (∀ m, t ≤ m → m ≤ t+B → ∀ J : Fam m, Anti J (m-t) →
        (t+1)*J.card ≤ t*m.descFactorial (m-t) + occupied t J) →
      ULayoutRate t t := by
  obtain ⟨B,kernel⟩ := ulam_mark_kernel k
  refine ⟨B,?_⟩
  intro t ht good test n d nd G anti
  have tn : t ≤ n := by omega
  have sub : n-t = d := by omega
  obtain ⟨F,best,gen⟩ := good n tn
  have h := kernel t ht test n tn F best.1 gen
  have b := best.2 G (by rwa [sub])
  obtain ⟨R,⟨rg,S,st,sep⟩,eq⟩ := realize tn G
  rw [sub] at h
  exact ⟨S,R,st,rg,sep,by omega⟩
