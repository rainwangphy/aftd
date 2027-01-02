import AFTD.Prelude
import AFTD.Kb.Tcs.UlamOmittedGapReplacement
import AFTD.Kb.Tcs.UlamPeelColors
import AFTD.Kb.Tcs.UlamPeelMatching
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_generator_shortening

Topic: combinatorics   Node: 9544dbaf4b4f

Provenance: original. Related work: IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Use the gap matching of ulam_anchor_gap_coupling and the count of ulam_projected_expansion. See state/campaigns/ulam_anticode_conjecture/peel-4048.md

Let n,t be natural with t≥3. Fix a permutation w of n labels and disjoint sets C,X with c=|C|≥t and |X|≥2c!(c+1), such that the number of C labels preceding x in w is the same for every x∈X. Let F be a family of permutations with a common subsequence of length at least t in each pair. For each a∈F and x∈X assume some subset of C∪{x} of size at least t has identical relative order in a and w. This is meet a w (insert x C) t and the subset may lie entirely in C. Let P be the cylinder w (univ minus C), namely all permutations agreeing with w in relative order on C. There exists a family H with the same pairwise subsequence property, containing all of P, with H minus F equal to P minus F, and at least twice as many rows in H minus F as in F minus H. For every a∈F, membership in H is equivalent to the existence of some subset of C of size at least t on which a and w agree in relative order.
-/

set_option maxHeartbeats 1400000
open Finset UBound UPeel

-- IN-4048, OP-4544. See state/campaigns/ulam_anticode_conjecture/peel-4048.md.

theorem ulam_generator_shortening {n t : ℕ} (ht : 3 ≤ t) (w : Word n)
    (C X : Pool n) (tc : t ≤ C.card) (dis : Disjoint C X)
    (many : 2 * C.card.factorial * (C.card+1) ≤ X.card)
    (gap : ∀ x ∈ X, ∀ y ∈ X, rk w C x = rk w C y)
    (F : Fam n) (ha : Anti F (n-t))
    (good : ∀ a ∈ F, ∀ x ∈ X, meet a w (insert x C) t) :
    ∃ H : Fam n, Anti H (n-t) ∧ cylinder w (univ \ C) ⊆ H ∧
      H \ F = cylinder w (univ \ C) \ F ∧ 2 * (F \ H).card ≤ (H \ F).card ∧
      ∀ a ∈ F, (a ∈ H ↔ meet a w C t) := by
  classical
  obtain ⟨d,rfl⟩ : ∃ d : ℕ, t = d+1 := ⟨t-1, by omega⟩
  apply ulam_omitted_gap_replacement ht w C X tc dis many F ha
  intro p hp bad
  obtain ⟨r,hr,avoid⟩ := ulam_peel_colors p w C bad
  obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.factorial_pos _)) (Nat.succ_pos _)) many)
  let g := rk w C x
  have hit : ∃ i ≤ C.card, ∃ h < d, edge p w C r i g h := by
    by_contra! miss
    have u := match_pack p w C r hr (range (C.card+1)) {g}
      ⟨0,mem_range.mpr (Nat.succ_pos _)⟩ (singleton_nonempty _)
      (fun i hi => Nat.le_of_lt_succ (mem_range.mp hi))
      (fun j hj => by rw [mem_singleton.mp hj]; exact UPacket.rk_bound _ _ _)
      (fun i hi j hj => by rw [mem_singleton.mp hj]; exact miss i (Nat.le_of_lt_succ (mem_range.mp hi)))
    rw [card_range, card_singleton] at u
    omega
  obtain ⟨i,ic,h,hd,e⟩ := hit
  refine ⟨i,ic,?_⟩
  intro a af _ co y hy eq
  apply avoid a co y (disjoint_right.mp dis hy) (good a af y hy) h hd
  rw [eq,gap y hy x hx]
  exact e
