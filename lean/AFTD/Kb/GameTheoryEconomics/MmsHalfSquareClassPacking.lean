import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsQuadraticClassPacking
import AFTD.Kb.GameTheoryEconomics.MmsRepeatedBidPacking
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mms_half_square_class_packing

Topic: fair_division   Node: e364c6860abd

Provenance: helper lemma. OP-4106, IN-2739. The smallest improvement on mms_quadratic_class_packing that needs a new idea. See state/campaigns/subadditive_half_mms/surplus.md.

There is a natural number N such that the following holds for all natural m, n and d with n at least N and n squared at most 2d. Let n agents each have d pairwise disjoint classes of goods from Fin m and a monotone winning predicate on sets of goods, such that for every class of an agent and every set S, the part of the class inside S or the part outside S wins for that agent. Then there are pairwise disjoint sets of goods, one per agent, each winning for its agent.
-/

theorem mms_half_square_class_packing :
    ∃ N : ℕ, ∀ (m n d : ℕ), N ≤ n → n * n ≤ 2 * d →
      ∀ (W : Fin n → Finset (Fin m) → Prop) (C : Fin n → Fin d → Finset (Fin m)),
        (∀ i S T, S ⊆ T → W i S → W i T) → mms_cut_blocks W C →
        ∃ S : Fin n → Finset (Fin m), (∀ i, W i (S i)) ∧
          Pairwise fun i j => Disjoint (S i) (S j) := by
  refine ⟨24, fun m n d hn hd W C mono h => ?_⟩
  let k := n / 4
  have hk : 6 ≤ k := by unfold k; omega
  have aux (j : ℕ) (hj : 6 ≤ j) : 8 * (j+1) ≤ 2^j := by
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j _ ih => rw [pow_succ]; omega
  have a : 2 * n < 2^k := by have := aux k hk; unfold k at *; omega
  have b : 2 * (n * k) ≤ d := by
    have t : 4*k ≤ n := by unfold k; omega
    nlinarith [Nat.mul_le_mul_left n t]
  have d0 : 0 < d := by nlinarith
  apply mms_repeated_bid_packing (k:=k) _ mono h
  nlinarith [Nat.mul_lt_mul_of_pos_left a d0, Nat.mul_le_mul_right (2^k) b]
