import AFTD.Prelude
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_gap_mark_sum

Topic: combinatorics   Node: 202e9ec5b4d7

Provenance: helper lemma. OP-4544, IN-4040. arXiv:2403.02276 Conjecture 1 at common length three, arXiv:2612.40620 Section 6. Rank sums in ulam_three_anticode. Extend the insertion-branch and paired-level arguments of ulam_cross_extension_deficit using the level slack of OP-2807. See state/campaigns/ulam_three_anticode/rank-game.md.

For any permutation and any subset S of labels, give each gap of the induced order on S weight one plus its number of other letters. The sum of the weights is n+1.
-/

open Finset UBound

namespace UGapMark

noncomputable def wt {n : ℕ} (S : Pool n) (i : ℕ) (w : Word n) : ℕ :=
  1 + ((univ \ S).filter fun z => rk w S z = i).card

lemma split {n : ℕ} (S : Pool n) (w : Word n) {x : Fin n} (hx : x ∉ S) (i : ℕ) :
    wt S i w = if rk w S x = i then wt (insert x S) i w + wt (insert x S) (i+1) w
      else wt (insert x S) (if rk w S x < i then i+1 else i) w := by
  let T := univ \ insert x S
  have comp : univ \ S = insert x T := by
    ext z
    by_cases h : z = x <;> simp [T, h, hx]
  have out : x ∉ T := by simp [T]
  have step (z : Fin n) :
      (rk w S z ≤ rk w S x ∧ rk w (insert x S) z = rk w S z) ∨
      (rk w S x ≤ rk w S z ∧ rk w (insert x S) z = rk w S z + 1) := by
    by_cases h : pos w x < pos w z
    · right
      refine ⟨UPacket.rk_mono h.le, ?_⟩
      simp only [rk, filter_insert, if_pos h]
      exact card_insert_of_notMem (fun hx' => hx (mem_filter.mp hx').1)
    · left
      refine ⟨UPacket.rk_mono (le_of_not_gt h), ?_⟩
      simp only [rk, filter_insert, if_neg h]
  simp only [wt, card_filter, comp, sum_insert out]
  by_cases eq : rk w S x = i
  · rw [if_pos eq, if_pos eq]
    have count : (∑ z ∈ T, if rk w S z = i then 1 else 0) =
        (∑ z ∈ T, if rk w (insert x S) z = i then 1 else 0) +
        (∑ z ∈ T, if rk w (insert x S) z = i+1 then 1 else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      have := step z
      split_ifs <;> omega
    rw [count]
    dsimp only [T]
    omega
  · rw [if_neg eq, if_neg eq, zero_add]
    congr 1
    refine sum_congr rfl fun z _ => ?_
    have := step z
    split_ifs <;> omega

end UGapMark

theorem ulam_gap_mark_sum {n : ℕ} (S : Pool n) (w : Word n) :
    ∑ i ∈ range (S.card+1), UGapMark.wt S i w = n+1 := by
  have maps : Set.MapsTo (rk w S) ↑(univ \ S) ↑(range (S.card+1)) :=
    fun z _ => mem_range.mpr (Nat.lt_succ_of_le (UPacket.rk_bound w S z))
  simp only [UGapMark.wt, sum_add_distrib, ← card_eq_sum_card_fiberwise maps,
    sum_const, card_range, smul_eq_mul, mul_one]
  have h := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ, Fintype.card_fin] at h
  omega
