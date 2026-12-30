import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapFlipSum
import AFTD.Kb.Tcs.KneserBipartiteMissCount

/-!
# kneser_overlap_deletion_count

Topic: combinatorics   Node: be694d7c7cc7

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Projecting the single-prefix matching bound to the original two-color problem.

For natural a<k and positive natural s, put B=2(k−a)+s−1. Let J be the sum of binomial(2a,a+i) times binomial(B,k−a+i) over natural i<s, and M the sum of binomial(2a+1,a−i) times binomial(B,k−a+i) over natural i<min(s,a+1). Then (2a+1)J+B times the miss count kneser_bipartite_miss_count k s a equals (k+s)M.
-/

open Finset in
theorem kneser_overlap_deletion_count {k s : ℕ} (hs : 0 < s) (a : ℕ) (ha : a < k) :
    let B := 2*(k-a)+s-1
    let J := ∑ i ∈ range s, (2*a).choose (a+i) * B.choose (k-a+i)
    let M := ∑ i ∈ range (min s (a+1)), (2*a+1).choose (a-i) * B.choose (k-a+i)
    (2*a+1)*J+B*kneser_bipartite_miss_count k s a = (k+s)*M := by
  intro B J M
  unfold J M kneser_bipartite_miss_count
  rw [kneser_overlap_flip_sum,kneser_overlap_flip_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have il := mem_range.mp hi
  have eq : 2*(k-a)+s-2+1 = B := by unfold B; omega
  have x := Nat.add_one_mul_choose_eq (2*a) (a+i)
  rw [show a+i+1=a+1+i by omega] at x
  have y := Nat.choose_mul_succ_eq (2*(k-a)+s-2) (k-a+i)
  rw [eq,mul_comm _ B] at y
  have z : a+1+i+(B-(k-a+i))=k+s := by unfold B; omega
  rw [← mul_assoc,x,mul_left_comm B,y,← z]
  ring
