import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapFlipSum
import AFTD.Kb.Tcs.KneserBipartiteMissCount

/-!
# kneser_overlap_inner_projection

Topic: combinatorics   Node: c1ee6703aae8

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Projecting the single-prefix matching bound to the original two-color problem.

For natural a<k and positive natural s, the miss count H at max(a−1,0) for k,s is at most the sum of binomial(2a,a+i) times binomial(2(k−a)+s−1,k−a+i) over natural i<s. Here H is kneser_bipartite_miss_count.
-/

open Finset in
theorem kneser_overlap_inner_projection {k s : ℕ} (hs : 0 < s) (a : ℕ) (ha : a < k) :
    let J := ∑ i ∈ range s, (2*a).choose (a+i) * (2*(k-a)+s-1).choose (k-a+i)
    kneser_bipartite_miss_count k s (a-1) ≤ J := by
  intro J
  unfold kneser_bipartite_miss_count
  rw [kneser_overlap_flip_sum]
  cases a with
  | zero =>
    unfold J
    apply sum_le_sum
    intro i hi
    by_cases eq : i = 0
    · subst i
      simp only [Nat.sub_zero, Nat.add_zero,Nat.mul_zero,
        Nat.choose_self,one_mul]
      exact Nat.choose_le_choose k (by omega)
    rw [Nat.choose_eq_zero_of_lt (show 2*(0-1)+1 < 0-1+1+i by omega),zero_mul]
    exact Nat.zero_le _
  | succ a =>
    let A := 2*a+1
    let d := k-(a+1)
    let B := 2*d+s-1
    let p (i : ℕ) := A.choose (a+i) * B.choose (d+i)
    let q (i : ℕ) := A.choose (a+1+i) * B.choose (d+i)
    have edge : p s ≤ p 0 := by
      have left : A.choose (a+s) ≤ A.choose a := by
        simpa [A,show (2*a+1)/2 = a by omega] using Nat.choose_le_middle (a+s) A
      have right : B.choose (d+s) ≤ B.choose d := by
        have positive : 1 ≤ d := by unfold d; omega
        rw [Nat.choose_symm_of_eq_add (show B = d+s+(d-1) by unfold B; omega)]
        have le := Nat.choose_le_succ_of_lt_half_left (n := B) (r := d-1) (by unfold B; omega)
        rw [Nat.sub_add_cancel positive] at le
        exact le
      exact Nat.mul_le_mul left right
    have telesc (t : ℕ) :
        (∑ i ∈ range t, p (i+1)) + p 0 = (∑ i ∈ range t, p i) + p t := by
      induction t with
      | zero => simp
      | succ t ih => rw [sum_range_succ,sum_range_succ]; omega
    have eq : J = (∑ i ∈ range s, (q i + p i)) := by
      unfold J
      apply sum_congr rfl
      intro i _
      change (2*(a+1)).choose (a+1+i) * B.choose (d+i) = _
      rw [show 2*(a+1)=A+1 by unfold A; omega, show a+1+i=a+i+1 by omega,
        Nat.choose_succ_succ',add_mul]
      unfold p q
      rw [show a+1+i=a+i+1 by omega,add_comm]
    rw [eq]
    refine le_trans (b := ∑ i ∈ range s, (q i + p (i+1))) ?_ ?_
    · apply sum_le_sum
      intro i _
      rw [Nat.succ_sub_one,show 2*(k-a)+s-2=B+1 by unfold B d; omega,
        show k-a+i=d+i+1 by unfold d; omega,Nat.choose_succ_succ',mul_add]
      unfold p q A
      rw [show a+(i+1)=a+1+i by omega,show d+(i+1)=d+i+1 by omega]
    rw [sum_add_distrib,sum_add_distrib]
    have := telesc s
    omega
