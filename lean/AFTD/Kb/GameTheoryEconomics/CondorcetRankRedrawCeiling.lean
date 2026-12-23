import AFTD.Prelude

/-!
# condorcet_rank_redraw_ceiling

Topic: social_choice   Node: eecec7c69cb5

Provenance: helper lemma. OP-4157, IN-2651. Studying simultaneous rank replies to four candidates. This is part of the independent attempt on condorcet_dimension_le_four motivated by the opposition bounds in https://hexagonmath.org/pdf/2611.00898v1 and https://arxiv.org/abs/2506.22133. See state/campaigns/condorcet_four_tools/redraw_tests.md.

Let n,k be natural, 0<u≤.001, nu=1 and ku=.63. The real masses p satisfy the fourth-power law below every cutoff i≤n. Let J have row sums u and column sums p over indices 0 through n−1, and each entry in column j at least .085 times u times p j. The total over columns no greater than their row is strictly below one half.
-/

open Finset
namespace RankRedraw
set_option maxHeartbeats 1200000
variable {u : ℝ} {n : ℕ}

lemma powerSum (hu : 0 < u) (n : ℕ) :
    (∑ j ∈ range n, u*(j*u)^4) ≤ (n*u)^5/5 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_add,Nat.cast_one]
    have h : 0 ≤ (10*(n:ℝ)^3+10*(n:ℝ)^2+5*(n:ℝ)+1)*u^5 := by positivity
    linarith only [ih,h]

lemma draw (hu : 0 < u) (tot : n*u=1) :
    (∑ j ∈ range n, u*((j+1)*u)^4) ≤ 1/5+u := by
  have e := sum_range_succ' (fun j : ℕ => u*(j*u)^4) n
  rw [sum_range_succ] at e
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_mul,zero_pow (by decide : 4≠0),
    mul_zero,add_zero,tot,one_pow,mul_one] at e
  have q := powerSum hu n
  rw [tot,one_pow] at q
  linarith

lemma rightBlock {k : ℕ} {J : ℕ → ℕ → ℝ} (hn : k ≤ n)
    (pos : ∀ i<n, ∀ j<n, 0 ≤ J i j)
    (row : ∀ i<n, (∑ j ∈ range n, J i j)=u) :
    (∑ i ∈ Ico k n, ∑ j ∈ range (i+1), J i j) ≤ n*u-k*u := by
  rw [← show (∑ _i ∈ Ico k n, u)=n*u-k*u by
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hn,sub_mul]]
  refine sum_le_sum fun i hi => ?_
  have t := (mem_Ico.mp hi).2
  rw [← row i t]
  exact sum_le_sum_of_subset_of_nonneg (range_mono t) (fun j hj _ => pos i t j (mem_range.mp hj))

lemma leftBlock {k : ℕ} {J : ℕ → ℕ → ℝ} {v : ℝ} (hn : k ≤ n)
    (pos : ∀ i<n, ∀ j<n, 0 ≤ J i j)
    (col : (∑ j ∈ range k, ∑ i ∈ range n, J i j)=v) :
    (∑ i ∈ range k, ∑ j ∈ range (i+1), J i j) ≤ v := by
  rw [← col,sum_comm (s:=range k) (t:=range n)]
  have h : (∑ i ∈ range k, ∑ j ∈ range (i+1), J i j) ≤
      ∑ i ∈ range k, ∑ j ∈ range k, J i j := by
    refine sum_le_sum fun i hi => ?_
    have t := mem_range.mp hi
    exact sum_le_sum_of_subset_of_nonneg (range_mono t) (fun j hj _ =>
      pos i (t.trans_le hn) j ((mem_range.mp hj).trans_le hn))
  exact h.trans (sum_le_sum_of_subset_of_nonneg (range_mono hn)
    (fun i hi _ => sum_nonneg (fun j hj =>
      pos i (mem_range.mp hi) j ((mem_range.mp hj).trans_le hn))))
end RankRedraw

theorem condorcet_rank_redraw_ceiling (n k : ℕ) (u : ℝ) (p : ℕ → ℝ)
    (J : ℕ → ℕ → ℝ) (hu : 0 < u) (tot : n*u=1) (fine : u ≤ 1/1000)
    (cut : k*u=63/100) (iid : ∀ i ≤ n, (∑ j ∈ range i, p j)=(i*u)^4)
    (row : ∀ i<n, (∑ j ∈ range n, J i j)=u)
    (col : ∀ j<n, (∑ i ∈ range n, J i j)=p j)
    (fresh : ∀ i<n, ∀ j<n, 17/200*u*p j ≤ J i j) :
    (∑ i ∈ range n, ∑ j ∈ range (i+1), J i j) < 1/2 := by
  have kn : k ≤ n := by
    by_contra! l
    linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr l) hu]
  let W := fun i j => J i j-17/200*u*p j
  have wp : ∀ i<n, ∀ j<n, 0 ≤ W i j :=
    fun i hi j hj => sub_nonneg.mpr (fresh i hi j hj)
  have wr : ∀ i<n, (∑ j ∈ range n, W i j)=183/200*u := by
    intro i hi
    unfold W
    rw [sum_sub_distrib,← mul_sum,iid n le_rfl,tot,row i hi]
    ring
  have wc : (∑ j ∈ range k, ∑ i ∈ range n, W i j)=183/200*(k*u)^4 := by
    rw [← iid k kn,mul_sum]
    apply sum_congr rfl
    intro j hj
    unfold W
    rw [sum_sub_distrib,col j ((mem_range.mp hj).trans_le kn),sum_const,card_range,nsmul_eq_mul]
    linear_combination -(17/200*p j)*tot
  have e : (∑ i ∈ range n, ∑ j ∈ range (i+1), J i j) =
      (∑ i ∈ range n, ∑ j ∈ range (i+1), W i j) +
      17/200*(∑ i ∈ range n, u*((i+1)*u)^4) := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    unfold W
    rw [sum_sub_distrib,← mul_sum,iid (i+1) (mem_range.mp hi),Nat.cast_add,Nat.cast_one]
    ring
  rw [e,← sum_range_add_sum_Ico _ kn]
  have a := RankRedraw.leftBlock kn wp wc
  rw [cut] at a
  have b := RankRedraw.rightBlock kn wp wr
  linarith only [a,b,RankRedraw.draw hu tot,cut,tot,fine]
