import AFTD.Prelude
import AFTD.Kb.Tcs.CycleTwoGroupSpliceLowerEnvelope
import AFTD.Kb.Tcs.HittingSplicePathPairShiftedDiagonalLower
import AFTD.Kb.Tcs.SimpleWalkRootedSpliceAsymptoticProfile
import AFTD.Kb.Tcs.HittingSplicePathPairGain
import AFTD.Kb.Tcs.HittingSplicePathPairSwitchBound

/-!
# hitting_splice_shifted_diagonal_moment_closed_lower

Topic: graphs   Node: 6ef25ac1f839

Provenance: helper lemma. AFTD fixed-order unicyclic hitting-time-index question OP-3056, following the all-pairs index in arXiv:2611.34295, Section 3.

The first switching diagonals give a polynomial lower bound on three times the signed change of the within-path position pairs, including the unequal-arm surplus.
-/

open Finset CycleGroupPoly
namespace CycleGroupMoments

theorem splitAt (n N : ℕ) (hn : n≤N) (F G : ℕ → ℚ) :
    (∑ i ∈ range N, if i<n then F i else G i) =
      (∑ i ∈ range n, F i)+(∑ i ∈ range N,G i)-∑ i ∈ range n,G i := by
  have e i : (if i<n then F i else G i)=G i+(if i<n then F i-G i else 0) := by
    split_ifs <;> ring
  simp_rw [e]
  rw [sum_add_distrib,SpliceLine.truncate_sum _ _ hn,sum_sub_distrib]
  ring

theorem early (g a : ℚ) (n : ℕ) :
    3*(∑ i ∈ range n, 2*a*(a+1)*(g-((i:ℚ)+1)))=3*a*(a+1)*n*(2*g-n-1) := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [sum_range_succ]; push_cast; linear_combination ih

theorem late (g a b : ℚ) (n : ℕ) :
    3*(∑ i ∈ range n, 2*a*(g-((i:ℚ)+1))*(b+1-((i:ℚ)+1)))=a*moment6 g b n := by
  induction n with
  | zero => norm_num [moment6]
  | succ n ih =>
    rw [sum_range_succ]; push_cast
    unfold moment6 at ih ⊢
    linear_combination ih

end CycleGroupMoments

theorem hitting_splice_shifted_diagonal_moment_closed_lower (g a b : ℕ) (hg : 3 ≤ g)
    (ha : 1 ≤ a) (hab : a ≤ b) :
    CycleGroupPoly.path3 g a b (min g (b-a) : ℕ) (min g b : ℕ) ≤ 3*hitting_splice_path_pair_gain g (a+b) a := by
  let n := min g (b-a)
  let N := min g b
  have hn : n≤N := by dsimp [n,N]; omega
  have hN : N≤g := min_le_left ..
  let v (s : ℕ) : ℚ := if s=0 then 0 else 2*((g:ℚ)-s)*((a:ℚ)*(a+1)-a*((s-(b-a):ℕ):ℚ))
  have shift (c : ℕ) (hc : c ≤ g) : (∑ s ∈ range c, v s) ≤
      hitting_splice_path_pair_gain g (a+b) a-SpliceLine.baseline g (a+b) a :=
    hitting_splice_path_pair_shifted_diagonal_lower g a b c hab hc
  have limit : (∑ i ∈ range N, v (i+1)) ≤
      hitting_splice_path_pair_gain g (a+b) a-SpliceLine.baseline g (a+b) a := by
    have eh : (∑ s ∈ range (N+1), v s)=(∑ i ∈ range N,v (i+1)) := by
      rw [sum_range_succ']; simp [v]
    rw [←eh]
    by_cases h : N<g
    · exact shift (N+1) (by omega)
    · have e : N=g := by omega
      rw [sum_range_succ,e]
      simpa [v] using shift g (le_refl _)
  let F (i : ℕ) : ℚ := 2*(a:ℚ)*(a+1)*((g:ℚ)-(i+1))
  let B (i : ℕ) : ℚ := 2*(a:ℚ)*((g:ℚ)-(i+1))*((b:ℚ)+1-(i+1))
  have val (i : ℕ) (hi : i∈range N) : v (i+1)=if i<n then F i else B i := by
    dsimp [v,F,B]
    have hi' := mem_range.mp hi
    by_cases h : i<n
    · have hh : i+1≤b-a := by dsimp [n] at h; omega
      rw [if_pos h,Nat.sub_eq_zero_of_le hh]; push_cast; ring
    · have hh : b-a ≤ i+1 := by dsimp [n,N] at h hi'; omega
      rw [if_neg h,Nat.cast_sub hh,Nat.cast_sub hab]; push_cast; ring
  rw [sum_congr rfl val,CycleGroupMoments.splitAt n N hn F B,SplicePathLimits.baseline_form] at limit
  push_cast at limit
  have he := CycleGroupMoments.early g a n
  have hl := CycleGroupMoments.late g a b n
  have hL := CycleGroupMoments.late g a b N
  change _ ≤ 3*_
  dsimp only [F,B] at limit
  change path3 g a b n N ≤ _
  unfold path3
  linarith only [limit,he,hl,hL]
