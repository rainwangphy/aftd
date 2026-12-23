import AFTD.Prelude

/-!
# condorcet_rank_shifted_diagonal

Topic: social_choice   Node: e408d88e6718

Provenance: helper lemma. OP-4157, IN-2587. An error bound for verifying rank response laws via approximate density and atom profiles. Relevant to the four-seat construction in state/campaigns/condorcet_four_tools/rank_transmission.md and the election question in https://hexagonmath.org/pdf/2611.00898v1.

Take joint masses of a shared rank x and another input rank i and project them to the maximum. Moving an atom of mass a x in each row from i=x to i=x+h, clipped at the top, changes the projected law in absolute sum by at most h times the total variation of a including the two boundary terms. Arbitrary extra row errors enter additively through their absolute sum.
-/

open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 2400
namespace RankShift
lemma move (n : ℕ) (a f : ℕ → ℝ) (small : ∀ i, |f i| ≤ 1) :
    |∑ x ∈ range n, a x*(f (x+1)-f x)| ≤
      |a 0|+|a n|+∑ x ∈ range n, |a (x+1)-a x| := by
  have h (x) : a x*(f (x+1)-f x) =
      (a (x+1)*f (x+1)-a x*f x) + (a x-a (x+1))*f (x+1) := by ring
  rw [sum_congr rfl (fun x _ => h x),sum_add_distrib,
      sum_range_sub (fun x => a x*f x)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,add_comm (|a 0|)]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (small _))
      (mul_le_of_le_one_right (abs_nonneg _) (small _))
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_sub_comm]
  exact mul_le_of_le_one_right (abs_nonneg _) (small _)

lemma steps (n h : ℕ) (a f : ℕ → ℝ) (small : ∀ i, |f i| ≤ 1) :
    |∑ x ∈ range n, a x*(f (x+h)-f x)| ≤
      (h:ℝ)*(|a 0|+|a n|+∑ x ∈ range n, |a (x+1)-a x|) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have e (x) : a x*(f (x+(h+1))-f x) =
      a x*(f (x+h)-f x) + a x*(f (x+1+h)-f (x+h)) := by
      rw [show x+(h+1)=x+1+h by omega]
      ring
    rw [sum_congr rfl (fun x _ => e x),sum_add_distrib,Nat.cast_succ,add_mul,one_mul]
    exact (abs_add_le _ _).trans (add_le_add ih (move n a (fun i => f (i+h)) (fun i => small _)))
end RankShift

theorem condorcet_rank_shifted_diagonal
    (n h : ℕ) (hn : 0 < n) (a : ℕ → ℝ) (P Q : ℕ → ℕ → ℝ) :
    let e := fun x i : ℕ => P x i-Q x i -
      ((if min (n-1) (x+h) = i then a x else 0) - (if x=i then a x else 0))
    let takeMax := fun (M : ℕ → ℕ → ℝ) (j : ℕ) =>
      ∑ x ∈ Finset.range n, ∑ i ∈ Finset.range n, if max x i=j then M x i else 0
    (∑ j ∈ Finset.range n, |takeMax P j-takeMax Q j|) ≤
      (∑ x ∈ Finset.range n, ∑ i ∈ Finset.range n, |e x i|) +
        (h:ℝ)*(|a 0|+|a n|+∑ x ∈ Finset.range n, |a (x+1)-a x|) := by
  intro e takeMax
  let b := fun j => if takeMax P j < takeMax Q j then (-1:ℝ) else 1
  have small (i) : |b i| ≤ 1 := by unfold b; split <;> norm_num
  have rep (M : ℕ → ℕ → ℝ) :
      (∑ j ∈ range n, takeMax M j*b j) =
      ∑ x ∈ range n, ∑ i ∈ range n, M x i*b (max x i) := by
    unfold takeMax
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    have z := max_lt (mem_range.mp hx) (mem_range.mp hi)
    simp [ite_mul,z]
  let f := fun x => b (min (n-1) x)
  have evalrow (x) (hx : x<n) :
      (∑ i ∈ range n, (P x i-Q x i)*b (max x i)) =
      (∑ i ∈ range n, e x i*b (max x i)) + a x*(f (x+h)-f x) := by
    have l : min (n-1) (x+h) < n := by omega
    have m : max x (min (n-1) (x+h)) = min (n-1) (x+h) := max_eq_right (by omega)
    unfold e f
    simp only [sub_mul,sum_sub_distrib,ite_mul,zero_mul]
    simp [l,hx,m,show min (n-1) x=x by omega]
    <;> ring
  have v (j) : |takeMax P j-takeMax Q j| = takeMax P j*b j-takeMax Q j*b j := by
    unfold b
    split
    next l => rw [abs_of_neg (sub_neg.mpr l)]; ring
    next l => rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt l))]; ring
  rw [sum_congr rfl (fun j _ => v j),sum_sub_distrib,rep P,rep Q,←sum_sub_distrib]
  simp_rw [←sum_sub_distrib,←sub_mul]
  rw [sum_congr rfl (fun x hx => evalrow x (mem_range.mp hx)),sum_add_distrib]
  refine add_le_add (sum_le_sum fun x _ => sum_le_sum fun i _ => ?_)
    ((le_abs_self _).trans (RankShift.steps n h a f (fun _ => small _)))
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (small _)
