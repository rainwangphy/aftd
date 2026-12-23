import AFTD.Prelude

/-!
# condorcet_rank_delayed_maximum

Topic: social_choice   Node: 41ed32e0f7f5

Provenance: helper lemma. OP-4157, IN-2587. For the five-gate test in the election question at https://hexagonmath.org/pdf/2611.00898v1. See the delayed polynomial comparison in state/campaigns/condorcet_four_tools/refresh_polynomials.md.

Let F(x,i) be the probability of a rank below i conditional on an anchor x with constant weight u. Compare the maximum with the anchor before and after delaying this rank by h positions. The loss in clipped payment including the unpromotable top is at most (h+1)u plus u times the sum of the variations of the h diagonals F(i+r,i), r below h. The inequality only needs F(x,0)=0.
-/

open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 2500

theorem condorcet_rank_delayed_maximum
    (n h : ℕ) (hn : h < n) (u : ℝ) (hu : 0 ≤ u)
    (F : ℕ → ℕ → ℝ) (zero : ∀ x, F x 0=0) :
    let K := fun i => u * ∑ x ∈ Finset.range i, F x i
    let L := fun i => u * ∑ x ∈ Finset.range i, F x (i-h)
    let D := fun i => ∑ r ∈ Finset.range h, |F (i+r) i-F (i+1+r) (i+1)|
    (∑ i ∈ Finset.range n, min u (K (i+1)-K i)) ≤
      (∑ i ∈ Finset.range (n-1), min u (L (i+1)-L i)) +
        u*((h:ℝ)+1+∑ i ∈ Finset.range (n-1-h), D i) := by
  intro K L D
  let m := n-1-h
  let A := fun i => min u (K (i+1)-K i)
  let B := fun i => min u (L (i+1)-L i)
  let R := fun i => ∑ r ∈ range h, F (i+r) i
  have shift (i) : L (h+i)=K i+u*R i := by
    unfold L K R
    rw [Nat.add_sub_cancel_left,Nat.add_comm h i,sum_range_add,mul_add]
  have bound (i) : R i-R (i+1) ≤ D i := by
    unfold R D
    rw [←sum_sub_distrib]
    exact sum_le_sum fun _ _ => le_abs_self _
  have row (i) : A i ≤ B (h+i)+u*D i := by
    have pos : 0 ≤ u*D i := mul_nonneg hu (sum_nonneg fun _ _ => abs_nonneg _)
    unfold A B
    rw [Nat.add_assoc h i 1,shift,shift]
    rw [min_def u (K (i+1) + _ - _)]
    split
    · exact (min_le_left _ _).trans (le_add_of_nonneg_right pos)
    apply (min_le_right _ _).trans
    linarith only [mul_le_mul_of_nonneg_left (bound i) hu]
  have head : ∑ i ∈ range h, B i=0 := by
    refine sum_eq_zero fun i hi => ?_
    have p := mem_range.mp hi
    have e (j) (l : j ≤ h) : L j=0 := by
      simp [L,Nat.sub_eq_zero_of_le l,zero]
    rw [show B i=min u (L (i+1)-L i) by rfl,e _ p,e _ p.le,sub_self,min_eq_right hu]
  have endpt : (∑ i ∈ range (h+1), A (m+i)) ≤ ((h:ℝ)+1)*u := by
    calc
      _ ≤ ∑ _i ∈ range (h+1), u := sum_le_sum (fun i _ => min_le_left _ _)
      _ = _ := by simp
  have H := sum_le_sum (s:=range m) (fun i _ => row i)
  rw [sum_add_distrib,←mul_sum] at H
  have k : (∑ i ∈ range n, A i) =
      (∑ i ∈ range m, A i) + ∑ i ∈ range (h+1), A (m+i) := by
    rw [←sum_range_add A, show m+(h+1)=n by unfold m; omega]
  have l : (∑ i ∈ range (n-1), B i) = ∑ i ∈ range m, B (h+i) := by
    rw [show n-1=h+m by unfold m; omega,sum_range_add B,head,zero_add]
  change (∑ i ∈ range n, A i) ≤ (∑ i ∈ range (n-1), B i) + u*((h:ℝ)+1+∑ i ∈ range m, D i)
  rw [k,l]
  linarith only [H,endpt]
