import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.AlternatingTverbergEvenRemainder
import AFTD.Kb.Tcs.AlternatingTverbergEvenGapBound
import AFTD.Kb.Tcs.AlternatingTverbergThresholdMem
import AFTD.Kb.Tcs.AlternatingTverbergHalfspaceWitness
import AFTD.Kb.Tcs.AlternatingTverbergWeakTests
import AFTD.Kb.Tcs.AlternatingTverbergNoPeriod
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# alternating_tverberg_even_strict

Topic: combinatorics   Node: d913bad3b95b

Provenance: original. Related work: OP-4489, arXiv:2612.40327, Question 1. Testing equality in the cyclic variation argument by transferring a separating test.

Write the largest zero-tolerance failing length in positive even dimension as qr+s with 0≤s<r. If s≥3, then q is strictly less than sd/2.
-/

open scoped Fin.CommRing
set_option maxHeartbeats 3000000

/-- Write the largest zero-tolerance failing length in positive even dimension as qr+s with 0≤s<r. If s≥3, then q is strictly less than sd/2. -/
theorem alternating_tverberg_even_strict {d r : ℕ} (heven : Even d) (hd : 1 ≤ d)
    (hr : 2 ≤ r) :
    let F := alternating_tverberg_number d r 0 - 1
    3 ≤ F%r → F/r < (F%r)*(d/2) := by
  classical
  intro F hs
  let s := F%r
  let D := d/2
  let n := D*(s*r)
  change 3 ≤ s at hs
  have hs' : s < r := Nat.mod_lt _ (by omega)
  have dD : d = 2*D := by obtain ⟨w,hw⟩ := heven; unfold D; omega
  have pos : 0 < D := by omega
  have le : F/r ≤ s*D := alternating_tverberg_even_remainder heven hd hr
  by_contra! h
  have eq : F/r = s*D := le.antisymm h
  have dv : s ∣ r-1 := by
    by_contra ne
    let k := (r-1)/s
    have hle : k*s ≤ r-1 := Nat.div_mul_le_self _ _
    have hlt : k*s < r-1 := hle.lt_of_ne (fun e => ne ⟨k,by rw [← e,Nat.mul_comm]⟩)
    have lift : s*D*(k+1) ≤ (r-1)*D := by
      rw [← eq]
      exact alternating_tverberg_even_gap_bound heven hd hr k hlt
    have gt : r-1 < s*(k+1) := by
      rw [Nat.mul_succ]
      have e := Nat.mod_add_div (r-1) s
      have hm := Nat.mod_lt (r-1) (show 0 < s by omega)
      unfold k
      omega
    rw [mul_right_comm] at lift
    exact (Nat.mul_lt_mul_of_pos_right gt pos).not_ge lift
  have hsize : 2*D+1 ≤ n := by
    have lb : 3 ≤ s*r := hs.trans (Nat.le_mul_of_pos_right _ (show 0 < r by omega))
    have := Nat.mul_le_mul_left D lb
    unfold n; omega
  have hdiv : r ∣ n := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have : NeZero n := ⟨by omega⟩
  have : NeZero r := ⟨by omega⟩
  have count : s+n = F := by
    have h' := Nat.mod_add_div F r
    rw [eq] at h'
    change s+r*(s*D)=F at h'
    rw [← h']
    unfold n; ring
  have he : n+s+1 = alternating_tverberg_number (2*D) r 0 := by
    rw [← dD]
    unfold F at count
    omega
  have ht : alternating_tverberg_tolerant (2*D) r 0 (n+s+1) := by
    rw [he]; exact alternating_tverberg_threshold_mem hr 0
  have bad : ¬ alternating_tverberg_tolerant (2*D) r 0 n := by
    intro hh
    have h : alternating_tverberg_number (2*D) r 0 ≤ n :=
      Nat.sInf_le (s := {m | alternating_tverberg_tolerant (2*D) r 0 m}) hh
    omega
  obtain ⟨p,Y,L,b,hp,hY,emp,hg⟩ := alternating_tverberg_halfspace_witness hr bad
  let P (j : Fin n) (i : Fin r) := (j.val : Fin r) = i
  obtain ⟨U,a,us,ug⟩ := alternating_tverberg_weak_tests hr p P L b emp (by
    intro j i eq
    unfold P at eq
    subst i
    exact hg j _ rfl (by simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hY)]))
  let t := (r:ℝ)⁻¹ / 2
  let V (i) := U i - t • ∑ l, U l
  let c (i) := a i - t * ∑ l, a l
  have ev (i x) : V i x - c i = (U i x - a i) - t * ∑ l, (U l x - a l) := by
    simp [V,c,Finset.sum_sub_distrib]
    ring
  have pr : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  apply alternating_tverberg_no_period hsize hdiv hs hs' dv (show n = D*(s*r) from rfl) ht p hp V c
  · intro x
    simp_rw [ev]
    rw [Finset.sum_sub_distrib (f := fun i => U i x - a i),Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,← mul_assoc,show (r:ℝ)*t = 1/2 by unfold t; field_simp]
    linarith [us x]
  intro j
  rw [← sub_pos,ev]
  have pt : 0 < t := by unfold t; positivity
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg pt (us _)).trans_le (sub_nonneg.mpr (ug j _ rfl)))
