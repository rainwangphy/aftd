import AFTD.Prelude
import AFTD.Kb.Tcs.HittingSpliceMixedFiniteLowerBound
import AFTD.Kb.Tcs.HittingSplicePathPairGain
import AFTD.Kb.Tcs.HittingSpliceBalancedMixedQuadraticLimit
import AFTD.Kb.Tcs.SimpleWalkRootedSplicePathPositionDecomposition

/-!
# hitting_splice_sparse_cycle_short_arm_credit

Topic: graphs   Node: 314422c060e2

Provenance: helper lemma. AFTD fixed-order unicyclic hitting-time-index question OP-3056, following the all-pairs index in arXiv:2611.34295, Section 3.

When g≤b and the potential z lies between zero and (a+b)g/4, a nonnegative correction to the sparse mixed floor comes from every depth of the shorter arm.
-/

open Finset SpliceGraphCoords

namespace CycleShortCredit

def phi (z p : ℚ) := |z-p|-|p|

theorem phi_clip (z p : ℚ) (hz : 0 ≤ z) :
    phi z p = z-2*min z (max p 0) := by
  unfold phi
  rcases le_total p 0 with hp|hp
  · rw [max_eq_right hp,min_eq_right hz,abs_of_nonpos hp,abs_of_nonneg (by linarith)]
    ring
  · rw [max_eq_left hp,abs_of_nonneg hp]
    rcases le_total p z with h|h
    · rw [min_eq_right h,abs_of_nonneg (by linarith)]; ring
    · rw [min_eq_left h,abs_of_nonpos (by linarith)]; ring

theorem phi_order (z p q : ℚ) (hz : 0 ≤ z) (hpq : p ≤ q) : phi z q ≤ phi z p := by
  rw [phi_clip z p hz,phi_clip z q hz]
  linarith only [min_le_min_left z (max_le_max_right 0 hpq)]

theorem clipped (u : ℕ) (d z Z : ℚ) (hd : 0≤d) (hz : 0≤z) (hZ : 0<Z) (hzZ : z≤Z) :
    z*((u:ℚ)+1)*min 1 ((u:ℚ)*d/Z) ≤ ∑ i ∈ range u, 2*min z (((i:ℚ)+1)*d) := by
  by_cases hu : u=0
  · simp [hu]
  have hu' : 0 < (u:ℚ) := by exact_mod_cast (Nat.pos_of_ne_zero hu)
  let q := min 1 ((u:ℚ)*d/Z)
  have hq : 0 ≤ q := le_min zero_le_one (div_nonneg (mul_nonneg hu'.le hd) hZ.le)
  have hqz : q*z ≤ z := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left 1 ((u:ℚ)*d/Z)) hz
  have hqd : q*z ≤ u*d := by
    calc
      _ ≤ q*Z := mul_le_mul_of_nonneg_left hzZ hq
      _ ≤ _ := (le_div_iff₀ hZ).mp (min_le_right 1 ((u:ℚ)*d/Z))
  have hp (i : ℕ) (hi : i ∈ range u) :
      (2*(q*z))*((i:ℚ)+1) ≤ (u:ℚ)*(2*min z (((i:ℚ)+1)*d)) := by
    have h₀ : 0 ≤ (i:ℚ)+1 := by positivity
    have h₁ : (i:ℚ)+1 ≤ u := by exact_mod_cast (mem_range.mp hi)
    have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hq hz)
    have h₃ := mul_le_mul_of_nonneg_left hqz hu'.le
    have h₄ := mul_le_mul_of_nonneg_right hqd h₀
    rcases le_total z (((i:ℚ)+1)*d) with h|h
    · rw [min_eq_left h]; nlinarith only [h₂,h₃]
    · rw [min_eq_right h]; nlinarith only [h₄]
  have hsum := sum_le_sum (s:=range u) hp
  rw [←mul_sum,←mul_sum,(SpliceBalanced.depth_moments u).1] at hsum
  change z*((u:ℚ)+1)*q ≤ _
  apply le_of_mul_le_mul_left (a := (u:ℚ))
  · linarith only [hsum]
  · exact hu'

theorem zero_eval (g a b : ℕ) (ha : 1≤a) (hab : a≤b) (h : g≤b) :
    SpliceFinite.mixedFloor g a b = SpliceLine.mixed g (a+b) a 0 := by
  rw [mixed_coords,SpliceFinite.row0 _ _ _ (by omega),SpliceFinite.row0 _ _ _ (by omega),
    SpliceFinite.row0 _ _ _ (by omega)]
  rw [SpliceBalanced.arm_sum,SpliceBalanced.arm_sum,SpliceBalanced.arm_sum]
  rw [show 2*(a+b)-(g+(a+b))=a+b-g by omega,show 2*a-(g+(a+b))=0 by omega,
    show 2*b-(g+(a+b))=b-a-g by omega]
  simp only [SpliceFinite.mixedFloor,if_pos h,Nat.cast_add]
  norm_num [SpliceFinite.w]; ring
end CycleShortCredit

open CycleShortCredit

theorem hitting_splice_sparse_cycle_short_arm_credit (g a b : ℕ) (hg : 3≤g) (ha : 1≤a) (hab : a≤b) (h : g≤b) (z : ℚ)
    (hz : 0≤z) (hu : z≤((a:ℚ)+b)*g/4) :
    let T := (a:ℚ)+b
    SpliceFinite.mixedFloor g a b + z*((a:ℚ)+1)*min 1 (4*(a:ℚ)*((g:ℚ)+b-a)/(T*g)) ≤ SpliceLine.mixed g (a+b) a z := by
  let f := arm g (a+b)
  let d := (g:ℚ)+b-a
  let Z := ((a:ℚ)+b)*g/4
  have ha' : 0<(a:ℚ) := by exact_mod_cast (show 0<a by omega)
  have hab' : (a:ℚ)≤b := by exact_mod_cast hab
  have hg' : 0<(g:ℚ) := by exact_mod_cast (show 0<g by omega)
  have hgb : (g:ℚ)≤b := by exact_mod_cast h
  have hd : 0≤d := by dsimp [d]; linarith
  have hZ : 0<Z := by dsimp [Z]; positivity
  have hA (i : ℕ) (hi : i ∈ range a) :
      2*min z (((i:ℚ)+1)*d) ≤ phi z (f (a+b) i)-phi z (f a i) := by
    have hi' : (i:ℚ)+1 ≤ a := by exact_mod_cast (mem_range.mp hi)
    have hp : f (a+b) i ≤ 0 := by
      dsimp [f,arm]; push_cast
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      linarith only [hi',hgb]
    have hq : ((i:ℚ)+1)*d ≤ f a i := by
      dsimp [f,arm,d]; push_cast
      nlinarith only [sq_nonneg ((i:ℚ)+1)]
    have hq' : 0 ≤ f a i := (mul_nonneg (by positivity) hd).trans hq
    rw [phi_clip _ _ hz,phi_clip _ _ hz,max_eq_right hp,max_eq_left hq',min_eq_right hz]
    linarith only [min_le_min_left z hq]
  have hB (j : ℕ) : phi z (f b j) ≤ phi z (f (a+b) (a+j)) := by
    apply phi_order _ _ _ hz
    dsimp [f,arm]; push_cast
    nlinarith only [mul_nonneg ha'.le (sub_nonneg.mpr hgb)]
  have hs := sum_le_sum (s:=range a) hA
  have hl := sum_le_sum (s:=range b) (fun j _ => hB j)
  have hsum := clipped a d z Z hd hz hZ hu
  have he : (a:ℚ)*d/Z = 4*(a:ℚ)*d/(((a:ℚ)+b)*g) := by dsimp [Z]; field_simp [show (a:ℚ)+b ≠ 0 by positivity, hg'.ne'] <;> ring
  rw [he] at hsum
  simp only [phi,sum_sub_distrib] at hs hl
  dsimp only
  rw [zero_eval g a b ha hab h,mixed_coords,mixed_coords]
  simp only [row,zero_sub,abs_neg,sum_range_add]
  dsimp only [f,d] at hs hl hsum ⊢
  linarith only [hs,hl,hsum]
