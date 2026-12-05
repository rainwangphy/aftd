import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkRootedSplicePathPositionDecomposition
import AFTD.Kb.Tcs.HittingSpliceCorePotentialLowerBoundSmallCore
import AFTD.Kb.Tcs.HittingSpliceBalancedMixedQuadraticLimit
import AFTD.Kb.Tcs.HittingSplicePathPairSwitchBound
import AFTD.Kb.Tcs.HittingSplicePathPairGain

/-!
# hitting_splice_mixed_finite_lower_bound

Topic: graphs   Node: 37453d5ec8a3

Provenance: helper lemma. Finite path-pair and mixed-potential estimates for the rooted hitting-time splice question OP-3055, following the index in arXiv:2611.34295 and AFTD’s rooted splice decomposition.

For arbitrary nonnegative rational core potential and arms 1≤a≤b, the mixed contrast is at least ab(2m−1)+[W(a+b−m)−W(b−a−m)]/3 when m≤b, where W(n)=n³−n on truncated natural differences. When m>b it is at least ab(2b−1).
-/

open Finset SpliceGraphCoords
namespace SpliceFinite

def w (n : ℕ) : ℚ := (n:ℚ)^3-n

def mixedFloor (m a b : ℕ) : ℚ :=
  if m ≤ b then (a:ℚ)*b*(2*m-1) + (w (a+b-m)-w (b-a-m))/3
  else (a:ℚ)*b*(2*b-1)

theorem w_mono : Monotone w := by
  apply monotone_nat_of_le_succ
  intro n; unfold w; push_cast
  nlinarith only [sq_nonneg (n:ℚ),Nat.cast_nonneg (α:=ℚ) n]

theorem floor_pos (m a b : ℕ) (hm : 0 < m) (ha : 0 < a) (hab : a≤b) : 0 < mixedFloor m a b := by
  have ha' : (0:ℚ) < a := by exact_mod_cast ha
  have hm' : (1:ℚ)≤ m := by exact_mod_cast hm
  have hb' : (1:ℚ)≤b := by exact_mod_cast (show 1≤b by omega)
  unfold mixedFloor; split_ifs
  · exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos ha' (by linarith)) (by linarith))
      (div_nonneg (sub_nonneg.mpr (w_mono (by omega))) (by norm_num))
  · exact mul_pos (mul_pos ha' (by linarith)) (by linarith)

theorem row0 (m t s : ℕ) (hs : s ≤ t) :
    row s (arm m t s) 0 = (∑ i ∈ range s, arm m t s i) + w (2*s-(m+t))/3 := by
  let k := 2*s-(m+t)
  have hk : k ≤ s := by dsimp [k]; omega
  have he (i : ℕ) : |arm m t s i| = arm m t s i +
      (if i<k then 2*((i:ℚ)+1)*((k:ℚ)-((i:ℚ)+1)) else 0) := by
    by_cases hi : i<k
    · have h : m+t ≤ 2*s := by dsimp [k] at hi; omega
      have hk' : (k:ℚ)=2*s-((m:ℚ)+t) := by
        dsimp [k]; rw [Nat.cast_sub h]; push_cast; rfl
      have hk'' : (i:ℚ)+1 ≤ k := by exact_mod_cast hi
      have hn : arm m t s i ≤ 0 := by
        unfold arm; apply mul_nonpos_of_nonneg_of_nonpos (by positivity); linarith only [hk',hk'']
      rw [abs_of_nonpos hn,if_pos hi,hk']; dsimp [arm]; ring
    · have h : 2*s ≤ m+t+(i+1) := by dsimp [k] at hi; omega
      have hn : 0 ≤ arm m t s i := by
        unfold arm; apply mul_nonneg (by positivity)
        linarith only [show 2*(s:ℚ) ≤ m+t+(i+1) by exact_mod_cast h]
      simp [abs_of_nonneg hn,hi]
  simp only [row,zero_sub,abs_neg,he,sum_add_distrib]
  congr 1
  rw [SpliceLine.truncate_sum _ _ hk]
  have hpoly (i : ℕ) : 2*((i:ℚ)+1)*((k:ℚ)-(i+1)) =
      2*(k:ℚ)*((i:ℚ)+1)-2*((i:ℚ)+1)^2 := by ring
  simp_rw [hpoly]
  rw [sum_sub_distrib,← mul_sum,← mul_sum,(SpliceBalanced.depth_moments k).1,
    (SpliceBalanced.depth_moments k).2]
  change _ = w k / 3
  unfold w; ring

theorem small (m a b : ℕ) (ha : 1≤a) (hab : a≤b) (hm : m≤b) (z : ℚ) (hz : 0≤z) :
    mixedFloor m a b ≤ SpliceLine.mixed m (a+b) a z := by
  have hc := hitting_splice_core_potential_lower_bound_small_core a b m z ha hab hm hz
  have hmin : SpliceLine.mixed m (a+b) a 0 ≤ SpliceLine.mixed m (a+b) a z := by
    simp only [mixed_coords,row,arm,Nat.cast_add,Nat.cast_one] at hc ⊢
    exact hc
  refine le_trans (le_of_eq ?_) hmin
  rw [mixed_coords,row0 _ _ _ (by omega),row0 _ _ _ (by omega),row0 _ _ _ (by omega)]
  rw [SpliceBalanced.arm_sum,SpliceBalanced.arm_sum,SpliceBalanced.arm_sum]
  rw [show 2*(a+b)-(m+(a+b))=a+b-m by omega,show 2*a-(m+(a+b))=0 by omega,
    show 2*b-(m+(a+b))=b-a-m by omega]
  simp only [mixedFloor,if_pos hm,Nat.cast_add]
  norm_num [w]; ring

theorem triangle (p q z : ℚ) : -|p-q| ≤ |z-p|-|z-q| := by
  have h := abs_add_le (z-p) (p-q)
  rw [show z-p+(p-q)=z-q by ring] at h; linarith

theorem large (m a b : ℕ) (hm : b < m) (z : ℚ) :
    mixedFloor m a b ≤ SpliceLine.mixed m (a+b) a z := by
  let f := arm m (a+b)
  have h₁ (i : ℕ) : -(2*(b:ℚ)*((i:ℚ)+1)) ≤ |z-f (a+b) i|-|z-f a i| := by
    have he : f (a+b) i-f a i = -(2*(b:ℚ)*((i:ℚ)+1)) := by dsimp [f,arm]; push_cast; ring
    have h := triangle (f (a+b) i) (f a i) z
    simpa only [he,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*(b:ℚ)*((i:ℚ)+1))] using h
  have h₂ (j : ℕ) : -((a:ℚ)*(m-b)) ≤ |z-f (a+b) (a+j)|-|z-f b j| := by
    have he : f (a+b) (a+j)-f b j = (a:ℚ)*(m-b) := by dsimp [f,arm]; push_cast; ring
    have h := triangle (f (a+b) (a+j)) (f b j) z
    simpa only [he,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℚ) a) (sub_nonneg.mpr (show (b:ℚ) ≤ m by exact_mod_cast hm.le)))] using h
  have hA := sum_le_sum (s:=range a) (fun i hi => h₁ i)
  have hB := sum_le_sum (s:=range b) (fun i hi => h₂ i)
  simp only [sum_neg_distrib,← mul_sum,(SpliceBalanced.depth_moments a).1,sum_const,card_range,nsmul_eq_mul,
    sum_sub_distrib] at hA hB
  rw [mixed_coords,mixedFloor,if_neg (not_le.mpr hm)]
  unfold row
  change _ ≤ _ + (∑ i ∈ range (a+b), |z-f (a+b) i|) - _ - _
  rw [sum_range_add]
  push_cast
  dsimp only [f] at hA hB ⊢
  linarith only [hA,hB]

end SpliceFinite
open SpliceFinite

theorem hitting_splice_mixed_finite_lower_bound (m a b : ℕ) (ha : 1≤a) (hab : a≤b) (z : ℚ) (hz : 0≤z) :
    mixedFloor m a b ≤ SpliceLine.mixed m (a+b) a z := by
  by_cases h : m≤b
  · exact small m a b ha hab h z hz
  · exact large m a b (lt_of_not_ge h) z
