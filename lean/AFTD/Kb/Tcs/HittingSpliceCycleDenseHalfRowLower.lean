import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkRootedSplicePathPositionDecomposition
import AFTD.Kb.Tcs.HittingSpliceMixedFiniteLowerBound
import AFTD.Kb.Tcs.HittingSplicePathPairGain
import AFTD.Kb.Tcs.HittingSpliceBalancedMixedQuadraticLimit
import AFTD.Kb.Tcs.HittingSplicePathPairSwitchBound

/-!
# hitting_splice_cycle_dense_half_row_lower

Topic: graphs   Node: fab313133175

Provenance: helper lemma. AFTD fixed-order and fixed-girth unicyclic extremum question OP-3056, motivated by arXiv:2611.34295, Section 3. The criterion concerns the sum of the larger directed hit over all vertex pairs.

When both arms have lengths at most g, every mixed row with input at most (a+b)g/4 contributes at least ab(g+b−1).
-/

open Finset SpliceGraphCoords

theorem hitting_splice_cycle_dense_half_row_lower (g a b : ℕ) (hab : a≤b) (hg : b≤ g) (z : ℚ)
    (hz : z≤((a:ℚ)+b)*g/4) :
    (a:ℚ)*b*(g+b-1) ≤ SpliceLine.mixed g (a+b) a z := by
  let f := arm g (a+b)
  let δ := (a:ℚ)*((g:ℚ)-b)
  have hgb : (b:ℚ)≤ g := by exact_mod_cast hg
  have hab' : (a:ℚ)≤b := by exact_mod_cast hab
  have hd : 0≤δ := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hgb)
  have sh (j : ℕ) : f (a+b) (a+j)-f b j=δ := by dsimp [f,arm,δ]; push_cast; ring
  have hApoint (i : ℕ) : -(2*(b:ℚ)*((i:ℚ)+1)) ≤ |z-f (a+b) i|-|z-f a i| := by
    have he : f (a+b) i-f a i = -(2*(b:ℚ)*((i:ℚ)+1)) := by dsimp [f,arm]; push_cast; ring
    have h := SpliceFinite.triangle (f (a+b) i) (f a i) z
    simpa only [he,abs_neg,abs_of_nonneg (by positivity : 0≤2*(b:ℚ)*((i:ℚ)+1))] using h
  have hBpoint (j : ℕ) : δ - (if j < b/2 then 2*δ else 0) ≤ |z-f (a+b) (a+j)|-|z-f b j| := by
    by_cases h : j < b/2
    · have ht := SpliceFinite.triangle (f (a+b) (a+j)) (f b j) z
      rw [sh,abs_of_nonneg hd] at ht; rw [if_pos h]; linarith only [ht]
    · have hJ : (b:ℚ) ≤ 2*((j:ℚ)+1) := by exact_mod_cast (show b≤2*(j+1) by omega)
      have hq : z ≤ f b j := by
        dsimp [f,arm]; push_cast
        have h₁ := mul_nonneg (sub_nonneg.mpr hJ)
          (show 0 ≤ 2*((j:ℚ)+1)+b+2*((g:ℚ)+a-b) by linarith only [hgb,Nat.cast_nonneg (α:=ℚ) a,Nat.cast_nonneg (α:=ℚ) b,Nat.cast_nonneg (α:=ℚ) j])
        have h₂ := mul_nonneg (sub_nonneg.mpr hab') (sub_nonneg.mpr hgb)
        nlinarith only [h₁,h₂,hz,mul_nonneg (Nat.cast_nonneg (α:=ℚ) a) (Nat.cast_nonneg (α:=ℚ) b)]
      have hq' : z≤f (a+b) (a+j) := by linarith only [sh j,hd,hq]
      rw [if_neg h,sub_zero,abs_of_nonpos (sub_nonpos.mpr hq'),abs_of_nonpos (sub_nonpos.mpr hq)]
      linarith only [sh j]
  have hA := sum_le_sum (s:=range a) (fun i hi => hApoint i)
  have hB := sum_le_sum (s:=range b) (fun j hj => hBpoint j)
  simp only [sum_neg_distrib,←mul_sum,(SpliceBalanced.depth_moments a).1,sum_sub_distrib] at hA
  rw [sum_sub_distrib,SpliceLine.truncate_sum _ _ (Nat.div_le_self ..),sum_const,sum_const,
    card_range,card_range,nsmul_eq_mul,nsmul_eq_mul,sum_sub_distrib] at hB
  have hh := mul_nonneg (sub_nonneg.mpr (show 2*((b/2:ℕ):ℚ) ≤ b by exact_mod_cast (show 2*(b/2)≤b by omega))) hd
  rw [mixed_coords]; unfold row
  change _ ≤ _ + (∑ i ∈ range (a+b), |z-f (a+b) i|) - _ - _
  rw [sum_range_add]; push_cast
  dsimp only [f] at hA hB ⊢
  linarith only [hA,hB,hh]
