import AFTD.Prelude
import AFTD.Kb.Tcs.HittingSpliceMixedFiniteLowerBound
import AFTD.Kb.Tcs.HittingSplicePathPairGain
import AFTD.Kb.Tcs.HittingSpliceSparseCycleShortArmCredit
import AFTD.Kb.Tcs.SimpleWalkRootedSplicePathPositionDecomposition
import AFTD.Kb.Tcs.HittingSpliceBalancedMixedQuadraticLimit
import AFTD.Kb.Tcs.HittingSplicePathPairSwitchBound

/-!
# hitting_splice_dense_cycle_mean_row_credit

Topic: graphs   Node: 4b8c76e3369c

Provenance: helper lemma. AFTD fixed-order unicyclic hitting-time-index question OP-3056, following the all-pairs index in arXiv:2611.34295, Section 3.

For b≤g and 0≤z≤(a+b)g/4 the mixed gain has the stated lower bound, using at most min(b/2,z/(g+a−b)) adversely shifted long-arm depths and u=min(a,a+b−g) guaranteed short-arm crossings.
-/

open Finset SpliceGraphCoords CycleShortCredit

theorem hitting_splice_dense_cycle_mean_row_credit (g a b : ℕ) (hg : 3≤g) (ha : 1≤a) (hab : a≤b) (h : b≤g) (z : ℚ)
    (hz : 0≤z) (hu : z≤((a:ℚ)+b)*g/4) :
    let T := (a:ℚ)+b
    let u := min a (a+b-g)
    (a:ℚ)*b*(2*(g:ℚ)-1)-2*a*((g:ℚ)-b)*min ((b:ℚ)/2) (z/((g:ℚ)+a-b)) + z*((u:ℚ)+1)*min 1 (4*(u:ℚ)*((g:ℚ)+b-a)/(T*g)) ≤ SpliceLine.mixed g (a+b) a z := by
  let f := arm g (a+b)
  let u := min a (a+b-g)
  let D := (g:ℚ)+b-a
  let C := (g:ℚ)+a-b
  let Z := ((a:ℚ)+b)*g/4
  let δ := (a:ℚ)*((g:ℚ)-b)
  let n := min (b/2) ⌊z/C⌋₊
  have hgb : (b:ℚ)≤g := by exact_mod_cast h
  have hba : (a:ℚ)≤b := by exact_mod_cast hab
  have ha' : 0<(a:ℚ) := by exact_mod_cast (show 0<a by omega)
  have hg' : 0<(g:ℚ) := by exact_mod_cast (show 0<g by omega)
  have hδ : 0≤δ := mul_nonneg ha'.le (sub_nonneg.mpr hgb)
  have hD : 0≤D := by dsimp [D]; linarith
  have hC : 0<C := by dsimp [C]; linarith
  have hZ : 0<Z := by dsimp [Z]; positivity
  have hn : n ≤ b/2 := min_le_left .. 
  have hnf : n ≤ ⌊z/C⌋₊ := min_le_right ..
  have hn' : (n:ℚ) ≤ min ((b:ℚ)/2) (z/C) := by
    apply le_min
    · have eh : (2:ℚ)*n ≤ b := by exact_mod_cast (show 2*n≤b by omega)
      linarith
    · exact (Nat.cast_le.mpr hnf).trans (Nat.floor_le (div_nonneg hz hC.le))
  have haShift (i : ℕ) : f (a+b) i-f a i = -2*(b:ℚ)*((i:ℚ)+1) := by dsimp [f,arm]; push_cast; ring
  have hpA (i : ℕ) : -2*(b:ℚ)*((i:ℚ)+1) +
      (if i<u then 2*min z (((i:ℚ)+1)*D) else 0) ≤ |z-f (a+b) i|-|z-f a i| := by
    by_cases hi : i<u
    · rw [if_pos hi]
      have hh : g+(i+1) ≤ a+b := by dsimp [u] at hi; omega
      have hp : f (a+b) i ≤ 0 := by
        dsimp [f,arm]; push_cast
        apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
        linarith only [show (g:ℚ)+(i+1)≤a+b by exact_mod_cast hh]
      have hq : ((i:ℚ)+1)*D ≤ f a i := by
        dsimp [f,arm,D]; push_cast; nlinarith only [sq_nonneg ((i:ℚ)+1)]
      rw [abs_of_nonneg (sub_nonneg.mpr (hp.trans hz))]
      rcases le_total z (f a i) with hqz|hqz
      · rw [abs_of_nonpos (sub_nonpos.mpr hqz)]
        linarith only [hp,haShift i,min_le_left z (((i:ℚ)+1)*D)]
      · rw [abs_of_nonneg (sub_nonneg.mpr hqz)]
        linarith only [hp,hq,haShift i,min_le_right z (((i:ℚ)+1)*D)]
    · rw [if_neg hi,add_zero]
      have h' := SpliceFinite.triangle (f (a+b) i) (f a i) z
      rw [haShift,abs_of_nonpos (by nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℚ) b) (show 0≤(i:ℚ)+1 by positivity)])] at h'
      linarith only [h']
  have sh (j : ℕ) : f (a+b) (a+j)-f b j=δ := by dsimp [f,arm,δ]; push_cast; ring
  have hpB (j : ℕ) : δ-(if j<n then 2*δ else 0) ≤ |z-f (a+b) (a+j)|-|z-f b j| := by
    by_cases hj : j<n
    · have h' := SpliceFinite.triangle (f (a+b) (a+j)) (f b j) z
      rw [sh,abs_of_nonneg hδ] at h'
      rw [if_pos hj]; linarith only [h']
    · have hr : z≤f b j := by
        by_cases hb : b/2 ≤ j
        · have hJ : (b:ℚ)≤2*((j:ℚ)+1) := by exact_mod_cast (show b≤2*(j+1) by omega)
          dsimp [f,arm]; push_cast
          have h₁ := mul_nonneg (sub_nonneg.mpr hJ)
            (show 0≤2*((j:ℚ)+1)+b+2*((g:ℚ)+a-b) by linarith only [hgb,ha'.le,Nat.cast_nonneg (α:=ℚ) j,Nat.cast_nonneg (α:=ℚ) b])
          nlinarith only [h₁,hu,mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hgb),mul_nonneg ha'.le (Nat.cast_nonneg (α:=ℚ) b)]
        · have hf : ⌊z/C⌋₊ ≤ j := by dsimp [n] at hj; omega
          have h₁ : z/C ≤ (j:ℚ)+1 := by
            linarith only [Nat.lt_floor_add_one (z/C),show (⌊z/C⌋₊:ℚ)≤j by exact_mod_cast hf]
          have h₂ := (div_le_iff₀ hC).mp h₁
          dsimp [f,arm,C] at h₂ ⊢; push_cast
          nlinarith only [h₂,sq_nonneg ((j:ℚ)+1)]
      have hr' : z≤f (a+b) (a+j) := by linarith only [hr,sh j,hδ]
      rw [if_neg hj,sub_zero,abs_of_nonpos (sub_nonpos.mpr hr'),abs_of_nonpos (sub_nonpos.mpr hr)]
      linarith only [sh j]
  have hA := sum_le_sum (s:=range a) (fun i _ => hpA i)
  have hB := sum_le_sum (s:=range b) (fun i _ => hpB i)
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,(SpliceBalanced.depth_moments a).1] at hA
  rw [SpliceLine.truncate_sum _ _ (min_le_left ..)] at hA
  rw [sum_sub_distrib,SpliceLine.truncate_sum _ _ (hn.trans (Nat.div_le_self ..)),sum_const,sum_const,
    card_range,card_range,nsmul_eq_mul,nsmul_eq_mul,sum_sub_distrib] at hB
  have hsum := clipped u D z Z hD hz hZ hu
  have he : (u:ℚ)*D/Z=4*(u:ℚ)*D/(((a:ℚ)+b)*g) := by dsimp [Z]; field_simp [show (a:ℚ)+b ≠ 0 by positivity, hg'.ne'] <;> ring
  rw [he] at hsum
  have hnδ := mul_le_mul_of_nonneg_right hn' hδ
  dsimp only
  rw [mixed_coords]; unfold row
  change _ ≤ _ + (∑ i ∈ range (a+b), |z-f (a+b) i|) - _ - _
  rw [sum_range_add]; push_cast
  dsimp only [f,C,D,δ,u] at hA hB hsum hnδ ⊢
  simp only [Nat.cast_min] at hsum ⊢
  linarith only [hA,hB,hsum,hnδ]
