import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040ZonalLowering
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial

/-!
# op4040_odd_order_lift

Topic: combinatorics   Node: 5eb31d45cd2e

Provenance: helper lemma. OP-4040, IN-2560. Optimization approach to the signed coefficients in the ordinary spherical design bound of arXiv:2612.00830, for the distance potential question in arXiv:2612.17520. See op4040_nonnegative_low_envelope.

In dimension at least two, let p be odd. A finite normalized nonnegative spherical zonal series with nonnegative even coefficients strictly below p and nonpositive even coefficients above p is dominated at one by a normalized nonnegative series of cutoff one larger with nonnegative coefficients strictly below p and nonpositive coefficients above p. All odd coefficients of the input are unrestricted.
-/

open Finset
set_option maxHeartbeats 2100000
set_option maxRecDepth 4000
namespace ZonalShift

noncomputable def up (d k : ℕ) : ℝ := if k=0 then 1 else ((k:ℝ)+d-2)/(2*k+d-2)

lemma ups (d k : ℕ) (hd : 2 ≤ d) : 0 < up d k ∧ up d k ≤ 1 := by
  have dr : (2:ℝ) ≤ d := by exact_mod_cast hd
  unfold up
  split
  · simp
  rename_i h
  have hk : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have pos : 0 < 2*(k:ℝ)+d-2 := by linarith
  exact ⟨div_pos (by linarith) pos,(div_le_one pos).mpr (by linarith)⟩

lemma mulZ (d k : ℕ) (hd : 2 ≤ d) (t : ℝ) :
    t*spherical_zonal_term d k t =
    up d k * spherical_zonal_term d (k+1) t + (1-up d k)*spherical_zonal_term d (k-1) t := by
  have dr : (2:ℝ) ≤ d := by exact_mod_cast hd
  by_cases h : k=0
  · rw [h,(spherical_zonal_term_one d k hd).2]
    have h1 : spherical_zonal_term d 1 t = t := by
      have nz : 1+((d:ℝ)-3)/2 ≠ 0 := by linarith
      unfold spherical_zonal_term
      dsimp only
      rw [div_eq_iff (DualSweep.upper 1 _ _ (by linarith)).ne']
      norm_num [shifted_jacobi_polynomial,Finset.sum_range_succ,Ring.choose_one_right]
      <;> ring
    simp [up,h1]
  have hk : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have pos : 0 < 2*(k:ℝ)+d-2 := by linarith
  unfold up
  rw [if_neg h]
  apply mul_left_cancel₀ pos.ne'
  rw [mul_add,←mul_assoc _ (_/_) _,←mul_assoc (2*(k:ℝ)+d-2) (1-_),mul_sub,mul_one,
    mul_div_cancel₀ _ pos.ne']
  linear_combination - (op4040_zonal_lowering d hd k t).2

lemma parity (d k : ℕ) (hd : 2 ≤ d) (t : ℝ) :
    spherical_zonal_term d k (-t) = (if k%2=0 then 1 else (-1:ℝ))*spherical_zonal_term d k t := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [(spherical_zonal_term_one d 0 hd).2]
    | succ k =>
      have m := mulZ d k hd (-t)
      have n := mulZ d k hd t
      rw [ih k (by omega),ih (k-1) (by omega)] at m
      apply mul_left_cancel₀ (ups d k hd).1.ne'
      by_cases e : k%2=0
      · rw [if_neg (show (k+1)%2≠0 by omega)]
        rw [if_pos e] at m
        by_cases b : k=0
        · subst k
          simp [up] at m n ⊢
          linarith
        rw [if_neg (show (k-1)%2≠0 by omega)] at m
        linear_combination -m -n
      rw [if_pos (show (k+1)%2=0 by omega)]
      rw [if_neg e,if_pos (show (k-1)%2=0 by omega)] at m
      linear_combination n -m

noncomputable def lift (d : ℕ) (e : ℕ → ℝ) (k : ℕ) :=
  e k + (if k=0 then 0 else up d (k-1)*e (k-1)) + (1-up d (k+1))*e (k+1)

lemma twice (d m : ℕ) (hd : 2 ≤ d) (e : ℕ → ℝ) (cut : ∀ k, m<k → e k=0) (z : ℝ) :
    spherical_zonal_series d (m+1) (lift d e) z = (1+z)*spherical_zonal_series d m e z := by
  let Z := spherical_zonal_term d
  have a : (∑ k ∈ range (m+1+1), e k*Z k z)=∑ k ∈ range (m+1), e k*Z k z := by
    rw [sum_range_succ,cut (m+1) (by omega),zero_mul,add_zero]
  have b : (∑ k ∈ range (m+1+1), (if k=0 then 0 else up d (k-1)*e (k-1))*Z k z) =
      ∑ k ∈ range (m+1), up d k*e k*Z (k+1) z := by
    rw [sum_range_succ']
    simp
  let T := fun k => (1-up d k)*e k*Z (k-1) z
  have c : (∑ k ∈ range (m+1+1), (1-up d (k+1))*e (k+1)*Z k z)=
      ∑ k ∈ range (m+1), T k := by
    have h := sum_range_succ' T (m+1+1)
    rw [sum_range_succ (n:=m+1+1),sum_range_succ (n:=m+1)] at h
    simpa [T,cut (m+1) (by omega),cut (m+1+1) (by omega),show up d 0=1 by simp [up]] using h.symm
  change (∑ k ∈ range (m+1+1), lift d e k * Z k z) = (1+z)*∑ k ∈ range (m+1), e k*Z k z
  simp only [lift,add_mul,sum_add_distrib]
  rw [a,b,c,←sum_add_distrib,←sum_add_distrib,one_mul,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  unfold T Z
  linear_combination -e k * mulZ d k hd z
end ZonalShift

open ZonalShift in
theorem op4040_odd_order_lift (d p m : ℕ) (hd : 2 ≤ d) (hp : p%2=1)
    (f : ℕ → ℝ) (hf : f 0=1)
    (hlow : ∀ k : ℕ, 1 ≤ k → k < p → k%2=0 → 0 ≤ f k)
    (htail : ∀ k : ℕ, p < k → k ≤ m → k%2=0 → f k ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z) :
    ∃ g : ℕ → ℝ, g 0=1 ∧ (∀ k : ℕ, 1 ≤ k → k < p → 0 ≤ g k) ∧
      (∀ k : ℕ, p < k → k ≤ m+1 → g k ≤ 0) ∧
      (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d (m+1) g z) ∧
      spherical_zonal_series d m f 1 ≤ spherical_zonal_series d (m+1) g 1 := by
  let e := fun k => if k ≤ m ∧ k%2=0 then f k else 0
  have ev (z : ℝ) : spherical_zonal_series d m e z =
      (spherical_zonal_series d m f z + spherical_zonal_series d m f (-z))/2 := by
    simp only [spherical_zonal_series_eq_sum_term,←sum_add_distrib,div_eq_mul_inv,sum_mul]
    refine sum_congr rfl fun k hk => ?_
    have km := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [parity d k hd z]
    by_cases b : k%2=0 <;> simp [e,km,b] <;> ring
  have eq (z : ℝ) : spherical_zonal_series d (m+1) (lift d e) z =
      (1+z)*((spherical_zonal_series d m f z+spherical_zonal_series d m f (-z))/2) := by
    rw [twice _ _ hd _ (by intro k hk;simp [e,not_le.mpr hk]),ev]
  have low (k : ℕ) (hk : k≤p) : 0 ≤ e k := by
    unfold e
    split
    · rename_i t
      by_cases b : k=0
      · simp [b,hf]
      exact hlow k (by omega) (by omega) t.2
    exact le_rfl
  have high (k : ℕ) (hk : p≤k) : e k ≤ 0 := by
    unfold e
    split
    · rename_i t
      exact htail k (by omega) t.1 t.2
    exact le_rfl
  refine ⟨lift d e,by simp [lift,e,hf],?_,?_,?_,?_⟩
  · intro k hk kp
    rw [lift,if_neg (by omega)]
    exact add_nonneg (add_nonneg (low k (by omega))
      (mul_nonneg (ups d _ hd).1.le (low _ (by omega))))
      (mul_nonneg (sub_nonneg.mpr (ups d _ hd).2) (low _ (by omega)))
  · intro k pk km
    rw [lift,if_neg (by omega)]
    exact add_nonpos (add_nonpos (high k (by omega))
      (mul_nonpos_of_nonneg_of_nonpos (ups d _ hd).1.le (high _ (by omega))))
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (ups d _ hd).2) (high _ (by omega)))
  · intro z hz
    rw [eq]
    exact mul_nonneg (by linarith [(abs_le.mp hz).1]) (div_nonneg
      (add_nonneg (hF z hz) (hF _ (by simpa using hz))) (by norm_num))
  rw [eq]
  linarith [hF (-1) (by simp)]
