import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.Op4040OddOrderLift
import AFTD.Kb.Tcs.SphericalDesignLpValues
import AFTD.Kb.Tcs.Op4040OptimizerLowBand
import AFTD.Kb.Tcs.Op4040ZonalLowering
import AFTD.Kb.Tcs.SphericalDesignLpContactIff
import AFTD.Kb.Tcs.SphericalDesignLpBounded
import AFTD.Kb.Tcs.Op4040FixedCutoffOptimum
import AFTD.Kb.Tcs.Op4040ContactQuadrature
import AFTD.Kb.Tcs.SphericalDesignLpUpperCoefficients
import AFTD.Kb.Tcs.MonicRecurrenceMomentGapSign

/-!
# spherical_design_lp_upper_strip

Topic: combinatorics   Node: 19149203ce1c

Provenance: original. Related work: OP-4040, IN-2720. Ordinary spherical design LP as in arXiv:2612.00830 in the approach to the unequal-radius problem extending arXiv:2612.17520. Compare the classical nonnegative linearization criterion in https://math.uni.wroc.pl/~szwarc/ps/linear.pdf#page=2 and the low band in op4040_optimizer_low_band.

For natural numbers d, p, m with d ≥ 4, p ≥ 2, m ≥ p, let f be a sequence of real coefficients with f(0)=1, and f(k)≤0 whenever p<k≤m. Its normalized zonal series F through m in dimension d is nonnegative on [−1,1]. Assume F(1) is the greatest element (IsGreatest, including membership) of spherical_design_lp_values d p over all finite cutoffs. For a natural j with 1≤j≤p, suppose every natural k satisfying p+1<k<p+1+j and k mod 2 = (p+1) mod 2 also satisfies k≤m and f(k)≠0. Then f(p+1−j)≥0.
-/

open Finset ZonalShift DesignBorder
namespace DesignStrip
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800

def scale (d : ℕ) : ℕ → ℝ
 | 0 => 1
 | k+1 => 2*up d k*scale d k

def rate (d : ℕ) : ℕ → ℝ
 | 0 => 0
 | k+1 => 4*up d k*(1-up d (k+1))

def basis (d k : ℕ) (x : ℝ) : ℝ := scale d k*spherical_zonal_term d k (x/2)

lemma pos (d : ℕ) (hd : 2 ≤ d) (k : ℕ) : 0 < scale d k := by
  induction k with
  | zero => simp [scale]
  | succ k ih =>
    rw [scale]
    exact mul_pos (mul_pos zero_lt_two (ups d k hd).1) ih

lemma recBasis (d : ℕ) (hd : 2 ≤ d) (x : ℝ) (k : ℕ) :
    basis d (k+1) x + rate d k * basis d (k-1) x = x*basis d k x := by
  have h : rate d k*scale d (k-1) = 2*(1-up d k)*scale d k := by
    cases k with
    | zero => simp [rate,up]
    | succ k => rw [rate,Nat.add_sub_cancel,show scale d (k+1)=2*up d k*scale d k by rfl];ring
  unfold basis
  rw [← mul_assoc (rate d k),h,show scale d (k+1)=2*up d k*scale d k by rfl]
  linear_combination -2 * scale d k * (mulZ d k hd (x/2))

lemma weights (d : ℕ) (hd : 4 ≤ d) :
    (∀ i, 0 ≤ rate d i) ∧ Monotone (rate d) ∧ (∀ i, rate d i ≤ 1) := by
  have d2 : 2 ≤ d := by omega
  have dr : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  have wn : ∀ i, 0 ≤ rate d i := by
    rintro (_|i)
    · exact le_rfl
    rw [rate]
    exact mul_nonneg (mul_nonneg (by norm_num) (ups d i d2).1.le)
      (sub_nonneg.mpr (ups d _ d2).2)
  have formula (i : ℕ) : rate d (i+1) =
      1-((d:ℝ)-2)*(d-4)/((2*i+d-2)*(2*i+d)) := by
    have e : up d i = ((i:ℝ)+d-2)/(2*i+d-2) := by
      unfold up
      split
      · subst i
        simp only [Nat.cast_zero,mul_zero,zero_add]
        rw [div_self (by linarith : (d:ℝ)-2≠0)]
      rfl
    rw [rate,e,up,if_neg (by omega)]
    push_cast
    have p0 : 0 < 2*(i:ℝ)+d-2 := by linarith [(Nat.cast_nonneg (α := ℝ) i)]
    have p1 : 0 < 2*(i:ℝ)+d := by linarith
    have p2 : 0 < 2*((i:ℝ)+1)+d-2 := by linarith
    rw [show 2*((i:ℝ)+1)+d-2=2*(i:ℝ)+d by ring]
    generalize hP : 2*(i:ℝ)+d-2 = a
    generalize hQ : 2*(i:ℝ)+d = b
    have ha : a ≠ 0 := by linarith
    have hb : b ≠ 0 := by linarith
    field_simp
    rw [←hP,←hQ]
    ring
  have n : 0 ≤ ((d:ℝ)-2)*(d-4) := mul_nonneg (by linarith) (by linarith)
  refine ⟨wn,monotone_nat_of_le_succ ?_,?_⟩
  · rintro (_|i)
    · exact wn 1
    rw [formula,formula]
    apply sub_le_sub_left
    apply div_le_div_of_nonneg_left n
    · have ip := Nat.cast_nonneg (α := ℝ) i
      exact mul_pos (by linarith) (by linarith)
    push_cast
    have ip := Nat.cast_nonneg (α := ℝ) i
    nlinarith
  rintro (_|i)
  · exact zero_le_one
  rw [formula]
  have ip := Nat.cast_nonneg (α := ℝ) i
  exact sub_le_self _ (div_nonneg n (mul_nonneg (by linarith) (by linarith)))

def rule {ι : Type} (s : Finset ι) (w z : ι → ℝ) : (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun F := ∑ i ∈ s, w i * F (2*z i)
  map_add' F G := by simp [mul_add,sum_add_distrib]
  map_smul' r F := by simp [mul_sum,mul_left_comm]

lemma rule_eval {ι : Type} (s : Finset ι) (w z : ι → ℝ) (F : ℝ → ℝ) :
    rule s w z F=∑ i ∈ s, w i * F (2*z i) := rfl

lemma rule_basis {ι : Type} (s : Finset ι) (w z : ι → ℝ) (d k : ℕ) :
    rule s w z (basis d k) = scale d k*(∑ i ∈ s, w i*spherical_zonal_term d k (z i)) := by
  rw [rule_eval,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [basis,mul_left_comm]

lemma mean (d m : ℕ) (hd : 2 ≤ d) (f U : ℕ → ℝ) (hf : f 0=1)
    (u0 : U 0=1) (cp : ∀ k, 1 ≤ k → k ≤ m → f k ≠ 0 → U k=0)
    {ι : Type} (s : Finset ι) (w z : ι → ℝ)
    (hU : ∀ k, U k=∑ i ∈ s,w i*spherical_zonal_term d k (z i)) :
    (∑ i ∈ s,w i*spherical_zonal_series d m f (z i))=1 := by
  rw [DesignBorder.swap,sum_range_succ']
  have v (k : ℕ) (hk : k ∈ range m) : f (k+1)*U (k+1)=0 := by
    by_cases h : f (k+1)=0
    · simp [h]
    rw [cp _ (by omega) (mem_range.mp hk) h,mul_zero]
  simp only [←hU,u0,hf,one_mul,add_eq_right]
  exact sum_eq_zero v

lemma on_rule (m d : ℕ) (f : ℕ → ℝ) (H : ℝ → ℝ)
    {ι : Type} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ |z i| ≤ 1)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (one : (∑ i ∈ s,w i*spherical_zonal_series d m f (z i))=1)
    (bh : ∀ x, |x| ≤ 2 → H x ≤ H 2) :
    rule s w z (fun x => H x*spherical_zonal_series d m f (x/2)) ≤ H 2 := by
  conv_rhs => rw [← mul_one (H 2),← one,mul_sum]
  rw [rule_eval]
  refine sum_le_sum fun i hi => ?_
  have a := hw i hi
  have t := hF _ a.2
  simp only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_right (bh _ (by rw [abs_mul,abs_of_pos zero_lt_two];linarith [a.2]))
    (mul_nonneg a.1 t)

lemma at_one (m d : ℕ) (f : ℕ → ℝ) (H : ℝ → ℝ)
    {ι : Type} (s : Finset ι) (w z : ι → ℝ)
    (sole : ∀ i ∈ s, (1-z i)*(w i*spherical_zonal_series d m f (z i))=0)
    (one : (∑ i ∈ s,w i*spherical_zonal_series d m f (z i))=1) :
    rule s w z (fun x => H x*spherical_zonal_series d m f (x/2)) = H 2 := by
  conv_rhs => rw [← mul_one (H 2),← one,mul_sum]
  rw [rule_eval]
  refine sum_congr rfl fun i hi => ?_
  simp only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [mul_left_comm]
  rcases mul_eq_zero.mp (sole i hi) with h|h
  · rw [← sub_eq_zero.mp h,mul_one]
  rw [h,mul_zero,mul_zero]

lemma reflect (d p m : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p)
    (f U : ℕ → ℝ) (hf : f 0=1) (ht : ∀ j, p < j → f j ≤ 0)
    (hc : ∀ j, m < j → f j=0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (u0 : U 0=1) (hu : ∀ k, 1 ≤ k → 0 ≤ U k ∧ (k ≤ p → U k=0))
    {ι : Type} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ |z i| ≤ 1 ∧ (z i = 1 ∨ spherical_zonal_series d m f (z i)=0))
    (us : ∀ k, U k=∑ i ∈ s,w i*spherical_zonal_term d k (z i))
    (one : (∑ i ∈ s,w i*spherical_zonal_series d m f (z i))=1)
    (odd : p%2=1) :
    ∀ i ∈ s, (1- -z i)*(w i*spherical_zonal_series d m f (-z i))=0 := by
  let e (k : ℕ) := if k%2=0 then 2*f k else 0
  let F := spherical_zonal_series d m f
  have ec : ∀ j, m < j → e j=0 := by intro j hj;simp [e,hc j hj]
  have val (x : ℝ) : spherical_zonal_series d m e x = F x + F (-x) := by
    simp only [F,spherical_zonal_series_eq_sum_term,← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [parity d k hd]
    unfold e
    split <;> ring
  let r := sh d 1 e
  have r0 : r 0=2 := by simp [r,sh,e,hf]
  have rn (k : ℕ) (hk : p < k) : r k ≤ 0 := by
    have en (j : ℕ) (hj : p ≤ j) : e j ≤ 0 := by
      unfold e
      split
      · exact mul_nonpos_of_nonneg_of_nonpos zero_le_two (ht _ (by omega))
      exact le_rfl
    exact (DesignBorder.neg d k hd (by omega) 1 zero_le_one e (en _ hk.le)
        (en _ (by omega))).trans
      (mul_nonpos_of_nonneg_of_nonpos (ups d _ hd).1.le (en _ (by omega)))
  have cost : (∑ i ∈ s,w i*spherical_zonal_series d (m+1) r (z i)) ≤ 2 := by
    rw [DesignBorder.swap,sum_range_succ']
    simp only [←us,r0,u0,mul_one,add_le_iff_nonpos_left]
    refine sum_nonpos fun i hi => ?_
    rcases le_or_gt (i+1) p with le|gt
    · simp [(hu (i+1) (by omega)).2 le]
    exact mul_nonpos_of_nonpos_of_nonneg (rn _ gt) (hu _ (by omega)).1
  let R (i : ι) := (1- -z i)*(w i*F (-z i))
  have eq : (∑ i ∈ s,w i*spherical_zonal_series d (m+1) r (z i)) =
      2*(∑ i ∈ s,w i*F (z i)) + ∑ i ∈ s,R i := by
    rw [mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    unfold r R
    rw [(DesignBorder.raise d m hd 1 e ec).2,val]
    rcases (hw i hi).2.2 with h|h
    · rw [h];ring
    rw [show F (z i)=0 from h];ring
  change (∑ i ∈ s,w i*F (z i))=1 at one
  rw [eq,one] at cost
  have nn (i : ι) (hi : i ∈ s) : 0 ≤ R i := by
    have a := hw i hi
    exact mul_nonneg (by linarith [(abs_le.mp a.2.1).1])
       (mul_nonneg a.1 (hF _ (by simpa using a.2.1)))
  exact (sum_eq_zero_iff_of_nonneg nn).mp (le_antisymm (by linarith) (sum_nonneg nn))

def sign (k : ℕ) := if k%2=0 then (1:ℝ) else -1

lemma neg_rule {ι : Type} (s : Finset ι) (w z : ι → ℝ) (d k : ℕ) (hd : 2 ≤ d) :
    (∑ i ∈ s,w i*spherical_zonal_term d k (-z i)) =
       sign k*(∑ i ∈ s,w i*spherical_zonal_term d k (z i)) := by
  simp only [parity d k hd,sign,mul_sum,mul_left_comm]

lemma projected (d p m j : ℕ) (hd : 4 ≤ d) (hp : 2 ≤ p) (hm : p ≤ m)
    (hj : 1 ≤ j) (jp : j ≤ p)
    (f U : ℕ → ℝ) (hf : f 0=1) (ht : ∀ k, p < k → f k ≤ 0)
    (hc : ∀ k, m < k → f k=0)
    (hF : ∀ t : ℝ, |t| ≤ 1 → 0 ≤ spherical_zonal_series d m f t)
    (u0 : U 0=1) (hu : ∀ k, 1 ≤ k → 0 ≤ U k ∧ (k ≤ p → U k=0))
    (cp : ∀ k, 1 ≤ k → k ≤ m → f k ≠ 0 → U k=0)
    (gap : ∀ k, p+1 < k → k < p+1+j → k%2=(p+1)%2 → U k=0)
    {ι : Type} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ |z i| ≤ 1 ∧ (z i = 1 ∨ spherical_zonal_series d m f (z i)=0))
    (us : ∀ k, U k=∑ i ∈ s,w i*spherical_zonal_term d k (z i)) :
    0 ≤ f (p+1-j) := by
  have h2 : 2 ≤ d := by omega
  let F := spherical_zonal_series d m f
  have one := mean d m h2 f U hf u0 cp s w z us
  have h1 : (∑ k ∈ range (m+1+1), sh d 0 f k*U k)=1 := by
    simp only [us]
    rw [←DesignBorder.swap,←one]
    refine sum_congr rfl fun i hi => ?_
    rw [(DesignBorder.raise d m h2 0 f hc).2]
    rcases (hw i hi).2.2 with h|h <;> simp [h]
  have pu := (DesignBorder.lead d p m h2 hp hm f U hf ht hc hF u0 hu h1).2
  obtain ⟨a,a0,at',aF,ab⟩ := op4040_fixed_cutoff_optimum d (m+j) (m+j) h2
  obtain ⟨ι',t,v,y,hy,hy1,hv,_⟩ :=
    op4040_contact_quadrature d (m+j) (m+j) h2 a a0 at' aF ab
  let W (k : ℕ) := ∑ i ∈ t,v i*spherical_zonal_term d k (y i)
  have w0 : W 0=1 := by simp [W,(spherical_zonal_term_one d 0 h2).2,hy1]
  have wz (k) (hk : 1 ≤ k) (km : k ≤ m+j) : W k = 0 := (hv k hk km).2 (.inl km)
  let g (k : ℕ) := f k/scale d k
  let L := rule s w z + sign (p+1) • rule s w (fun i => -z i) -
      (1+sign (p+1)) • rule t v y
  have ev (k : ℕ) : L (basis d k) = scale d k*
      ((1+sign (p+1)*sign k)*U k-(1+sign (p+1))*W k) := by
    simp only [L,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,rule_basis,neg_rule s w z d k h2,←us]
    unfold W
    ring
  have evpos (k : ℕ) (hk : 1 ≤ k) (km : k ≤ m+j) :
      L (basis d k) = if k%2=(p+1)%2 then 2*scale d k*U k else 0 := by
    rw [ev,wz k hk km]
    unfold sign
    split_ifs <;> first | omega | ring
  obtain ⟨vn,vm,vc⟩ := weights d hd
  have gn : 0 ≤ g (p+1-j) := by
    refine monic_recurrence_moment_gap_sign (rate d) rfl vn vm vc (basis d) (recBasis d h2)
      (p+1) j m hj (by omega) (by omega) g ?_ L ?_ ?_ ?_ ?_ ?_ ?_
    · intro k hn _
      exact div_nonpos_of_nonpos_of_nonneg (ht _ hn) (pos d h2 k).le
    · intro k hk
      by_cases hk0 : k=0
      · rw [hk0,ev,w0,u0,show sign 0=1 by simp [sign]]
        ring
      rw [evpos k (by omega) (by omega),(hu k (by omega)).2 (by omega)]
      simp
    · intro k h km
      by_cases hk0 : k=0
      · rw [hk0,ev,w0,u0,show sign 0=1 by simp [sign]]
        ring
      rw [evpos k (by omega) km,if_neg h]
    · intro k hk km
      rw [evpos k (by omega) km]
      split
      · exact mul_nonneg (mul_nonneg zero_le_two (pos d h2 k).le) (hu _ (by omega)).1
      exact le_rfl
    · rw [evpos _ (by omega) (by omega),if_pos rfl]
      exact mul_pos (mul_pos zero_lt_two (pos d h2 _)) pu
    · intro k hk ku ke
      rw [evpos _ (by omega) (by omega),gap k hk ku ke]
      simp
    intro H bh
    have rewriteF (x : ℝ) : (∑ b ∈ range (m+1),g b*basis d b x) = F (x/2) := by
      unfold F
      rw [spherical_zonal_series_eq_sum_term]
      refine sum_congr rfl fun b _ => ?_
      rw [basis,←mul_assoc,show g b * scale d b = f b from div_mul_cancel₀ _ (pos d h2 b).ne']
    have only1 : ∀ i ∈ s, (1-z i)*(w i*F (z i))=0 := by
      intro i hi
      rcases (hw i hi).2.2 with h|h
      · simp [h]
      simp [F,h]
    have onem := mean d m h2 f (fun k => sign k*U k) hf (by simp [sign,u0])
      (fun k hk km h => by rw [cp _ hk km h,mul_zero]) s w (fun i => -z i)
      (fun k => by rw [us,neg_rule s w z d k h2])
    have onew := mean d m h2 f W hf w0 (fun k hk km _ => wz k hk (by omega)) t v y (fun k => rfl)
    simp only [rewriteF,F,L,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [at_one m d f H s w z only1 one]
    by_cases odd : p%2=1
    · have ref := reflect d p m h2 hp f U hf ht hc hF u0 hu s w z hw us one odd
      rw [at_one m d f H s w (fun i => -z i) ref onem, show sign (p+1)=1 from if_pos (by omega)]
      have le := on_rule m d f H t v y (fun i hi => ⟨(hy i hi).1,(hy i hi).2.1⟩) hF onew bh
      linarith
    rw [show sign (p+1)= -1 from if_neg (by omega)]
    have le := on_rule m d f H s w (fun i => -z i)
      (fun i hi => ⟨(hw i hi).1, by simpa using (hw i hi).2.1⟩) hF onem bh
    linarith
  have z := mul_nonneg gn (pos d h2 (p+1-j)).le
  rwa [show g (p+1-j)*scale d (p+1-j)=f (p+1-j) from div_mul_cancel₀ _ (pos d h2 _).ne'] at z
end
end DesignStrip

open DesignStrip
set_option maxHeartbeats 2200000

theorem spherical_design_lp_upper_strip (d p m j : ℕ) (hd : 4 ≤ d) (hp : 2 ≤ p)
    (hm : p ≤ m) (hj : 1 ≤ j) (jp : j ≤ p)
    (f : ℕ → ℝ) (hf : f 0=1)
    (ht : ∀ k, p < k → k ≤ m → f k ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (best : IsGreatest (spherical_design_lp_values d p) (spherical_zonal_series d m f 1))
    (block : ∀ k, p+1 < k → k < p+1+j → k%2=(p+1)%2 → k ≤ m ∧ f k ≠ 0) :
    0 ≤ f (p+1-j) := by
  have h2 : 2 ≤ d := by omega
  obtain ⟨ι,s,w,z,hw,hw1,_,hu⟩ :=
    (spherical_design_lp_contact_iff d p m h2 f hf ht hF).mp best
  let U (k : ℕ) := ∑ i ∈ s,w i*spherical_zonal_term d k (z i)
  have u0 : U 0=1 := by simp [U,(spherical_zonal_term_one d 0 h2).2,hw1]
  have un (k) (hk : 1 ≤ k) : 0 ≤ U k ∧ (k ≤ p → U k=0) :=
    ⟨(hu k hk).1,fun h => (hu k hk).2 (.inl h)⟩
  let g (k : ℕ) := if k ≤ m then f k else 0
  have g0 : g 0=1 := by simp [g,hf]
  have eg : spherical_zonal_series d m g = spherical_zonal_series d m f :=
    funext (DesignMass.extend d m m le_rfl f)
  have gc (k) (hk : m < k) : g k=0 := if_neg (by omega)
  have gt (k) (hk : p < k) : g k ≤ 0 := by
    unfold g
    split
    · exact ht _ hk (by assumption)
    exact le_rfl
  have cp (k) (hk : 1 ≤ k) (km : k ≤ m) (h : g k ≠ 0) : U k=0 :=
    (hu k hk).2 (.inr ⟨km,by rwa [show f k=g k from (if_pos km).symm]⟩)
  have gap (k) (hk : p+1 < k) (ku : k < p+1+j) (ke : k%2=(p+1)%2) : U k=0 :=
    (hu k (by omega)).2 (.inr (block k hk ku ke))
  have e : g (p+1-j)=f (p+1-j) := if_pos (by omega)
  rw [←e]
  exact DesignStrip.projected d p m j hd hp hm hj jp g U g0 gt gc (by rwa [eg])
    u0 un cp gap s w z (by rwa [eg]) (fun _ => rfl)
