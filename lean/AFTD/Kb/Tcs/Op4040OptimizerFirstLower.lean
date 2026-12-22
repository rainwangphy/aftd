import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.Op4040ThirdSignLargeOrder
import AFTD.Kb.Tcs.Op4040FirstTwoSigns
import AFTD.Kb.Tcs.Op4040ContactQuadrature
import AFTD.Kb.Tcs.Op4040OddOrderLift

/-!
# op4040_optimizer_first_lower

Topic: combinatorics   Node: 696836ae1a27

Provenance: helper lemma. OP-4040, IN-2573. The ordinary design LP in arXiv:2612.00830, for the unequal-radius extension of arXiv:2612.17520. Uses the contact quadrature and angular resolvent argument of op4040_third_sign_large_order. Computations 73799 and 73831.

Let d≥2 and m≥p≥2 be integers. At fixed d,p,m suppose F is a spherical zonal series through degree m with coefficients f(k) in dimension d and maximizes the value at one among those with f(0)=1, f(k)≤0 for p<k≤m and nonnegative values throughout [−1,1]. Write A=3p²+3(d−1)p+(d−1)². Then the degree one coefficient f(1) satisfies d p³ ≤ (p³+(d−1)A) f(1).
-/

open ZonalShift CubicFlux Finset
namespace DesignMean
set_option maxHeartbeats 2900000
set_option maxRecDepth 4500

noncomputable def top (d k : ℕ) (t c r : ℝ) :=
  1 - t*k + CubicFlux.Q c r d k

lemma rates (d p m : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p) (hm : p ≤ m) :
    ∃ t c r : ℝ, 0 < t ∧ 0 < c ∧ 0 < r ∧
      (∀ k : ℕ, p ≤ k → k ≤ m → 0 ≤ top d k t c r ∧
        (k=p ∨ k=m → top d k t c r=0)) ∧
      ((d:ℝ)*t + top d 1 t c r) * p^3 ≤ (p:ℝ)^3 +
        (d-1)*(3*(p:ℝ)^2+3*(d-1)*p+((d:ℝ)-1)^2) := by
  let D := (d:ℝ)-2
  have dr : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have dn : 0 ≤ D := by unfold D; linarith
  have pr : 2 ≤ (p:ℝ) := by exact_mod_cast hp
  have mr : (p:ℝ) ≤ m := by exact_mod_cast hm
  have pp : 0 < (p:ℝ) := by linarith
  have mp : 0 < (m:ℝ) := by linarith
  let r := (D+p)*(D+m)+(p:ℝ)*(D+p+m)
  let t := r/((p:ℝ)^2*m)
  let c := t*(D+2*p+m)-1
  have hr : 0 < r := by unfold r; positivity
  have ht : 0 < t := by unfold t; positivity
  have tc : t*((p:ℝ)^2*m)=r := div_mul_cancel₀ _ (by positivity)
  have ct : 0 < c := by
    apply sub_pos.mpr
    have tr : 1 < t*p := by
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ (p:ℝ)*m by positivity)
      rw [one_mul,show t*p*((p:ℝ)*m)=r by rw [←tc] <;> ring]
      unfold r
      nlinarith [mul_nonneg dn pp.le,mul_nonneg dn mp.le,sq_nonneg D]
    exact tr.trans_le (mul_le_mul_of_nonneg_left (by linarith) ht.le)
  refine ⟨t,c,r,ht,ct,hr,?_,?_⟩
  · intro k hpk hkm
    have kr : (p:ℝ) ≤ k := by exact_mod_cast hpk
    have km : (k:ℝ) ≤ m := by exact_mod_cast hkm
    have K : 0 < (k:ℝ) := by linarith
    have hden : 0 < r+(k:ℝ)*(k+d-2) := by
      exact add_pos hr (mul_pos K (by linarith))
    have form : top d k t c r = t*((k:ℝ)-p)^2*(m-k) / (r+(k:ℝ)*(k+d-2)) := by
      unfold top CubicFlux.Q c
      field_simp
      dsimp only [t,r,D]
      field_simp
      ring
    rw [form]
    exact ⟨div_nonneg (mul_nonneg (by positivity) (by linarith)) hden.le,
      fun e => by rcases e with rfl|rfl <;> simp⟩
  · have h1 : 0 < (d:ℝ)-1 := by linarith
    have h2 : 0 < r+((d:ℝ)-1) := by positivity
    have ratio : c/(r+((d:ℝ)-1)) ≤ (D+2*p+m)/((p:ℝ)^2*m) := by
      rw [div_le_div_iff₀ h2 (by positivity)]
      calc
        _ ≤ t*(D+2*p+m)*((p:ℝ)^2*m) :=
          mul_le_mul_of_nonneg_right (by unfold c; linarith) (by positivity)
        _ = (D+2*p+m)*r := by linear_combination (D+2*p+m)*tc
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    let L := 3*(p:ℝ)^2 + 3*(d-1)*p + ((d:ℝ)-1)^2
    have q : (t + c/(r+((d:ℝ)-1)))*(p:ℝ)^3 ≤ L := by
      apply le_trans (mul_le_mul_of_nonneg_right (add_le_add_right ratio t) (by positivity))
      unfold t
      field_simp
      unfold r L
      rw [show (d:ℝ)=D+2 by unfold D;ring]
      have x := mul_nonneg (sub_nonneg.mpr mr)
        (show 0 ≤ D^2+2*D*p+(p:ℝ)^2+D+2*p by positivity)
      nlinarith only [x,mul_nonneg dn pp.le,mul_nonneg dn mp.le,pp.le,mp.le,
        mul_nonneg pp.le mp.le]
    change _ ≤ (p:ℝ)^3 + (d-1)*L
    have aux : (d:ℝ)*t + top d 1 t c r = 1 + (d-1)*(t+c/(r+((d:ℝ)-1))) := by
      simp only [top,CubicFlux.Q,Nat.cast_one,mul_one,one_mul,show 1+(d:ℝ)-2 = d-1 by ring]
      ring
    rw [aux]
    linarith only [mul_le_mul_of_nonneg_left q h1.le]
end DesignMean

open Finset ZonalShift CubicFlux
namespace DesignMean
set_option maxHeartbeats 2300000
noncomputable def flux (d k : ℕ) (t c r : ℝ) (U : ℕ → ℝ) : ℝ :=
  t*k*U (k-1)+top d k t c r*(up d k*U (k+1)+(1-up d k)*U (k-1))-
    (1+CubicFlux.Q c r d k)*U k

lemma support (d m : ℕ) (hd : 2 ≤ d) (f : ℕ → ℝ)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (t c r : ℝ) (hc : 0 < c) (hr : 0 < r) (z : ℝ) (hz : |z| ≤ 1)
    (h : z=1 ∨ spherical_zonal_series d m f z=0) :
    0 ≤ ∑ k ∈ range (m+1), f k*flux d k t c r (fun i => spherical_zonal_term d i z) := by
  rcases h with rfl|h
  · exact sum_nonneg fun k _ => by
      simp only [flux,top,(spherical_zonal_term_one d _ hd).1]
      exact le_of_eq (by ring)
  have v := ZonalShift.vanish d m hd f hF z hz h
  have q := CubicFlux.contact d m hd f hF c r hc hr z hz h
  rw [spherical_zonal_series_eq_sum_term] at h
  calc
    0 ≤ (z-1)*((∑ k ∈ range (m+1), f k*CubicFlux.Q c r d k*spherical_zonal_term d k z)+
          ∑ k ∈ range (m+1), f k*spherical_zonal_term d k z) +
        t*((∑ k ∈ range (m+1), f k*(k:ℝ)*spherical_zonal_term d (k-1) z)
          -z*∑ k ∈ range (m+1), f k*(k:ℝ)*spherical_zonal_term d k z) := by
      rw [h,v,sub_self,mul_zero,add_zero,add_zero]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (abs_le.mp hz).2) q
    _ = _ := by
      simp only [mul_sum,←sum_add_distrib,←sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      simp only [flux,top,← mulZ d k hd z]
      ring

lemma avg (d p m : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p) (hm : p ≤ m)
    (f U : ℕ → ℝ) (hf : f 0=1) (ht : ∀ k : ℕ, p < k → k ≤ m → f k ≤ 0)
    (u0 : U 0=1) (hu : ∀ k, 1 ≤ k → k ≤ m → 0 ≤ U k ∧ (k ≤ p ∨ f k ≠ 0 → U k=0))
    (t c r : ℝ) (ht' : 0 < t)
    (hc : ∀ k : ℕ, p ≤ k → k ≤ m → 0 ≤ top d k t c r ∧
        (k=p ∨ k=m → top d k t c r=0)) :
    (∑ k ∈ range (m+1), f k*flux d k t c r U) ≤
        -1+(t+top d 1 t c r/d)*f 1 := by
  have lo (k) (k1 : 1 ≤ k) (kp : k ≤ p) : U k=0 :=
    (hu k k1 (kp.trans hm)).2 (.inl kp)
  have he : (∑ k ∈ range (m+1), f k*flux d k t c r U) ≤
      ∑ k ∈ range 2, f k*flux d k t c r U := by
    rw [← sum_sdiff (range_mono (show 2 ≤ m+1 by omega))]
    apply add_le_of_nonpos_left
    apply sum_nonpos
    intro k h
    simp only [mem_sdiff,mem_range] at h
    have km : k ≤ m := by omega
    rcases lt_or_ge k p with kp|pk
    · simp [flux,lo (k+1) (by omega) kp,lo k (by omega) kp.le,lo (k-1) (by omega) (by omega)]
    by_cases e : f k=0
    · simp [e]
    obtain ⟨hn,he⟩ := hc k pk km
    unfold flux
    rw [(hu k (by omega) km).2 (.inr e),mul_zero,sub_zero]
    rcases eq_or_lt_of_le pk with rfl|pk
    · simp [lo (p-1) (by omega) (by omega),he (.inl rfl)]
    apply mul_nonpos_of_nonpos_of_nonneg (ht k pk km)
    have v := (hu (k-1) (by omega) (by omega)).1
    refine add_nonneg (mul_nonneg (by positivity) v) ?_
    rcases eq_or_lt_of_le km with rfl|km
    · rw [he (.inr rfl),zero_mul]
    exact mul_nonneg hn (add_nonneg (mul_nonneg (ups d k hd).1.le (hu _ (by omega) km).1)
      (mul_nonneg (sub_nonneg.mpr (ups d k hd).2) v))
  refine he.trans (le_of_eq ?_)
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have bz : 1-up d 1 = 1/(d:ℝ) := by
    simp only [up,if_neg (by decide : (1:ℕ) ≠ 0),Nat.cast_one]
    rw [show 2*1+(d:ℝ)-2=d by ring]
    field_simp
    ring
  simp only [sum_range_succ,sum_range_zero,flux,bz]
  norm_num [hf,u0,lo 1 (by omega) (by omega),lo 2 (by omega) (by omega),
    show CubicFlux.Q c r d 0=0 by simp [CubicFlux.Q],show up d 0=1 by simp [up]]
  ring
end DesignMean

theorem op4040_optimizer_first_lower (d p m : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p) (hm : p ≤ m)
    (f : ℕ → ℝ) (hf : f 0 = 1)
    (ht : ∀ k : ℕ, p < k → k ≤ m → f k ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (best : ∀ g : ℕ → ℝ, g 0 = 1 → (∀ k : ℕ, p < k → k ≤ m → g k ≤ 0) →
      (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m g z) →
      spherical_zonal_series d m g 1 ≤ spherical_zonal_series d m f 1) :
    (d:ℝ)*p^3 ≤ ((p:ℝ)^3+(d-1)*(3*(p:ℝ)^2+3*(d-1)*p+((d:ℝ)-1)^2))*f 1 := by
  classical
  obtain ⟨t,c,r,ht',hc,hr,hwc,hprice⟩ := DesignMean.rates d p m hd hp hm
  have h1 := (op4040_first_two_signs d p m hd hp hm f hf ht hF best).1
  obtain ⟨ι,s,w,z,hw,hw1,hu,_⟩ := op4040_contact_quadrature d p m hd f hf ht hF best
  let U (k : ℕ) := ∑ i ∈ s, w i*spherical_zonal_term d k (z i)
  have u0 : U 0=1 := by simp [U,(spherical_zonal_term_one d 0 hd).2,hw1]
  have h : 0 ≤ -1+(t+DesignMean.top d 1 t c r/d)*f 1 := by
    apply le_trans _ (DesignMean.avg d p m hd hp hm f U hf ht u0 hu t c r ht' hwc)
    have hpos : 0 ≤ ∑ i ∈ s, w i * (∑ k ∈ range (m+1), f k *
        DesignMean.flux d k t c r (fun l => spherical_zonal_term d l (z i))) := by
      refine sum_nonneg fun i hi => mul_nonneg (hw i hi).1 ?_
      exact DesignMean.support d m hd f hF t c r hc hr _ (hw i hi).2.1 (hw i hi).2.2
    apply hpos.trans
    apply le_of_eq
    simp only [DesignMean.flux,U,mul_sum,←sum_add_distrib,←sum_sub_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have lower : (d:ℝ) ≤ (d*t+DesignMean.top d 1 t c r)*f 1 := by
    field_simp at h
    linarith
  exact le_trans (by simpa only [mul_right_comm _ (f 1)] using
      mul_le_mul_of_nonneg_right lower (pow_nonneg (Nat.cast_nonneg p) 3))
    (mul_le_mul_of_nonneg_right hprice h1)
