import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040ContactQuadrature
import AFTD.Kb.Tcs.Op4040ZonalVariation
import AFTD.Kb.Tcs.Op4040FirstTwoSigns
import AFTD.Kb.Tcs.Op4040ZonalContact
import AFTD.Kb.Tcs.Op4040OddOrderLift
import AFTD.Kb.Tcs.Op4040DecayingAngularTransport
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm

/-!
# op4040_third_sign_large_order

Topic: combinatorics   Node: e70224002152

Provenance: helper lemma. OP-4040, IN-2560. Optimization route to the design LP in arXiv:2612.00830 for the unequal-radius question in arXiv:2612.17520. See the cubic resolvent calculation in experiments 73676 to 73680 and op4040_third_sign.

Let d≥3 and m≥p≥8d. At every maximizer of the value at one of a nonnegative zonal polynomial of mean one through degree m with nonpositive coefficients above p, its coefficient of degree three is nonnegative.
-/

open Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
namespace CubicFlux
noncomputable def den (D p m : ℝ) : ℝ := -7*D^2 - 4*D*m - 4*D*p + 3*D + 2*m*p - 2*m - 2*p + 2
noncomputable def gain (D p m : ℝ) : ℝ := (-2*D + m - 1)*(-2*D + p - 1)*(D + m + p)
noncomputable def base (D p m : ℝ) : ℝ := (D + m)*(D + p)*(-2*D^2 + D*m + D*p + 3*D + 2*m*p - 2*m - 2*p + 2)
noncomputable def root (D p m : ℝ) : ℝ := D^3 + 7*D^2*m + 7*D^2*p + 4*D^2 + 4*D*m*p - 3*D*m - 3*D*p + 7*D + 2*m*p - 2*m - 2*p + 2

lemma pos0 (D p m : ℝ) (hd : 1 ≤ D) (hp : 8*(D+2) ≤ p) (hm : p ≤ m) :
    0 < den D p m := by
  let x := D-1
  let y := p-8*(D+2)
  let z := m-p
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hy : 0 ≤ y := sub_nonneg.mpr hp
  have hz : 0 ≤ z := sub_nonneg.mpr hm
  rw [show den D p m = 57*x^2 + 24*x*y + 12*x*z + 469*x + 2*y^2 + 2*y*z + 84*y + 42*z + 862 by
    dsimp [den,base,gain,root,x,y,z]
    ring]
  positivity

lemma pos1 (D p m : ℝ) (hd : 1 ≤ D) (hp : 8*(D+2) ≤ p) (hm : p ≤ m) :
    0 < gain D p m := by
  let x := D-1
  let y := p-8*(D+2)
  let z := m-p
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hy : 0 ≤ y := sub_nonneg.mpr hp
  have hz : 0 ≤ z := sub_nonneg.mpr hm
  rw [show gain D p m = 612*x^3 + 276*x^2*y + 138*x^2*z + 6048*x^2 + 41*x*y^2 + 41*x*y*z + 1806*x*y + 6*x*z^2 + 903*x*z + 19845*x + 2*y^3 + 3*y^2*z + 133*y^2 + y*z^2 + 133*y*z + 2940*y + 21*z^2 + 1470*z + 21609 by
    dsimp [den,base,gain,root,x,y,z]
    ring]
  positivity

lemma pos2 (D p m : ℝ) (hd : 1 ≤ D) (hp : 8*(D+2) ≤ p) (hm : p ≤ m) :
    0 < base D p m := by
  let x := D-1
  let y := p-8*(D+2)
  let z := m-p
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hy : 0 ≤ y := sub_nonneg.mpr hp
  have hz : 0 ≤ z := sub_nonneg.mpr hm
  rw [show base D p m = 11502*x^4 + 5310*x^3*y + 2655*x^3*z + 128619*x^3 + 916*x^2*y^2 + 916*x^2*y*z + 44396*x^2*y + 153*x^2*z^2 + 22198*x^2*z + 537967*x^2 + 70*x*y^3 + 105*x*y^2*z + 5091*x*y^2 + 35*x*y*z^2 + 5091*x*y*z + 123426*x*y + 848*x*z^2 + 61713*x*z + 997525*x + 2*y^4 + 4*y^3*z + 194*y^3 + 2*y^2*z^2 + 291*y^2*z + 7057*y^2 + 97*y*z^2 + 7057*y*z + 114100*y + 1175*z^2 + 57050*z + 691875 by
    dsimp [den,base,gain,root,x,y,z]
    ring]
  positivity

lemma pos3 (D p m : ℝ) (hd : 1 ≤ D) (hp : 8*(D+2) ≤ p) (hm : p ≤ m) :
    0 < p*den D p m-root D p m := by
  let x := D-1
  let y := p-8*(D+2)
  let z := m-p
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hy : 0 ≤ y := sub_nonneg.mpr hp
  have hz : 0 ≤ z := sub_nonneg.mpr hm
  rw [show p*den D p m-root D p m = 87*x^3 + 171*x^2*y + 57*x^2*z + 2681*x^2 + 36*x*y^2 + 24*x*y*z + 1407*x*y + 469*x*z + 12966*x + 2*y^3 + 2*y^2*z + 126*y^2 + 84*y*z + 2586*y + 862*z + 17122 by
    dsimp [den,base,gain,root,x,y,z]
    ring]
  positivity

lemma pos4 (D p m : ℝ) (hd : 1 ≤ D) (hp : 8*(D+2) ≤ p) (hm : p ≤ m) :
    0 < (3*D-2)*(base D p m+(D+1)*den D p m)-4*(D+1)*gain D p m := by
  let x := D-1
  let y := p-8*(D+2)
  let z := m-p
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hy : 0 ≤ y := sub_nonneg.mpr hp
  have hz : 0 ≤ z := sub_nonneg.mpr hm
  rw [show (3*D-2)*(base D p m+(D+1)*den D p m)-4*(D+1)*gain D p m = 34506*x^5 + 15930*x^4*y + 7965*x^4*z + 395082*x^4 + 2748*x^3*y^2 + 2748*x^3*y*z + 137466*x^3*y + 459*x^3*z^2 + 68733*x^3*z + 1715238*x^3 + 210*x^2*y^3 + 315*x^2*y^2*z + 16031*x^2*y^2 + 105*x^2*y*z^2 + 16031*x^2*y*z + 405662*x^2*y + 2673*x^2*z^2 + 202831*x^2*z + 3408761*x^2 + 6*x*y^4 + 12*x*y^3*z + 644*x*y^3 + 6*x*y^2*z^2 + 966*x*y^2*z + 25416*x*y^2 + 322*x*y*z^2 + 25416*x*y*z + 440154*x*y + 4241*x*z^2 + 220077*x*z + 2834926*x + 2*y^4 + 4*y^3*z + 178*y^3 + 2*y^2*z^2 + 267*y^2*z + 5997*y^2 + 89*y*z^2 + 5997*y*z + 90748*y + 1007*z^2 + 45374*z + 520727 by
    dsimp [den,base,gain,root,x,y,z]
    ring]
  positivity

lemma fit (D p m : ℝ) (hd : 1 ≤ D) (hp : 8*(D+2) ≤ p) (hm : p ≤ m) :
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ 4*(D+1)*c ≤ (3*D-2)*(r+D+1) ∧
    ∀ k : ℝ, p ≤ k → k ≤ m →
      let W := (2*k+D-2)*(k+D)*c-(k-2*D-1)*(r+k*(k+D))
      0 ≤ W ∧ (k=p ∨ k=m → W=0) := by
  have a := pos0 D p m hd hp hm
  refine ⟨gain D p m / den D p m, base D p m / den D p m, div_pos (pos1 D p m hd hp hm) a,
    div_pos (pos2 D p m hd hp hm) a,?_,?_⟩
  · apply le_of_mul_le_mul_right _ a
    rw [mul_assoc _ (gain _ _ _ / _) _,div_mul_cancel₀ _ a.ne',mul_assoc (3*D-2) _ _,add_mul,add_mul,div_mul_cancel₀ _ a.ne']
    linarith only [pos4 D p m hd hp hm]
  intro k hk kl
  dsimp only
  have v : 0 ≤ k*den D p m-root D p m := by
    linarith only [pos3 D p m hd hp hm,mul_le_mul_of_nonneg_right hk a.le]
  rw [show (2*k+D-2)*(k+D)*(gain D p m/den D p m) -
      (k-2*D-1)*(base D p m/den D p m+k*(k+D)) =
      ((k-p)*(m-k)*(k*den D p m-root D p m))/den D p m by
    field_simp
    unfold den gain base root
    ring]
  exact ⟨div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr kl)) v) a.le,
    fun e => by rcases e with rfl|rfl <;> simp⟩
end CubicFlux
open Finset
set_option maxHeartbeats 2500000
namespace CubicFlux
noncomputable def Q (c r : ℝ) (d k : ℕ) :=
  c*((k:ℝ)*(k+d-2))/(r+(k:ℝ)*(k+d-2))

lemma contact (d m : ℕ) (hd : 2 ≤ d) (f : ℕ → ℝ)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (c r : ℝ) (hc : 0 < c) (hr : 0 < r) (z : ℝ) (hz : |z| ≤ 1)
    (he : spherical_zonal_series d m f z = 0) :
    (∑ k ∈ range (m+1), f k * Q c r d k * spherical_zonal_term d k z) ≤ 0 := by
  let g (k : ℕ) := f k/(r+(k:ℝ)*(k+d-2))
  let U := spherical_zonal_series d m g
  let V := fun y => ∑ k ∈ range (m+1), g k*((k:ℝ)*(k+d-2))*spherical_zonal_term d k y
  have h (y : ℝ) : spherical_zonal_series d m f y = r*U y+V y := by
    simp only [U,V,spherical_zonal_series_eq_sum_term,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have den : 0 < r+(k:ℝ)*(k+d-2) := add_pos_of_pos_of_nonneg hr
      (mul_nonneg (by positivity) (by linarith [(Nat.cast_nonneg (α:=ℝ) k),
        (show (2:ℝ) ≤ d by exact_mod_cast hd)]))
    unfold g
    field_simp
  obtain ⟨x,hx,hm⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_isMinOn
    (show (Set.Icc (-1:ℝ) 1).Nonempty from ⟨z,abs_le.mp hz⟩)
    (ZonalShift.cont d m g).continuousOn
  have vx : V x ≤ 0 := MixedPropagation.angular d m hd g x (abs_le.mpr hx)
    (fun u hu => hm (abs_le.mp hu))
  have ux : 0 ≤ U x := nonneg_of_mul_nonneg_right
    (by linarith [h x,hF x (abs_le.mpr hx)] : 0 ≤ r*U x) hr
  have uz : 0 ≤ U z := ux.trans (hm (abs_le.mp hz))
  have vz : V z ≤ 0 := by linarith [h z,mul_nonneg hr.le uz]
  apply le_trans _ (mul_nonpos_of_nonneg_of_nonpos hc.le vz)
  unfold V
  rw [mul_sum]
  apply le_of_eq
  refine sum_congr rfl fun k _ => ?_
  unfold Q g
  ring
end CubicFlux
open Finset ZonalShift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace CubicFlux
noncomputable def liftRate (c r : ℝ) (d k : ℕ) :=
  2*(k:ℝ)+Q c r d k-5*dropRate d k
noncomputable def lowerRate (c r : ℝ) (d k : ℕ) :=
  5*dropRate d k*up d (k-2)-3*(k:ℝ)/4+liftRate c r d k*(1-up d k)

lemma rates (d p m : ℕ) (hd : 3 ≤ d) (hp : 8*d ≤ p) (hm : p ≤ m) :
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ lowerRate c r d 1 ≤ 0 ∧
      ∀ k : ℕ, p ≤ k → k ≤ m → 0 ≤ liftRate c r d k ∧
         (k=p ∨ k=m → liftRate c r d k=0) ∧ 0 ≤ lowerRate c r d k := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hp' : (8:ℝ)*d ≤ p := by exact_mod_cast hp
  obtain ⟨c,r,hc,hr,he,hw⟩ := fit ((d:ℝ)-2) p m (by linarith) (by linarith) (by exact_mod_cast hm)
  refine ⟨c,r,hc,hr,?_,?_⟩
  · simp only [lowerRate,liftRate,Q,dropRate,up,Nat.cast_one,if_neg (by decide : ¬2 ≤ 1),
      if_neg (by decide : (1:ℕ) ≠ 0),mul_zero,zero_mul,mul_one,one_mul]
    have a : 0 < (2:ℝ)+d-2 := by linarith
    have b : 0 < r+(1+(d:ℝ)-2) := by linarith
    field_simp
    nlinarith only [he]
  intro k pk km
  have pk' : (p:ℝ) ≤ k := by exact_mod_cast pk
  have km' : (k:ℝ) ≤ m := by exact_mod_cast km
  have kp : (2:ℝ) ≤ k := by linarith
  have a : 0 < 2*(k:ℝ)+d-4 := by linarith
  have u : 0 < (k:ℝ) := by linarith
  have v : 0 < r+(k:ℝ)*(k+d-2) := add_pos hr (mul_pos u (by linarith))
  let W := (2*(k:ℝ)+(d-2)-2)*(k+(d-2))*c -
    (k-2*((d:ℝ)-2)-1)*(r+k*(k+(d-2)))
  have eq : liftRate c r d k = (k:ℝ)*W/((2*k+d-4)*(r+(k:ℝ)*(k+d-2))) := by
    unfold liftRate Q W
    rw [dropRate,if_pos (by omega)]
    field_simp
    ring
  have l : 0 ≤ liftRate c r d k := by
    rw [eq]
    exact div_nonneg (mul_nonneg u.le (hw k pk' km').1) (mul_pos a v).le
  refine ⟨l,fun e => ?_,?_⟩
  · have w0 : W=0 := (hw k pk' km').2 (by exact_mod_cast e)
    rw [eq,w0,mul_zero,zero_div]
  have b : 2*(k:ℝ) ≤ 5*dropRate d k := by
    rw [dropRate,if_pos (by omega),←mul_div_assoc,le_div_iff₀ a]
    nlinarith only [mul_nonneg u.le (show 0 ≤ (k:ℝ)-2*d+3 by linarith)]
  have um : 1/2 ≤ up d (k-2) := by
    rw [up,if_neg (by omega),Nat.cast_sub (by omega : 2 ≤ k)]
    push_cast
    rw [le_div_iff₀ (by linarith)]
    linarith
  have w := mul_nonneg l (sub_nonneg.mpr (ups d k (by omega)).2)
  unfold lowerRate
  nlinarith only [w,u,mul_le_mul b um (by norm_num) (by linarith)]
end CubicFlux
open Finset ZonalShift
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
namespace CubicFlux

noncomputable def act (d : ℕ) (c r : ℝ) (k : ℕ) (z : ℝ) :=
  5*z*(dropRate d k*(spherical_zonal_term d (k-2) z-spherical_zonal_term d k z)) +
    5/4*((k:ℝ)*spherical_zonal_term d (k-1) z-k*spherical_zonal_term d k z) -
    2*((k:ℝ)*spherical_zonal_term d (k-1) z-z*(k*spherical_zonal_term d k z)) -
    (1-z)*(Q c r d k*spherical_zonal_term d k z)

lemma onSupport (d m : ℕ) (hd : 2 ≤ d) (f : ℕ → ℝ)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (c r : ℝ) (hc : 0 < c) (hr : 0 < r) (z : ℝ) (hz : |z| ≤ 1)
    (he : z=1 ∨ spherical_zonal_series d m f z = 0) :
    0 ≤ ∑ k ∈ range (m+1), f k*act d c r k z := by
  rcases he with rfl|he
  · apply sum_nonneg
    intro k _
    simp only [act,(spherical_zonal_term_one d _ hd).1,sub_self,one_mul,mul_zero,zero_mul]
    simp
  have a := op4040_zonal_contact d m hd f hF z hz he
  have b := contact d m hd f hF c r hc hr z hz he
  have v := vanish d m hd f hF z hz he
  let D := ∑ k ∈ range (m+1), f k*(k:ℝ)*spherical_zonal_term d k z
  let J := ∑ k ∈ range (m+1), f k*Q c r d k*spherical_zonal_term d k z
  have h : 0 ≤ -(1-z)*(5*(z+1/2)^2*D+J) :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sub_nonneg.mpr (abs_le.mp hz).2))
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) a) b)
  apply h.trans
  apply le_of_eq
  calc
    _ = -(1-z)*(5*(z+1/2)^2*D+J) +
        (5*z^2+5/4-2)*((∑ k ∈ range (m+1), f k*(k:ℝ)*spherical_zonal_term d (k-1) z)-z*D) := by
          rw [v,show (∑ k ∈ range (m+1), f k*(k:ℝ)*spherical_zonal_term d k z)=D from rfl]
          ring
    _ = _ := by
      simp only [D,J,mul_sum,←sum_add_distrib,←sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [act,jump d k hd]
      ring

lemma expand (d : ℕ) (hd : 2 ≤ d) (c r : ℝ) (k : ℕ) (z : ℝ) :
    act d c r k z =
      (5*dropRate d k*(1-up d (k-2)))*spherical_zonal_term d (k-3) z +
      lowerRate c r d k*spherical_zonal_term d (k-1) z +
      (liftRate c r d k*up d k)*spherical_zonal_term d (k+1) z -
      (5/4*(k:ℝ)+Q c r d k)*spherical_zonal_term d k z := by
  rcases lt_or_ge k 2 with h|h
  · have e : dropRate d k=0 := if_neg (not_le.mpr h)
    unfold act lowerRate liftRate
    rw [e]
    linear_combination (2*(k:ℝ)+Q c r d k) * mulZ d k hd z
  have v := mulZ d (k-2) hd z
  rw [show k-2+1=k-1 by omega,show k-2-1=k-3 by omega] at v
  unfold act lowerRate liftRate
  linear_combination 5*dropRate d k * v + (2*(k:ℝ)+Q c r d k-5*dropRate d k) * mulZ d k hd z

lemma sign (d p m : ℕ) (hd : 3 ≤ d) (hp : 8*d ≤ p) (hm : p ≤ m)
    (f U : ℕ → ℝ) (hl : 0 ≤ f 1)
    (ht : ∀ k : ℕ, p < k → k ≤ m → f k ≤ 0)
    (u0 : U 0=1) (hu : ∀ k : ℕ, 1 ≤ k → k ≤ m →
        0 ≤ U k ∧ (k ≤ p ∨ f k ≠ 0 → U k=0))
    (c r : ℝ) (low : lowerRate c r d 1 ≤ 0)
    (good : ∀ k : ℕ, p ≤ k → k ≤ m → 0 ≤ liftRate c r d k ∧
       (k=p ∨ k=m → liftRate c r d k=0) ∧ 0 ≤ lowerRate c r d k)
    (neg : f 3 < 0) :
    (∑ k ∈ range (m+1), f k * ((5*dropRate d k*(1-up d (k-2)))*U (k-3) +
      lowerRate c r d k*U (k-1) + (liftRate c r d k*up d k)*U (k+1) -
      (5/4*(k:ℝ)+Q c r d k)*U k)) < 0 := by
  have hd2 : 2 ≤ d := by omega
  have base (k : ℕ) (h : 1 ≤ k) (u : k ≤ p) : U k = 0 :=
    (hu k h (u.trans hm)).2 (Or.inl u)
  have uni : 0 < 1-up d 1 := by
    rw [up,if_neg (by decide : (1:ℕ) ≠ 0),Nat.cast_one,sub_pos]
    have dr : (3:ℝ) ≤ d := by exact_mod_cast hd
    rw [div_lt_one (by linarith)]
    linarith
  have pos : 0 < dropRate d 3 := by
    rw [dropRate,if_pos (by decide)]
    push_cast
    have dr : (3:ℝ) ≤ d := by exact_mod_cast hd
    exact div_pos (by norm_num) (by linarith)
  apply sum_neg'
  · intro k hk
    have km : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
    rcases lt_or_ge k p with kp|pk
    · rw [base (k+1) (by omega) (by omega),mul_zero,add_zero]
      by_cases k0 : k=0
      · simp [k0,dropRate,lowerRate,liftRate,Q]
      rw [base k (by omega) (by omega),mul_zero,sub_zero]
      by_cases k1 : k=1
      · subst k
        simpa [dropRate,u0] using mul_nonpos_of_nonneg_of_nonpos hl low
      rw [base (k-1) (by omega) (by omega),mul_zero,add_zero]
      by_cases k2 : k=2
      · subst k
        simp [up]
      by_cases k3 : k=3
      · subst k
        simpa only [show (3:ℕ)-3=0 by rfl,show (3:ℕ)-2=1 by rfl,u0,mul_one] using
          mul_nonpos_of_nonpos_of_nonneg neg.le (mul_nonneg (mul_nonneg (by norm_num) pos.le) uni.le)
      rw [base (k-3) (by omega) (by omega),mul_zero,mul_zero]
    obtain ⟨a,b,g⟩ := good k pk km
    by_cases fk : f k=0
    · simp [fk]
    rw [(hu k (by omega) km).2 (.inr fk),mul_zero,sub_zero]
    rcases eq_or_lt_of_le pk with e|e
    · subst k
      simp only [b (.inl rfl),base (p-3) (by omega) (by omega),base (p-1) (by omega) (by omega),
        mul_zero,zero_mul,add_zero,le_refl]
    apply mul_nonpos_of_nonpos_of_nonneg (ht k e km)
    refine add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (signRate d k hd2)) (sub_nonneg.mpr (ups d (k-2) hd2).2)) (hu _ (by omega) (by omega)).1)
      (mul_nonneg g (hu _ (by omega) (by omega)).1)) ?_
    rcases eq_or_lt_of_le km with km|km
    · rw [b (.inr km),zero_mul,zero_mul]
    exact mul_nonneg (mul_nonneg a (ups d k hd2).1.le) (hu _ (by omega) (by omega)).1
  refine ⟨3,mem_range.mpr (by omega),?_⟩
  rw [base (3+1) (by decide) (by omega),base 3 (by decide) (by omega),base (3-1) (by decide) (by omega)]
  simp only [show (3:ℕ)-3=0 by rfl,show (3:ℕ)-2=1 by rfl,u0,mul_one,mul_zero,add_zero,sub_zero]
  exact mul_neg_of_neg_of_pos neg (mul_pos (mul_pos (by norm_num) pos) uni)
end CubicFlux

open CubicFlux in
theorem op4040_third_sign_large_order (d p m : ℕ) (hd : 3 ≤ d) (hp : 8*d ≤ p) (hm : p ≤ m)
    (f : ℕ → ℝ) (hf : f 0 = 1)
    (ht : ∀ k : ℕ, p < k → k ≤ m → f k ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (best : ∀ g : ℕ → ℝ, g 0 = 1 → (∀ k : ℕ, p < k → k ≤ m → g k ≤ 0) →
      (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m g z) →
      spherical_zonal_series d m g 1 ≤ spherical_zonal_series d m f 1) :
    0 ≤ f 3 := by
  classical
  by_contra! neg
  have hd2 : 2 ≤ d := by omega
  have hl := (op4040_first_two_signs d p m hd2 (by omega) hm f hf ht hF best).1
  obtain ⟨ι,s,w,z,hw,hw1,hu,_⟩ := op4040_contact_quadrature d p m hd2 f hf ht hF best
  let U (k : ℕ) := ∑ i ∈ s, w i*spherical_zonal_term d k (z i)
  have u0 : U 0=1 := by simp [U,(spherical_zonal_term_one d 0 hd2).2,hw1]
  obtain ⟨c,r,hc,hr,low,good⟩ := rates d p m hd hp hm
  have t := CubicFlux.sign d p m hd hp hm f U hl ht u0 hu c r low good neg
  apply t.not_ge
  have v : 0 ≤ ∑ i ∈ s, w i*(∑ k ∈ range (m+1), f k*act d c r k (z i)) := by
    refine sum_nonneg fun i hi => mul_nonneg (hw i hi).1 ?_
    exact onSupport d m hd2 f hF c r hc hr _ (hw i hi).2.1 (hw i hi).2.2
  apply v.trans
  apply le_of_eq
  simp only [U,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  rw [CubicFlux.expand d hd2]
  ring
