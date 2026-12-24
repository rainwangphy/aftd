import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040ThirdSignLargeOrder
import AFTD.Kb.Tcs.Op4040OptimizerFirstLower
import AFTD.Kb.Tcs.Op4040ZonalContact
import AFTD.Kb.Tcs.Op4040ContactQuadrature
import AFTD.Kb.Tcs.Op4040OddOrderLift
import AFTD.Kb.Tcs.Op4040FirstTwoSigns
import AFTD.Kb.Tcs.Op4040ZonalVariation
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalSeries

/-!
# op4040_optimizer_strict_cubic

Topic: combinatorics   Node: 8bce76ade691

Provenance: original. Related work: OP-4040, IN-2586. Ordinary design program of arXiv:2612.00830, for the unequal-radius extension of arXiv:2612.17520. Reuses the drop rates, support and spectral resolvent proofs from op4040_third_sign_large_order, now with a dimension-dependent drift, a discrete root constraint and the strict first sign from op4040_optimizer_first_lower. Earlier proofs required p at least 8d, or 4d outside dimension three, and only gave nonnegativity.

For integers d at least three and m at least p at least four, let F be a zonal series of dimension d through degree m which maximizes the value at one among all such series of constant coefficient one, nonnegative on the closed interval from minus one to one and with all coefficients above p nonpositive. Its coefficient of degree three is strictly positive provided at least one of the following holds. Ten times p is at least 29 times d, or p is at least twice d and m at least six times p, or four times p is at least seven times d and m at least 72 times p.
-/

open Finset ZonalShift
namespace DesignCubic
noncomputable section
set_option maxHeartbeats 4700000
set_option maxRecDepth 5000

def turn (D : ℝ) := D/2 + 9/4
def den (D p m : ℝ) :=
  2*m*p - 2*m*turn D - 2*p*turn D + 2*turn D - (D^2 + 3*D*turn D - 2*D)
def gain (D p m : ℝ) := (m-turn D)*(p-turn D)*(D+m+p)
def base (D p m : ℝ) :=
  (D+m)*(D+p)*(D*m+D*p-D*turn D+2*m*p-2*m-2*p+2*turn D)
def root (D p m : ℝ) :=
  D^3+D^2*m+D^2*p+2*D^2*turn D-2*D^2+3*D*m*turn D-2*D*m+3*D*p*turn D-
  2*D*p-D*(turn D)^2+2*m*p*turn D-2*m*turn D-2*p*turn D+2*(turn D)^2

def Fits (D p m : ℝ) :=
  0 < den D p m ∧ 0 < gain D p m ∧ 0 < base D p m ∧
  0 < (p+1)*den D p m - root D p m ∧
  0 < base D p m + (D+1)*den D p m - 8*(D+1)*gain D p m

lemma region1 (D p m : ℝ) (hd : 1 ≤ D) (hp : 29/10*(D+2) ≤ p) (hm : 1*p ≤ m) :
    Fits D p m := by
  obtain ⟨a,ha,rfl⟩ : ∃ a, 0 ≤ a ∧ D = 1+a := ⟨D-1,by linarith,by ring⟩
  obtain ⟨b,hb,rfl⟩ : ∃ b, 0 ≤ b ∧ p = 29/10*(1+a+2)+b :=
    ⟨p-29/10*(1+a+2),by linarith,by ring⟩
  obtain ⟨c,hc,rfl⟩ : ∃ c, 0 ≤ c ∧ m = 1*(29/10*(1+a+2)+b)+c :=
    ⟨m-1*(29/10*(1+a+2)+b),by linarith,by ring⟩
  unfold Fits den root gain base turn
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring_nf <;> positivity

lemma region2 (D p m : ℝ) (hd : 1 ≤ D) (hp : 2*(D+2) ≤ p) (hm : 6*p ≤ m) :
    Fits D p m := by
  obtain ⟨a,ha,rfl⟩ : ∃ a, 0 ≤ a ∧ D = 1+a := ⟨D-1,by linarith,by ring⟩
  obtain ⟨b,hb,rfl⟩ : ∃ b, 0 ≤ b ∧ p = 2*(1+a+2)+b :=
    ⟨p-2*(1+a+2),by linarith,by ring⟩
  obtain ⟨c,hc,rfl⟩ : ∃ c, 0 ≤ c ∧ m = 6*(2*(1+a+2)+b)+c :=
    ⟨m-6*(2*(1+a+2)+b),by linarith,by ring⟩
  unfold Fits den root gain base turn
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring_nf <;> positivity

lemma region3 (D p m : ℝ) (hd : 1 ≤ D) (hp : 7/4*(D+2) ≤ p) (hm : 72*p ≤ m) :
    Fits D p m := by
  obtain ⟨a,ha,rfl⟩ : ∃ a, 0 ≤ a ∧ D = 1+a := ⟨D-1,by linarith,by ring⟩
  obtain ⟨b,hb,rfl⟩ : ∃ b, 0 ≤ b ∧ p = 7/4*(1+a+2)+b :=
    ⟨p-7/4*(1+a+2),by linarith,by ring⟩
  obtain ⟨c,hc,rfl⟩ : ∃ c, 0 ≤ c ∧ m = 72*(7/4*(1+a+2)+b)+c :=
    ⟨m-72*(7/4*(1+a+2)+b),by linarith,by ring⟩
  unfold Fits den root gain base turn
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring_nf <;> positivity

lemma params (D p m : ℝ) (hd : 1 ≤ D) (fit : Fits D p m) :
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ 2*(D+1)*c < D*(r+D+1) ∧
      ∀ k : ℝ, p ≤ k → k ≤ m → (k = p ∨ p+1 ≤ k) →
        let v := (2*k+D-2)*(k+D)*c - 4*D*(k-turn D)*(r+k*(k+D))
        0 ≤ v ∧ (k=p ∨ k=m → v=0) := by
  obtain ⟨h,g,b,w,q⟩ := fit
  have a : 0 < D := by linarith
  refine ⟨4*D*(gain D p m/den D p m), base D p m/den D p m, by positivity, by positivity,?_,?_⟩
  · field_simp
    linarith only [q]
  intro k kp km step
  dsimp only
  have eq : (2*k+D-2)*(k+D)*(4*D*(gain D p m/den D p m)) -
        4*D*(k-turn D)*(base D p m/den D p m+k*(k+D)) =
        4*D*(k-p)*(m-k)*(k*den D p m-root D p m)/den D p m := by
    field_simp
    unfold gain den base root
    ring
  rw [eq]
  constructor
  · rcases step with rfl|step
    · simp
    have lo : 0 ≤ k*den D p m - root D p m := by
      linarith only [w,mul_le_mul_of_nonneg_right step h.le]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (sub_nonneg.mpr kp)) (sub_nonneg.mpr km)) lo) h.le
  rintro (rfl|rfl) <;> simp

open CubicFlux
def mult (d : ℕ) : ℝ := 8*((d:ℝ)-2)+10
def drift (d : ℕ) : ℝ := 2*((d:ℝ)-2)+5

lemma epos (d : ℕ) (hd : 3 ≤ d) : 0 < mult d := by
  have : 3 ≤ (d:ℝ) := by exact_mod_cast hd
  unfold mult; linarith

def rise (c r : ℝ) (d k : ℕ) :=
  drift d*(k:ℝ)+Q c r d k-mult d*dropRate d k
def desc (c r : ℝ) (d k : ℕ) :=
  mult d*dropRate d k*up d (k-2)+(mult d/4-drift d)*(k:ℝ)+rise c r d k*(1-up d k)

lemma rates (d p m : ℕ) (hd : 3 ≤ d) (hp : 7*d ≤ 4*p) (hm : p ≤ m)
    (reg : 29*d ≤ 10*p ∨ (2*d ≤ p ∧ 6*p ≤ m) ∨ (7*d ≤ 4*p ∧ 72*p ≤ m)) :
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ desc c r d 1 < 0 ∧
      ∀ k : ℕ, p ≤ k → k ≤ m → 0 ≤ rise c r d k ∧
         (k=p ∨ k=m → rise c r d k=0) ∧ 0 ≤ desc c r d k := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hp' : (7:ℝ)*d ≤ 4*p := by exact_mod_cast hp
  have hm' : (p:ℝ) ≤ m := by exact_mod_cast hm
  have f : Fits ((d:ℝ)-2) p m := by
    rcases reg with e|⟨e,t⟩|⟨_,t⟩
    · have x : (29:ℝ)*d ≤ 10*p := by exact_mod_cast e
      apply region1 <;> linarith
    · have x : (2:ℝ)*d ≤ p := by exact_mod_cast e
      have y : (6:ℝ)*p ≤ m := by exact_mod_cast t
      apply region2 <;> linarith
    have y : (72:ℝ)*p ≤ m := by exact_mod_cast t
    apply region3 <;> linarith
  obtain ⟨c,r,hc,hr,he,hw⟩ := params _ _ _ (by linarith) f
  refine ⟨c,r,hc,hr,?_,?_⟩
  · simp only [desc,rise,Q,dropRate,up,mult,drift,Nat.cast_one,if_neg (by decide : ¬2 ≤ 1),
      if_neg (by decide : (1:ℕ) ≠ 0),mul_zero,zero_mul,mul_one,one_mul]
    rw [show 2+(d:ℝ)-2 = d by ring]
    have z : 0 < (d:ℝ) := by linarith
    have b : 0 < r+(1+(d:ℝ)-2) := by linarith
    field_simp
    nlinarith only [he]
  intro k pk km
  have pk' : (p:ℝ) ≤ k := by exact_mod_cast pk
  have km' : (k:ℝ) ≤ m := by exact_mod_cast km
  have kp : 2 ≤ (k:ℝ) := by linarith
  have a : 0 < 2*(k:ℝ)+d-4 := by linarith
  have u : 0 < (k:ℝ) := by linarith
  have v : 0 < r+(k:ℝ)*(k+d-2) := add_pos hr (mul_pos u (by linarith))
  let W := (2*(k:ℝ)+(d-2)-2)*(k+(d-2))*c -
    4*(d-2)*(k-turn (d-2))*(r+k*(k+(d-2)))
  have eq : rise c r d k = (k:ℝ)*W/((2*k+d-4)*(r+(k:ℝ)*(k+d-2))) := by
    unfold rise Q W mult drift turn
    rw [dropRate,if_pos (by omega)]
    field_simp
    ring
  have step : (k:ℝ) = p ∨ (p:ℝ)+1 ≤ k := by
    exact_mod_cast (show k = p ∨ p+1 ≤ k by omega)
  have l : 0 ≤ rise c r d k := by
    rw [eq]
    exact div_nonneg (mul_nonneg u.le (hw k pk' km' step).1) (mul_pos a v).le
  refine ⟨l,fun e => ?_,?_⟩
  · have w0 : W=0 := (hw k pk' km' step).2 (by exact_mod_cast e)
    rw [eq,w0,mul_zero,zero_div]
  have b : 5*(k:ℝ) ≤ mult d*dropRate d k := by
    rw [dropRate,if_pos (by omega),←mul_div_assoc,le_div_iff₀ a]
    unfold mult
    have q : (5:ℝ) ≤ k := by linarith
    have b : (5:ℝ)*(2*k+d-4) ≤ (8*((d:ℝ)-2)+10)*(k-1) := by
      nlinarith only [q,hd',mul_nonneg (show 0 ≤ (d:ℝ)-3 by linarith)
        (show 0 ≤ (k:ℝ)-5 by linarith)]
    linarith only [mul_le_mul_of_nonneg_left b u.le]
  have um : 1/2 ≤ up d (k-2) := by
    rw [up,if_neg (by omega),Nat.cast_sub (by omega : 2 ≤ k)]
    push_cast
    rw [le_div_iff₀ (by linarith)]
    linarith
  have w := mul_nonneg l (sub_nonneg.mpr (ups d k (by omega)).2)
  unfold desc
  rw [show mult d/4-drift d = -5/2 by unfold mult drift;ring]
  nlinarith only [w,u,mul_le_mul b um (by norm_num) (by linarith)]

def action (d : ℕ) (c r : ℝ) (k : ℕ) (z : ℝ) :=
  mult d*z*(dropRate d k*(spherical_zonal_term d (k-2) z-spherical_zonal_term d k z)) +
    mult d/4*((k:ℝ)*spherical_zonal_term d (k-1) z-k*spherical_zonal_term d k z) -
    drift d*((k:ℝ)*spherical_zonal_term d (k-1) z-z*(k*spherical_zonal_term d k z)) -
    (1-z)*(Q c r d k*spherical_zonal_term d k z)

lemma atContact (d m : ℕ) (hd : 2 ≤ d) (hpos : 0 < mult d) (f : ℕ → ℝ)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (c r : ℝ) (hc : 0 < c) (hr : 0 < r) (z : ℝ) (hz : |z| ≤ 1)
    (he : z=1 ∨ spherical_zonal_series d m f z = 0) :
    0 ≤ ∑ k ∈ range (m+1), f k*action d c r k z := by
  rcases he with rfl|he
  · apply sum_nonneg
    intro k _
    simp only [action,(spherical_zonal_term_one d _ hd).1,sub_self,one_mul,mul_zero,zero_mul]
    simp
  have a := op4040_zonal_contact d m hd f hF z hz he
  have b := contact d m hd f hF c r hc hr z hz he
  have v := vanish d m hd f hF z hz he
  let D := ∑ k ∈ range (m+1), f k*(k:ℝ)*spherical_zonal_term d k z
  let J := ∑ k ∈ range (m+1), f k*Q c r d k*spherical_zonal_term d k z
  have h : 0 ≤ -(1-z)*(mult d*(z+1/2)^2*D+J) :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sub_nonneg.mpr (abs_le.mp hz).2))
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) a) b)
  apply h.trans
  apply le_of_eq
  calc
    _ = -(1-z)*(mult d*(z+1/2)^2*D+J) +
        (mult d*z^2+mult d/4-drift d)*((∑ k ∈ range (m+1), f k*(k:ℝ)*spherical_zonal_term d (k-1) z)-z*D) := by
          rw [v,show (∑ k ∈ range (m+1), f k*(k:ℝ)*spherical_zonal_term d k z)=D from rfl]
          ring
    _ = _ := by
      simp only [D,J,mul_sum,←sum_add_distrib,←sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [action,jump d k hd]
      ring

lemma modes (d : ℕ) (hd : 2 ≤ d) (c r : ℝ) (k : ℕ) (z : ℝ) :
    action d c r k z =
      (mult d*dropRate d k*(1-up d (k-2)))*spherical_zonal_term d (k-3) z +
      desc c r d k*spherical_zonal_term d (k-1) z +
      (rise c r d k*up d k)*spherical_zonal_term d (k+1) z -
      (mult d/4*(k:ℝ)+Q c r d k)*spherical_zonal_term d k z := by
  rcases lt_or_ge k 2 with h|h
  · have e : dropRate d k=0 := if_neg (not_le.mpr h)
    unfold action desc rise
    rw [e]
    linear_combination (drift d*(k:ℝ)+Q c r d k) * mulZ d k hd z
  have v := mulZ d (k-2) hd z
  rw [show k-2+1=k-1 by omega,show k-2-1=k-3 by omega] at v
  unfold action desc rise
  linear_combination mult d*dropRate d k * v + (drift d*(k:ℝ)+Q c r d k-mult d*dropRate d k) * mulZ d k hd z

lemma totalNeg (d p m : ℕ) (hd : 3 ≤ d) (hp : 7*d ≤ 4*p) (hm : p ≤ m)
    (f U : ℕ → ℝ) (hl : 0 < f 1)
    (ht : ∀ k : ℕ, p < k → k ≤ m → f k ≤ 0)
    (u0 : U 0=1) (hu : ∀ k : ℕ, 1 ≤ k → k ≤ m →
        0 ≤ U k ∧ (k ≤ p ∨ f k ≠ 0 → U k=0))
    (c r : ℝ) (low : desc c r d 1 < 0)
    (good : ∀ k : ℕ, p ≤ k → k ≤ m → 0 ≤ rise c r d k ∧
       (k=p ∨ k=m → rise c r d k=0) ∧ 0 ≤ desc c r d k)
    (neg : f 3 ≤ 0) :
    (∑ k ∈ range (m+1), f k * ((mult d*dropRate d k*(1-up d (k-2)))*U (k-3) +
      desc c r d k*U (k-1) + (rise c r d k*up d k)*U (k+1) -
      (mult d/4*(k:ℝ)+Q c r d k)*U k)) < 0 := by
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
      · simp [k0,dropRate,desc,rise,Q]
      rw [base k (by omega) (by omega),mul_zero,sub_zero]
      by_cases k1 : k=1
      · subst k
        simpa [dropRate,u0] using mul_nonpos_of_nonneg_of_nonpos hl.le low.le
      rw [base (k-1) (by omega) (by omega),mul_zero,add_zero]
      by_cases k2 : k=2
      · subst k
        simp [up]
      by_cases k3 : k=3
      · subst k
        simpa only [show (3:ℕ)-3=0 by rfl,show (3:ℕ)-2=1 by rfl,u0,mul_one] using
          mul_nonpos_of_nonpos_of_nonneg neg (mul_nonneg (mul_nonneg (epos d hd).le pos.le) uni.le)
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
    refine add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (epos d hd).le
      (signRate d k hd2)) (sub_nonneg.mpr (ups d (k-2) hd2).2)) (hu _ (by omega) (by omega)).1)
      (mul_nonneg g (hu _ (by omega) (by omega)).1)) ?_
    rcases eq_or_lt_of_le km with km|km
    · rw [b (.inr km),zero_mul,zero_mul]
    exact mul_nonneg (mul_nonneg a (ups d k hd2).1.le) (hu _ (by omega) (by omega)).1
  refine ⟨1,mem_range.mpr (by omega),?_⟩
  rw [base (1+1) (by decide) (by omega),base 1 (by decide) (by omega)]
  simpa [dropRate,u0] using mul_neg_of_pos_of_neg hl low
end
end DesignCubic

open DesignCubic in

theorem op4040_optimizer_strict_cubic (d p m : ℕ) (hd : 3 ≤ d) (hp : 4 ≤ p) (hm : p ≤ m)
    (reg : 29*d ≤ 10*p ∨ (2*d ≤ p ∧ 6*p ≤ m) ∨ (7*d ≤ 4*p ∧ 72*p ≤ m))
    (f : ℕ → ℝ) (hf : f 0 = 1)
    (ht : ∀ k : ℕ, p < k → k ≤ m → f k ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (best : ∀ g : ℕ → ℝ, g 0 = 1 → (∀ k : ℕ, p < k → k ≤ m → g k ≤ 0) →
      (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m g z) →
      spherical_zonal_series d m g 1 ≤ spherical_zonal_series d m f 1) :
    0 < f 3 := by
  classical
  by_contra! neg
  have hd2 : 2 ≤ d := by omega
  have fpos := op4040_optimizer_first_lower d p m hd2 (by omega) hm f hf ht hF best
  have dp : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have u : 0 < (d:ℝ)-1 := by linarith
  have hl : 0 < f 1 := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) fpos) (by positivity)
  have wide : 7*d ≤ 4*p := by omega
  obtain ⟨ι,s,w,z,hw,hw1,hu,_⟩ := op4040_contact_quadrature d p m hd2 f hf ht hF best
  let U (k : ℕ) := ∑ i ∈ s, w i*spherical_zonal_term d k (z i)
  have u0 : U 0=1 := by simp [U,(spherical_zonal_term_one d 0 hd2).2,hw1]
  obtain ⟨c,r,hc,hr,low,good⟩ := rates d p m hd wide hm reg
  have t := totalNeg d p m hd wide hm f U hl ht u0 hu c r low good neg
  apply t.not_ge
  have v : 0 ≤ ∑ i ∈ s, w i*(∑ k ∈ range (m+1), f k*action d c r k (z i)) := by
    refine sum_nonneg fun i hi => mul_nonneg (hw i hi).1 ?_
    exact atContact d m hd2 (epos d hd) f hF c r hc hr _ (hw i hi).2.1 (hw i hi).2.2
  apply v.trans
  apply le_of_eq
  simp only [U,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  rw [modes d hd2]
  ring
