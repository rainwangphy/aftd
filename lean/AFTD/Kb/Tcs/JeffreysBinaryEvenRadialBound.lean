import AFTD.Prelude
import AFTD.Kb.Tcs.JeffreysSymmetricSevenCoshBound

/-!
# jeffreys_binary_even_radial_bound

Topic: information   Node: 9dfb03ba1c55

Provenance: helper lemma. AFTD argument for OP-3413, arXiv:2612.13851, Conjecture 1, Theorem 3 and Appendix C. The paper proves strict excess above the critical order and gives a reduction to binary inputs. Auxiliary estimate for the binary upper bound through the critical order.

For 1<s<2 and 0≤x<1 write H(s,x)=exp(((s+1)/2)log(1+x)+((1−s)/2)log(1−x)) and X=(H(s,x)+H(−s,x))/2−1. Then X+(s²+3)X²/(3(s²−1))≤W, where W=x times the derivative of X with respect to x minus X.
-/

namespace ErasedBinary
noncomputable section
open Real
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

def profile (s t : ℝ) := cosh (s*t)/cosh t-1
def radialProfile (s t : ℝ) :=
  s*sinh t*sinh (s*t)-sinh t^2*(profile s t+1)

lemma identity (s t : ℝ) :
    value (modes s) t = 8*cosh t^2*
    (radialProfile s t-2*profile s t-coeff s*(profile s t)^2) := by
  have ct := cosh_pos t
  have th : sinh (3*t)=4*sinh t*cosh t^2-sinh t := by
    rw [sinh_three_mul,pow_succ (sinh t) 2,sinh_sq]
    ring
  simp only [modes,value,profile,radialProfile,
    show (s+3)*t=s*t+3*t by ring,show (2*s)*t=2*(s*t) by ring,
    show (s+1)*t=s*t+t by ring,show (3-s)*t=3*t-s*t by ring,
    show (s-1)*t=s*t-t by ring, zero_mul,cosh_zero,
    cosh_add,cosh_sub,cosh_three_mul,th,cosh_two_mul,sinh_sq]
  field_simp
  ring

lemma profileSlope {s : ℝ} (hs : 1 < s) (hu : s < 2) (t : ℝ) (ht : 0 ≤ t) :
    2*profile s t + coeff s * (profile s t)^2 ≤ radialProfile s t := by
  have cmp := jeffreys_symmetric_seven_cosh_bound s hs hu t ht
  rw [identity] at cmp
  have ct := cosh_pos t
  have h := nonneg_of_mul_nonneg_right cmp (by positivity)
  linarith only [h]

end
end ErasedBinary

namespace ErasedBinary
noncomputable section
open Real
set_option maxHeartbeats 1200000

def angle (x : ℝ) := (log (1+x)-log (1-x))/2
def H (s x : ℝ) := exp ((s+1)/2*log (1+x)+(1-s)/2*log (1-x))
def DH (s x : ℝ) := H s x * ((s-x)/(1-x^2))

lemma dH (s : ℝ) {x : ℝ} (xl : 0 ≤ x) (xu : x < 1) :
    HasDerivAt (H s) (DH s x) x := by
  have p : 0 < 1+x := by linarith
  have q : 0 < 1-x := by linarith
  have d := hasDerivAt_id' x
  have h := ((((d.const_add 1).log p.ne').const_mul ((s+1)/2)).add
    (((d.const_sub 1).log q.ne').const_mul ((1-s)/2))).exp
  convert h using 1 <;> try rfl
  unfold DH H
  simp only [Pi.add_apply]
  rw [show 1-x^2=(1+x)*(1-x) by ring]
  field_simp
  ring

lemma ddH (s : ℝ) {x : ℝ} (xl : 0 ≤ x) (xu : x < 1) :
    HasDerivAt (DH s) ((s^2-1)*H s x/(1-x^2)^2) x := by
  have p : 0 < 1-x^2 := by nlinarith
  have d := hasDerivAt_id' x
  convert (dH s xl xu).mul ((d.const_sub s).div ((d.pow 2).const_sub 1) p.ne') using 1 <;> try rfl
  unfold DH
  norm_num
  field_simp
  ring

lemma repH (s : ℝ) {x : ℝ} (xl : 0 ≤ x) (xu : x < 1) :
    H s x = exp (s*angle x) / cosh (angle x) := by
  have p : 0 < 1+x := by linarith
  have q : 0 < 1-x := by linarith
  apply (eq_div_iff (cosh_pos _).ne').mpr
  rw [Real.cosh_eq,mul_div_assoc',mul_add]
  unfold H angle
  rw [← exp_add,← exp_add]
  rw [show (s+1)/2*log (1+x)+(1-s)/2*log (1-x)+(log (1+x)-log (1-x))/2 =
    log (1+x)+s*((log (1+x)-log (1-x))/2) by ring,
    show (s+1)/2*log (1+x)+(1-s)/2*log (1-x)+ -((log (1+x)-log (1-x))/2) =
    log (1-x)+s*((log (1+x)-log (1-x))/2) by ring,
    exp_add,exp_add (log (1-x)),exp_log p,exp_log q]
  ring

lemma angleP {x : ℝ} (xl : 0 ≤ x) (xu : x < 1) : 0 ≤ angle x := by
  unfold angle
  exact div_nonneg (sub_nonneg.mpr (log_le_log (by linarith) (by linarith))) (by norm_num)

lemma angleEq {x : ℝ} (xl : 0 ≤ x) (xu : x < 1) :
    sinh (angle x) = x*cosh (angle x) := by
  have a := (eq_div_iff (cosh_pos _).ne').mp (repH 1 xl xu)
  have b := (eq_div_iff (cosh_pos _).ne').mp (repH (-1) xl xu)
  norm_num [H,exp_log (show 0 < 1+x by linarith),exp_log (show 0 < 1-x by linarith)] at a b
  rw [Real.sinh_eq]
  linarith

def X (s x : ℝ) := (H s x+H (-s) x)/2-1
def Y (s x : ℝ) := (H s x-H (-s) x)/2-s*x
def DX (s x : ℝ) := (DH s x+DH (-s) x)/2
def DY (s x : ℝ) := (DH s x-DH (-s) x)/2-s
def W (s x : ℝ) := x * DX s x - X s x
def Z (s x : ℝ) := x * DY s x - Y s x
def P (s x : ℝ) := X s x / x
def Q (s x : ℝ) := Y s x / x

lemma dX (s : ℝ) {x : ℝ} (xl : 0 ≤ x) (xu : x < 1) :
    HasDerivAt (X s) (DX s x) x :=
  (((dH s xl xu).add (dH (-s) xl xu)).div_const 2).sub_const 1

lemma dY (s : ℝ) {x : ℝ} (xl : 0 ≤ x) (xu : x < 1) :
    HasDerivAt (Y s) (DY s x) x := by
  convert ((((dH s xl xu).sub (dH (-s) xl xu)).div_const 2).sub
    ((hasDerivAt_id' x).const_mul s)) using 1 <;> first | rfl | simp [DY]

lemma dP (s : ℝ) {x : ℝ} (xl : 0 < x) (xu : x < 1) :
    HasDerivAt (P s) (W s x/x^2) x := by
  convert (dX s xl.le xu).div (hasDerivAt_id' x) xl.ne' using 1 <;> try rfl
  unfold W
  ring

lemma dQ (s : ℝ) {x : ℝ} (xl : 0 < x) (xu : x < 1) :
    HasDerivAt (Q s) (Z s x/x^2) x := by
  convert (dY s xl.le xu).div (hasDerivAt_id' x) xl.ne' using 1 <;> try rfl
  unfold Z
  ring
end
end ErasedBinary

namespace ErasedBinary
noncomputable section
open Real
set_option maxHeartbeats 2000000
lemma coshx (s : ℝ) {x : ℝ} (xl : 0 ≤ x) (xu : x < 1) :
    X s x = profile s (angle x) := by
  rw [X,repH s xl xu,repH (-s) xl xu,neg_mul,profile,cosh_eq (s*angle x)]
  ring

lemma slopex (s : ℝ) {x : ℝ} (xl : 0 ≤ x) (xu : x < 1) :
    x*DX s x = radialProfile s (angle x) := by
  have a := angleEq xl xu
  have k := Real.cosh_sq_sub_sinh_sq (angle x)
  rw [a] at k
  have b : 1-x^2 = 1/(cosh (angle x))^2 := by
    apply (eq_div_iff (by positivity : (cosh (angle x))^2 ≠ 0)).mpr
    linarith only [k]
  rw [DX,DH,DH,repH s xl xu,repH (-s) xl xu,b,neg_mul,radialProfile,a,profile,
    Real.sinh_eq,Real.cosh_eq (s*angle x)]
  have hp := cosh_pos (angle x)
  field_simp
  ring

end
end ErasedBinary

theorem jeffreys_binary_even_radial_bound (s x : ℝ) (hs : 1 < s) (hu : s < 2)
    (xl : 0 ≤ x) (xu : x < 1) :
    ErasedBinary.X s x + ErasedBinary.coeff s * ErasedBinary.X s x ^ 2 ≤
      ErasedBinary.W s x := by
  unfold ErasedBinary.W
  rw [ErasedBinary.coshx s xl xu, ErasedBinary.slopex s xl xu]
  linarith only [ErasedBinary.profileSlope hs hu _ (ErasedBinary.angleP xl xu)]
