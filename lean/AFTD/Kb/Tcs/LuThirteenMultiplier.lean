import AFTD.Prelude
import AFTD.Kb.Tcs.LuReflectedMultiplier
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.LuRatioSubstitution
import AFTD.Kb.Tcs.M

/-!
# lu_thirteen_multiplier

Topic: graphs   Node: e9d4f2236918

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Compare arXiv:2611.32201 on lifting and arXiv:2611.16470 on exact lengths. Experiments 65098, 65100, 65106 and 65107. Reuses the periodic multipliers of lu_girth_reflected_powers.

In characteristic other than two and three, whenever 13 is a square, multiplying any palindromic pure word length by 13 again gives a palindromic pure word length. This covers the prime fields with p>5 and p−1 a power of two.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 6400
namespace LUMult
open Polynomial LUFold LUJac Matrix
variable {F : Type} [Field F]

lemma step {l : List F} (z : F) {a b c d : F[X]}
    (h : P X l=!![a,b;c,d]) :
    P X (z::l)=!![a*X+b,-a*C z;c*X+d,-c*C z] := by
  rw [P,h]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [LUJac.M,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

lemma trace13 (x : F) (e : x^2=x+3) :
    (P X [3*x,-4-2*x,10-4*x,-18,6+4*x,-6+2*x,24-6*x,-6+2*x,6+4*x,-18,10-4*x,-4-2*x,3*x]).trace=X^13 := by
  have eq : (C x)^2=C x+3 := by simpa [map_ofNat] using congrArg (C : F →+* F[X]) e
  have h0 : P X ([]:List F) = !![1,0;0,1] := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [P]
  have h1 : P X [3*x] =
      !![X,-3*C x;1,0] := by
    rw [step _ h0]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [map_ofNat]
  have h2 : P X [-4-2*x,3*x] =
      !![X^2-3*C x,4*X+2*C x*X;X,4+2*C x] := by
    rw [step _ h1]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [map_ofNat]
    all_goals ring
  have h3 : P X [10-4*x,-4-2*x,3*x] =
      !![X^3+4*X-C x*X,-10*X^2+4*C x*X^2-36+18*C x;X^2+4+2*C x,-10*X+4*C x*X] := by
    rw [step _ h2]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [map_ofNat]
    · ring
    · linear_combination (-12) * eq
    · ring
    · ring
  have h4 : P X [-18,10-4*x,-4-2*x,3*x] =
      !![X^4-6*X^2+3*C x*X^2-36+18*C x,18*X^3+72*X-18*C x*X;X^3-6*X+6*C x*X,18*X^2+72+36*C x] := by
    rw [step _ h3]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [map_ofNat]
    · ring
    · ring
    · ring
    · ring
  have h5 : P X [6+4*x,-18,10-4*x,-4-2*x,3*x] =
      !![X^5+12*X^3+3*C x*X^3+36*X,-6*X^4-4*C x*X^4-6*C x*X^2-36*C x;X^4+12*X^2+6*C x*X^2+72+36*C x,-6*X^3-4*C x*X^3-36*X-36*C x*X] := by
    rw [step _ h4]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [map_ofNat]
    · ring
    · linear_combination (-12*X^2-72) * eq
    · ring
    · linear_combination (-24*X) * eq
  have h6 : P X [-6+2*x,6+4*x,-18,10-4*x,-4-2*x,3*x] =
      !![X^6+6*X^4-C x*X^4+36*X^2-6*C x*X^2-36*C x,6*X^5-2*C x*X^5+54*X^3-12*C x*X^3+216*X-72*C x*X;X^5+6*X^3+2*C x*X^3+36*X,6*X^4-2*C x*X^4+36*X^2+216] := by
    rw [step _ h5]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [map_ofNat]
    · ring
    · linear_combination (-6*X^3) * eq
    · ring
    · linear_combination (-12*X^2-72) * eq
  have h7 : P X [24-6*x,-6+2*x,6+4*x,-18,10-4*x,-4-2*x,3*x] =
      !![X^7+12*X^5-3*C x*X^5+90*X^3-18*C x*X^3+216*X-108*C x*X,-24*X^6+6*C x*X^6-162*X^4+54*C x*X^4-972*X^2+324*C x*X^2-648+648*C x;X^6+12*X^4+72*X^2+216,-24*X^5+6*C x*X^5-108*X^3-864*X+216*C x*X] := by
    rw [step _ h6]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [map_ofNat]
    · ring
    · linear_combination (-6*X^4-36*X^2-216) * eq
    · ring
    · linear_combination (12*X^3) * eq
  have h8 : P X [-6+2*x,24-6*x,-6+2*x,6+4*x,-18,10-4*x,-4-2*x,3*x] =
      !![X^8-12*X^6+3*C x*X^6-72*X^4+36*C x*X^4-756*X^2+216*C x*X^2-648+648*C x,6*X^7-2*C x*X^7+90*X^5-36*C x*X^5+648*X^3-252*C x*X^3+1944*X-864*C x*X;X^7-12*X^5+6*C x*X^5-36*X^3-648*X+216*C x*X,6*X^6-2*C x*X^6+72*X^4-24*C x*X^4+432*X^2-144*C x*X^2+1296-432*C x] := by
    rw [step _ h7]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [map_ofNat]
    · ring
    · linear_combination (6*X^5+36*X^3+216*X) * eq
    · ring
    · ring
  have h9 : P X [6+4*x,-6+2*x,24-6*x,-6+2*x,6+4*x,-18,10-4*x,-4-2*x,3*x] =
      !![X^9-6*X^7+C x*X^7+18*X^5-108*X^3-36*C x*X^3+1296*X-216*C x*X,-6*X^8-4*C x*X^8+36*X^6+18*C x*X^6-72*C x*X^4+1944*X^2+864*C x*X^2-3888-3888*C x;X^8-6*X^6+4*C x*X^6+36*X^4-24*C x*X^4-216*X^2+72*C x*X^2+1296-432*C x,-6*X^7-4*C x*X^7-12*C x*X^5+216*X^3+144*C x*X^3+1296*X+432*C x*X] := by
    rw [step _ h8]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [map_ofNat]
    · ring
    · linear_combination (-12*X^6-144*X^4-864*X^2-2592) * eq
    · ring
    · linear_combination (-24*X^5-864*X) * eq
  have h10 : P X [-18,6+4*x,-6+2*x,24-6*x,-6+2*x,6+4*x,-18,10-4*x,-4-2*x,3*x] =
      !![X^10-12*X^8-3*C x*X^8+54*X^6+18*C x*X^6-108*X^4-108*C x*X^4+3240*X^2+648*C x*X^2-3888-3888*C x,18*X^9-108*X^7+18*C x*X^7+324*X^5-1944*X^3-648*C x*X^3+23328*X-3888*C x*X;X^9-12*X^7+36*X^5-36*C x*X^5+216*C x*X^3+2592*X,18*X^8-108*X^6+72*C x*X^6+648*X^4-432*C x*X^4-3888*X^2+1296*C x*X^2+23328-7776*C x] := by
    rw [step _ h9]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [map_ofNat]
    · ring
    · ring
    · ring
    · ring
  have h11 : P X [10-4*x,-18,6+4*x,-6+2*x,24-6*x,-6+2*x,6+4*x,-18,10-4*x,-4-2*x,3*x] =
      !![X^11+6*X^9-3*C x*X^9-54*X^7+36*C x*X^7+216*X^5-108*C x*X^5+1296*X^3+19440*X-7776*C x*X,-10*X^10+4*C x*X^10+84*X^8-30*C x*X^8-324*X^6+108*C x*X^6-216*X^4+216*C x*X^4-24624*X^2+9072*C x*X^2-7776+7776*C x;X^10+6*X^8-72*X^6+36*C x*X^6+648*X^4-216*C x*X^4-1296*X^2+1296*C x*X^2+23328-7776*C x,-10*X^9+4*C x*X^9+120*X^7-48*C x*X^7-792*X^5+360*C x*X^5+2592*X^3-1296*C x*X^3-25920*X+10368*C x*X] := by
    rw [step _ h10]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [map_ofNat]
    · ring
    · linear_combination (-12*X^8+72*X^6-432*X^4+2592*X^2-15552) * eq
    · ring
    · linear_combination (-144*X^5+864*X^3) * eq
  have h12 : P X [-4-2*x,10-4*x,-18,6+4*x,-6+2*x,24-6*x,-6+2*x,6+4*x,-18,10-4*x,-4-2*x,3*x] =
      !![X^12-4*X^10+C x*X^10+30*X^8+6*C x*X^8-108*X^6+1080*X^4+216*C x*X^4-5184*X^2+1296*C x*X^2-7776+7776*C x,4*X^11+2*C x*X^11+6*X^9-6*C x*X^9+108*C x*X^7+216*X^5-216*C x*X^5+5184*X^3+2592*C x*X^3+31104*X-7776*C x*X;X^11-4*X^9+4*C x*X^9+48*X^7-12*C x*X^7-144*X^5+144*C x*X^5+1296*X^3-2592*X+2592*C x*X,4*X^10+2*C x*X^10+24*X^8+12*C x*X^8-72*X^6+72*C x*X^6+1296*X^4+2592*X^2+5184*C x*X^2+46656] := by
    rw [step _ h11]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [map_ofNat]
    · ring
    · linear_combination (-6*X^9+72*X^7-216*X^5-15552*X) * eq
    · ring
    · linear_combination (72*X^6-432*X^4+2592*X^2-15552) * eq
  have h13 : P X [3*x,-4-2*x,10-4*x,-18,6+4*x,-6+2*x,24-6*x,-6+2*x,6+4*x,-18,10-4*x,-4-2*x,3*x] =
      !![X^13+3*C x*X^11+36*X^9-108*X^7+108*C x*X^7+1296*X^5+3888*C x*X^3+23328*X,-3*C x*X^12-9*X^10+9*C x*X^10-54*X^8-108*C x*X^8+324*C x*X^6-1944*X^4-3888*C x*X^4-11664*X^2+11664*C x*X^2-69984;X^12+6*C x*X^10+72*X^8-216*X^6+216*C x*X^6+2592*X^4+7776*C x*X^2+46656,-3*C x*X^11-36*X^9+108*X^7-108*C x*X^7-1296*X^5-3888*C x*X^3-23328*X] := by
    rw [step _ h12]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [map_ofNat]
    · ring
    · linear_combination (-3*X^10-18*X^8-648*X^4-3888*X^2-23328) * eq
    · ring
    · linear_combination (-12*X^9+36*X^7-432*X^5-7776*X) * eq
  rw [h13]
  simp [Matrix.trace_fin_two]
  <;> ring
end LUMult

open LUFold in
theorem lu_thirteen_multiplier {F : Type} [Field F] (h2 : (2:F)≠0)
    (h3 : (3:F)≠0) (sq : IsSquare (13:F)) :
    Multiplier F 13 := by
  obtain ⟨z,hz⟩ := sq
  let x := (1+z)/2
  have e : x^2=x+3 := by
    unfold x
    field_simp
    linear_combination -hz
  let y := (2-x)/3
  have hx : x≠0 := by intro h;rw [h] at e;simp at e;exact h3 e.symm
  have hb : 1-x≠0 := by intro h;rw [←sub_eq_zero.mp h] at e;simp [h3] at e
  have hy : y≠0 := by
    apply div_ne_zero _ h3
    intro h
    rw [←sub_eq_zero.mp h] at e
    apply one_ne_zero (α:=F)
    linear_combination -e
  have hv : 1-y≠0 := by
    intro h
    have r : x= -1 := by
      have u := sub_eq_zero.mp h
      unfold y at u
      have g := (eq_div_iff h3).mp u
      linear_combination g
    rw [r] at e
    apply one_ne_zero (α:=F)
    linear_combination -e
  have f := Fold.wrap (1/2:F) (Fold.wrap (1-x) (Fold.wrap y (Fold.wrap x
    (Fold.wrap x (Fold.wrap y (Fold.single (1-x)))))))
  have h6 : (6:F)≠0 := by rw [show (6:F)=2*3 by norm_num];exact mul_ne_zero h2 h3
  let w : List F := [3*x,-4-2*x,10-4*x,-18,6+4*x,-6+2*x,24-6*x,-6+2*x,6+4*x,-18,10-4*x,-4-2*x,3*x]
  have eq : (w.map ((6:F)⁻¹*·)) =
      [(1/2)*(1-(1-x)),(1-x)*(1-y),y*(1-x),x*(1-x),x*(1-y),y*(1-(1-x)),
       (1-x)*(1-x),y*(1-(1-x)),x*(1-y),x*(1-x),y*(1-x),(1-x)*(1-y),(1/2)*(1-(1-x))] := by
    simp only [w,List.map_cons,List.map_nil,List.cons.injEq,and_true,y]
    repeat' apply And.intro
    all_goals field_simp
    all_goals first | ring1 | linear_combination e | linear_combination -e |
      linear_combination 2*e | linear_combination -2*e | linear_combination 6*e | linear_combination -6*e
  have t := LUThick.scale_trace (show (LUJac.P Polynomial.X w).trace=Polynomial.X^w.length from
    LUMult.trace13 x e) (6:F)⁻¹ (inv_ne_zero h6) Polynomial.X
  rw [eq] at t
  apply lu_reflected_multiplier h2 _ f
  · simp [hx,hy,hb,hv,h2]
  exact t
