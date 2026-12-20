import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiRationalPacketAffine
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_two_packet_separation

Topic: combinatorics   Node: 5926e8f0c672

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2386, experiment 69735. Excludes a cancellation between two depth groups when the stated tests apply.

Suppose x,y and y minus x tend to infinity along two natural sequences. It is impossible for each rational function fᵢ at x to agree eventually with a corresponding Fᵢ at y and for P(x)/Q(x)=U(y)/V(y) to hold eventually under the following conditions. The degrees of the fᵢ have no common natural divisor except one. The polynomials Q and V are nonzero. All rational roots of Q are integers. For every prime p there are two rational roots of V at which U is nonzero and whose distance is a natural number indivisible by p.
-/

namespace BonsaiDirections
open Polynomial Filter
set_option maxHeartbeats 900000
lemma poleBlock {x y : ℕ → ℕ} (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop)
    (sep : Tendsto (fun i => y i - x i) atTop atTop)
    (P Q U V : ℚ[X]) (q : Q ≠ 0) (v : V ≠ 0)
    (ints : ∀ z : ℚ, Q.eval z = 0 → ∃ c : ℤ, z = c)
    (gaps : ∀ p : ℕ, p.Prime → ∃ w : ℚ, ∃ d : ℕ, ¬p ∣ d ∧
      V.eval w = 0 ∧ U.eval w ≠ 0 ∧ V.eval (w+d) = 0 ∧ U.eval (w+d) ≠ 0)
    (eq : ∀ᶠ i in atTop, P.eval (x i:ℚ)/Q.eval (x i:ℚ) = U.eval (y i:ℚ)/V.eval (y i:ℚ))
    (a b : ℚ) (ab : ∀ᶠ i in atTop, (x i:ℚ) = a*(y i:ℚ)+b) : False := by
  let Z : ℚ[X] := C a * X + C b
  let W := P.comp Z * V - U * Q.comp Z
  have iden : W = 0 := by
    by_contra bad
    obtain ⟨i,wi,h,e,t,s⟩ := (((castTop hy).eventually (W.eventually_atTop_not_isRoot bad)).and
      (eq.and (ab.and (((castTop hx).eventually (Q.eventually_atTop_not_isRoot q)).and
        ((castTop hy).eventually (V.eventually_atTop_not_isRoot v)))))).exists
    have t' : Q.eval (x i:ℚ) ≠ 0 := t
    have s' : V.eval (y i:ℚ) ≠ 0 := s
    have z : eval (y i:ℚ) Z = (x i:ℚ) := by simp [Z,e]
    apply wi
    change W.eval (y i:ℚ) = 0
    simp only [W,eval_sub,eval_mul,eval_comp,z,sub_eq_zero]
    exact (div_eq_div_iff t' s').mp h
  have pole (r : ℚ) (u : U.eval r ≠ 0) (v : V.eval r = 0) :
      ∃ c : ℤ, a*r+b = c := by
    apply ints
    have e := congrArg (Polynomial.eval r) iden
    simp only [W,Z,eval_sub,eval_mul,eval_comp,eval_add,eval_C,eval_X,v,mul_zero,
      zero_sub,eval_zero,neg_eq_zero,mul_eq_zero] at e
    exact e.resolve_left u
  have one : a.den = 1 := by
    by_contra bad
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd bad
    obtain ⟨w,d,nd,w0,u0,w1,u1⟩ := gaps p hp
    obtain ⟨c,hc⟩ := pole _ u0 w0
    obtain ⟨l,hl⟩ := pole _ u1 w1
    have h : a * (d:ℚ) = (l:ℚ)-c := by linarith only [hc,hl]
    have g : (a.num:ℚ)*d = (a.den:ℚ)*(l-c) := by
      rw [← h,←mul_assoc,mul_comm _ a,Rat.mul_den_eq_num]
    have gg : a.num * (d:ℤ) = (a.den:ℤ)*(l-c) := by exact_mod_cast g
    have dv : (a.den:ℤ) ∣ (d:ℤ) :=
      a.isCoprime_num_den.symm.dvd_of_dvd_mul_left ⟨l-c,gg⟩
    exact nd (pd.trans (by exact_mod_cast dv))
  have slope : a = (a.num:ℚ) := (a.den_eq_one_iff.mp one).symm
  rcases le_or_gt a.num 0 with dc|dc
  · have na : a ≤ 0 := by rw [slope]; exact_mod_cast dc
    obtain ⟨i,h,e⟩ := (((castTop hx).eventually (eventually_gt_atTop b)).and ab).exists
    change b < (x i:ℚ) at h
    linarith only [e,h,mul_nonpos_of_nonpos_of_nonneg na (Nat.cast_nonneg (α:=ℚ) (y i))]
  have pa : 1 ≤ a := by rw [slope]; exact_mod_cast (show 1 ≤ a.num by omega)
  obtain ⟨i,h,e⟩ := (((castTop sep).eventually (eventually_gt_atTop (max 0 (-b)))).and ab).exists
  change max 0 (-b) < ((y i-x i:ℕ):ℚ) at h
  obtain ⟨p,t⟩ := max_lt_iff.mp h
  have xy : x i ≤ y i := by
    have : 0 < y i-x i := by exact_mod_cast p
    omega
  rw [Nat.cast_sub xy] at t
  linarith only [e,t,mul_le_mul_of_nonneg_right pa (Nat.cast_nonneg (α:=ℚ) (y i))]

end BonsaiDirections

open Filter Polynomial in
theorem bonsai_two_packet_separation (x y : ℕ → ℕ)
    (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop)
    (sep : Tendsto (fun i => y i - x i) atTop atTop)
    {I : Type} (f F : I → RatFunc ℚ)
    (cop : ∀ d : ℕ, (∀ i, d ∣ max (f i).num.natDegree (f i).denom.natDegree) → d = 1)
    (P Q U V : ℚ[X]) (q : Q ≠ 0) (v : V ≠ 0)
    (ints : ∀ z : ℚ, Q.eval z = 0 → ∃ c : ℤ, z = c)
    (gaps : ∀ p : ℕ, p.Prime → ∃ w : ℚ, ∃ d : ℕ, ¬p ∣ d ∧
      V.eval w = 0 ∧ U.eval w ≠ 0 ∧ V.eval (w+d) = 0 ∧ U.eval (w+d) ≠ 0)
    (hf : ∀ i, ∀ᶠ j in atTop, RatFunc.eval (RingHom.id ℚ) (x j:ℚ) (f i) =
      RatFunc.eval (RingHom.id ℚ) (y j:ℚ) (F i))
    (eq : ∀ᶠ i in atTop, P.eval (x i:ℚ)/Q.eval (x i:ℚ) = U.eval (y i:ℚ)/V.eval (y i:ℚ)) :
    False := by
  have small : ∀ᶠ i in atTop, x i ≤ y i := by
    filter_upwards [sep.eventually (eventually_gt_atTop 0)] with i hi
    change 0 < y i - x i at hi
    omega
  obtain ⟨a,b,h⟩ := bonsai_rational_packet_affine x y hx hy small f F cop hf
  exact BonsaiDirections.poleBlock hx hy sep P Q U V q v ints gaps eq a b h
