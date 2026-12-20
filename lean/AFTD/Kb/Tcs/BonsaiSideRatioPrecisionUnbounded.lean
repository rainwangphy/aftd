import AFTD.Prelude

/-!
# bonsai_side_ratio_precision_unbounded

Topic: combinatorics   Node: 2e9bad34668a

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2386. Experiments 69705 and 69755. Two ordered side forests after clearing path denominators. See lean/AFTD/Scratch/In2386/Ratio.md.

For a commutative ring, u,x in the ring and natural k, form the displayed cleared products D and cross difference N. Then D is u^(4k+1) times (x−1)(1−u)²(1−ux)^12 plus a correction divisible inside the parentheses by u^(3k), and u^(15k+1) divides N. Here A and B clear the denominators of two eleven-leaf sides and P and Q those of the two subsequent pairs of paths. Over the polynomial ring for positive k this makes the loss in the proposed side-ratio precision bound unbounded even with thirteen leaves.
-/

namespace BonsaiCap
variable {R : Type} [CommRing R]
set_option maxHeartbeats 1200000

lemma sidePair (z u x d : R) :
    (z-u*(1-x)*d^4)*(z-u*(1-x)*(d^4*u^2)) - (z-u*(1-x)*(d^4*u))^2 =
      u*d^4*((x-1)*(1-u)^2*z) := by ring

lemma changeId (U V W E c e h u r : R) :
    (U+e*c*h^4)*V*(W+e*c*u*h^3)*E - U*(V+e*c*h^3)*W*(E+e*r) =
      e*(c*h^4*V*(W+e*c*u*h^3)*E + U*c*h^3*(u*V-W)*E -
         U*(V+e*c*h^3)*W*r) := by ring

lemma coarse (u x z h : R) (hz : z=1-u*x) (hh : h=1-u) :
    z * ((1-x)*u^2*h^4*z^3*z^3*z + z^4*((1-x)*u^2)*h^3*(u*z^3-z^3)*z) *
      z^2 * z^2 + u*x*u^2*h^2*(z^4*z^3*z^3*z*((x-1)*h^2*z)) = 0 := by
  have v : h + (u-1)*z = h*(u*x) := by rw [hz,hh]; ring
  linear_combination (1-x)*u^2*h^3*z^12 * v


lemma joint {u d A B P Q J v : R}
    (h₁ : A-B=u*d^12*J) (h₂ : P-Q=u*d^4*v) :
    A*P-B*Q = u*d^4*(d^8*J*P+B*v) := by
  rw [show A*P-B*Q=(A-B)*P+B*(P-Q) by ring,h₁,h₂]
  ring

lemma finish {u x d A B P Q J D h K z : R}
    (h₁ : A-B=u*d^12*J) (h₂ : D=u*d^4*K) :
    z*(A-B)*P*Q+(u*x)*(d^8*u^2)*h^2*D =
      u*d^12*(z*J*P*Q+u*x*u^2*h^2*K) := by
  rw [h₁,h₂]; ring

lemma collect (z x h : R) :
    z^4*z^3*z^3*z*((x-1)*h^2*z) - (x-1)*h^2*z^12 = 0 := by ring

lemma pathShift (z u x d : R) :
    z - u*(1-x)*(d^16*u^3) = (z-u*(1-x)*(d^16*u^2)) +
      u*d^12*((1-x)*u^2*d^4*(1-u)) := by ring

lemma cap (u x d : R) :
    u*(1-x)*d^12*u^2=u*d^12*((1-x)*u^2) := by ring

lemma p15 (u d : R) : u*d^15 = u*d^12*d^3 := by ring

end BonsaiCap

set_option maxHeartbeats 600000 in
theorem bonsai_side_ratio_precision_unbounded {R : Type} [CommRing R]
    (u x : R) (k : ℕ) :
    let d := u^k
    let h := 1-u
    let t := u*x
    let z := 1-t
    let p := fun v : R => z - u*(1-x)*v
    let U := (p (d^3))^2 * (p (d^3*u))^2
    let V := (p (d^4))^2 * p (d^4*u^2)
    let W := (p (d^4*u))^3
    let c := u*(1-x)*d^12*u^2
    let A := (U+c*h^4)*V*(W+c*u*h^3)*p (d^16*u^2)
    let B := U*(V+c*h^3)*W*p (d^16*u^3)
    let P := p (d^4)*p (d^4*u^2)
    let Q := (p (d^4*u))^2
    let D := A*P-B*Q
    let N := z*(A-B)*P*Q+t*(d^8*u^2)*h^2*D
    (∃ T, D = u^(4*k+1)*((x-1)*h^2*z^12+u^(3*k)*T)) ∧ u^(15*k+1) ∣ N := by
  intro d h t z p U V W c A B P Q D N
  let e := u*d^12
  let C := (1-x)*u^2
  let E := p (d^16*u^2)
  let r := C*d^4*h
  let J := C*h^4*V*(W+e*C*u*h^3)*E + U*C*h^3*(u*V-W)*E -
    U*(V+e*C*h^3)*W*r
  let K := d^8*J*P + B*((x-1)*h^2*z)
  have ec : c=e*C := BonsaiCap.cap u x d
  have pe : p (d^16*u^3) = E + e*r := BonsaiCap.pathShift z u x d
  have diff : A-B=e*J := by
    unfold A B
    rw [ec,pe]
    exact BonsaiCap.changeId _ _ _ _ _ _ _ _ _
  have dp : P-Q=u*d^4*((x-1)*h^2*z) := BonsaiCap.sidePair z u x d
  have dd : D=u*d^4*K := BonsaiCap.joint (u:=u) (d:=d) (J:=J)
    (v:=(x-1)*h^2*z) diff dp
  let I := Ideal.span ({d^3} : Set R)
  let f := Ideal.Quotient.mk I
  have modI (a : R) : d^3 ∣ a ↔ f a = 0 :=
    by rw [←Ideal.mem_span_singleton,←Ideal.Quotient.eq_zero_iff_mem]
  have van (i : ℕ) (hi : 3 ≤ i) : f (d^i) = 0 :=
    (modI _).mp (pow_dvd_pow d hi)
  have path (i : ℕ) (hi : 3 ≤ i) (a : R) : f (p (d^i*a)) = f z := by
    rw [show p (d^i*a)=z-u*(1-x)*(d^i*a) from rfl,map_sub,map_mul,map_mul f (d^i),
      van i hi,zero_mul,mul_zero,sub_zero]
  have path' (i : ℕ) (hi : 3 ≤ i) : f (p (d^i)) = f z := by simpa using path i hi 1
  have fu : f U = (f z)^4 := by
    unfold U
    rw [map_mul,map_pow,map_pow,path' 3 (by decide),path 3 (by decide)]
    ring
  have fv : f V = (f z)^3 := by
    unfold V
    rw [map_mul,map_pow,path' 4 (by decide),path 4 (by decide)]
    ring
  have fw : f W = (f z)^3 := by unfold W; rw [map_pow,path 4 (by decide)]
  have fp : f P = (f z)^2 := by
    unfold P
    rw [map_mul,path' 4 (by decide),path 4 (by decide),sq]
  have fq : f Q = (f z)^2 := by unfold Q; rw [map_pow,path 4 (by decide)]
  have fe : f e = 0 := by unfold e; rw [map_mul,van 12 (by decide),mul_zero]
  have fr : f r = 0 := by unfold r; rw [map_mul,map_mul,van 4 (by decide),mul_zero,zero_mul]
  have fc : f c = 0 := by rw [ec,map_mul,fe,zero_mul]
  have fb : f B = (f z)^4*(f z)^3*(f z)^3*f z := by
    unfold B
    rw [map_mul,path 16 (by decide),map_mul,fw,map_mul,fu,map_add,fv,map_mul,fc,zero_mul,add_zero]
  have fk : f K = (f z)^4*(f z)^3*(f z)^3*f z*((f x-1)*(f h)^2*f z) := by
    unfold K
    rw [map_add,map_mul,map_mul,van 8 (by decide),zero_mul,zero_mul,zero_add,map_mul,fb,
      map_mul,map_mul,map_sub f x 1,map_one,map_pow]
  have fj : f J = (1-f x)*(f u)^2*(f h)^4*(f z)^3*(f z)^3*f z +
      (f z)^4*((1-f x)*(f u)^2)*(f h)^3*(f u*(f z)^3-(f z)^3)*f z := by
    have fE : f E = f z := path 16 (by decide) _
    have fC : f C = (1-f x)*(f u)^2 := by unfold C; rw [map_mul,map_sub,map_one,map_pow]
    unfold J
    simp only [map_sub,map_add,map_mul,fu,fv,fw,fe,fr,fC,fE,map_pow,zero_mul,mul_zero,
      add_zero,sub_zero]
  constructor
  · have hK : d^3 ∣ K - (x-1)*h^2*z^12 := by
      rw [modI,map_sub,fk,map_mul,map_mul,map_sub,map_one,map_pow,map_pow]
      exact BonsaiCap.collect _ _ _
    obtain ⟨T,hT⟩ := hK
    refine ⟨T,?_⟩
    rw [dd,show u^(4*k+1)=u*d^4 by unfold d; rw [pow_succ',Nat.mul_comm 4,pow_mul],
      show u^(3*k)=d^3 by unfold d; rw [Nat.mul_comm 3,pow_mul],←hT]
    rw [add_comm ((x-1)*h^2*z^12),sub_add_cancel]
  have hN : d^3 ∣ z*J*P*Q + u*x*u^2*h^2*K := by
    rw [modI,map_add,map_mul,fq,map_mul,fp,map_mul,fj,map_mul,fk,map_mul,map_pow,
      map_mul,map_pow,map_mul]
    exact BonsaiCap.coarse _ _ _ _ (by unfold z t; rw [map_sub,map_one,map_mul])
      (by unfold h; rw [map_sub,map_one])
  obtain ⟨T,hT⟩ := hN
  refine ⟨T,?_⟩
  rw [show u^(15*k+1) = e*d^3 by
    unfold e d
    rw [pow_succ',Nat.mul_comm 15,pow_mul]
    exact BonsaiCap.p15 _ _, mul_assoc,←hT]
  exact BonsaiCap.finish (u:=u) (d:=d) (J:=J) (K:=K) (x:=x) diff dd
