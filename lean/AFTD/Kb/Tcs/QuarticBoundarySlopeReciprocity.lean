import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticTurnOfBalancedIntersections
import AFTD.Kb.Tcs.QuarticPairFlexibilityOfThreeDeletions
import AFTD.Kb.Tcs.QuarticTriangleEdgePins
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.QuarticSelfDualLineCount
import AFTD.Kb.Tcs.QuarticThreeEdgeParity
import AFTD.Kb.Tcs.QuarticDeletedRootMass
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticTwoPinOmissionTransfer
import AFTD.Kb.Tcs.QuarticOmissionCrossingTransfer
import AFTD.Kb.Tcs.QuarticHalfCrossingIdentity
import AFTD.Kb.Tcs.QuarticDoubleDeletionCycleParity
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Weight

/-!
# quartic_boundary_slope_reciprocity

Topic: graphs   Node: 0564c5a60e55

Provenance: helper lemma. OP-3798. Derived here from the parity of one affine fiber with two edge tests. Compare https://www.dpmms.cam.ac.uk/~agt2/HC.pdf#page=5 on even counts and https://rainwangphy.github.io/aftd-platform/blog/2026-12-17-op-3798-2/ on the second moment.

Let V be a finite binary vector space of size 2 to the power the size of a nonempty finite index set I. Let B be symmetric with B(x,.) linear taking sum-zero I-vectors, with a nonzero kernel vector for every x. Suppose B is represented as a sum over a finite E of the products of linear bits on the two arguments times fixed sum-zero vectors q(e). For two linear tests u,v let the slope in direction r at x be the sum of u(y)v(y) over B(x,y)=0 plus the analogous sum over B(x,y)=r. Define deriv for a linear test s and a vector z at x by summing over e the e-bit of z times the slope for s and bit e in direction q(e). Write weight of a test at x for its sum on the kernel of B(x,.). For any linear f,g,s and z the sum over x of f(x)g(x) times deriv for s,z at x equals the sum over x of s(x) times the sum of f(z) times the weight of g and g(z) times the weight of f.
-/

set_option maxHeartbeats 4800000
set_option maxRecDepth 3600
namespace Q3798Fiber
open Finset Q3798Fourier
open scoped Classical
noncomputable section
variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module F V] [Fintype V]

abbrev Test (V : Type) [AddCommGroup V] [Module F V] := V →ₗ[F] F
def balanced (q : I → F) : Prop := ∑ i, q i=0
lemma bal0 : balanced (0:I → F) := by simp [balanced]
lemma balAdd {q r : I → F} (a : balanced q) (b : balanced r) : balanced (q+r) := by
  unfold balanced at *
  simpa [sum_add_distrib,a,b]
lemma balSum {J : Type} [Fintype J] (q : J → I → F) (a : ∀ j,balanced (q j)) :
    balanced (∑ j,q j) := by
  unfold balanced
  simp_rw [Finset.sum_apply]
  rw [sum_comm]
  exact sum_eq_zero fun j _=>a j

variable (B : V →ₗ[F] (I → F)) (f g : Test V)

def fiber (q : I → F) : F := ∑ y, if B y=q then f y*g y else 0
def slope (q : I → F) : F := fiber B f g 0 + fiber B f g q
lemma slope_zero : slope B f g 0=0 := dbl _

lemma collide {U W : Type} [AddCommGroup U] [Module F U] [Fintype U]
    [AddCommGroup W] [Module F W] [Fintype W]
    (L : U → W) (add : ∀ u v,L (u+v)=L u+L v)
    (size : Fintype.card U=Fintype.card W) (bad : ¬ Function.Surjective L) :
    ∃ w : U,w≠0 ∧ L w=0 := by
  have t : ¬Function.Injective L := fun h =>
    bad ((Fintype.bijective_iff_injective_and_card L).mpr ⟨h,size⟩).2
  rw [Function.Injective] at t
  push Not at t
  obtain ⟨u,v,eq,d⟩ := t
  exact ⟨u+v,fun e=>d (add_right_cancel (e.trans (dbl v).symm)),by rw [add,eq,dbl]⟩

lemma fsum (a : F → F) : ∑ t,a t=a 0+a 1 := by
  rw [show (univ : Finset F)={0,1} by decide,sum_pair (by decide)]

lemma slope_add [Nonempty I] (size : Fintype.card V=2^Fintype.card I)
    (hb : ∀ y,balanced (B y)) (q r : I → F) (a : balanced q) (b : balanced r) :
    slope B f g (q+r)=slope B f g q+slope B f g r := by
  let L := fun p : V × F × F => (B p.1+p.2.1 • q+p.2.2 • r, f p.1,g p.1)
  have add : ∀ u v,L (u+v)=L u+L v := by
    intro u v
    simp only [L,Prod.fst_add,Prod.snd_add,map_add,add_smul,Prod.mk_add_mk]
    congr 1
    abel
  have card : Fintype.card (V × F × F)=Fintype.card ((I → F) × F × F) := by
    simp [size,Fintype.card_fun,Q3798Fourier.F,ZMod.card]
  have bad : ¬Function.Surjective L := by
    intro sur
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨p,h⟩ := sur (fun j=>if j=i then 1 else 0,0,0)
    have t : balanced (L p).1 := by
      have k (s : F) (u : I → F) (hu : balanced u) : balanced (s • u) := by
        rcases (by decide : ∀ s:F,s=0 ∨ s=1) s with rfl|rfl <;> simp [bal0,hu]
      exact balAdd (balAdd (hb _) (k _ _ a)) (k _ _ b)
    rw [h] at t
    simp [balanced] at t
  obtain ⟨w,nw,hw⟩ := collide L add card bad
  let R := fun p : V × F × F => if (L p).1=0 then (L p).2.1*(L p).2.2 else (0:F)
  have e : ∑ p,R p=0 := pair_off _ nw (by intro p;simp [R,add,hw])
  have z (x y : I → F) : x+y=0 ↔ x=y :=
    ⟨fun h=>add_right_cancel (h.trans (dbl _).symm),fun h=>by rw [h,dbl]⟩
  rw [Fintype.sum_prod_type] at e
  simp only [Fintype.sum_prod_type,fsum,R,L,zero_smul,one_smul,add_zero,zero_add,add_assoc (B _),z,
    sum_add_distrib] at e
  unfold slope fiber
  exact (by decide : ∀ a b c d:F, a+b+(c+d)=0 → a+d=a+b+(a+c)) _ _ _ _ e


lemma slope_sum [Nonempty I] (size : Fintype.card V=2^Fintype.card I)
    (hb : ∀ y,balanced (B y)) {J : Type} [Fintype J] (z : J → F)
    (q : J → I → F) (a : ∀ i,balanced (q i)) :
    slope B f g (∑ i,z i • q i)= ∑ i,z i*slope B f g (q i) := by
  have h (s : Finset J) : balanced (∑ i ∈ s,z i • q i) := by
    unfold balanced
    simp_rw [Finset.sum_apply]
    rw [sum_comm]
    refine sum_eq_zero fun i _=>?_
    rcases (by decide : ∀ t:F,t=0 ∨ t=1) (z i) with e|e
    · simp [e]
    rw [e,one_smul];exact a i
  generalize (univ : Finset J)=s
  induction s using Finset.induction_on with
  | empty => simp [slope_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    rcases (by decide : ∀ t:F,t=0 ∨ t=1) (z i) with e|e
    · simp [e,ih]
    rw [e,one_smul,one_mul,slope_add B f g size hb _ _ (a i) (h s),ih]

lemma slope_support [Nonempty I] (size : Fintype.card V=2^Fintype.card I)
    (hb : ∀ y,balanced (B y)) (l : (I → F) →ₗ[F] F) (ann : ∀ y,l (B y)=0)
    (nt : ∃ t,balanced t ∧ l t=1) (q : I → F) (a : balanced q) :
    slope B f g q=l q * fiber B f g 0 := by
  have aux (r : I → F) (h : l r=1) : slope B f g r=fiber B f g 0 := by
    have c (y : V) : B y≠r := fun e =>zero_ne_one ((ann y).symm.trans ((congrArg l e).trans h))
    simp [slope,fiber,c]
  rcases (by decide : ∀ t:F,t=0 ∨ t=1) (l q) with e|e
  · obtain ⟨t,bt,lt⟩ := nt
    have k := aux (q+t) (by rw [map_add,e,lt,zero_add])
    rw [slope_add B f g size hb _ _ a bt,aux t lt] at k
    rw [e,zero_mul]
    exact add_right_cancel (k.trans (zero_add _).symm)
  rw [e,one_mul,aux q e]

lemma slope_in (z : V) (pair : ∃ x : V,x≠0 ∧ ∀ y,B y=0 ↔ y=0 ∨ y=x) :
    slope B f g (B z)=f z*(∑ y, if B y=0 then g y else 0) +
      g z*(∑ y, if B y=0 then f y else 0) := by
  obtain ⟨x,nx,p⟩ := pair
  have k : (univ.filter fun y=>B y=0)={x,0} := by ext;simp [p,or_comm]
  have t : fiber B f g (B z)=∑ y,if B y=0 then f (y+z)*g (y+z) else 0 := by
    unfold fiber
    rw [←Equiv.sum_comp (Equiv.addRight z)]
    simp
  rw [slope,t,fiber]
  simp only [←sum_filter,k,sum_pair nx,map_zero,map_add,zero_add]
  exact (by decide : ∀ a b c d:F,a*b+0*0+((a+c)*(b+d)+c*d)=c*(b+0)+d*(a+0)) _ _ _ _

end
end Q3798Fiber



namespace Q3798Fiber
open Finset Q3798Fourier
open scoped Classical
noncomputable section
variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module F V] [Fintype V]

lemma shifted (B : V →ₗ[F] (I → F)) (f g : Test V) (z : V)
    (k : ∃ t,t≠0 ∧ B t=0) :
    slope B f g (B z)=f z*(∑ y, if B y=0 then g y else 0) +
      g z*(∑ y, if B y=0 then f y else 0) := by
  obtain ⟨t,nt,bt⟩ := k
  have a : (∑ y, if B y=0 then f z*g z else 0) =
      (0:F) := by
    apply pair_off _ nt
    intro x
    rw [map_add,bt,add_zero]
  have b : fiber B f g (B z)=∑ y,if B y=0 then f (y+z)*g (y+z) else 0 := by
    unfold fiber
    rw [←Equiv.sum_comp (Equiv.addRight z)]
    simp
  rw [slope,b,fiber]
  conv => rhs; rw [←add_zero (_ + _)]; rhs; rw [←a]
  rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : B y=0
  · simp only [h,if_true,map_add]
    exact (by decide : ∀ a b c d:F,a*b+(a+c)*(b+d)=c*b+d*a+c*d) _ _ _ _
  simp [h]

variable {E : Type} [Fintype E] (B : V → V →ₗ[F] (I → F)) (q : E → I → F)
    (bit : E → Test V)

def deriv (s : Test V) (z x : V) : F :=
  ∑ e,bit e z*slope (B x) s (bit e) (q e)

def weight (s : Test V) (x : V) : F :=
  ∑ y,if B x y=0 then s y else 0

lemma duality [Nonempty I] (size : Fintype.card V=2^Fintype.card I)
    (hb : ∀ y x,balanced (B y x)) (hs : ∀ y x,B y x=B x y)
    (hk : ∀ y,∃ t,t≠0 ∧ B y t=0) (hq : ∀ e,balanced (q e))
    (rep : ∀ y z, B y z=∑ e,(bit e z*bit e y) • q e)
    (f g s : Test V) (z : V) :
    (∑ x, f x*g x*deriv B q bit s z x)=
      ∑ x,s x*(f z*weight B g x+g z*weight B f x) := by
  have rot (e : E) (r : I → F) :
      (∑ x, f x*g x*fiber (B x) s (bit e) r) =
      ∑ x,s x*bit e x*fiber (B x) f g r := by
    unfold fiber
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [hs y x];split <;> ring
  have a (e : E) :
      (∑ x, f x*g x*(bit e z*slope (B x) s (bit e) (q e))) =
      ∑ x,s x*((bit e z*bit e x)*slope (B x) f g (q e)) := by
    simp only [slope,mul_left_comm (f _*g _) (bit e z),mul_left_comm (s _) (bit e z*bit e _),
      mul_assoc (bit e z),mul_sum,←sum_add_distrib]
    simp only [←mul_sum,mul_add,sum_add_distrib,←mul_assoc (s _) (bit e _)]
    simp only [rot,mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intros <;> ring
  unfold deriv
  simp only [mul_sum]
  rw [sum_comm,sum_congr rfl fun e _=>a e,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [←mul_sum,←slope_sum (B x) f g size (hb x) _ q hq,←rep,shifted _ _ _ _ (hk x)]
  rfl
end
end Q3798Fiber

open Q3798Fiber Q3798Fourier in
theorem quartic_boundary_slope_reciprocity {I V E : Type}
    [Fintype I] [DecidableEq I] [Nonempty I] [AddCommGroup V] [Module F V] [Fintype V]
    [Fintype E] (B : V → V →ₗ[F] (I → F)) (q : E → I → F)
    (bit : E → Test V) (size : Fintype.card V=2^Fintype.card I)
    (hb : ∀ y x,balanced (B y x)) (hs : ∀ y x,B y x=B x y)
    (hk : ∀ y,∃ t,t≠0 ∧ B y t=0) (hq : ∀ e,balanced (q e))
    (rep : ∀ y z, B y z=∑ e,(bit e z*bit e y) • q e)
    (f g s : Test V) (z : V) :
    (∑ x, f x*g x*deriv B q bit s z x)=
      ∑ x,s x*(f z*weight B g x+g z*weight B f x) := by
  exact duality B q bit size hb hs hk hq rep f g s z
