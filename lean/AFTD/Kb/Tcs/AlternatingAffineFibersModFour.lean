import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticAlternatingFiberModFour
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.F

/-!
# alternating_affine_fibers_mod_four

Topic: graphs   Node: 269bfc0ea21d

Provenance: original. Related work: OP-3798. In a graph minus the root, prescribe boundaries on both sides of an intersection by translating each variable. This leads to two linear shifts and a constant added to the alternating bilinear map in quartic_alternating_fiber_mod_four. Experiments 68750 and 68754.

Let V,W be finite binary vector spaces with dim V at least three and at least dim W. Let B from V times V to W be symmetric bilinear with B(x,x)=0. There is a biadditive function t of two linear maps from V to W, valued in the integers modulo four and zero on the diagonal. For every pair of linear maps a,b and every target s in W, the number of ordered pairs satisfying B(x,y)=a(x)+b(y)+s equals the number satisfying B(x,y)=0 plus t(a,b), modulo four. Thus a single linear shift leaves all the residues unchanged.
-/

open Finset
set_option maxHeartbeats 3500000
set_option maxRecDepth 3600
namespace Q3798Affine
open Q3798Fourier Q3798Plane
open scoped Classical
noncomputable section
variable {V W : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup W] [Module F W] [Fintype W] [DecidableEq W]

def row (a : V → W) (s : W) : D :=
  ∑ x, if a x=s then (1:D) else 0

lemma two (f : F → D) : ∑ i, f i = f 0+f 1 := by
  rw [show (univ : Finset F)={0,1} by decide,sum_pair (by decide : (0:F)≠1)]

lemma add (a : V → W) (ad : ∀ x y, a (x+y)=a x+a y)
    (size : Fintype.card W ≤ Fintype.card V) (r s : W) :
    row a (r+s)+row a 0 = row a r + row a s := by
  let b := fun p : F × F × V => p.1 • r + p.2.1 • s + a p.2.2
  have h := ker4 b (by intro x y;simp only [b,Prod.fst_add,Prod.snd_add,add_smul,ad]; abel)
    (by simp only [Fintype.card_prod,Q3798Fourier.F,ZMod.card];omega)
  let c := fun p : F × V => p.1 • (r+s) + a p.2
  have k := ker2 c (by intro x y;simp only [c,Prod.fst_add,Prod.snd_add,add_smul,ad]; abel)
    (by simp only [Fintype.card_prod,Q3798Fourier.F,ZMod.card];omega)
  have z (x y : W) : x+y=0 ↔ y=x := by
    constructor
    · intro e
      exact add_left_cancel (e.trans (dbl x).symm)
    rintro rfl;exact dbl _
  simp only [Fintype.sum_prod_type,two,b,c,zero_smul,one_smul,zero_add,add_zero,z r,z s,z (r+s)] at h k
  unfold row
  generalize (∑ x, if a x=0 then (1:D) else 0) = i at *
  generalize (∑ x, if a x=r then (1:D) else 0) = j at *
  generalize (∑ x, if a x=s then (1:D) else 0) = l at *
  generalize (∑ x, if a x=r+s then (1:D) else 0) = m at *
  exact (by decide : ∀ i j l m : D, i+l+(j+m)=0 → 2*(i+m)=0 → m+i=j+l) _ _ _ _ h k

variable (B : V →ₗ[F] V →ₗ[F] W)
def mix (g h : V → W) (s : W) : D :=
  ∑ x, ∑ y, if B x y = g x + h y + s then (1:D) else 0

lemma swap (sym : ∀ x y,B x y=B y x) (g h : V → W) (s : W) :
    mix B g h s=mix B h g s := by
  unfold mix
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [sym y x,add_comm (g y)]

lemma twice (size : Fintype.card W ≤ Fintype.card V)
    (h : V → W) (ah : ∀ x y,h (x+y)=h x+h y) (g k : V → W) (r s : W) :
    mix B (g+k) h (r+s)+mix B 0 h 0 = mix B g h r+mix B k h s := by
  have conv (g : V → W) (q : W) :
      mix B g h q=∑ x,row (fun y => B x y + h y) (g x+q) := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have e (a b c d : W) : a=b+c+d ↔ a+c=b+d := by
      rw [add_right_comm b c d,←add_left_inj c,add_assoc,dbl,add_zero]
    simp only [e (B x y) (g x) (h y) q]
  rw [conv,conv,conv,conv,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Pi.add_apply,Pi.zero_apply,zero_add,add_add_add_comm (g x) (k x)]
  exact add _ (by intro y z;simp only [map_add,ah];abel) size (g x+r) (k x+s)

lemma slice (sym : ∀ x y,B x y=B y x) (diag : ∀ x,B x x=0)
    (pos : 3 ≤ Module.finrank F V) (p : V → F)
    (ap : ∀ x y,p (x+y)=p x+p y) (s : W) :
    (∑ x, ∑ y, if p x=1 ∧ B x y=s then (1:D) else 0)=0 := by
  let f (x y : V) : D := if p x=1 ∧ p y=0 ∧ B x y=s then 1 else 0
  have cut (x) : (∑ y, if p x=1 ∧ B x y=s then (1:D) else 0)=
      2*∑ y,f x y := by
    have t : (∑ y,f x (y+x))=∑ y,f x y := Fintype.sum_equiv (Equiv.addRight x) _ _ (fun _ => rfl)
    rw [two_mul]
    conv_rhs => lhs; rw [←t]
    rw [←sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : p x=1
    · rcases (by decide : ∀ z : F,z=0 ∨ z=1) (p y) with e|e <;>
        simp [f,h,ap,e,map_add,diag,show (1:F)+1=0 by decide]
    simp [f,h]
  simp_rw [cut]
  rw [←mul_sum,sum_comm,mul_sum]
  refine sum_eq_zero fun y _ => ?_
  by_cases h : p y=0
  · by_cases hy : y=0
    · subst y
      by_cases hs : s=0
      · subst s
        have k := ker2 p ap (by rw [Q3798Fourier.count V,show Fintype.card F=2 by exact ZMod.card 2]
                                exact (Nat.pow_le_pow_right (by decide : 0<2) (show 2≤Module.finrank F V by omega)))
        have z : (2:D)*(Fintype.card V:D)=0 := by
          rw [Q3798Fourier.count V,Nat.cast_pow,Nat.cast_ofNat,←pow_succ',
            show Module.finrank F V+1=2+(Module.finrank F V-1) by omega,pow_add,show (2:D)^2=0 by decide,zero_mul]
        have u : (∑ x,if p x=0 then (1:D) else 0)+(∑ x,f x 0)=Fintype.card V := by
          rw [←sum_add_distrib, show (Fintype.card V:D) = ∑ _x : V,(1:D) by simp]
          refine sum_congr rfl fun x _ => ?_
          rcases (by decide : ∀ z : F,z=0 ∨ z=1) (p x) with e|e <;> simp [f,h,e]
        rw [←u,mul_add,k,zero_add] at z
        exact z
      simp [f,Ne.symm hs]
    rw [mul_sum]
    apply sum_involution (fun x _ => x+y)
    · intro x _
      have e : f (x+y) y=f x y := by simp [f,ap,h,map_add,LinearMap.add_apply,diag]
      rw [e]
      exact (by decide : ∀ z : D,2*z+2*z=0) _
    · intro x _ _ e
      exact hy (add_left_cancel (e.trans (add_zero x).symm))
    · exact fun _ _ => mem_univ _
    intro x _
    rw [add_assoc,dbl,add_zero]
  simp [f,h]

lemma simple (sym : ∀ x y,B x y=B y x) (diag : ∀ x,B x x=0)
    (pos : 3 ≤ Module.finrank F V) (p : V → F)
    (ap : ∀ x y,p (x+y)=p x+p y) (s : W) :
    mix B (fun x => p x • s) 0 0=mix B 0 0 0 := by
  have e (x y : V) :
      (if B x y=p x • s then (1:D) else 0)+(if p x=1 ∧ B x y=0 then 1 else 0)=
      (if B x y=0 then (1:D) else 0)+(if p x=1 ∧ B x y=s then 1 else 0) := by
    rcases (by decide : ∀ z : F,z=0 ∨ z=1) (p x) with h|h <;> simp [h,add_comm]
  have u := congrArg (fun g : V → V → D => ∑ x,∑ y,g x y) (funext fun x => funext (e x))
  simp only [sum_add_distrib,slice B sym diag pos p ap] at u
  simpa only [mix,Pi.zero_apply,add_zero] using u

lemma single (sym : ∀ x y,B x y=B y x) (diag : ∀ x,B x x=0)
    (pos : 3 ≤ Module.finrank F V) (size : Module.finrank F W ≤ Module.finrank F V)
    (g : V →ₗ[F] W) : mix B g 0 0=mix B 0 0 0 := by
  have le : Fintype.card W ≤ Fintype.card V := by
    rw [Q3798Fourier.count W,Q3798Fourier.count V]
    exact Nat.pow_le_pow_right (by decide) size
  let b := Module.finBasis F V
  let a (i : Fin (Module.finrank F V)) (x : V) := b.repr x i • g (b i)
  have u (S : Finset (Fin (Module.finrank F V))) :
      mix B (∑ i∈S,a i) 0 0=mix B 0 0 0 := by
    induction S using Finset.induction_on with
    | empty => rw [sum_empty]
    | @insert i S hi ih =>
      have t := twice B le 0 (by simp) (a i) (∑ j∈S,a j) 0 0
      have v : mix B (a i) 0 0=mix B 0 0 0 :=
        simple B sym diag pos (fun x => b.repr x i) (by intros;simp) (g (b i))
      rw [zero_add,ih,v] at t
      rw [sum_insert hi]
      exact add_right_cancel t
  have t : (∑ i,a i) = (g : V → W) := by
    funext x
    rw [Finset.sum_apply]
    simpa only [a,map_sum,map_smul] using congrArg g (b.sum_repr x)
  simpa only [t] using u univ

end
end Q3798Affine

open Finset Q3798Fourier in
open scoped Classical in
theorem alternating_affine_fibers_mod_four {V W : Type*}
    [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup W] [Module F W] [Fintype W] [DecidableEq W]
    (B : V →ₗ[F] V →ₗ[F] W)
    (sym : ∀ x y,B x y=B y x) (diag : ∀ x,B x x=0)
    (pos : 3 ≤ Module.finrank F V) (size : Module.finrank F W ≤ Module.finrank F V) :
    ∃ t : (V →ₗ[F] W) → (V →ₗ[F] W) → ZMod 4,
      (∀ a b c,t (a+b) c=t a c+t b c) ∧
      (∀ a b c,t a (b+c)=t a b+t a c) ∧
      (∀ a,t a a=0) ∧
      ∀ (a b : V →ₗ[F] W) (s : W),
        (∑ x : V,∑ y : V, if B x y=a x + b y + s then (1:ZMod 4) else 0) =
          (∑ x : V,∑ y : V, if B x y=0 then (1:ZMod 4) else 0) + t a b := by
  open Q3798Affine in
    let d := mix B 0 0 0
    have le : Fintype.card W ≤ Fintype.card V := by
      rw [Q3798Fourier.count W,Q3798Fourier.count V]
      exact Nat.pow_le_pow_right (by decide) size
    have base (s : W) : mix B 0 0 s=d := by
      by_cases h : s=0
      · subst s;rfl
      have e := (ZMod.natCast_eq_natCast_iff _ _ 4).mpr
        (quartic_alternating_fiber_mod_four B sym diag pos size s h)
      simpa only [d,mix,Pi.zero_apply,add_zero,zero_add,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using e
    have left (a : V →ₗ[F] W) (s : W) : mix B a 0 s=d := by
      have h := twice B le 0 (by simp) a 0 0 s
      rw [add_zero,zero_add,base,base,single B sym diag pos size a] at h
      exact add_right_cancel h
    have right (a : V →ₗ[F] W) (s : W) : mix B 0 a s=d := by
      rw [swap B sym,left]
    let t (a b : V →ₗ[F] W) := mix B a b 0-d
    have alt (a : V →ₗ[F] W) : t a a=0 := by
      apply sub_eq_zero.mpr
      rw [←left a 0]
      rw [swap B sym a 0]
      refine sum_congr rfl fun x _ => ?_
      apply Fintype.sum_equiv (Equiv.addRight x)
      intro y
      simp [diag,add_comm (a x)]
    have lin (a b c : V →ₗ[F] W) : t (a+b) c=t a c+t b c := by
      have h := twice B le c (map_add c) a b 0 0
      rw [zero_add,right] at h
      change mix B ((a+b : V →ₗ[F] W) : V → W) c 0+d=mix B a c 0+mix B b c 0 at h
      unfold t
      linear_combination h
    have rev (a b : V →ₗ[F] W) : t a b=t b a := by unfold t;rw [swap B sym]
    refine ⟨t,lin,fun a b c => by rw [rev,lin,rev b,rev c],alt,?_⟩
    intro a b s
    have h := twice B le b (map_add b) a 0 0 s
    rw [add_zero,zero_add,right,right] at h
    have k : d=∑ x : V,∑ y : V,if B x y=0 then (1:ZMod 4) else 0 := by simp [d,mix]
    rw [←k,show d+t a b=mix B a b 0 by unfold t;abel]
    exact add_right_cancel h
