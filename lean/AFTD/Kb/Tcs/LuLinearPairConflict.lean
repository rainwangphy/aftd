import AFTD.Prelude
import AFTD.Kb.Tcs.LuExactSplitWindows
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# lu_linear_pair_conflict

Topic: graphs   Node: 0b019e48952b

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Linear factor obstruction at arbitrary heights. Applied to a packed odd prefix take T=X^h or X^(h+1), and scale the values by b in the second parity.

At an extension point x of degree j=a+d+1, let y+v=T(x). At the base point b, with x≠b, consider the two assignments of distinct z and u to the two ends. One end blocks an assignment if there is a nonzero short pair (f,g), of degrees at most a,d, with f(x)=y g(x) and f(b)=z g(b), or the corresponding assignment at the other end. Both assignments are blocked exactly when one end has a pair at x alone with both bounds reduced by one, or an opposite-end conflict at z or u. For a conflict at z take a pair at each end with denominators nonzero at b. The first has slope z there and the remainder of Tgg′ modulo the minimal polynomial of x must evaluate to 2z g(b)g′(b) at b.
-/

namespace LULinear
open Polynomial LUCurve LUPoly LUHeads
variable {F E : Type} [Field F] [Field E] [Algebra F E]
  {x y v : E} {b z u : F} {a d : ℕ} {f g f' g' T : F[X]}

def fits (x y : E) (a d : ℕ) (f g : F[X]) : Prop :=
  Low f a ∧ Low g d ∧ aeval x f = y*aeval x g ∧ ¬(f=0 ∧ g=0)

def short (F : Type) [Field F] [Algebra F E] (x y : E) (a d : ℕ) : Prop :=
  ∃ f g : F[X], fits x y a d f g

def blocked (x y : E) (a d : ℕ) (b z : F) : Prop :=
  ∃ f g : F[X], fits x y (a+1) (d+1) f g ∧ f.eval b=z*g.eval b

def conflict (x y v : E) (a d : ℕ) (T : F[X]) (b z : F) : Prop :=
  ∃ f g f' g' : F[X], fits x y (a+1) (d+1) f g ∧ fits x v (a+1) (d+1) f' g' ∧
    g.eval b≠0 ∧ g'.eval b≠0 ∧ f.eval b=z*g.eval b ∧
    ((T*g*g')%(minpoly F x)).eval b = 2*z*g.eval b*g'.eval b

lemma degree (p : F[X]) (h : Low p (a+1)) : p.natDegree ≤ a := by
  by_cases v : p=0
  · simp [v]
  · exact Nat.le_of_lt_succ (h.deg v)

lemma remove (h : Low ((X-C b)*f) (a+1)) : Low f a := by
  by_cases v : f=0
  · intro i _;simp [v]
  · have l := degree _ h
    rw [natDegree_mul (X_sub_C_ne_zero _) v,natDegree_X_sub_C] at l
    exact low_of_deg (by omega)

lemma lower (hx : x≠algebraMap F E b) (h : fits x y (a+1) (d+1) f g)
    (hf : f.eval b=0) (hg : g.eval b=0) : short F x y a d := by
  obtain ⟨r,rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot f b from hf)
  obtain ⟨s,rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot g b from hg)
  obtain ⟨u,v,e,t⟩ := h
  refine ⟨r,s,remove u,remove v,?_,fun p => t (by simp [p.1,p.2])⟩
  rw [map_mul,map_mul,map_sub,aeval_X,aeval_C,mul_left_comm y] at e
  exact mul_left_cancel₀ (sub_ne_zero.mpr hx) e

lemma raise (h : short F x y a d) (b z : F) : blocked x y a d b z := by
  obtain ⟨r,s,u,v,e,t⟩ := h
  have l {k : ℕ} {p : F[X]} (w : Low p k) : Low ((X-C b)*p) (k+1) := by
    by_cases hp : p=0
    · intro i _;simp [hp]
    · have := w.deg hp
      apply low_of_deg
      rw [natDegree_mul (X_sub_C_ne_zero b) hp,natDegree_X_sub_C]
      omega
  refine ⟨_,_,⟨l u,l v,?_,?_⟩,?_⟩
  · rw [map_mul,map_mul,e,mul_left_comm]
  · intro p
    exact t ⟨(mul_eq_zero.mp p.1).resolve_left (X_sub_C_ne_zero _),
      (mul_eq_zero.mp p.2).resolve_left (X_sub_C_ne_zero _)⟩
  · simp

lemma same (hx : x≠algebraMap F E b) (hd : (minpoly F x).natDegree=a+d+1)
    (hz : z≠u) (h : blocked x y a d b z) (k : blocked x y a d b u) : short F x y a d := by
  obtain ⟨f,g,h,l⟩ := h
  obtain ⟨f',g',k,m⟩ := k
  have e : minpoly F x ∣ f*g'-f'*g := by
    apply minpoly.dvd
    rw [map_sub,map_mul,map_mul,h.2.2.1,k.2.2.1]
    ring
  have p := from_low (sub_low
    (low_of_deg ((natDegree_mul_le ..).trans_lt (Nat.lt_succ_of_le
      (Nat.add_le_add (degree f h.1) (degree g' k.2.1)))))
    (low_of_deg ((natDegree_mul_le ..).trans_lt (Nat.lt_succ_of_le
      (Nat.add_le_add (degree f' k.1) (degree g h.2.1))))))
    ((degree_eq_natDegree (show minpoly F x≠0 by intro r;simp [r] at hd)).trans (congrArg _ hd)) e
  have r := congrArg (eval b) p
  rw [eval_sub,eval_mul,eval_mul,eval_zero,l,m] at r
  have v : (z-u)*(g.eval b*g'.eval b)=0 := by linear_combination r
  rcases mul_eq_zero.mp ((mul_eq_zero.mp v).resolve_left (sub_ne_zero.mpr hz)) with i|i
  · exact lower hx h (by rw [l,i,mul_zero]) i
  · exact lower hx k (by rw [m,i,mul_zero]) i

lemma residue (hd : (minpoly F x).natDegree=a+d+1) (ht : aeval x T=y+v)
    (h : fits x y (a+1) (d+1) f g) (k : fits x v (a+1) (d+1) f' g') :
    T*g*g'%(minpoly F x)=f*g'+f'*g := by
  have hm : minpoly F x≠0 := by intro r;simp [r] at hd
  refine eq_rem hm ?_ ?_
  · rw [degree_eq_natDegree hm,hd,degree_lt_iff_coeff_zero]
    exact add_low
      (low_of_deg ((natDegree_mul_le ..).trans_lt (Nat.lt_succ_of_le
        (Nat.add_le_add (degree f h.1) (degree g' k.2.1)))))
      (low_of_deg ((natDegree_mul_le ..).trans_lt (Nat.lt_succ_of_le
        (Nat.add_le_add (degree f' k.1) (degree g h.2.1)))))
  · apply minpoly.dvd
    simp only [map_sub,map_add,map_mul,ht,h.2.2.1,k.2.2.1]
    ring

lemma pair (hx : x≠algebraMap F E b) (hd : (minpoly F x).natDegree=a+d+1)
    (ht : aeval x T=y+v) (s : ¬short F x y a d) (t : ¬short F x v a d) :
    blocked x y a d b z ∧ blocked x v a d b z ↔ conflict x y v a d T b z := by
  constructor
  · rintro ⟨⟨f,g,h,l⟩,f',g',k,m⟩
    refine ⟨f,g,f',g',h,k,fun r => s (lower hx h (by rw [l,r,mul_zero]) r),
      fun r => t (lower hx k (by rw [m,r,mul_zero]) r),l,?_⟩
    rw [residue hd ht h k,eval_add,eval_mul,eval_mul,l,m]
    ring
  · rintro ⟨f,g,f',g',h,k,r,_,l,m⟩
    refine ⟨⟨f,g,h,l⟩,f',g',k,?_⟩
    rw [residue hd ht h k,eval_add,eval_mul,eval_mul,l] at m
    apply mul_right_cancel₀ r
    linear_combination m

end LULinear

open Polynomial LULinear in
theorem lu_linear_pair_conflict {F E : Type} [Field F] [Field E] [Algebra F E]
    {x y v : E} {b z u : F} {a d : ℕ} {T : F[X]}
    (hx : x≠algebraMap F E b) (hd : (minpoly F x).natDegree=a+d+1)
    (ht : aeval x T=y+v) (hz : z≠u) :
    ((blocked x y a d b z ∨ blocked x v a d b u) ∧
      (blocked x y a d b u ∨ blocked x v a d b z)) ↔
    short F x y a d ∨ short F x v a d ∨ conflict x y v a d T b z ∨ conflict x y v a d T b u := by
  by_cases s : short F x y a d
  · exact iff_of_true ⟨.inl (raise s _ _),.inl (raise s _ _)⟩ (.inl s)
  by_cases t : short F x v a d
  · exact iff_of_true ⟨.inr (raise t _ _),.inr (raise t _ _)⟩ (.inr (.inl t))
  rw [or_iff_right s,or_iff_right t,←pair hx hd ht s t,←pair hx hd ht s t]
  constructor
  · rintro ⟨h|h,k|k⟩
    · exact (s (same hx hd hz h k)).elim
    · exact .inl ⟨h,k⟩
    · exact .inr ⟨k,h⟩
    · exact (t (same hx hd hz k h)).elim
  · rintro (⟨h,k⟩|⟨h,k⟩)
    · exact ⟨.inl h,.inr k⟩
    · exact ⟨.inr k,.inl h⟩
