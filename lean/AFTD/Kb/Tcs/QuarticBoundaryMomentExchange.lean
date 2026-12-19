import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.F

/-!
# quartic_boundary_moment_exchange

Topic: graphs   Node: 78019f834f9c

Provenance: helper lemma. OP-3798, proposed here in campaign IN-2298. Compare https://www.science.smith.edu/~rhaas/cone/abs/cam-paper.html Theorem 5 on parity for fixed degrees and arXiv:2304.05299 Theorem 5.17 on tree partitions. Write z=x+y for a pair of equal boundary. Count opposite bits by symmetry. Two times the count with both bits one reduces to the diagonal contribution, which vanishes by the dimension bound. Translate by x to read off the compatible kernel. The second term vanishes by a fixed point free translation.

Let V and W be finite vector spaces over the binary field with |V| at least four times |W|. Let A be additive from V to W, B symmetric biadditive on V with values in W and B(x,x)=A(x), and p a binary linear form on V. Let R(x,a,b) count y with A(y)=a and B(x,y)=b. For every r in W, the sum of R(x,r,0) minus R(x,0,r) over x with A(x)=0 and p(x)=1 equals twice the sum of R(x,0,0) over x with A(x)=r and p(x)=1 modulo four.
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3600
namespace Q3798Sums
open Q3798Fourier
open scoped Classical
noncomputable section
abbrev Z := ZMod 4

variable {V W : Type} [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup W] [Module F W] [Fintype W] [DecidableEq W]

lemma even_level (L : V → W) (a : ∀ x y, L (x+y)=L x+L y)
    (h : 2*Fintype.card W ≤ Fintype.card V) (r : W) :
    2*(∑ x, if L x = r then (1:Z) else 0)=0 := by
  by_cases e : ∃ x, L x=r
  · obtain ⟨x,rfl⟩ := e
    rw [←Equiv.sum_comp (Equiv.addRight x)]
    simp only [Equiv.coe_addRight,a,add_eq_right]
    exact Q3798Plane.ker2 L a h
  simp only [not_exists] at e
  simp [e]

omit [AddCommGroup V] [Module F V] in
lemma diag (M : V → V → Prop) [DecidableRel M] (sym : ∀ x y, M x y ↔ M y x) :
    2*(∑ x,∑ y, if M x y then (1:Z) else 0) =
    2*(∑ x, if M x x then (1:Z) else 0) := by
  classical
  have vanish : ∑ p : V × V, (if p.1 ≠ p.2 ∧ M p.1 p.2 then (2:Z) else 0)=0 := by
    apply sum_involution (fun p _ => p.swap)
    · rintro ⟨x,y⟩ _
      simp only [Prod.swap_prod_mk]
      simp only [sym y x,ne_comm (a:=y) (b:=x)]
      split <;> decide
    · rintro ⟨x,y⟩ _ h e
      simp at e
      simp [e.1] at h
    · intros;exact Prod.swap_swap _
    · intros;exact mem_univ _
  rw [Fintype.sum_prod_type] at vanish
  rw [mul_sum,mul_sum,←sub_eq_zero,←sum_sub_distrib]
  refine Eq.trans ?_ vanish
  refine sum_congr rfl fun x _ => ?_
  have point : (∑ y, if x=y then 2*(if M x y then (1:Z) else 0) else 0) =
      2*(if M x x then (1:Z) else 0) := by simp
  rw [mul_sum,←point,←sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : x=y <;> simp [h]

omit [AddCommGroup V] [Module F V] in
lemma cross (M : V → V → Prop) [DecidableRel M] (sym : ∀ x y, M x y ↔ M y x) (p : V → F)
    (d : 2*(∑ x, if M x x ∧ p x=1 then (1:Z) else 0)=0) :
    (∑ x,∑ y, if M x y ∧ p x+p y=1 then (1:Z) else 0) =
    2*(∑ x, if p x=1 then ∑ y, if M x y then (1:Z) else 0 else 0) := by
  let N (x y : V) := M x y ∧ p x=1 ∧ p y=1
  letI : DecidableRel N := fun x y => instDecidableAnd
  have t := diag N (by intro x y;unfold N;rw [sym x y,and_comm (a:=p x=1)])
  simp only [N,and_self] at t
  rw [d] at t
  have e : (∑ x,∑ y, if M x y ∧ p y=1 then (1:Z) else 0) =
      ∑ x,∑ y, if M x y ∧ p x=1 then (1:Z) else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [sym y x]
  have f (x y : V) :
      (if M x y ∧ p x+p y=1 then (1:Z) else 0) =
      (if M x y ∧ p x=1 then (1:Z) else 0) +
      (if M x y ∧ p y=1 then (1:Z) else 0) -
      2*(if M x y ∧ p x=1 ∧ p y=1 then (1:Z) else 0) := by
    by_cases h : M x y
    · simp only [h,true_and]
      exact (by decide : ∀ a b:F, (if a+b=1 then (1:Z) else 0) =
        (if a=1 then (1:Z) else 0) + (if b=1 then (1:Z) else 0) -
        2*(if a=1 ∧ b=1 then (1:Z) else 0)) _ _
    simp [h]
  simp_rw [f,sum_sub_distrib,sum_add_distrib,←mul_sum]
  rw [e,t,sub_zero,two_mul]
  congr 1
  all_goals
    refine sum_congr rfl fun x _ => ?_
    by_cases k : p x=1 <;> simp [k]

variable (A : V → W) (B : V → V → W) (p : V → F)
def row (x : V) (a b : W) :=
  ∑ y, if A y=a ∧ B x y=b then (1:Z) else 0

lemma shift (a t : W)
    (ha : ∀ x y, A (x+y)=A x+A y) (hp : ∀ x y, p (x+y)=p x+p y)
    (sym : ∀ x y, B x y=B y x) (bi : ∀ x y z, B x (y+z)=B x y+B x z)
    (self : ∀ x, B x x=A x)
    (size : 2*Fintype.card (W × F) ≤ Fintype.card V) :
    (∑ z, if A z=0 ∧ p z=1 then row A B z a (t+a) else 0) =
    2*(∑ x, if A x=a ∧ p x=1 then row A B x 0 (t+a) else 0) := by
  let M (x y : V) := A x=a ∧ A y=a ∧ B x y=t
  letI : DecidableRel M := fun x y => instDecidableAnd
  have d : 2*(∑ x, if M x x ∧ p x=1 then (1:Z) else 0)=0 := by
    by_cases e : a=t
    · subst t
      simpa [M,self] using even_level (fun x => (A x,p x))
        (by intro x y;rw [ha,hp];rfl) size (a,1)
    have w (x) : ¬ M x x := by simp only [M,self];grind
    simp [w]
  have eq := cross M (by intro x y;unfold M;rw [sym x y];tauto) p d
  refine Eq.trans ?_ (eq.trans ?_)
  · conv_rhs => rw [sum_comm]
    unfold row
    have unfoldIf (z : V) :
        (if A z=0 ∧ p z=1 then ∑ y, if A y=a ∧ B z y=t+a then (1:Z) else 0 else 0) =
        ∑ y, if A z=0 ∧ p z=1 then if A y=a ∧ B z y=t+a then (1:Z) else 0 else 0 := by
      by_cases k : A z=0 ∧ p z=1 <;> simp only [k,true_and,ite_true,ite_false,sum_const_zero]
    simp_rw [unfoldIf]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    conv_rhs => rw [←Equiv.sum_comp (Equiv.addRight y)]
    refine sum_congr rfl fun z _ => ?_
    simp only [Equiv.coe_addRight,M,ha,hp,sym (z+y) y,bi,self,add_assoc,dbl,add_zero]
    by_cases h : A y=a
    · simp only [h,sym y z]
      have sub : B z y + a=t ↔ B z y=t+a := by
        rw [←eq_sub_iff_add_eq,sub_eq_add_neg,show -a=a by exact neg_eq_of_add_eq_zero_left (dbl a)]
      simp only [sub,add_eq_right]
      split_ifs <;> first | rfl | tauto
    simp [h]
  · congr 1
    refine sum_congr rfl fun x _ => ?_
    by_cases h : p x=1 ∧ A x=a
    · have hx := h.2
      rw [if_pos h.1,if_pos ⟨hx,h.1⟩]
      unfold row
      conv_lhs => rw [←Equiv.sum_comp (Equiv.addRight x)]
      refine sum_congr rfl fun y _ => ?_
      have sub : B x y + a=t ↔ B x y=t+a := by
        rw [←eq_sub_iff_add_eq,sub_eq_add_neg,show -a=a by exact neg_eq_of_add_eq_zero_left (dbl a)]
      simp [M,ha,bi,self,hx,sub]
    by_cases k : p x=1
    · have l : A x≠a := fun l => h ⟨k,l⟩
      simp [M,l]
    simp [k]

end
end Q3798Sums

open Q3798Fourier Q3798Sums in
open scoped Classical in
theorem quartic_boundary_moment_exchange {V W : Type}
    [AddCommGroup V] [Module F V] [Fintype V] [AddCommGroup W] [Module F W]
    [Fintype W] [DecidableEq W] (A : V → W) (B : V → V → W) (p : V → F) (r : W)
    (ha : ∀ x y, A (x+y)=A x+A y) (hp : ∀ x y, p (x+y)=p x+p y)
    (sym : ∀ x y, B x y=B y x) (bi : ∀ x y z, B x (y+z)=B x y+B x z)
    (self : ∀ x, B x x=A x)
    (size : 2*Fintype.card (W × F) ≤ Fintype.card V) :
    (∑ x, if A x=0 ∧ p x=1 then row A B x r 0 - row A B x 0 r else 0) =
    2*(∑ x, if A x=r ∧ p x=1 then row A B x 0 0 else 0) := by
  have c := shift A B p r r ha hp sym bi self size
  have d := shift A B p 0 r ha hp sym bi self size
  rw [dbl] at c
  rw [add_zero] at d
  have e : 2*(∑ x, if A x=0 ∧ p x=1 then row A B x 0 r else 0) = 0 := by
    rw [mul_sum]
    refine sum_eq_zero fun x _ => ?_
    by_cases h : A x=0 ∧ p x=1
    · have nz : x ≠ 0 := by
        intro hz
        have u := hp x x
        rw [h.2,dbl,←hz,h.2] at u
        exact absurd u (by decide)
      rw [if_pos h,row,mul_sum]
      apply sum_involution (fun y _ => y+x)
      · intro y _
        rw [ha,bi,self,h.1,add_zero,add_zero]
        split <;> decide
      · intro y _ _ k;exact nz (add_left_cancel (k.trans (add_zero _).symm))
      · intros;exact mem_univ _
      · intros;rw [add_assoc,dbl,add_zero]
    simp [h]
  rw [e] at d
  rw [←c,←sub_zero (∑ x, if A x=0 ∧ p x=1 then row A B x r 0 else 0)]
  conv_rhs => rhs;rw [←d]
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : A x=0 ∧ p x=1 <;> simp only [h,true_and,ite_true,ite_false,sub_zero]
