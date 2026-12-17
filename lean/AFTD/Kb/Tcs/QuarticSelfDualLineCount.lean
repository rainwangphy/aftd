import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C

/-!
# quartic_self_dual_line_count

Topic: graphs   Node: 41f48018cea9

Provenance: helper lemma. OP-3798, AFTD question from op3440_pinned_tour_parity, with the tree count from arXiv:2304.05299, Theorem 5.17. Character orthogonality identifies the orthogonal code with the original one by counting. Transform the constant function at the root and the individual line indicators elsewhere. Each line is its own annihilator and contributes a factor of two.

Let X embed a binary vector space V of size 2^|I| additively into one binary plane per site in I. Assume the sum of the local determinants is zero on any two words. Fix one of the three lines at every site except the root. Of the words lying on these lines exactly half have zero root projection.
-/

open Finset
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000
namespace Q3798Plane
noncomputable section
open Q3798Fourier
abbrev P := ZMod 2 × ZMod 2
def det (z w : P) : F := z.1*w.2+z.2*w.1
def line (i : Fin 3) : P := if i=0 then (0,1) else if i=1 then (1,0) else (1,1)
def hit (i : Fin 3) (z : P) := det z (line i)=0
instance instHit (i : Fin 3) (z : P) : Decidable (hit i z) := inferInstanceAs (Decidable (det z (line i)=0))

lemma det_add (z x y : P) : det z (x+y)=det z x+det z y := by decide +revert
lemma add_det (x y z : P) : det (x+y) z=det x z+det y z := by decide +revert
lemma det_symm (x y : P) : det x y=det y x := by decide +revert
lemma det_self (x : P) : det x x=0 := by decide +revert
lemma hit_zero (i : Fin 3) : hit i 0 := by decide +revert
lemma hit_sum (i : Fin 3) (x y : P) (a : hit i x) (b : hit i y) : hit i (x+y) := by
  unfold hit at *
  rw [add_det,a,b,zero_add]
lemma hit_parallel (i : Fin 3) (x y : P) (a : hit i x) (b : hit i y) : det x y=0 := by
  exact (by decide : ∀ i, ∀ x y, hit i x → hit i y → det x y=0) i x y a b
lemma hit_count (x : P) : (∑ i : Fin 3, if hit i x then (1:ℕ) else 0) =
    if x=0 then 3 else 1 := by decide +revert
lemma joint (x y : P) : (∑ i : Fin 3, if hit i x ∧ hit i y then (1:ℕ) else 0) =
    if det x y=0 then (if x=0 ∧ y=0 then 3 else 1) else 0 := by decide +revert

def sgn (a b : P) := Q3798Fourier.sign (det a b)

lemma local_zero (x : P) : ∑ z : P, sgn z x = if x=0 then (4:ℤ) else 0 := by
  decide +revert
lemma local_line (x : P) (i : Fin 3) :
    (∑ z : P, sgn z x * (if hit i z then 1 else 0)) = 2*(if hit i x then (1:ℤ) else 0) := by
  decide +revert

variable {V I : Type*} [AddCommGroup V] [Module F V] [Fintype V] [Fintype I] [DecidableEq I]

def form (x y : I → P) := ∑ i, det (x i) (y i)

lemma charprod (x y : I → P) :
    Q3798Fourier.sign (form x y) = ∏ i, sgn (x i) (y i) := by
  have e (s : Finset I) : Q3798Fourier.sign (∑ i ∈ s, det (x i) (y i)) =
      ∏ i ∈ s, sgn (x i) (y i) := by
    induction s using Finset.induction_on with
    | empty => simp [Q3798Fourier.sign]
    | @insert i s hi ih =>
      rw [sum_insert hi,prod_insert hi,←ih]
      exact (by decide : ∀ a b : F, Q3798Fourier.sign (a+b)=
        Q3798Fourier.sign a*Q3798Fourier.sign b) _ _
  exact e _

lemma all_sum (x : I → P) : (∑ z : I → P, Q3798Fourier.sign (form z x)) =
    if x=0 then (4:ℤ)^Fintype.card I else 0 := by
  simp_rw [charprod]
  rw [←Fintype.prod_sum (fun i z => sgn z (x i))]
  simp_rw [local_zero]
  split
  · next e => simp [e]
  next ne =>
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! no
      exact ne (funext no)
    exact prod_eq_zero (mem_univ i) (if_neg hi)

variable (X : V → I → P) (ad : ∀ x y, X (x+y)=X x+X y)
    (inj : Function.Injective X)
    (size : Fintype.card V=2^Fintype.card I)
    (iso : ∀ x y, form (X x) (X y)=0)

include ad in
lemma zero : X 0=0 := by
  have h := ad 0 0
  rw [zero_add,dbl] at h;exact h

include ad inj size iso in
lemma dual (z : I → P) : (∀ y, form z (X y)=0) ↔ z ∈ univ.image X := by
  classical
  let T := univ.filter fun q : I → P => ∀ y, form q (X y)=0
  have sub : univ.image X ⊆ T := by
    intro q h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,iso x⟩
  let N := ∑ q : I → P, ∑ y : V, Q3798Fourier.sign (form q (X y))
  have count1 : N=(T.card:ℤ)*Fintype.card V := by
    have t (q : I → P) : (∑ y, Q3798Fourier.sign (form q (X y))) =
        if ∀ y, form q (X y)=0 then (Fintype.card V:ℤ) else 0 := by
      apply Q3798Fourier.ortho
      intro x y
      simp only [form,ad,Pi.add_apply,det_add,sum_add_distrib]
    unfold N T
    simp_rw [t]
    rw [←sum_filter,sum_const,nsmul_eq_mul]
  have count2 : N=(4:ℤ)^Fintype.card I := by
    unfold N
    rw [sum_comm]
    simp_rw [all_sum]
    rw [sum_eq_single (0:V)]
    · rw [if_pos (zero X ad)]
    · intro i _ ne;exact if_neg fun e => ne (inj (e.trans (zero X ad).symm))
    · simp
  have c : T.card=Fintype.card V := by
    have e : (Fintype.card V:ℤ)*(Fintype.card V:ℤ)=(4:ℤ)^Fintype.card I := by
      rw [size];push_cast;rw [←mul_pow];norm_num
    have p : (T.card:ℤ)=(Fintype.card V:ℤ) :=
      mul_right_cancel₀ (by positivity) (count1.symm.trans (count2.trans e.symm))
    exact_mod_cast p
  have eq : univ.image X=T := eq_of_subset_of_card_le sub
    (by rw [card_image_of_injective _ inj,card_univ,c])
  rw [eq]
  simp [T]

include ad inj size iso in
lemma transform (w : I → P → ℤ) :
    (∑ x, ∏ i, ∑ z : P, sgn z (X x i)*w i z) =
      (Fintype.card V:ℤ)*(∑ x, ∏ i, w i (X x i)) := by
  classical
  have e (x : V) : (∏ i, ∑ z : P, sgn z (X x i)*w i z) =
      ∑ q : I → P, (∏ i, w i (q i))*Q3798Fourier.sign (form q (X x)) := by
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [charprod,prod_mul_distrib,mul_comm]
  simp_rw [e]
  rw [sum_comm]
  have h (q : I → P) : (∑ x, Q3798Fourier.sign (form q (X x))) =
      if q ∈ univ.image X then (Fintype.card V:ℤ) else 0 := by
    have p : (∀ x y, form q (X (x+y))=form q (X x)+form q (X y)) := by
      intro x y;simp only [form,ad,Pi.add_apply,det_add,sum_add_distrib]
    rw [Q3798Fourier.ortho _ p]
    exact if_congr (dual X ad inj size iso q) rfl rfl
  simp_rw [←mul_sum,h,mul_ite,mul_zero]
  rw [←sum_filter]
  have eq : (univ.filter fun z => z ∈ univ.image X)=univ.image X := by ext;simp
  rw [eq,sum_image inj.injOn,←sum_mul,mul_comm]

def off (r : I) (t : I → Fin 3) (x : I → P) := ∀ i, i≠r → hit (t i) (x i)

end
end Q3798Plane
open Q3798Plane

open scoped Classical in
theorem quartic_self_dual_line_count {V I : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [Fintype I] [DecidableEq I]
    (X : V → I → Q3798Plane.P) (ad : ∀ x y, X (x+y)=X x+X y)
    (inj : Function.Injective X)
    (size : Fintype.card V=2^Fintype.card I)
    (iso : ∀ x y, Q3798Plane.form (X x) (X y)=0)
    (r : I) (t : I → Fin 3) :
    (∑ x, if off r t (X x) then (1:ℕ) else 0) =
      2*∑ x, if off r t (X x) ∧ X x r=0 then (1:ℕ) else 0 := by
  classical
  let w (i : I) (z : P) : ℤ := if i=r then 1 else if hit (t i) z then 1 else 0
  have e (x : V) : (∏ i, w i (X x i))=if off r t (X x) then 1 else 0 := by
    split
    · next h =>
      refine prod_eq_one fun i _ => ?_
      by_cases a : i=r
      · simp [w,a]
      simp [w,a,h i a]
    next h =>
      unfold off at h
      push Not at h
      obtain ⟨i,ne,g⟩ := h
      exact prod_eq_zero (mem_univ i) (by simp [w,ne,g])
  have f (x : V) : (∏ i, ∑ z : P, sgn z (X x i)*w i z) =
      (Fintype.card V:ℤ)*2*(if off r t (X x) ∧ X x r=0 then 1 else 0) := by
    let c := fun i => if i=r then (if X x r=0 then (2:ℤ) else 0) else 1
    have q (i) : (∑ z : P, sgn z (X x i)*w i z)=2*(w i (X x i)*c i) := by
      by_cases a : i=r
      · subst i
        simp only [w,c,if_true,mul_one,one_mul,local_zero]
        split <;> norm_num
      simp only [w,c,if_neg a,mul_one,local_line]
    have g : (∏ i, c i)=if X x r=0 then (2:ℤ) else 0 := by
      rw [prod_eq_single r]
      · simp [c]
      · intro i _ hi;simp [c,hi]
      · simp
    simp_rw [q]
    rw [prod_mul_distrib,prod_const,card_univ,prod_mul_distrib,e,g,size]
    push_cast;split_ifs <;> ring <;> tauto
  have h := transform X ad inj size iso w
  simp_rw [e,f] at h
  rw [←mul_sum,mul_assoc] at h
  have k := mul_left_cancel₀ (by positivity : (Fintype.card V:ℤ)≠0) h
  exact_mod_cast k.symm
