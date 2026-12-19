import AFTD.Prelude
import AFTD.Kb.Tcs.SchurToroidalTwoCoordinateTest
import AFTD.Kb.Tcs.C

/-!
# schur_toroidal_octagon_tests

Topic: quantum   Node: 630c0dce81e0

Provenance: helper lemma. Helper for OP-3980, proposed here. Compare arXiv:2003.14405, §5 on toroidal correlation matrices.

There is an eight-test polygon with finitely many feasible unit phases. For every two tests at least three distinct feasible phases satisfy both inequalities strictly.
-/

open scoped ComplexConjugate
open SC2303
set_option maxHeartbeats 1800000

namespace SC2303
noncomputable section

def chord (t y : ℂ) := ‖y‖ = 1 ∧ ‖y+t‖ = 1

theorem diameter {t y : ℂ} (hy : chord t y) : ‖t‖ ≤ 2 := by
  have h := norm_sub_le (y+t) y
  rw [add_sub_cancel_left,hy.1,hy.2] at h
  norm_num at h
  exact h

theorem chord_law {t y : ℂ} (h : chord t y) :
    y * conj t + conj y * t + t * conj t = 0 := by
  have hy := (phase _).mp h.1
  have hu := (phase _).mp h.2
  rw [map_add] at hu
  linear_combination hu - hy

theorem chord_finite {t : ℂ} (ht : t ≠ 0) : {y | chord t y}.Finite := by
  by_cases ex : ∃ y, chord t y
  · obtain ⟨y,hy⟩ := ex
    apply ((Set.finite_singleton (-t-y)).insert y).subset
    intro x hx
    have poly (a : ℂ) (ha : chord t a) :
        a^2*conj t + a*t*conj t + t = 0 := by
      linear_combination a * chord_law ha - t * (phase a |>.mp ha.1)
    have eq : (x-y)*(x-(-t-y))*conj t = 0 := by
      linear_combination poly x hx - poly y hy
    have ne : conj t ≠ 0 := by simpa using ht
    exact (show x = y ∨ x = -t-y by
      simpa only [mul_eq_zero,sub_eq_zero] using (mul_eq_zero.mp eq).resolve_right ne)
  · exact Set.finite_empty.subset fun x hx => False.elim (ex ⟨x,hx⟩)

theorem chord_points (t : ℂ) (ht : t ≠ 0) (h : ‖t‖ ≤ 2) :
    ∃ y v, chord t y ∧ chord t v ∧ (‖t‖ < 2 → y ≠ v) := by
  let a : ℝ := 1/‖t‖^2 - 1/4
  have hp : 0 < ‖t‖ := norm_pos_iff.mpr ht
  have ha : 0 ≤ a := sub_nonneg.mpr (by rw [le_div_iff₀ (by positivity)]; nlinarith)
  let w : ℂ := (Real.sqrt a:ℂ)
  have wc : conj w = w := Complex.conj_ofReal _
  have prod : t*conj t*((1:ℂ)/4 + w^2) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    have eq : ‖t‖^2*(1/4+(Real.sqrt a)^2) = 1 := by
      rw [Real.sq_sqrt ha]
      unfold a
      field_simp
      <;> ring
    simpa only [w,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat] using congrArg Complex.ofReal eq
  let Y (b : ℂ) := t * (-(1:ℂ)/2+Complex.I*b)
  have sol (b : ℂ) (hb : conj b = b) (hs : b^2 = w^2) : chord t (Y b) := by
    have p : t*conj t*((1:ℂ)/4+b^2) = 1 := by rw [hs,prod]
    unfold chord Y
    simp only [phase,map_mul,map_add,map_div₀,map_neg,map_one,map_ofNat,Complex.conj_I,hb]
    constructor <;> linear_combination p - t * conj t * b^2 * Complex.I_mul_I
  refine ⟨Y w,Y (-w),sol w wc rfl,sol (-w) (by rw [map_neg,wc]) (neg_sq _),?_⟩
  intro hl e
  have ap : 0 < a := sub_pos.mpr (by rw [lt_div_iff₀ (by positivity)]; nlinarith)
  have nz : w ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ap).ne'
  have h1 : t*Complex.I*w = 0 := by unfold Y at e; linear_combination e/2
  exact mul_ne_zero (mul_ne_zero ht Complex.I_ne_zero) nz h1

theorem difference {s : ℝ} (sp : 0 < s) {t y v : ℂ}
    (h : chord ((s:ℂ)*t) y) (g : chord ((s:ℂ)*t) v) :
    (y-v) * conj t + (conj y - conj v)*t = 0 := by
  have f := chord_law h
  have u := chord_law g
  rw [map_mul,Complex.conj_ofReal] at f u
  apply (mul_eq_zero.mp (show (s:ℂ)*((y-v) * conj t + (conj y-conj v)*t) = 0 by
    linear_combination f-u)).resolve_left (Complex.ofReal_ne_zero.mpr sp.ne')

theorem eliminate {s : ℝ} (sp : 0 < s) {t y v : ℂ}
    (h : chord ((s:ℂ)*t) y) (g : chord ((s:ℂ)*t) v) (ne : y ≠ v)
    {A B : ℂ} (e : A*(y-v)+B*(conj y-conj v) = 0) : A*t-B*conj t = 0 := by
  apply (mul_eq_zero.mp (show (y-v)*(A*t-B*conj t) = 0 by
    linear_combination t*e - B*difference sp h g)).resolve_left (sub_ne_zero.mpr ne)

def Free3 (S : Set ℂ) := ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ x ≠ z ∧ y ≠ z

theorem three_separate {S : Set ℂ} (h : Free3 S) (un : ∀ z ∈ S, ‖z‖ = 1)
    (A B C : ℂ) (eq : ∀ z ∈ S, A + B*z + C*conj z = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := h
  have quad (a) (ha : a ∈ S) : C+A*a+B*a^2 = 0 := by
    linear_combination a*eq a ha - C*(phase _ |>.mp (un a ha))
  have line (a) (ha : a ∈ S) (n : x ≠ a) : A+B*(x+a) = 0 := by
    apply (mul_eq_zero.mp (show (x-a)*(A+B*(x+a)) = 0 by
      linear_combination quad x hx - quad a ha)).resolve_left (sub_ne_zero.mpr n)
  have b : B = 0 := (mul_eq_zero.mp (show B*(y-z)=0 by
    linear_combination line y hy xy - line z hz xz)).resolve_right (sub_ne_zero.mpr yz)
  have a : A = 0 := by simpa [b] using line y hy xy
  exact ⟨a,b,by simpa [a,b] using quad x hx⟩

end
end SC2303

open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 2300000
namespace SC2303
noncomputable section

structure Polygon (I : Type) where
  c : I → ℂ
  s : I → ℝ
  pos : ∀ i, 0 < s i
  large : ∀ i, 1 < ‖c i‖
  inj : Function.Injective c
  fin : {z : ℂ | ‖z‖ = 1 ∧ ∀ i, ‖(s i : ℂ)*(z+c i)‖ ≤ 2}.Finite
  room : ∀ i j, Free3 {z : ℂ | (‖z‖ = 1 ∧ ∀ k, ‖(s k : ℂ)*(z+c k)‖ ≤ 2) ∧
      ‖(s i : ℂ)*(z+c i)‖ < 2 ∧ ‖(s j : ℂ)*(z+c j)‖ < 2}

namespace Polygon
variable {I : Type} (P : Polygon I)

def shift (z : ℂ) (i : I) := (P.s i : ℂ)*(z+P.c i)
def corners := {z : ℂ | ‖z‖ = 1 ∧ ∀ i, ‖P.shift z i‖ ≤ 2}
def interior (i j : I) := {z ∈ P.corners | ‖P.shift z i‖ < 2 ∧ ‖P.shift z j‖ < 2}
def sol (z : ℂ) (y : I → ℂ) := ∀ i, chord (P.shift z i) (y i)

theorem nz (z : ℂ) (hz : ‖z‖ = 1) (i) : P.shift z i ≠ 0 := by
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (P.pos i).ne') ?_
  intro h
  have ne := eq_neg_of_add_eq_zero_left h
  rw [ne,norm_neg] at hz
  exact (P.large i).ne hz.symm

theorem many (z : ℂ) (hz : z ∈ P.corners) :
    ∃ y v : I → ℂ, P.sol z y ∧ P.sol z v ∧ ∀ i, ‖P.shift z i‖ < 2 → y i ≠ v i := by
  choose y v h using fun i => chord_points (P.shift z i) (P.nz z hz.1 i) (hz.2 i)
  exact ⟨y,v,fun i => (h i).1,fun i => (h i).2.1,fun i => (h i).2.2⟩

theorem vary (z : ℂ) (hz : z ∈ P.corners) (i : I) (hi : ‖P.shift z i‖ < 2)
    (y : I → ℂ) (hy : P.sol z y) :
    ∃ v : I → ℂ, P.sol z v ∧ y i ≠ v i ∧ ∀ j, j ≠ i → y j = v j := by
  classical
  obtain ⟨u,w,hu,hw,d⟩ := P.many z hz
  obtain ⟨x,hx,n⟩ : ∃ x, chord (P.shift z i) x ∧ y i ≠ x := by
    by_cases e : y i = u i
    · exact ⟨w i,hw i,e ▸ d i hi⟩
    · exact ⟨u i,hu i,e⟩
  refine ⟨Function.update y i x,?_,by simpa,fun j hj => (Function.update_of_ne hj _ _).symm⟩
  intro j
  by_cases e : j = i
  · subst j; rw [Function.update_self]; exact hx
  · rw [Function.update_of_ne e]; exact hy j

theorem three (i j : I) (A B C : ℂ)
    (h : ∀ z ∈ P.interior i j, A+B*z+C*conj z = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 :=
  three_separate (P.room i j) (fun z hz => hz.1.1) A B C h

theorem nonunit (i : I) : 1 - P.c i * conj (P.c i) ≠ 0 := by
  intro h
  exact (P.large i).ne' ((phase _).mpr (sub_eq_zero.mp h).symm)

theorem cross (i j : I) (ne : i ≠ j) (p q : ℂ)
    (h : ∀ z ∈ P.interior i j,
      p*(z+P.c i)*conj (z+P.c j)+q*(z+P.c j)*conj (z+P.c i) = 0) : p = 0 := by
  obtain ⟨a,b,d⟩ := P.three i j
    (p*(1+P.c i*conj (P.c j))+q*(1+P.c j*conj (P.c i)))
    (p*conj (P.c j)+q*conj (P.c i)) (p*P.c i+q*P.c j) (by
      intro z hz
      have e := h z hz
      rw [map_add,map_add] at e
      linear_combination e - (p+q)*(phase z |>.mp hz.1.1))
  have cn : conj (P.c i) ≠ conj (P.c j) := fun e => ne (P.inj ((starRingEnd ℂ).injective e))
  have f : p * ((conj (P.c i)-conj (P.c j)) * (1-P.c i*conj (P.c i))) = 0 := by
    linear_combination conj (P.c i)*a - b - (conj (P.c i))^2*d
  exact (mul_eq_zero.mp f).resolve_right (mul_ne_zero (sub_ne_zero.mpr cn) (P.nonunit i))

theorem single (i : I) (p q r : ℂ)
    (h : ∀ z ∈ P.interior i i, (p+r*conj z)*(z+P.c i)-q*conj (z+P.c i) = 0) :
    p = 0 ∧ q = 0 ∧ r = 0 := by
  obtain ⟨a,b,d⟩ := P.three i i (p*P.c i+r-q*conj (P.c i)) p (r*P.c i-q) (by
    intro z hz
    have e := h z hz
    rw [map_add] at e
    linear_combination e - r*(phase z |>.mp hz.1.1))
  have re : r = 0 := by
    apply (mul_eq_zero.mp (show r*(1-P.c i*conj (P.c i)) = 0 by
      linear_combination a - P.c i*b - conj (P.c i)*d)).resolve_right (P.nonunit i)
  exact ⟨b,by simpa [re] using d,re⟩

end Polygon
end
end SC2303

open scoped ComplexConjugate
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

namespace SC2303.Oct
noncomputable section

abbrev Idx := Fin 8
def a : Idx → ℤ := ![2,-2,0,0,2,2,-2,-2]
def b : Idx → ℤ := ![0,0,2,-2,2,-2,2,-2]
def D : Idx → ℤ := ![41,41,41,41,73,73,73,73]
def x : Idx → ℤ := ![3,4,-3,-4,3,4,-3,-4]
def y : Idx → ℤ := ![4,3,4,3,-4,-3,-4,-3]
def N (l i : Idx) := (x l + 5*a i)^2 + (y l + 5*b i)^2

theorem axes : ∀ i, 0 < D i ∧ 1 < (a i)^2+(b i)^2 := by decide +kernel
theorem distinct : ∀ i j, a i = a j → b i = b j → i = j := by decide +kernel
theorem corners : ∀ l, x l^2 + y l^2 = 25 ∧ ∀ i, N l i ≤ 5 * D i := by decide +kernel
theorem diff : ∀ i j, x i = x j → y i = y j → i = j := by decide +kernel

def slack (i j l : Idx) := N l i < 5*D i ∧ N l j < 5*D j
instance (i j l) : Decidable (slack i j l) := by unfold slack; infer_instance
theorem enough : ∀ i j, ∃ l m n, slack i j l ∧ slack i j m ∧ slack i j n ∧
    l ≠ m ∧ l ≠ n ∧ m ≠ n := by decide +kernel

def c (i : Idx) : ℂ := ⟨a i,b i⟩
def z (i : Idx) : ℂ := ⟨(x i:ℝ)/5,(y i:ℝ)/5⟩
def s (i : Idx) := 2 / Real.sqrt ((D i:ℝ)/5)
theorem dp (i : Idx) : 0 < (D i:ℝ) := by exact_mod_cast (axes i).1
theorem sp (i : Idx) : 0 < s i := by have := dp i; unfold s; positivity

theorem mag (v : ℂ) : ‖v‖^2 = v.re^2 + v.im^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]; ring

theorem large (i : Idx) : 1 < ‖c i‖ := by
  have h : (1:ℝ) < (a i:ℝ)^2 + (b i:ℝ)^2 := by exact_mod_cast (axes i).2
  have m := mag (c i)
  change ‖c i‖^2 = (a i:ℝ)^2+(b i:ℝ)^2 at m
  nlinarith [norm_nonneg (c i)]

theorem ci : Function.Injective c := by
  intro i j e
  apply distinct i j
  · exact_mod_cast (show (a i:ℝ)=(a j:ℝ) from congrArg Complex.re e)
  · exact_mod_cast (show (b i:ℝ)=(b j:ℝ) from congrArg Complex.im e)

theorem zi : Function.Injective z := by
  intro i j e
  apply diff i j
  · have h : (x i:ℝ)/5=(x j:ℝ)/5 := congrArg Complex.re e
    exact_mod_cast (div_left_inj' (by norm_num : (5:ℝ) ≠ 0)).mp h
  · have h : (y i:ℝ)/5=(y j:ℝ)/5 := congrArg Complex.im e
    exact_mod_cast (div_left_inj' (by norm_num : (5:ℝ) ≠ 0)).mp h

theorem nz (l : Idx) : ‖z l‖ = 1 := by
  have h : (x l:ℝ)^2+(y l:ℝ)^2=25 := by exact_mod_cast (corners l).1
  have m := mag (z l)
  change ‖z l‖^2 = ((x l:ℝ)/5)^2+((y l:ℝ)/5)^2 at m
  nlinarith [norm_nonneg (z l)]

theorem crit (v : ℂ) (i : Idx) :
    (‖(s i:ℂ)*(v+c i)‖ ≤ 2 ↔ 5*((v.re+(a i:ℝ))^2+(v.im+(b i:ℝ))^2) ≤ (D i:ℝ)) ∧
    (‖(s i:ℂ)*(v+c i)‖ < 2 ↔ 5*((v.re+(a i:ℝ))^2+(v.im+(b i:ℝ))^2) < (D i:ℝ)) := by
  have p := dp i
  have r := Real.sq_sqrt (by positivity : 0 ≤ (D i:ℝ)/5)
  have t := Real.sqrt_nonneg ((D i:ℝ)/5)
  have m := mag (v+c i)
  change ‖v+c i‖^2 = (v.re+(a i:ℝ))^2+(v.im+(b i:ℝ))^2 at m
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sp i)]
  unfold s
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),div_lt_iff₀ (by positivity),← m]
  have h := norm_nonneg (v+c i)
  constructor <;> constructor <;> intro h1 <;> nlinarith

theorem ok (l i : Idx) : ‖(s i:ℂ)*(z l+c i)‖ ≤ 2 := by
  apply (crit _ _).1.mpr
  have h : ((x l:ℝ)+5*a i)^2 + ((y l:ℝ)+5*b i)^2 ≤ 5 * D i := by
    exact_mod_cast (show (x l+5*a i)^2+(y l+5*b i)^2 ≤ 5*D i from (corners l).2 i)
  dsimp only [z]
  linarith only [h]

theorem margin (l i : Idx) (he : N l i < 5*D i) : ‖(s i:ℂ)*(z l+c i)‖ < 2 := by
  apply (crit _ _).2.mpr
  have h : ((x l:ℝ)+5*a i)^2 + ((y l:ℝ)+5*b i)^2 < 5 * D i := by
    unfold N at he; exact_mod_cast he
  dsimp only [z]
  linarith only [h]

theorem coord {u v : ℝ} (eq : u^2+v^2=1) (hu : |u| ≤ 4/5) (hv : |v| ≤ 4/5)
    (h : |u|+|v| ≤ 7/5) : u ∈ ({3/5,-3/5,4/5,-4/5} : Set ℝ) := by
  have su : 0 ≤ 16/25-u^2 := by nlinarith [sq_abs u,abs_nonneg u]
  have sv : 0 ≤ 16/25-v^2 := by nlinarith [sq_abs v,abs_nonneg v]
  have prod : |u| * |v| ≤ 12/25 := by nlinarith [sq_abs u,sq_abs v,abs_nonneg u,abs_nonneg v]
  have up : u^2*v^2 ≤ 144/625 := by
    rw [← sq_abs u,← sq_abs v,← mul_pow]
    nlinarith [mul_nonneg (abs_nonneg u) (abs_nonneg v)]
  have e : (16/25-u^2)*(16/25-v^2) = 0 := by nlinarith [mul_nonneg su sv]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  rcases mul_eq_zero.mp e with p|p
  · right; right
    have z : (u-4/5)*(u- -4/5)=0 := by nlinarith
    simpa only [mul_eq_zero,sub_eq_zero] using z
  · have z : (u-3/5)*(u- -3/5)=0 := by nlinarith
    rcases mul_eq_zero.mp z with he|he
    · exact Or.inl (sub_eq_zero.mp he)
    · exact Or.inr (Or.inl (sub_eq_zero.mp he))

theorem finite : {v : ℂ | ‖v‖ = 1 ∧ ∀ i, ‖(s i:ℂ)*(v+c i)‖ ≤ 2}.Finite := by
  let T : Set ℝ := {3/5,-3/5,4/5,-4/5}
  have ht : T.Finite := by simp [T]
  apply ((ht.prod ht).image fun p => (⟨p.1,p.2⟩ : ℂ)).subset
  rintro v ⟨n,h⟩
  have q : v.re^2+v.im^2 = 1 := by rw [← mag,n,one_pow]
  have bnd (i) := (crit v i).1.mp (h i)
  have l0 := bnd 0
  have l1 := bnd 1
  have l2 := bnd 2
  have l3 := bnd 3
  have l4 := bnd 4
  have l5 := bnd 5
  have l6 := bnd 6
  have l7 := bnd 7
  change 5*((v.re+((2:ℤ):ℝ))^2+(v.im+((0:ℤ):ℝ))^2) ≤ ((41:ℤ):ℝ) at l0
  change 5*((v.re+((-2:ℤ):ℝ))^2+(v.im+((0:ℤ):ℝ))^2) ≤ ((41:ℤ):ℝ) at l1
  change 5*((v.re+((0:ℤ):ℝ))^2+(v.im+((2:ℤ):ℝ))^2) ≤ ((41:ℤ):ℝ) at l2
  change 5*((v.re+((0:ℤ):ℝ))^2+(v.im+((-2:ℤ):ℝ))^2) ≤ ((41:ℤ):ℝ) at l3
  change 5*((v.re+((2:ℤ):ℝ))^2+(v.im+((2:ℤ):ℝ))^2) ≤ ((73:ℤ):ℝ) at l4
  change 5*((v.re+((2:ℤ):ℝ))^2+(v.im+((-2:ℤ):ℝ))^2) ≤ ((73:ℤ):ℝ) at l5
  change 5*((v.re+((-2:ℤ):ℝ))^2+(v.im+((2:ℤ):ℝ))^2) ≤ ((73:ℤ):ℝ) at l6
  change 5*((v.re+((-2:ℤ):ℝ))^2+(v.im+((-2:ℤ):ℝ))^2) ≤ ((73:ℤ):ℝ) at l7
  norm_num at l0 l1 l2 l3 l4 l5 l6 l7
  have u : |v.re| ≤ 4/5 := abs_le.mpr (by constructor <;> linarith only [l0,l1,q])
  have w : |v.im| ≤ 4/5 := abs_le.mpr (by constructor <;> linarith only [l2,l3,q])
  have t : |v.re|+|v.im| ≤ 7/5 := by
    simp only [abs_eq_max_neg,max_def]
    split_ifs <;> linarith only [l4,l5,l6,l7,q]
  exact ⟨(v.re,v.im),⟨coord q u w t,coord (by linarith) w u (by linarith)⟩,rfl⟩

def poly : Polygon Idx where
  c := c
  s := s
  pos := sp
  large := large
  inj := ci
  fin := finite
  room := by
    intro i j
    obtain ⟨l,m,n,p,q,r,lm,ln,mn⟩ := enough i j
    exact ⟨z l,⟨⟨nz l,ok l⟩,margin _ _ p.1,margin _ _ p.2⟩,
      z m,⟨⟨nz m,ok m⟩,margin _ _ q.1,margin _ _ q.2⟩,
      z n,⟨⟨nz n,ok n⟩,margin _ _ r.1,margin _ _ r.2⟩,
      zi.ne lm,zi.ne ln,zi.ne mn⟩
end
end SC2303.Oct

theorem schur_toroidal_octagon_tests : Nonempty (SC2303.Polygon (Fin 8)) := by
  exact ⟨SC2303.Oct.poly⟩
