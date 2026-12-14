import AFTD.Prelude
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Tcs.G

/-!
# jeffreys_symmetric_seven_cosh_bound

Topic: information   Node: 76a8116b3281

Provenance: helper lemma. AFTD argument for OP-3413, arXiv:2612.13851, Conjecture 1, Theorem 3 and Appendix C. The paper proves strict excess above the critical order and gives a reduction to binary inputs. Auxiliary estimate for the binary upper bound through the critical order.

For 1<s<2 the seven-term hyperbolic cosine sum ErasedBinary.value (ErasedBinary.modes s) t is nonnegative for every real t≥0. The coefficients and frequencies are specified in modes, with coeff s=(s²+3)/(3(s²−1)).
-/

namespace ErasedBinary
noncomputable section
open Real
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

def value : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | (w,b)::l, t => b*cosh (w*t)+value l t

def slope : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | (w,b)::l, t => b*w*sinh (w*t)+slope l t

def op (a : ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | (w,b)::l => (w,(w^2-a^2)*b)::op a l

lemma dvalue (l : List (ℝ × ℝ)) (t : ℝ) : HasDerivAt (value l) (slope l t) t := by
  induction l with
  | nil => change HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 t; exact hasDerivAt_const t (0:ℝ)
  | cons p l ih =>
    rcases p with ⟨w,b⟩
    have g := ((hasDerivAt_cosh (w*t)).comp t ((hasDerivAt_id' t).const_mul w)).const_mul b
    convert g.add ih using 1
    all_goals first | rfl | (simp only [slope]; ring)

lemma dslope (a : ℝ) (l : List (ℝ × ℝ)) (t : ℝ) :
    HasDerivAt (slope l) (a^2*value l t+value (op a l) t) t := by
  induction l with
  | nil =>
    change HasDerivAt (fun _ : ℝ => (0:ℝ)) (a^2*0+0) t
    simpa using (hasDerivAt_const t (0:ℝ))
  | cons p l ih =>
    rcases p with ⟨w,b⟩
    have g := ((hasDerivAt_sinh (w*t)).comp t ((hasDerivAt_id' t).const_mul w)).const_mul (b*w)
    convert g.add ih using 1
    all_goals first | rfl | (simp only [value,op]; ring)

lemma slope_zero (l : List (ℝ × ℝ)) : slope l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih => rcases p with ⟨w,b⟩; simp [slope,ih]

lemma rise {f : ℝ → ℝ} (origin : f 0=0)
    (d : ∀ t : ℝ, 0 ≤ t → ∃ v, HasDerivAt f v t ∧ 0 ≤ v) :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ f t := by
  have h : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro x hx
      exact (d x hx).choose_spec.1.continuousAt.continuousWithinAt
    · intro x hx
      exact (d x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨v,dx,b⟩ := d x (interior_subset hx)
      rwa [dx.deriv]
  intro t ht
  have b := h (show (0:ℝ) ∈ Set.Ici (0:ℝ) from Set.mem_Ici.mpr le_rfl) (show t ∈ Set.Ici (0:ℝ) from ht) ht
  rwa [origin] at b

lemma unop {l : List (ℝ × ℝ)} {a : ℝ} (origin : value l 0=0)
    (key : ∀ t : ℝ, 0 ≤ t → 0 ≤ value (op a l) t) :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ value l t := by
  let f := fun t => exp (-a*t)*(slope l t+a*value l t)
  have hf : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t := by
    apply rise (by simp [f,slope_zero,origin])
    intro t ht
    have g := ((hasDerivAt_id' t).const_mul (-a)).exp
    refine ⟨_,g.mul ((dslope a l t).add ((dvalue l t).const_mul a)),?_⟩
    linarith only [mul_nonneg (exp_pos (-a*t)).le (key t ht)]
  let j := fun t => exp (a*t)*value l t
  have hj : ∀ t : ℝ, 0 ≤ t → 0 ≤ j t := by
    apply rise (by simp [j,origin])
    intro t ht
    have k : 0 ≤ slope l t+a*value l t := nonneg_of_mul_nonneg_right (hf t ht) (exp_pos _)
    refine ⟨_,(((hasDerivAt_id' t).const_mul a).exp.mul (dvalue l t)),?_⟩
    linarith only [mul_nonneg (exp_pos (a*t)).le k]
  intro t ht
  exact nonneg_of_mul_nonneg_right (hj t ht) (exp_pos _)

lemma dominate {s A B C D : ℝ} (hs : 1 < s) (hu : s < 2)
    (b : B ≤ 0) (c : C ≤ 0) (p : 0 ≤ A+B+C) (q : 0 ≤ A+B+C+D)
    (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ A*cosh ((s+3)*t)+B*cosh ((s+1)*t)+C*cosh ((3-s)*t)+D*cosh ((s-1)*t) := by
  have cmp (w : ℝ) (l : 0 ≤ w) (u : w ≤ s+3) : cosh (w*t) ≤ cosh ((s+3)*t) := by
    rw [Real.cosh_le_cosh,abs_of_nonneg (mul_nonneg l ht),
      abs_of_nonneg (mul_nonneg (l.trans u) ht)]
    exact mul_le_mul_of_nonneg_right u ht
  have bm := mul_le_mul_of_nonpos_left (cmp (s+1) (by linarith) (by linarith)) b
  have cm := mul_le_mul_of_nonpos_left (cmp (3-s) (by linarith) (by linarith)) c
  rcases le_total D 0 with d|d
  · have dm := mul_le_mul_of_nonpos_left (cmp (s-1) (by linarith) (by linarith)) d
    linarith only [bm,cm,dm,mul_nonneg q (cosh_pos ((s+3)*t)).le]
  linarith only [bm,cm,mul_nonneg d (cosh_pos ((s-1)*t)).le,mul_nonneg p (cosh_pos ((s+3)*t)).le]

def coeff (s : ℝ) := (s^2+3)/(3*(s^2-1))
def modes (s : ℝ) : List (ℝ × ℝ) :=
  [(s+3,s-1),(2*s,-4*coeff s),(s+1,s+8*coeff s-7),(2,4*(2-coeff s)),
   (3-s,-s-1),(s-1,8*coeff s-7-s),(0,8*(1-coeff s))]

def ca (s : ℝ) := 3*(3-s)*(s-1)*(s+1)^2*(s+3)^2*(s+5)
def cb (s : ℝ) := -((s-3)^2*(s-1)*(s+1)*(s+3)*(3*s+1)*(3*s+5)/3)
def cc (s : ℝ) := -(3*(5-s)*(s-3)^2*(s-1)^2*(s+1)*(s+3))
def ce (s : ℝ) := (s-3)*(s-1)*(s+1)*(s+3)^2*(3*s-5)*(3*s-1)/3

lemma four {s : ℝ} (hs : 1 < s) (hu : s < 2) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ value (op 0 (op 2 (op (2*s) (modes s)))) t := by
  have a : 0 < s-1 := by linarith
  have b : 0 < 3-s := by linarith
  have z : 0 < 5-s := by linarith
  have y : 0 < s := by linarith
  have b1 : cb s ≤ 0 := by unfold cb; exact neg_nonpos.mpr (by positivity)
  have c1 : cc s ≤ 0 := by unfold cc; exact neg_nonpos.mpr (by positivity)
  have p : 0 ≤ ca s + cb s + cc s := by
    have pos : 0 < 9*s^3+153*s^2-49*s+255 := by nlinarith [show 0 < s^3 by positivity]
    rw [show ca s + cb s + cc s =
      (3-s)*(s-1)*(s+1)*(s+3)*(9*s^3+153*s^2-49*s+255)/3 by unfold ca cb cc; ring]
    positivity
  have q : 0 ≤ ca s + cb s + cc s + ce s := by
    rw [show ca s + cb s + cc s + ce s =
      16*(3-s)*(s-1)*(s+1)*(s+3)*(3*s^2+5) by unfold ca cb cc ce; ring]
    positivity
  refine (dominate hs hu b1 c1 p q t ht).trans_eq ?_
  have den : 0 < s^2-1 := by nlinarith
  simp only [modes,value,op,coeff,ca,cb,cc,ce]
  field_simp
  ring

end
end ErasedBinary

theorem jeffreys_symmetric_seven_cosh_bound (s : ℝ) (hs : 1 < s) (hu : s < 2) :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ ErasedBinary.value (ErasedBinary.modes s) t := by
  have den : 0 < s^2-1 := by nlinarith
  apply ErasedBinary.unop (a:=2*s)
  · simp [ErasedBinary.modes,ErasedBinary.value,ErasedBinary.coeff]
    field_simp
    ring
  apply ErasedBinary.unop (a:=2)
  · simp [ErasedBinary.modes,ErasedBinary.value,ErasedBinary.coeff,ErasedBinary.op]
    field_simp
    ring
  apply ErasedBinary.unop (a:=0)
  · simp [ErasedBinary.modes,ErasedBinary.value,ErasedBinary.coeff,ErasedBinary.op]
    field_simp
    ring
  exact ErasedBinary.four hs hu
