import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainMomentStability
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique

/-!
# cradle_two_grid_perturbation

Topic: classical_mechanics   Node: 58b3f28e3374

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

For grids x,y of n+1 points starting at zero with all other points at least one, let u,z and w,t be weights on x and y respectively. Suppose u,w are nonnegative, |u−z|≤e u, |w−t|≤e w for 0≤e≤1/2, and z,w match moments through n. There is a grid X of 2n+1 points drawn from x and y with the same lower bounds and nonnegative weights U,T satisfying |U−T|≤4eU, U₀≥u₀/4, giving the moments through n of u and t respectively. Integration against T−U equals the sum of integration against z−u and t−w for every real function.
-/

namespace CradleJoin
open CradleScale Finset
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 1500000
variable {n : ℕ} {e : ℝ} {x y : Vec n}

def combine (o : ℝ) (x y : Vec n) : Vec (n+n) :=
  Fin.cons o (Fin.append (fun i : Fin n => x i.succ) (fun i : Fin n => y i.succ))

def join (x y : Vec n) : Vec (n+n) := combine (x 0+y 0) x y

theorem eval (x y u v : Vec n) (x0 : x 0=0) (y0 : y 0=0) (f : ℝ → ℝ) :
    (∑ j, join u v j*f (combine 0 x y j)) =
      (∑ j, u j*f (x j))+(∑ j, v j*f (y j)) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_add,Fin.sum_univ_succ (fun j => u j*f (x j)),
    Fin.sum_univ_succ (fun j => v j*f (y j))]
  simp only [join,combine,Fin.cons_succ,Fin.cons_zero,Fin.append_left,Fin.append_right,x0,y0]
  ring

theorem valid
    (h : ∀ i, i≠0 → 1 ≤ x i) (g : ∀ i, i≠0 → 1 ≤ y i)
    (i : Fin (n+n+1)) (ne : i≠0) : 1 ≤ combine 0 x y i := by
  cases i using Fin.cases with
  | zero => contradiction
  | succ i =>
    rw [combine,Fin.cons_succ]
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left];exact h _ (Fin.succ_ne_zero _)
    | right i => rw [Fin.append_right];exact g _ (Fin.succ_ne_zero _)

def close {e : ℝ} (a b : ℝ) : Prop := 0 ≤ a ∧ |a-b| ≤ 4*e*a

theorem plus {a b c d : ℝ} (u : close (e:=e) a b) (v : close (e:=e) c d) :
    close (e:=e) (a+c) (b+d) := by
  refine ⟨add_nonneg u.1 v.1,?_⟩
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp u.2,abs_le.mp v.2]

theorem keep (u v w t : Vec n) (a : ∀ i, close (e:=e) (u i) (w i))
    (b : ∀ i, close (e:=e) (v i) (t i)) (i : Fin (n+n+1)) :
    close (e:=e) (join u v i) (join w t i) := by
  cases i using Fin.cases with
  | zero => simpa only [join,combine,Fin.cons_zero] using plus (a 0) (b 0)
  | succ i =>
    simp only [join,combine,Fin.cons_succ]
    cases i using Fin.addCases with
    | left i => simp only [Fin.append_left];exact a i.succ
    | right i => simp only [Fin.append_right];exact b i.succ

end
end CradleJoin

open CradleJoin Finset
set_option maxHeartbeats 1500000

theorem cradle_two_grid_perturbation {n : ℕ} {x y u z w t : Fin (n+1) → ℝ}
    {e : ℝ} (pe : 0 ≤ e) (se : e ≤ 1/2) (x0 : x 0=0) (y0 : y 0=0)
    (fl : ∀ i, i≠0 → 1 ≤ x i) (gl : ∀ i, i≠0 → 1 ≤ y i)
    (pu : ∀ i, 0 ≤ u i) (pw : ∀ i, 0 ≤ w i)
    (mom : CradleScale.moments n x z y w)
    (a : CradleScale.near e u z) (b : CradleScale.near e w t) :
    ∃ X U T : Fin (n+n+1) → ℝ,
      X 0=0 ∧ (∀ i, i≠0 → 1 ≤ X i) ∧
      (∀ i, (∃ j, X i=x j) ∨ ∃ j, X i=y j) ∧
      u 0/4 ≤ U 0 ∧ (∀ i, 0 ≤ U i) ∧ (∀ i, 0 ≤ T i) ∧ CradleScale.near (4*e) U T ∧
      (∀ f : Polynomial ℝ, f.natDegree ≤ n →
        (∑ j, U j*f.eval (X j))=∑ j, u j*f.eval (x j)) ∧
      (∀ f : Polynomial ℝ, f.natDegree ≤ n →
        (∑ j, T j*f.eval (X j))=∑ j, t j*f.eval (y j)) ∧
      ∀ f : ℝ → ℝ, (∑ j, (T j-U j)*f (X j)) =
        (∑ j, (z j-u j)*f (x j)) + ∑ j, (t j-w j)*f (y j) := by
  let A := fun j => u j-z j/2
  let B := fun j => w j/2
  let C := fun j => z j/2
  let D := fun j => t j-w j/2
  have a' (j) : u j/4 ≤ A j ∧ 0 ≤ C j := by
    unfold A C;constructor <;> linarith only [abs_le.mp (a j),pu j,mul_le_mul_of_nonneg_right se (pu j)]
  have b' (j) : 0 ≤ B j ∧ 0 ≤ D j := by
    unfold B D;constructor <;> linarith only [abs_le.mp (b j),pw j,mul_le_mul_of_nonneg_right se (pw j)]
  have ac (j) : close (e:=e) (A j) (C j) := by
    refine ⟨by linarith only [(a' j).1,pu j],?_⟩
    rw [show A j-C j=u j-z j by unfold A C;ring]
    exact (a j).trans (by linarith only [mul_le_mul_of_nonneg_left (a' j).1 pe])
  have bd (j) : close (e:=e) (B j) (D j) := by
    refine ⟨(b' j).1,?_⟩
    rw [show B j-D j=w j-t j by unfold B D;ring]
    exact (b j).trans (by unfold B;linarith only [mul_nonneg pe (pw j)])
  have ok := keep A B C D ac bd
  refine ⟨combine 0 x y,join A B,join C D,by simp [combine],valid fl gl,?_,
    ?_,fun j => (ok j).1,?_,fun j => (ok j).2,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact .inl ⟨0,by simp [combine,x0]⟩
    | succ i =>
      cases i using Fin.addCases with
      | left i => exact .inl ⟨i.succ,by simp [combine]⟩
      | right i => exact .inr ⟨i.succ,by rw [combine,Fin.cons_succ,Fin.append_right]⟩
  · simp only [join,combine,Fin.cons_zero]
    linarith only [(a' 0).1,(b' 0).1]
  · intro i
    exact (keep (e:=0) C D C D
      (fun j => ⟨(a' j).2,by simp⟩) (fun j => ⟨(b' j).2,by simp⟩) i).1
  · intro f df
    rw [CradleJoin.eval x y A B x0 y0 (fun a => f.eval a)]
    simp only [A,B,sub_mul,div_mul_eq_mul_div,sum_sub_distrib,←sum_div,mom f df]
    ring
  · intro f df
    rw [CradleJoin.eval x y C D x0 y0 (fun a => f.eval a)]
    simp only [C,D,sub_mul,div_mul_eq_mul_div,sum_sub_distrib,←sum_div,mom f df]
    ring
  intro f
  simp only [sub_mul,sum_sub_distrib]
  rw [CradleJoin.eval x y C D x0 y0 f,CradleJoin.eval x y A B x0 y0 f]
  simp only [A,B,C,D,sub_mul,div_mul_eq_mul_div,sum_sub_distrib,←sum_div]
  ring
