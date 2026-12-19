import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLossStrictNearDiagonal

/-!
# qubit_spherical_polarization

Topic: quantum   Node: 55e2abf490c0

Provenance: helper lemma. OP-3544 and arXiv:2612.14414 equation (3). The arXiv:2002.05010 identity for the four-sphere in Section 3.2, (76)–(78), gives a flat family on four levels. Experiments 67164 and 67180 suggest asking for a sharp lower bound on the commutator energy of general such families.

Let A be a list of m complex r by r matrices and c real. If for every complex column x the sum of the squares of xᴴ Aᵢ x equals c times the square of xᴴ x, then for all indices i,j,k,l the sum of products of entries at i,j and k,l plus the sum for i,l and k,j equals c times the sum of the products of the respective diagonal indicators. The squares are complex algebraic squares.
-/

namespace QUniform
open Matrix Finset Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
variable {m r : ℕ}
abbrev Vec (r : ℕ) := Matrix (Fin r) Unit ℂ
abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ
abbrev Fam (r m : ℕ) := Fin m → Mat r
def f (B : Mat r) (x y : Vec r) := (xᴴ*B*y) () ()
def flat (A : Fam r m) (c : ℝ) : Prop :=
  ∀ x : Vec r, ∑ a, f (A a) x x ^ 2 = (c:ℂ) * f 1 x x ^ 2

def branch (B : Mat r) (x y : Vec r) (t : ℂ) :=
  f B (x+t • y) (x+t • y)^2 + f B (x+(-t) • y) (x+(-t) • y)^2 -
    2*f B x x^2 - 2*(t*conj t)^2*f B y y^2

lemma branch_sum (A : Fam r m) {c : ℝ} (h : flat A c) (x y : Vec r) (t : ℂ) :
    ∑ a, branch (A a) x y t = (c:ℂ) * branch 1 x y t := by
  unfold flat at h
  simp only [branch,sum_sub_distrib,sum_add_distrib,← mul_sum,h]
  ring

lemma branch_expand (B : Mat r) (x y : Vec r) (t : ℂ) :
    branch B x y t =
      2*t^2*f B x y^2+2*(conj t)^2*f B y x^2+
      4*(t*conj t)*(f B x x*f B y y + f B x y*f B y x) := by
  simp only [branch,f,conjTranspose_add,conjTranspose_smul,Complex.star_def,map_neg,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,
    Matrix.add_apply]
  ring

lemma isolate (B : Mat r) (x y : Vec r) :
    8*f B x y^2 = branch B x y 1 - branch B x y I -
      I*(branch B x y (1+I) - branch B x y 1 - branch B x y I) := by
  simp only [branch_expand,map_add,map_one,conj_I]
  ring_nf
  <;> norm_num [Complex.I_sq,show I^3 = -I by rw [pow_succ,I_sq]; ring]
  <;> ring

lemma flat2 (A : Fam r m) {c : ℝ} (h : flat A c) (x y : Vec r) :
    ∑ a, f (A a) x y ^ 2 = (c:ℂ)* f 1 x y ^ 2 := by
  apply mul_left_cancel₀ (show (8:ℂ) ≠ 0 by norm_num)
  rw [mul_sum,mul_left_comm (8:ℂ) (c:ℂ)]
  simp only [isolate,sum_sub_distrib,← mul_sum,branch_sum A h]
  ring

lemma flat3 (A : Fam r m) {c : ℝ} (h : flat A c) (x y z : Vec r) :
    ∑ a, f (A a) x y * f (A a) z y = (c:ℂ)*(f 1 x y * f 1 z y) := by
  have e (B : Mat r) : f B (x+z) y = f B x y + f B z y := by
    simp [f,Matrix.add_mul]
  have p := flat2 A h (x+z) y
  simp only [e,add_sq,sum_add_distrib,← mul_assoc] at p
  simp only [mul_assoc,← mul_sum,flat2 A h] at p
  linear_combination p / 2

lemma flat4 (A : Fam r m) {c : ℝ} (h : flat A c) (x y z w : Vec r) :
    (∑ a, f (A a) x y*f (A a) z w) + (∑ a, f (A a) x w * f (A a) z y) =
      (c:ℂ)*(f 1 x y * f 1 z w + f 1 x w * f 1 z y) := by
  have e (B : Mat r) (v : Vec r) : f B v (y+w) = f B v y + f B v w := by
    simp [f,Matrix.mul_add]
  have p := flat3 A h x (y+w) z
  simp only [e,add_mul,mul_add,sum_add_distrib,flat3 A h] at p
  linear_combination p

def kd (i j : Fin r) : ℂ := if i=j then 1 else 0
def dot (A : Fam r m) (i j k l : Fin r) := ∑ a, A a i j * A a k l
def e (i : Fin r) : Vec r := Matrix.single i () 1
lemma val (B : Mat r) (i j : Fin r) : f B (e i) (e j) = B i j := by
  simp [f,e,Matrix.mul_apply,Matrix.single,ite_and]
lemma polar {A : Fam r m} {c : ℝ} (h : flat A c) (i j k l : Fin r) :
    dot A i j k l + dot A i l k j = (c:ℂ)*(kd i j*kd k l+kd i l*kd k j) := by
  simpa only [val,dot,kd,Matrix.one_apply] using flat4 A h (e i) (e j) (e k) (e l)

def move (A : Fam r m) (U : Mat r) : Fam r m := fun i => Uᴴ*A i*U
lemma moving {A : Fam r m} {c : ℝ} (h : flat A c) (U : Mat r) (hu : Uᴴ*U=1) :
    flat (move A U) c := by
  intro x
  have v : f 1 (U*x) (U*x) = f 1 x x := by
    rw [f,f,conjTranspose_mul,Matrix.mul_one,Matrix.mul_one,← Matrix.mul_assoc,Matrix.mul_assoc xᴴ,
      hu,Matrix.mul_one]
  rw [← v,← h]
  simp only [f,move,conjTranspose_mul,Matrix.mul_assoc]
end
end QUniform

theorem qubit_spherical_polarization {r m : ℕ} {A : QUniform.Fam r m} {c : ℝ} (h : QUniform.flat A c) (i j k l : Fin r) :
    QUniform.dot A i j k l + QUniform.dot A i l k j =
      (c:ℂ)*(QUniform.kd i j*QUniform.kd k l+QUniform.kd i l*QUniform.kd k j) := by exact QUniform.polar h i j k l
