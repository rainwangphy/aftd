import AFTD.Prelude
import AFTD.Kb.Tcs.QubitSphericalDimensionObstruction
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.V

/-!
# qubit_compression_loss_zero_of_quadratic_expectation_length

Topic: quantum   Node: 4f6b947b335a

Provenance: original. Related work: OP-3544 and arXiv:2612.14414 equation (3). The arXiv:2002.05010 identity for the four-sphere in Section 3.2, (76)–(78), gives a flat family on four levels. Experiments 67164 and 67180 suggest asking for a sharp lower bound on the commutator energy of general such families.

For every n≥3, let A be n−1 traceless Hermitian complex n by n matrices. Suppose there is a positive semidefinite n by n complex matrix G such that for every complex column x the sum of the squares of xᴴ Aᵢ x equals (xᴴGx)². Then there exists an n by two complex frame Q with orthonormal columns, every compression Qᴴ Aᵢ Q zero and loss zero.
-/

namespace QUniform
open Matrix Finset Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {n m r : ℕ}
def peaked (A : Fam n m) (G : Mat n) :=
  ∀ x : Vec n, ∑ i, f (A i) x x ^ 2 = f G x x ^ 2
def pull (X : Matrix (Fin n) (Fin r) ℂ) (B : Mat n) := Xᴴ*B*X
lemma restrict {A : Fam n m} {G : Mat n} (h : peaked A G) (X : Matrix (Fin n) (Fin r) ℂ) :
    peaked (fun i => pull X (A i)) (pull X G) := by
  intro y
  simpa only [pull,f,conjTranspose_mul,Matrix.mul_assoc] using h (X*y)

lemma pullh (X : Matrix (Fin n) (Fin r) ℂ) {B : Mat n} (hb : B.IsHermitian) :
    (pull X B).IsHermitian := by
  change (pull X B)ᴴ = _
  simp [pull,hb.eq,Matrix.mul_assoc]

lemma vreal (x : Vec n) (B : Mat n) (hb : B.IsHermitian) :
    conj (f B x x)=f B x x := by
  have g : (xᴴ * B * x)ᴴ = xᴴ * B * x := by simp [hb.eq,Matrix.mul_assoc]
  exact congrFun (congrFun g ()) ()

lemma clear {A : Fam n m} {G : Mat n} (h : peaked A G)
    (ha : ∀ i,(A i).IsHermitian) (x : Vec n) (hx : f G x x=0) (a : Fin m) :
    f (A a) x x = 0 := by
  have p : ∑ i, normSq (f (A i) x x) = 0 := by
    apply Complex.ofReal_injective
    simp only [ofReal_sum,normSq_eq_conj_mul_self,fun i => vreal x _ (ha i),← sq,h x,hx]
    norm_num
  have z := (sum_eq_zero_iff_of_nonneg (fun i _ => normSq_nonneg (f (A i) x x))).mp p a (mem_univ _)
  simpa using z

lemma annihilate {A : Fam n m} (h : peaked A 0)
    (ha : ∀ i,(A i).IsHermitian) (a : Fin m) : A a = 0 := by
  have e0 (x : Vec n) : f (A a) x x=0 := clear h ha x (by simp [f]) a
  have sum (x y : Vec n) : f (A a) x y + f (A a) y x=0 := by
    have p := e0 (x+y)
    simp only [f,conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.add_apply] at p
    change f (A a) x x + f (A a) y x + (f (A a) x y + f (A a) y y) = 0 at p
    simpa [e0,add_comm] using p
  ext i j
  have u := sum (e i) (e j)
  have v := sum (e i) (I • e j)
  have l (x y : Vec n) : f (A a) x (I • y) = I*f (A a) x y := by simp [f,Matrix.mul_smul]
  have b (x y : Vec n) : f (A a) (I • x) y = -I*f (A a) x y := by simp [f,Matrix.smul_mul]
  rw [l,b,neg_mul,← sub_eq_add_neg,← mul_sub] at v
  have q := (mul_eq_zero.mp v).resolve_left I_ne_zero
  rw [val,val] at u q
  rw [Matrix.zero_apply]
  linear_combination (u+q)/2

def dg (d : Fin n → ℝ) : Mat n := diagonal fun j => (d j:ℂ)
def select (g : Fin r → Fin n) (w : Fin r → ℂ) : Matrix (Fin n) (Fin r) ℂ :=
  Matrix.of fun i k => if i=g k then w k else 0
lemma pull_entry (g : Fin r → Fin n) (w : Fin r → ℂ) (B : Mat n) (i j : Fin r) :
    pull (select g w) B i j = conj (w i)*B (g i) (g j)*w j := by
  simp [pull,select,Matrix.mul_apply,apply_ite conj,ite_mul,mul_ite]
lemma sel_iso (g : Fin r → Fin n) (hg : Function.Injective g) :
    (select g (fun _ => 1))ᴴ * select g (fun _ => 1) = 1 := by
  have p : pull (select g (fun _ => 1)) 1=1 := by
    ext i j
    simp [pull_entry,Matrix.one_apply,hg.eq_iff]
  simpa [pull] using p
def normInv (g : Fin r → Fin n) (d : Fin n → ℝ) (j : Fin r) :=
  (Real.sqrt (d (g j)):ℂ)⁻¹
lemma norm_i (g : Fin r → Fin n) (d : Fin n → ℝ)
    (p : ∀ j, 0< d (g j)) (j : Fin r) :
    conj (normInv g d j) * normInv g d j = (d (g j):ℂ)⁻¹ := by
  simp only [normInv,map_inv₀,conj_ofReal,← mul_inv,← ofReal_mul,Real.mul_self_sqrt (p j).le]
lemma sel_norm (g : Fin r → Fin n) (d : Fin n → ℝ)
    (hg : Function.Injective g) (p : ∀ j, 0< d (g j)) :
    pull (select g (normInv g d)) (dg d) = 1 := by
  ext i j
  rw [pull_entry,Matrix.one_apply]
  by_cases e : i=j
  · subst j
    rw [if_pos rfl,dg,Matrix.diagonal_apply_eq,mul_right_comm,norm_i g d p]
    exact inv_mul_cancel₀ (by exact_mod_cast (p i).ne')
  · simp [dg,Matrix.diagonal_apply,hg.eq_iff,e]
end
end QUniform

namespace QUniform
open Matrix Finset Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {n r m : ℕ}
lemma whitens {A : Fam n m} {d : Fin n → ℝ} (h : peaked A (dg d))
    (ha : ∀ i,(A i).IsHermitian) (ht : ∀ i,(A i).trace=0)
    (g : Fin r → Fin n) (hg : Function.Injective g)
    (p : ∀ j, 0< d (g j)) (covers : ∀ j, d j≠0 → ∃ k, g k=j)
    (hr : 0< r) :
    r+1 ≤ m ∧ 2*r ≤ m+3 := by
  let Z := select g (normInv g d)
  let F := fun a => pull Z (A a)
  have f0 : flat F 1 := by
    intro x
    have v := restrict h Z x
    rw [show pull Z (dg d) = 1 from sel_norm g d hg p] at v
    simpa [F] using v
  have hf (a) : (F a).IsHermitian := pullh Z (ha a)
  have pos : 0 < ∑ j, d j := by
    let t : Fin r := ⟨0,hr⟩
    have l (j : Fin n) : 0 ≤ d j := by
      by_cases w : d j=0
      · exact w.ge
      obtain ⟨k,rfl⟩ := covers j w
      exact (p k).le
    exact (p t).trans_le (single_le_sum (fun j _ => l j) (mem_univ _))
  apply nonconstant_dim f0 hf (by norm_num)
  intro z
  let t : Fin r := ⟨0,hr⟩
  have all (a : Fin m) (j : Fin n) : A a j j = (D F t a:ℂ) * d j := by
    by_cases w : d j=0
    · have e0 : f (dg d) (e j) (e j) = 0 := by simp [dg,val,w]
      rw [w,ofReal_zero,mul_zero,← val (A a)]
      exact clear h ha (e j) e0 a
    obtain ⟨k,rfl⟩ := covers j w
    rw [← z k t,de hf]
    change A a (g k) (g k) = pull (select g (normInv g d)) (A a) k k * _
    rw [pull_entry,mul_right_comm (conj _),norm_i g d p,mul_comm _ (A a (g k) (g k)),mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast w),mul_one]
  have v (a : Fin m) : D F t a = 0 := by
    have o : (D F t a:ℂ) * (↑(∑ j, d j):ℂ) = 0 := by
      rw [ofReal_sum,mul_sum]
      simp_rw [← all]
      exact ht a
    exact_mod_cast (mul_eq_zero.mp o).resolve_right (by exact_mod_cast pos.ne')
  have q := diagD f0 hf t
  simp [v] at q

lemma two_zero {A : Fam n (n-1)} {d : Fin n → ℝ} (hn : 3 ≤ n) (h : peaked A (dg d))
    (ha : ∀ i,(A i).IsHermitian) (ht : ∀ i,(A i).trace=0) (p : ∀ j, 0≤ d j) :
    ∃ (x y : Fin n), x≠y ∧ d x=0 ∧ d y=0 := by
  classical
  let S := {j : Fin n // 0< d j}
  let r := Fintype.card S
  let b := (Fintype.equivFin S).symm
  let g : Fin r → Fin n := fun i => (b i).val
  have bound : r ≤ n-2 := by
    by_cases z : 0< r
    · have pg (i) : 0< d (g i) := (b i).property
      have hg : Function.Injective g := fun _ _ e => b.injective (Subtype.ext e)
      have cv (i) (e : d i≠0) : ∃ j, g j = i := by
        obtain ⟨j,hj⟩ := b.surjective ⟨i,lt_of_le_of_ne (p i) (Ne.symm e)⟩
        exact ⟨j,congrArg Subtype.val hj⟩
      have u := (whitens h ha ht g hg pg cv z).1
      omega
    omega
  let E := {j : Fin n // ¬0< d j}
  have two : 1 < Fintype.card E := by
    have q : Fintype.card E = n-r := by
      simpa only [Fintype.card_fin,S,r,E] using Fintype.card_subtype_compl (fun i => 0< d i)
    omega
  have u : Nontrivial E := Fintype.one_lt_card_iff_nontrivial.mp two
  obtain ⟨x,y,ne⟩ := exists_pair_ne E
  exact ⟨x,y,fun w => ne (Subtype.ext w),le_antisymm (le_of_not_gt x.property) (p _),
    le_antisymm (le_of_not_gt y.property) (p _)⟩
end
end QUniform

namespace QUniform
open Matrix Finset Complex
open scoped ComplexConjugate ComplexOrder
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

lemma diagonal_code {A : Fam n (n-1)} {d : Fin n → ℝ}
    (p : ∀ j, 0≤ d j) (hn : 3 ≤ n) (h : peaked A (dg d))
    (ha : ∀ i,(A i).IsHermitian) (ht : ∀ i,(A i).trace=0) :
    ∃ V : Matrix (Fin n) (Fin 2) ℂ, Vᴴ*V=1 ∧ ∀ i, Vᴴ * A i * V = 0 := by
  obtain ⟨x,y,e,hx,hy⟩ := two_zero hn h ha ht p
  let g : Fin 2 → Fin n := ![x,y]
  have hi : Function.Injective g := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [g,e,Ne.symm e]
  let V := select g (fun _ => 1)
  have hg : pull V (dg d) = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [V,pull_entry,g,dg,Matrix.diagonal_apply,e,Ne.symm e,hx,hy]
  have z := restrict h V
  rw [hg] at z
  exact ⟨V,sel_iso g hi,annihilate z (fun i => pullh V (ha i))⟩

lemma exact_code (n : ℕ) (hn : 3≤ n) (A : Fam n (n-1)) (G : Mat n)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (ps : G.PosSemidef) (h : peaked A G) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, Qᴴ*Q=1 ∧ (∀ i, Qᴴ * A i * Q = 0) ∧
      qubit_compression_loss A Q = 0 := by
  let U : Mat n := ps.1.eigenvectorUnitary
  let d := ps.1.eigenvalues
  have hu : Uᴴ*U=1 := by
    simpa [U,Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self ps.1.eigenvectorUnitary
  have uh := mul_eq_one_comm.mp hu
  have ev : G=U*dg d*Uᴴ := by
    simpa [U,d,dg,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def]
      using ps.1.spectral_theorem
  have ut : pull U G=dg d := by
    rw [pull,ev,Matrix.mul_assoc Uᴴ,Matrix.mul_assoc (U*dg d) Uᴴ U,hu,Matrix.mul_one,← Matrix.mul_assoc,hu,Matrix.one_mul]
  have q := restrict h U
  rw [ut] at q
  have l (i) : (pull U (A i)).trace=0 := by
    rw [pull,Matrix.trace_mul_cycle,uh,Matrix.one_mul,ht]
  obtain ⟨V,hV,w⟩ := diagonal_code (fun j => ps.eigenvalues_nonneg j) hn q
    (fun i => pullh U (ha i)) l
  have z (i) : (U*V)ᴴ*A i*(U*V)=0 := by
    simpa only [pull,conjTranspose_mul,Matrix.mul_assoc] using w i
  refine ⟨U*V,?_,z,?_⟩
  · rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Vᴴ,hu,Matrix.mul_one,hV]
  · simp only [qubit_compression_loss,z]
    simp
end
end QUniform
open scoped ComplexOrder

theorem qubit_compression_loss_zero_of_quadratic_expectation_length (n : ℕ) (hn : 3 ≤ n) (A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (h : ∃ G : Matrix (Fin n) (Fin n) ℂ, G.PosSemidef ∧
      ∀ x : Matrix (Fin n) Unit ℂ,
        ∑ i, ((x.conjTranspose * A i * x) () ())^2 = ((x.conjTranspose * G * x) () ())^2) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, Q.conjTranspose*Q=1 ∧
      (∀ i, Q.conjTranspose*A i*Q=0) ∧ qubit_compression_loss A Q=0 := by
  obtain ⟨G,p,q⟩ := h
  exact QUniform.exact_code n hn A G ha ht p q
