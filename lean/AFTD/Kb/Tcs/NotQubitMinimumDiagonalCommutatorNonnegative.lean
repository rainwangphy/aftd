import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLossStrictNearDiagonal
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V

/-!
# not_qubit_minimum_diagonal_commutator_nonnegative

Topic: quantum   Node: b2977af3f87d

Provenance: original. Related work: OP-3544, studying possible obstructions to the critical loss bound motivated by arXiv:2612.14414 Eq. (3). Auxiliary trace test arising from the second derivative at a minimum of the joint diagonal energy, IN-2187. The numerical tests 65749 and 65755 suggested even twice the diagonal energy as a lower bound. Experiments 65806 and 65810 led to a counterexample with noninteger multiplicities.

The following proposed implication is false. For every n ≥ 4 and n−1 traceless Hermitian complex n by n matrices A_k orthonormal for the trace pairing, assume the current basis globally minimizes the sum of squared moduli of all diagonal entries under simultaneous unitary changes of basis. Then the sum over k,j,i of Re(A_k(i,i)) times Re((A_j A_j A_k − A_j A_k A_j)(i,i)) is nonnegative.
-/

namespace QCount
open Complex Matrix Finset
open scoped ComplexConjugate
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section

lemma budget (a b : Fin 4 → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (sa : ∑ i, a i = 1) (sb : ∑ i, b i = 1) :
    4/3 ≤ ∑ i, (164*a i*b i+(4-5*a i-11*b i)^2) := by
  let c := fun i => 4-5*a i-11*b i
  have sc : ∑ i, c i = 0 := by
    simp only [c,sum_sub_distrib,← mul_sum,sa,sb,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  have each (i : Fin 4) : 4*(c i)^2 ≤ 3*∑ j, (c j)^2 := by
    have e := single_le_sum (f:=fun j => (3*c j+c i)^2)
      (fun j _ => sq_nonneg _) (mem_univ i)
    simp_rw [show ∀ j, (3*c j+c i)^2 = 9*c j^2+(6*c i)*c j+c i^2 by intro; ring] at e
    simp only [sum_add_distrib,← mul_sum,sc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
    push_cast at e
    nlinarith
  change 4/3 ≤ ∑ i, (164*a i*b i+c i^2)
  simp only [sum_add_distrib, mul_assoc,← mul_sum]
  by_contra! h
  have ab := sum_nonneg (s:=univ) (fun i (_ : i ∈ (univ : Finset (Fin 4))) => mul_nonneg (ha i) (hb i))
  have lt (i : Fin 4) : c i < 1 := by nlinarith [each i]
  by_cases ex : ∃ i, 29/50 ≤ a i
  · obtain ⟨i,hi⟩ := ex
    have small (j : Fin 4) (hj : j ≠ i) : a j ≤ 21/50 := by
      have e := sum_le_sum_of_subset_of_nonneg (show ({j,i} : Finset (Fin 4)) ⊆ univ from subset_univ _)
        (fun k _ _ => ha k)
      rw [sum_pair hj,sa] at e
      linarith
    have g : ∑ j, (9/110:ℝ) * (a j - (if j=i then a i else 0)) ≤ ∑ j, a j * b j := by
      refine sum_le_sum fun j _ => ?_
      by_cases ji : j=i
      · subst j; simp [mul_nonneg (ha i) (hb i)]
      rw [if_neg ji,sub_zero,mul_comm]
      have q := lt j
      unfold c at q
      exact mul_le_mul_of_nonneg_left (by linarith [small j ji]) (ha j)
    rw [← mul_sum,sum_sub_distrib,sa] at g
    simp only [sum_ite_eq',mem_univ,if_true] at g
    have u : a i ≤ 1 := (single_le_sum (f:=a) (fun j _ => ha j) (mem_univ i)).trans_eq sa
    have v : -1 + 5*(1-a i) ≥ c i := by unfold c; linarith [hb i]
    nlinarith [each i,sq_nonneg (1+c i)]
  · push Not at ex
    have g : ∑ j, a j*(1/110:ℝ) ≤ ∑ j, a j*b j := by
      refine sum_le_sum fun j _ => ?_
      have q := lt j
      unfold c at q
      exact mul_le_mul_of_nonneg_left (by linarith [ex j]) (ha j)
    rw [← sum_mul,sa] at g
    linarith [sum_nonneg (s:=univ) (fun i (_ : i ∈ (univ : Finset (Fin 4))) => sq_nonneg (c i))]

local notation "Mat" => Matrix (Fin 4) (Fin 4) ℂ

def edge (w : ℂ) : Mat := Matrix.of fun i j =>
  if i=0 then if j=0 then 0 else w else if j=0 then conj w else 0

def block (z : ℝ) : Mat := Matrix.of fun i j =>
  if i=0 then if j=0 then -(z:ℂ) else 0 else if j=0 then 0
    else (if i=j then 4 else 0) * (z:ℂ) - (11/3:ℂ) * z

def fam (w z : ℝ) : Fin 3 → Mat :=
  fun a => if a=0 then edge w else if a=1 then edge (I*w) else block z

lemma f40 : (2:Fin 4) ≠ 0 := by decide
lemma f41 : (2:Fin 4) ≠ 1 := by decide
lemma f42 : (3:Fin 4) ≠ 0 := by decide
lemma f43 : (3:Fin 4) ≠ 1 := by decide
lemma f44 : (3:Fin 4) ≠ 2 := by decide
lemma f30 : (2:Fin 3) ≠ 0 := by decide
lemma f31 : (2:Fin 3) ≠ 1 := by decide

attribute [local simp] f40 f41 f42 f43 f44 f30 f31
@[local simp] lemma r40 : (0:Fin 4) ≠ 2 := Ne.symm f40
@[local simp] lemma r41 : (1:Fin 4) ≠ 2 := Ne.symm f41
@[local simp] lemma r42 : (0:Fin 4) ≠ 3 := Ne.symm f42
@[local simp] lemma r43 : (1:Fin 4) ≠ 3 := Ne.symm f43
@[local simp] lemma r44 : (2:Fin 4) ≠ 3 := Ne.symm f44
@[local simp] lemma r30 : (0:Fin 3) ≠ 2 := Ne.symm f30
@[local simp] lemma r31 : (1:Fin 3) ≠ 2 := Ne.symm f31

lemma herm (w z : ℝ) (a : Fin 3) : (fam w z a).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  fin_cases a <;> simp [fam,edge,block,eq_comm] <;> split_ifs <;> simp_all [map_ofNat]

lemma traceless (w z : ℝ) (a : Fin 3) : (fam w z a).trace=0 := by
  fin_cases a <;> norm_num [fam,edge,block,Matrix.trace,Fin.sum_univ_four] <;> ring

lemma gram (w z : ℝ) (hw : w^2=1/6) (hz : z^2=1/82) (a b : Fin 3) :
    (fam w z a * fam w z b).trace = if a=b then 1 else 0 := by
  have ew : (w:ℂ)^2=1/6 := by rw [← Complex.ofReal_pow,hw]; norm_num
  have ez : (z:ℂ)^2=1/82 := by rw [← Complex.ofReal_pow,hz]; norm_num
  fin_cases a <;> fin_cases b <;>
    norm_num [fam,edge,block,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_four] <;>
    ring_nf <;> norm_num [ew,ez,Complex.I_sq]

lemma old (w z : ℝ) (hz : z^2=1/82) :
    QFlat.diagMass (n:=4) (fam w z) = 2/123 := by
  change (∑ a : Fin 3, ∑ i : Fin 4, normSq (fam w z a i i)) = _
  norm_num [Fin.sum_univ_three,Fin.sum_univ_four,fam,edge,block,Complex.normSq_apply,Complex.div_re,Complex.div_im]
  nlinarith

lemma pair (w z : ℝ) (hw : w^2=1/6) (hz : z^2=1/82) :
    (∑ k : Fin 3, ∑ j : Fin 3, ∑ i : Fin 4,
      (fam w z k i i).re * ((fam w z j*fam w z j*fam w z k -
        fam w z j*fam w z k*fam w z j) i i).re) = -4/41 := by
  have d (i : Fin 4) (v : ℂ) : edge v i i=0 := by by_cases hi : i=0 <;> simp [edge,hi]
  rw [Fin.sum_univ_three]
  norm_num [fam,d,Fin.sum_univ_three,sub_self]
  norm_num [Fin.sum_univ_four,Matrix.mul_apply,edge,block,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im]
  ring_nf
  norm_num [hw,hz]

def aa (U : Mat) (i : Fin 4) := normSq (U 0 i)
def vv (U : Mat) (i : Fin 4) := U 1 i + U 2 i + U 3 i
def bb (U : Mat) (i : Fin 4) := normSq (vv U i)/3

lemma sumA (U : Mat) (hu : U*Uᴴ=1) : ∑ i, aa U i = 1 := by
  have e := congrArg (fun V : Mat => (V 0 0).re) hu
  simpa [Matrix.mul_apply,aa,Complex.mul_conj] using e

lemma sumB (U : Mat) (hu : U*Uᴴ=1) : ∑ i, bb U i = 1 := by
  let V : Matrix (Fin 1) (Fin 4) ℂ := Matrix.of fun _ i => if i=0 then 0 else 1
  have u : (V*U)*(V*U)ᴴ=V*Vᴴ := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U,hu,Matrix.one_mul]
  have ef : ∀ i, (V*U) 0 i = vv U i := by
    intro i
    simp [V,Matrix.mul_apply,Fin.sum_univ_four,vv,add_assoc]
  have e := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => (M 0 0).re) u
  have vp : (V*Vᴴ) 0 0 = 3 := by norm_num [V, Matrix.mul_apply,Fin.sum_univ_four]
  change (((V*U)*(V*U)ᴴ) 0 0).re = ((V*Vᴴ) 0 0).re at e
  rw [vp,Matrix.mul_apply] at e
  simp [Matrix.conjTranspose_apply,ef,Complex.mul_conj] at e
  unfold bb
  rw [← Finset.sum_div]
  linarith


lemma eg (U : Mat) (i : Fin 4) (w : ℂ) :
    (Uᴴ * edge w * U) i i =
      w * (conj (U 0 i) * vv U i) + conj w * conj (conj (U 0 i) * vv U i) := by
  norm_num [Matrix.mul_apply,Fin.sum_univ_four,edge,vv]
  ring

lemma egCost (U : Mat) (i : Fin 4) (w : ℝ) (hw : w^2=1/6) :
    normSq ((Uᴴ * edge w * U) i i) + normSq ((Uᴴ * edge (I*w) * U) i i) =
      2 * aa U i * bb U i := by
  have calc1 (v : ℂ) : normSq ((w:ℂ)*v + conj (w:ℂ) * conj v) +
      normSq ((I*w)*v + conj (I*w) * conj v) = 4*w^2*normSq v := by
    simp [Complex.normSq_apply]
    ring
  rw [eg,eg,calc1,hw,map_mul,Complex.normSq_conj]
  unfold aa bb
  ring

lemma bg (U : Mat) (hu : Uᴴ * U = 1) (i : Fin 4) (z : ℝ) :
    (Uᴴ * block z * U) i i = ((z * (4-5*aa U i-11*bb U i):ℝ):ℂ) := by
  have h := congrArg (fun V : Mat => V i i) hu
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply_eq,Fin.sum_univ_four,
    Complex.star_def] at h
  unfold aa bb
  push_cast
  rw [← Complex.mul_conj,← Complex.mul_conj]
  norm_num [Matrix.mul_apply, Fin.sum_univ_four, block,vv]
  linear_combination (4*(z:ℂ))*h

lemma least (w z : ℝ) (hw : w^2=1/6) (hz : z^2=1/82) (U : Mat) (hu : Uᴴ * U=1) :
    QFlat.diagMass (n:=4) (fam w z) ≤ QFlat.diagMass (QFlat.changeBasis (n:=4) (fam w z) U) := by
  have uv : U*Uᴴ=1 := mul_eq_one_comm.mp hu
  have g := budget (aa U) (bb U) (fun i => Complex.normSq_nonneg _)
    (fun i => div_nonneg (Complex.normSq_nonneg _) (by norm_num)) (sumA U uv) (sumB U uv)
  have e : ∑ i, (164*aa U i*bb U i+(4-5*aa U i-11*bb U i)^2) =
      82*QFlat.diagMass (QFlat.changeBasis (n:=4) (fam w z) U) := by
    change _ = 82*(∑ a : Fin 3, ∑ i : Fin 4, normSq ((Uᴴ*fam w z a*U) i i))
    rw [sum_comm, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_three]
    change _ = 82*(normSq ((Uᴴ * edge w * U) i i) +
      normSq ((Uᴴ * edge (I*w) * U) i i) + normSq ((Uᴴ * block z * U) i i))
    rw [egCost U i w hw,bg U hu i z]
    simp only [Complex.normSq_ofReal, ← sq,mul_pow,hz]
    ring
  rw [old w z hz]
  linarith

end
end QCount

theorem not_qubit_minimum_diagonal_commutator_nonnegative :
    ¬ (∀ (n : ℕ), 4 ≤ n → ∀ A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ,
      (∀ i, (A i).IsHermitian) → (∀ i, (A i).trace = 0) →
      (∀ i j, (A i * A j).trace = if i=j then 1 else 0) →
      (∀ U : Matrix (Fin n) (Fin n) ℂ, U.conjTranspose * U = 1 →
        QFlat.diagMass A ≤ QFlat.diagMass (QFlat.changeBasis A U)) →
      0 ≤ ∑ k, ∑ j, ∑ i, (A k i i).re * ((A j*A j*A k - A j*A k*A j) i i).re) := by
  intro h
  let w : ℝ := Real.sqrt (1/6)
  let z : ℝ := Real.sqrt (1/82)
  have hw : w^2=1/6 := Real.sq_sqrt (by norm_num)
  have hz : z^2=1/82 := Real.sq_sqrt (by norm_num)
  have q := h 4 le_rfl (QCount.fam w z) (QCount.herm w z) (QCount.traceless w z)
    (QCount.gram w z hw hz) (QCount.least w z hw hz)
  exact (not_lt_of_ge q) ((QCount.pair w z hw hz).trans_lt (by norm_num))
