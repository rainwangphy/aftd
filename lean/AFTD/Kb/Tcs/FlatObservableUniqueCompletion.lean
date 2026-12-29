import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableResidualStability
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.FlatObservableFamilyCovariance
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization

/-!
# flat_observable_unique_completion

Topic: quantum   Node: baf8c3ab89a2

Provenance: original. Related work: Original. OP-4066. A single code prescribes projected columns with a small orthogonal complement. This uniqueness statement also allows the total numbers of observables of the two completions to differ initially. Related background on equality of fidelities at https://arxiv.org/abs/1102.0948 .

Let r,m,l,n,p be natural numbers with p≤n, and c,d real numbers with 0<d≤c≤1/4096 and nc≤1. Let A and B consist respectively of m and l traceless Hermitian r by r complex matrices with the trace of each within-list product equal to the Kronecker delta. For every complex column x of length r assume that the sum of (xᴴ A_i x)² equals c times (xᴴ x)², and the sum of (xᴴ B_i x)² equals d times (xᴴ x)². Let Y and Z consist respectively of n and p arbitrary complex r by r matrices, orthonormal within each list for the Hilbert–Schmidt inner product. Assume Y_i = ∑_j tr(A_j Y_i) A_j and Z_i = ∑_j tr(B_j Z_i) B_j for each respective index i. Assume also that r is positive. For any list U set P_U(T)=∑_j tr(U_jᴴ T) U_j. Suppose P_A(T)−P_Y(T)=P_B(T)−P_Z(T) for every complex r by r matrix T. Then n=p and m=l and P_A(T)=P_B(T) for every complex r by r matrix T.
-/

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatRec
noncomputable section
open QUniform FlatAction FlatCov
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
variable {r m n p : ℕ} {A : Fam r m} {Y Z U V : Fam r n} {c : ℝ}

lemma zero_traces (ta : ∀ i,(A i).trace=0) (yp : ∀ i, part A (Y i) = Y i) (i : Fin n) :
    (Y i).trace = 0 := by
  rw [← yp i]
  simp [part,trace_sum,ta]

lemma cover_trace (yo : ortho Y) (yt : ∀ i, (Y i).trace = 0) :
    (reading Y 1).trace = (n:ℂ) := by
  have a (i : Fin n) : (Y i * (Y i)ᴴ).trace = 1 := by
    rw [trace_mul_comm, yo i i, if_pos rfl]
  simp [reading,proj,FlatCov.applyY,trace_sum,Matrix.trace_conjTranspose,yt,a]

lemma energy_scale (yo : ortho Y) (a : ℝ) :
    (∑ i, energy ((a:ℂ) • Y i)) = (n:ℝ)*a^2 := by
  have e (i : Fin n) : energy (Y i) = 1 := by
    simp [energy,yo i i]
  simp only [esc,Complex.normSq_ofReal,e]
  simp [sq]


lemma equal_proj {p : ℕ} {Z : Fam r p} (hid : sizeSq (resid Y Z)=0)
    (hz : sizeSq (resid Z Y)=0) (T : Mat r) : proj Y T = proj Z T := by
  have inc {a b : ℕ} {U : Fam r a} {W : Fam r b}
      (h : sizeSq (resid U W)=0) (i : Fin a) : U i = proj W (U i) := by
    have le : energy (resid U W i) ≤ sizeSq (resid U W) := by
      unfold sizeSq
      exact Finset.single_le_sum (f := fun j => energy (resid U W j))
        (fun j _ => FlatAction.ep _) (Finset.mem_univ i)
    rw [h] at le
    have eq : resid U W i = 0 := by
      by_contra ne
      exact (not_lt_of_ge le) (FlatAction.en ne)
    exact sub_eq_zero.mp eq
  have rev (i : Fin n) (j : Fin p) :
      star ((Y i)ᴴ * Z j).trace = ((Z j)ᴴ * Y i).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]
  calc
    proj Y T = ∑ i, ((Y i)ᴴ * T).trace • proj Z (Y i) := by
      change (∑ i, ((Y i)ᴴ * T).trace • Y i) = _
      refine sum_congr rfl fun i _ => ?_
      rw [← inc hid i]
    _ = ∑ j, ((proj Y (Z j))ᴴ * T).trace • Z j := by
      simp only [proj,conjTranspose_sum,conjTranspose_smul,rev,Matrix.sum_mul,
        Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul,Finset.smul_sum,
        Finset.sum_smul,smul_smul]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      rw [mul_comm]
    _ = proj Z T := by
      change _ = ∑ j, ((Z j)ᴴ * T).trace • Z j
      refine sum_congr rfl fun j _ => ?_
      rw [← inc hz j]

lemma swap {l : ℕ} (A : Fam r m) (B : Fam r l) (Y : Fam r n) (Z : Fam r p)
    (ha : ∀ i, (A i).IsHermitian) (hb : ∀ i, (B i).IsHermitian)
    (shared : ∀ T : Mat r, part A T - proj Y T = part B T - proj Z T)
    (T : Mat r) :
    avg A T - FlatCov.applyY Y T = avg B T - FlatCov.applyY Z T := by
  have tr (M : Mat r) (b v : Fin r) :
      (M * Matrix.single b v (1:ℂ)).trace = M v b := by
    rw [trace_mul_comm,trace_single_mul,one_smul]
  have entry {d : ℕ} (C : Fam r d) (a b : Fin r) :
      FlatCov.applyY C T a b =
        ∑ v, ∑ u, proj C (Matrix.single b v (1:ℂ)) a u * T u v := by
    simp only [FlatCov.applyY,proj,Matrix.sum_apply,Matrix.mul_apply,
      Matrix.smul_apply,smul_eq_mul,tr,Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    refine sum_congr rfl fun v _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun i _ => ?_
    ring
  have sh (M : Mat r) : proj A M - proj Y M = proj B M - proj Z M := by
    simpa only [proj,QUniform.part,fun i => (ha i).eq,fun i => (hb i).eq] using shared M
  have ax : avg A T = FlatCov.applyY A T := by
    simp only [QUniform.avg,FlatCov.applyY,fun i => (ha i).eq]
  have bx : avg B T = FlatCov.applyY B T := by
    simp only [QUniform.avg,FlatCov.applyY,fun i => (hb i).eq]
  rw [ax,bx]
  ext a b
  simp only [Matrix.sub_apply,entry,← Finset.sum_sub_distrib,← sub_mul]
  refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  rw [← Matrix.sub_apply,sh,Matrix.sub_apply]


end
end FlatRec
open QUniform FlatRec

theorem flat_observable_unique_completion {r m n l p : ℕ}
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (B : Fin l → Matrix (Fin r) (Fin r) ℂ)
    (Y : Fin n → Matrix (Fin r) (Fin r) ℂ) (Z : Fin p → Matrix (Fin r) (Fin r) ℂ)
    (c d : ℝ) (pn : p ≤ n) (hd : 0 < d) (dc : d ≤ c)
    (hmax : c ≤ 1/4096) (hn : (n:ℝ)*c ≤ 1)
    (ha : ∀ i,(A i).IsHermitian) (hb : ∀ i,(B i).IsHermitian)
    (ta : ∀ i,(A i).trace=0) (tb : ∀ i,(B i).trace=0)
    (ga : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (gb : ∀ i j,(B i*B j).trace=if i=j then 1 else 0)
    (fa : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose*A i*x) () ())^2 =
      (c:ℂ)*((x.conjTranspose*x) () ())^2)
    (fb : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose*B i*x) () ())^2 =
      (d:ℂ)*((x.conjTranspose*x) () ())^2)
    (yp : ∀ i,QUniform.part A (Y i)=Y i)
    (zp : ∀ i,QUniform.part B (Z i)=Z i)
    (yo : ∀ i j,((Y i)ᴴ * Y j).trace=if i=j then 1 else 0)
    (zo : ∀ i j,((Z i)ᴴ * Z j).trace=if i=j then 1 else 0)
    (hr : 0 < r)
    (shared : ∀ T : Matrix (Fin r) (Fin r) ℂ,
      QUniform.part A T - FlatRec.proj Y T = QUniform.part B T - FlatRec.proj Z T) :
    n=p ∧ m=l ∧ ∀ T : Matrix (Fin r) (Fin r) ℂ,
      QUniform.part A T = QUniform.part B T := by
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using fa x
  have g : QUniform.flat B d := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using fb x
  have eq (T : Mat r) : reading Y T - reading Z T =
      ((c-d:ℝ):ℂ) • (T + T.trace • 1) := by
    have x := shared T
    have z := FlatRec.swap A B Y Z ha hb shared T
    rw [eq_sub_of_add_eq (QUniform.channel h _),eq_sub_of_add_eq (QUniform.channel g _)] at z
    rw [Complex.ofReal_sub,sub_smul,reading,reading]
    have j := congrArg₂ (· + ·) x z
    apply sub_eq_zero.mp
    refine Eq.trans ?_ (sub_eq_zero.mpr j.symm)
    abel
  have yt := FlatRec.zero_traces ta yp
  have zt := FlatRec.zero_traces tb zp
  have w (i : Fin n) :
      reading Y (Y i) - reading Z (Y i) = ((c-d:ℝ):ℂ) • Y i := by
    rw [eq,yt,zero_smul,add_zero]
  obtain ⟨lower,upper⟩ := flat_observable_residual_stability A B Y Z c d pn hd dc hmax hn
    ha hb ta tb ga gb fa fb yp zp yo zo
  simp_rw [w] at upper
  rw [energy_scale yo] at upper

  have np : n=p := by
    by_contra ne
    have diff : 1 ≤ (n:ℝ)-p := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show 1+p ≤ n by omega)
    have f : (c-d)^2 ≤ c*c := by nlinarith
    have f' : (n:ℝ)*(c-d)^2 ≤ c := by
      have j := mul_le_mul_of_nonneg_right hn (hd.trans_le dc).le
      nlinarith only [j,mul_le_mul_of_nonneg_left f (Nat.cast_nonneg n)]
    linarith only [lower,upper,diff,f',hmax]
  have cd : c=d := by
    have f := congrArg Matrix.trace (eq 1)
    rw [trace_sub,cover_trace yo yt,cover_trace zo zt,np,sub_self,trace_smul,
      trace_add,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul,smul_eq_mul] at f
    have f' : ((c-d:ℝ):ℂ) = 0 := by
      apply (mul_eq_zero.mp f.symm).resolve_right
      exact_mod_cast (show r+r*r ≠ 0 by positivity)
    exact sub_eq_zero.mp (by exact_mod_cast f')
  have ml : m=l := by
    have x := QUniform.scale h ta ga
    rw [cd,← QUniform.scale g tb gb] at x
    exact_mod_cast x
  have xy : FlatRec.sizeSq (resid Y Z) = 0 := by
    rw [cd,sub_self] at upper
    exact le_antisymm (by simpa [sizeSq,resid] using upper) (size_nn _)
  have yx : FlatRec.sizeSq (resid Z Y) = 0 := by
    rw [resid_eq yo zo,show (n:ℝ) = p by exact_mod_cast np,sub_self,zero_add] at xy
    exact xy
  refine ⟨np,ml,fun T => ?_⟩
  have f := shared T
  rw [equal_proj xy yx] at f
  simpa only [sub_add_cancel] using congrArg (fun X => X + FlatRec.proj Z T) f
