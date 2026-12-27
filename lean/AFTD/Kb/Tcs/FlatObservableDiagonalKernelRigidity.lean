import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableKernelVariance
import AFTD.Kb.Tcs.FlatObservableCompressionColumns
import AFTD.Kb.Tcs.FlatObservableTripleEnergy
import AFTD.Kb.Tcs.QubitSphericalDimensionObstruction
import AFTD.Kb.Tcs.FlatObservableSingleCodeSquareRootGap
import AFTD.Kb.Tcs.FlatObservableTwoCodes
import AFTD.Kb.Tcs.FlatObservableKernelTraceGap
import AFTD.Kb.Tcs.FlatObservableFamilyCovariance
import AFTD.Kb.Tcs.FlatObservableScalarCompressionBound
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.FlatObservableUnitarySymmetryTrace
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# flat_observable_diagonal_kernel_rigidity

Topic: quantum   Node: a4b11b17d746

Provenance: original. Related work: OP-4066. Compare the compression bounds in flat_observable_scalar_compression_bound and the full coloring condition in flat_observable_minimal_coloring. Related to arXiv:2610.36076 Theorem 2 for Pauli subsets, arXiv:2509.17782 on operator system colorings and arXiv:2610.09900 on quantum design bounds.

Let k,r,m be nonnegative integers with k ≥ 10 and r = k². Let A be m traceless Hermitian complex r by r matrices with trace(A i A j) equal to the Kronecker delta. Suppose c is positive and the sum over i of (xᴴ A i x)² equals c times (xᴴ x)² for every complex column x of length r. Let P be a Hermitian idempotent matrix of trace k such that each P A i P is a complex scalar multiple of P. Write W for the complex span of the A i. Assume there is a complex r by r matrix U with Uᴴ U=I such that Uᴴ X U is diagonal for every X in W satisfying P X=0. Then m=(k−1)(r+1) and r(r+1)²=(m+r+1)².
-/

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatTilt
noncomputable section
open QUniform FlatCode FlatAction FlatCov
set_option maxHeartbeats 1800000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
variable {r m n : ℕ} {A : Fam r m} {Y : Fam r n} {c : ℝ} {U : Mat r}

lemma diagonal_bound (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (yp : ∀ j, part A (Y j) = Y j)
    (yg : ∀ i j, ((Y i)ᴴ * Y j).trace = if i=j then 1 else 0)
    (hu : Uᴴ*U=1) (p : Fin r) :
    ∑ i, Complex.normSq ((Uᴴ*Y i*U) p p) ≤ c := by
  let L := U * Matrix.single p p (1:ℂ) * Uᴴ
  have evalL (X : Mat r) : (X*L).trace=(Uᴴ*X*U) p p := by
    unfold L
    rw [← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,
      trace_mul_single, MulOpposite.op_one, one_smul]
  have rot : ∀ i, (move A U i).IsHermitian := by
    intro j
    change (Uᴴ*A j*U)ᴴ = Uᴴ*A j*U
    simp [(ha j).eq,Matrix.mul_assoc]
  have eql : energy (part A L) = c := by
    apply Complex.ofReal_injective
    rw [ec,← project ha hg,FlatThird.test_part ha L,← diagD (moving h U hu) rot p,
      Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [evalL]
    change (Complex.normSq (move A U i p p):ℂ)=_
    rw [← de rot,Complex.normSq_ofReal,sq]
  have v := FlatCov.small ha hg yp yg L
  simp_rw [evalL,eql] at v
  exact v

lemma diagonal_purity (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (yp : ∀ j, part A (Y j) = Y j)
    (yg : ∀ i j, ((Y i)ᴴ * Y j).trace = if i=j then 1 else 0)
    (hu : Uᴴ*U=1) (diagY : ∀ i, ∃ f : Fin r → ℂ, Uᴴ*Y i*U = diagonal f) :
    let E := ∑ i, Y i * (Y i)ᴴ
    (E*E).trace.re ≤ (n:ℝ)*c := by
  let E := ∑ i, Y i * (Y i)ᴴ
  choose f hf using diagY
  let d (p : Fin r) := ∑ i, Complex.normSq (f i p)
  have cap (p : Fin r) : d p ≤ c := by
    have g := diagonal_bound h ha hg yp yg hu p
    simpa only [hf,diagonal_apply_eq] using g
  have uu := mul_eq_one_comm.mp hu
  have one (i : Fin n) : Uᴴ*(Y i*(Y i)ᴴ)*U =
      diagonal (fun p => (Complex.normSq (f i p) : ℂ)) := by
    have g : Uᴴ*(Y i*(Y i)ᴴ)*U=(Uᴴ*Y i*U)*(Uᴴ*Y i*U)ᴴ := by
      simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
        ← Matrix.mul_assoc U Uᴴ,uu,Matrix.one_mul]
    have q : (diagonal (f i))ᴴ = diagonal (fun j => conj (f i j)) := by
      ext a b
      by_cases e : a=b <;> simp [e,Ne.symm]
    rw [g,hf,q,diagonal_mul_diagonal]
    congr 1
    funext p
    rw [Complex.normSq_eq_conj_mul_self,mul_comm]
  have e : Uᴴ*E*U=diagonal (fun p => (d p:ℂ)) := by
    simp only [E,Matrix.mul_sum,Matrix.sum_mul,one]
    ext a b
    by_cases e : a=b <;> simp [e,d,Matrix.sum_apply,Complex.ofReal_sum]
  have tr (X : Mat r) : X.trace=(Uᴴ*X*U).trace := by
    rw [trace_mul_cycle,uu,Matrix.one_mul]
  have et : (∑ p, d p)=(n:ℝ) := by
    have v (i : Fin n) : (Y i*(Y i)ᴴ).trace=1 := by rw [trace_mul_comm,yg,if_pos rfl]
    have t : E.trace=(n:ℂ) := by simp [E,trace_sum,v]
    rw [tr E,e,trace_diagonal,← Complex.ofReal_sum] at t
    exact_mod_cast t
  have ee : Uᴴ*(E*E)*U=(Uᴴ*E*U)*(Uᴴ*E*U) := by
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc U Uᴴ,uu,Matrix.one_mul]
  change (E*E).trace.re ≤ _
  rw [tr (E*E),ee,e,diagonal_mul_diagonal,trace_diagonal,Complex.re_sum,← et,sum_mul]
  refine sum_le_sum fun p _ => ?_
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_left (cap p) (sum_nonneg fun _ _ => Complex.normSq_nonneg _)
end
end FlatTilt

theorem flat_observable_diagonal_kernel_rigidity {r m k : ℕ} (hr : r=k^2) (hk : 10 ≤ k)
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (hc : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (P : Matrix (Fin r) (Fin r) ℂ) (ph : P.IsHermitian) (pp : P * P = P) (pk : P.trace = k)
    (hp : ∀ i, ∃ a : ℂ, P * A i * P = a • P)
    (U : Matrix (Fin r) (Fin r) ℂ) (hu : U.conjTranspose * U = 1)
    (hd : ∀ X : Matrix (Fin r) (Fin r) ℂ, (∑ i, (A i * X).trace • A i) = X →
      P * X = 0 → ∃ f : Fin r → ℂ, U.conjTranspose * X * U = Matrix.diagonal f) :
    m=(k-1)*(r+1) ∧ r*(r+1)^2=(m+r+1)^2 := by
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using hf x
  have hr' : 2 ≤ r := by rw [hr]; nlinarith
  have kp : 0 < k := by omega
  have lower := flat_observable_compression_columns hr' kp A c hc ha ht hg hf P ph pp pk hp
  have upper := (flat_observable_scalar_compression_bound hr' kp A c hc ha ht hg hf P ph pp pk hp).2
  have up : m+r+1 ≤ k*(r+1) := by
    apply Nat.le_of_mul_le_mul_left _ kp
    rwa [← Nat.mul_assoc,← sq,← hr]
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le lower
  have kr : k ≤ r := by rw [hr]; nlinarith
  have sn : m+k*k=k*r+1+n := by
    rw [Nat.mul_sub] at hn
    have l := Nat.mul_le_mul_left k kr
    omega
  have eq : m+r+1 = k*(r+1) := by
    by_contra ne
    have hm := lt_of_le_of_ne up ne
    have hp0 := hp
    choose a ac using hp0
    obtain ⟨Y,yp,yg,yd⟩ := FlatKer.exists_family ha hg pp pk ac sn
    have v := flat_observable_kernel_variance hr hk A c hc ha ht hg hf P ph pp pk hp
      sn hm Y yp yg yd
    exact (not_lt_of_ge (FlatTilt.diagonal_purity h ha hg yp yg hu
      (fun i => hd (Y i) (yp i) (yd i)))) v.2
  constructor
  · rw [Nat.sub_mul,Nat.one_mul]
    omega
  · rw [eq,mul_pow,← hr]
