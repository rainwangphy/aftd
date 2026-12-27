import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableSingleCodeSpectralFloor
import AFTD.Kb.Tcs.FlatObservableKernelVariance
import AFTD.Kb.Tcs.FlatObservableFamilyPurity
import AFTD.Kb.Tcs.FlatObservableSingleCodeSquareRootGap
import AFTD.Kb.Tcs.FlatObservableCompressionColumns
import AFTD.Kb.Tcs.FlatObservableFamilyCovariance
import AFTD.Kb.Tcs.FlatObservableTwoCodes
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.FlatObservableScalarCompressionBound
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.QubitSphericalDimensionObstruction
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.FlatObservableTripleEnergy

/-!
# flat_observable_single_code_additive_gap

Topic: quantum   Node: 0a4c8351bb8e

Provenance: original. Related work: OP-4066. Sharpens flat_observable_single_code_square_root_gap using the variance lower bound flat_observable_kernel_variance. Theorem 2 of arXiv:2610.36076 concerns Pauli subsets. Corollary 5 of arXiv:1102.0948 gives the symmetric-square signal criterion, without the dimension conclusion.

Let k, r, m be natural numbers, k ≥ 64 and r = k². Let A consist of m traceless Hermitian complex r by r matrices with trace(A i A j) equal to the Kronecker delta. Assume c > 0 and that the sum over i of (xᴴ A i x)² equals c times (xᴴ x)² for every complex column x of length r. Suppose P is a Hermitian projection of trace k such that every P A i P is a scalar multiple of P. Then the dimension deficit k(r+1)−(m+r+1) is strictly less than the real square root of k plus six.
-/

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatCeil
noncomputable section
open QUniform FlatAction FlatFloor FlatCode
set_option maxHeartbeats 2000000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

lemma observable_square_max (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (hc : 0 < c) {Y : Mat r} (yh : Y.IsHermitian) (yp : part A Y = Y) :
    (((c * energy Y : ℝ) : ℂ) • (1 : Mat r) - Y * Y).PosSemidef := by
  let b := fun i => (A i * Y).trace.re
  have hr (i : Fin m) := hermreal (ha i) yh
  have cb : ∑ i, (b i : ℂ) • A i = Y := by
    simpa only [b, part, hr] using yp
  have sb : ∑ i, b i ^ 2 = energy Y := by
    have eq := FlatThird.test_part ha Y
    rw [yp, ← ec] at eq
    apply Complex.ofReal_injective
    rw [eq, Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [← hr i, Complex.normSq_ofReal]
    rw [sq]
  let U : Mat r := yh.eigenvectorUnitary
  let v := yh.eigenvalues
  let T := fun f : Fin r → ℝ => U * diagonal (fun i => (f i : ℂ)) * Uᴴ
  have hu : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self yh.eigenvectorUnitary
  have ev : Y = T v := by
    simpa [T, U, v, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using yh.spectral_theorem
  have eg : Uᴴ * Y * U = diagonal (fun i => (v i : ℂ)) := by
    rw [ev]
    unfold T
    rw [Matrix.mul_assoc Uᴴ, Matrix.mul_assoc (U * _) Uᴴ U, hu, Matrix.mul_one,
      ← Matrix.mul_assoc, hu, Matrix.one_mul]
  have hrot : ∀ j, (move A U j).IsHermitian := by
    intro j
    change (Uᴴ * A j * U)ᴴ = Uᴴ * A j * U
    simp [(ha j).eq, Matrix.mul_assoc]
  let t := c * energy Y
  have lb (i : Fin r) : 0 ≤ t - v i * v i := by
    have e : ∑ a, D (move A U) i a * b a = v i := by
      apply Complex.ofReal_injective
      rw [← diagonal_apply_eq (fun j => (v j : ℂ)) i, ← eg]
      conv_rhs => rw [← cb]
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, de hrot, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        move, mul_comm]
    have g := Finset.sum_mul_sq_le_sq_mul_sq univ (D (move A U) i) b
    rw [e, diagD (moving h U hu) hrot, sq (v i)] at g
    exact sub_nonneg.mpr (g.trans (mul_le_mul_of_nonneg_left sb.le hc.le))
  have prod (f g : Fin r → ℝ) : T f * T g = T (fun i => f i * g i) := by
    unfold T
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hu,
      Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U, diagonal_mul_diagonal]
    simp
  have z : (diagonal fun j => ((t - v j * v j : ℝ) : ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun j => by exact ⟨lb j, rfl⟩)
  have zz := z.mul_mul_conjTranspose_same U
  have deq : diagonal (fun j => ((t - v j * v j : ℝ) : ℂ)) =
      (t : ℂ) • (1 : Mat r) - diagonal (fun i => ((v i * v i : ℝ) : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [h, diagonal_apply, Matrix.one_apply]
  change ((t : ℂ) • (1 : Mat r) - Y * Y).PosSemidef
  rw [ev, prod]
  rw [deq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, mul_eq_one_comm.mp hu] at zz
  exact zz

lemma observable_max (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (hc : 0 < c) {Y : Mat r} (yp : part A Y = Y) :
    (((2 * c * energy Y : ℝ) : ℂ) • (1 : Mat r) - Y * Yᴴ).PosSemidef := by
  let U := Y + Yᴴ
  let V := Complex.I • (Y - Yᴴ)
  have ya : part A Yᴴ = Yᴴ := by rw [← part_star ha, yp]
  have uh : U.IsHermitian := by
    change Uᴴ = U
    rw [show U = Y + Yᴴ from rfl, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  have vh : V.IsHermitian := by
    change Vᴴ = V
    unfold V
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_I, conjTranspose_sub,
      conjTranspose_conjTranspose, neg_smul, ← smul_neg, neg_sub]
  have up : part A U = U := by unfold U; rw [part_add, yp, ya]
  have vp : part A V = V := by unfold V; rw [part_scale, part_sub, yp, ya]
  have en : energy V + energy U = 4 * energy Y := by
    unfold V U
    rw [esc, Complex.normSq_I, one_mul, para, es]
    ring
  have prod : V * V + U * U = Y * Yᴴ + Y * Yᴴ + Yᴴ * Y + Yᴴ * Y := by
    unfold V U
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have p := (observable_square_max h ha hc vh vp).add (observable_square_max h ha hc uh up)
  rw [sub_add_sub_comm, prod, ← add_smul, ← Complex.ofReal_add, ← mul_add, en] at p
  have q := Matrix.posSemidef_conjTranspose_mul_self Y
  have twice : ((2 : ℂ) • (((2 * c * energy Y : ℝ) : ℂ) • (1 : Mat r) - Y * Yᴴ)).PosSemidef := by
    convert p.add (q.add q) using 1
    push_cast
    module
  have res := twice.smul (inv_nonneg.mpr (show (0 : ℂ) ≤ 2 by norm_num))
  rwa [inv_smul_smul₀ (show (2 : ℂ) ≠ 0 by norm_num)] at res

lemma psi_max (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i * A j).trace = if i=j then 1 else 0) (hc : 0 < c)
    (T : Mat m) (th : T.PosSemidef) :
    ((((2*c*T.trace.re : ℝ) : ℂ) • (1 : Mat r)) - psi A T).PosSemidef := by
  obtain ⟨B, hB⟩ := FlatCov.factor th
  let Y : Fam r m := fun l => ∑ i, B i l • A i
  have col (j : Fin m) : (∑ i, (B*Bᴴ) i j • A i) = ∑ l, star (B j l) • Y l := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_smul, Y,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by rw [mul_comm (B i l)]
  have adj (l : Fin m) : (Y l)ᴴ = ∑ j, star (B j l) • A j := by
    simp only [Y, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, fun i => (ha i).eq]
  have decomp : psi A T = ∑ l, Y l * (Y l)ᴴ := by
    rw [← hB]
    unfold psi
    simp_rw [col, Matrix.sum_mul, Matrix.smul_mul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun l _ => by rw [adj, Matrix.mul_sum]; simp only [Matrix.mul_smul]
  have fixed (l : Fin m) : part A (Y l) = Y l := by
    have coeff (i : Fin m) : (A i * Y l).trace = B i l := by
      simp [Y, Matrix.mul_sum, Matrix.trace_sum, hg]
    change (∑ i, (A i * Y l).trace • A i) = ∑ i, B i l • A i
    simp only [coeff]
  have total : ∑ l, energy (Y l) = T.trace.re := by
    rw [← psi_trace hg T, decomp, Matrix.trace_sum, Complex.re_sum]
    exact sum_congr rfl fun l _ => by rw [energy, trace_mul_comm]
  have p : (∑ l, (((2 * c * energy (Y l) : ℝ) : ℂ) • (1 : Mat r) -
      Y l * (Y l)ᴴ)).PosSemidef :=
    Matrix.posSemidef_sum _ fun l _ => observable_max h ha hc (fixed l)
  rw [sum_sub_distrib, ← Finset.sum_smul, ← Complex.ofReal_sum, ← Finset.mul_sum,
    total, ← decomp] at p
  exact p

end
end FlatCeil

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatIndef
noncomputable section
open QUniform FlatAction FlatCov
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2300000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
variable {r m n : ℕ} {A : Fam r m} {c : ℝ}

lemma indefinite (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (_ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hc : 0 < c) (M : Mat r) (mh : M.IsHermitian)
    (Y : Fam r n) (yp : ∀ j, part A (Y j)=Y j)
    (yg : ∀ i j, ((Y i)ᴴ * Y j).trace=if i=j then 1 else 0) :
    let E := ∑ i, Y i * (Y i)ᴴ
    let G := energy M
    (∑ j, ((Y j)ᴴ * (M*Y j)).trace.re)^2 ≤ (n:ℝ)*c*
      ((E*(M*M)).trace.re + energy (part A M) +
        Real.sqrt ((G^2 + energy (M*M)) * (n+energy E))) := by
  let E := ∑ i, Y i * (Y i)ᴴ
  let Z : Fam r n := fun j => (Y j)ᴴ
  have zp (j : Fin n) : part A (Z j)=Z j := by
    unfold Z
    rw [← part_star ha,yp]
  have zg (i j : Fin n) : ((Z i)ᴴ * Z j).trace=if i=j then 1 else 0 := by
    simp only [Z,conjTranspose_conjTranspose]
    rw [trace_mul_comm,yg]
    simp only [eq_comm (a:=j) (b:=i)]
  have ze : mass Z = E := by
    simp only [mass,Z,E,conjTranspose_conjTranspose]
  have gram1 : FlatCov.gram Z (1:Mat r)=(n:ℝ) := by
    have item (i j : Fin n) :
        Complex.normSq (Z i * (1:Mat r) * (Z j)ᴴ).trace =
          if i=j then (1:ℝ) else 0 := by
      simp only [Z,Matrix.mul_one,conjTranspose_conjTranspose,yg]
      by_cases e : i=j <;> simp [e]
    unfold FlatCov.gram
    simp_rw [item]
    simp
  let X := fun i => M*A i*M
  let V := fun i => applyY Y (A i)
  have ex : ∑ i, energy (X i) ≤ c*((energy M)^2+energy (M*M)) := by
    have eq : ∑ i, energy (X i) = channelE A (M*M) := by
      simp only [energy,channelE,avg,Matrix.sum_mul,trace_sum,Complex.re_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [X,conjTranspose_mul,mh.eq,(ha i).eq,Matrix.mul_assoc]
      rw [trace_mul_comm M]
      simp only [Matrix.mul_assoc]
    have tr := ec M
    rw [mh.eq] at tr
    have sqtr : Complex.normSq (M*M).trace = (energy M)^2 := by
      rw [← tr,Complex.normSq_ofReal,sq]
    rw [eq,cost h ha hg,sqtr,add_comm (energy (M*M))]
    exact sub_le_self _ (ep _)
  have ev : ∑ i, energy (V i) ≤ c*((n:ℝ)+energy E) := by
    have one := pair_bound h ha hg Z (Matrix.isHermitian_one (n:=Fin r) (α:=ℂ))
    have me : (mass Z * (1:Mat r) * mass Z * 1).trace.re = energy E := by
      rw [Matrix.mul_one,Matrix.mul_one,← ze,energy,(mass_psd Z).1.eq]
    rw [me,gram1,add_comm (energy E),sum_comm] at one
    refine le_trans (le_of_eq ?_) one
    have row (i : Fin m) : energy (V i) =
        ∑ j, ∑ l, ((Y j*A i*(Y j)ᴴ)ᴴ * (Y l*A i*(Y l)ᴴ)).trace.re := by
      unfold energy V applyY
      rw [conjTranspose_sum,Matrix.sum_mul]
      simp only [Matrix.mul_sum,trace_sum,Complex.re_sum]
    simp only [row,channelE,avg,Matrix.sum_mul,trace_sum,Complex.re_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
    simp only [Z,Matrix.mul_one,conjTranspose_mul,conjTranspose_conjTranspose,
      (ha i).eq,Matrix.mul_assoc]
    rw [trace_mul_comm (Y j)]
    simp only [Matrix.mul_assoc]
  have corr : ∑ i, ((X i)ᴴ * V i).trace.re = ∑ j, channelE A (Z j*M) := by
    simp only [V,applyY,channelE,avg,Matrix.sum_mul,Matrix.mul_sum,trace_sum,
      Complex.re_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    simp only [X,Z,conjTranspose_mul,conjTranspose_conjTranspose,mh.eq,(ha i).eq,
      Matrix.mul_assoc]
    rw [trace_mul_comm (A i)]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm ((Y j)ᴴ)]
    simp only [Matrix.mul_assoc]
  have cs := family_bound X V ex ev
  rw [corr,show c*((energy M)^2+energy (M*M)) * (c*((n:ℝ)+energy E)) =
    c^2*(((energy M)^2+energy (M*M))*((n:ℝ)+energy E)) by ring,
    Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc.le] at cs
  have cross := cs.trans (cross_bound h hc ha hg zp zg mh)
  rw [ze,Matrix.mul_assoc E] at cross
  have major : FlatCov.gram Z M ≤ c*((E*(M*M)).trace.re + energy (part A M) +
      Real.sqrt (((energy M)^2+energy (M*M))*((n:ℝ)+energy E))) := by
    linarith only [cross]
  have w : (∑ j, ((Y j)ᴴ * (M*Y j)).trace.re) = (E*M).trace.re := by
    simp only [E,Matrix.sum_mul,trace_sum,Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_assoc,trace_mul_comm (Y j),Matrix.mul_assoc]
  have result := (first_moment Z M).trans
    (mul_le_mul_of_nonneg_left major (Nat.cast_nonneg n))
  rw [ze,← w,← mul_assoc (n:ℝ) c] at result
  exact result

end
end FlatIndef

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatCeil
noncomputable section
open QUniform FlatCode FlatAction FlatPair FlatFloor
set_option maxHeartbeats 1900000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
variable {r m k n : ℕ} {A : Fam r m} {c t d : ℝ} {P B Q X L S : Mat r}


lemma number {g n u c z : ℝ} (hz : 8 ≤ z) (ng : n+g+2=z^2)
    (nn : 0 ≤ n) (cp : 0 < c) (ck : c*z^2 ≤ 1)
    (lb : (z^2-z-3)^2*g < z^4*u-n^2)
    (ub : u^2 ≤ n*c*(3*u + Real.sqrt ((u^2+4*u)*(n+u)))) :
    g < z+6 := by
  by_contra! bad
  have zp : 0 < z := by linarith
  have gp : 0 ≤ g := by linarith
  have ns : n ≤ z^2-z-8 := by linarith
  have low : z^3+5*z^2-19*z-46 < z^2*u := by
    have h₁ : z^4 - 2*z^2*(g+2) ≤ n^2 := by
      rw [show n=z^2-(g+2) by linarith]
      nlinarith only [sq_nonneg (g+2)]
    have h₂ := mul_nonneg (show 0 ≤ 6*z+9 by linarith) gp
    have h₃ := mul_le_mul_of_nonneg_left bad
      (show 0 ≤ z^2*(z^2-2*z-7) from mul_nonneg (sq_nonneg z) (by nlinarith))
    apply lt_of_mul_lt_mul_left _ (sq_nonneg z)
    linarith only [lb,h₁,h₂,h₃]
  have zu : z < u := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg z)
    nlinarith only [low,hz]
  have up := zp.trans zu
  let v := Real.sqrt (n+u)
  have vp : 0 ≤ v := Real.sqrt_nonneg _
  have vs : v^2=n+u := Real.sq_sqrt (by positivity)
  have vu : v ≤ u := by
    by_contra! gt
    nlinarith only [vs,ns,zu,mul_pos (sub_pos.mpr zu)
      (show 0 < u+z-1 by linarith),mul_pos (sub_pos.mpr gt) (show 0 < v+u by linarith)]
  have su : Real.sqrt ((u^2+4*u)*(n+u)) ≤ (u+2)*v := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,vs]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have u1 : u ≤ n*c*(5+v) := by
    apply le_of_mul_le_mul_right _ up
    rw [mul_assoc (n*c)]
    rw [← sq]
    apply ub.trans
    exact mul_le_mul_of_nonneg_left (by linarith only [su,vu]) (by positivity)
  have nc : n*c ≤ 1 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (show n ≤ z^2 by linarith) cp.le).trans ck
  have sv : v ≤ z := by
    have uf := u1.trans (mul_le_of_le_one_left (show 0 ≤ 5+v by positivity) nc)
    by_contra! gt
    nlinarith only [uf,vs,ns,mul_pos (sub_pos.mpr gt) (show 0 < v+z-1 by linarith)]
  have hi : z^2*u ≤ (z^2-z-8)*(5+z) := by
    have a : z^2*(n*c) ≤ z^2-z-8 := by
      linarith only [mul_le_mul_of_nonneg_left ck nn,ns]
    apply (mul_le_mul_of_nonneg_left u1 (sq_nonneg z)).trans
    rw [← mul_assoc]
    exact mul_le_mul a (by linarith) (by positivity) (by linarith)
  nlinarith only [low,hi,hz]


lemma purity_ineq (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hc : 0 < c) (Y : Fam r n) (yp : ∀ j, part A (Y j)=Y j)
    (yg : ∀ i j, ((Y i)ᴴ * Y j).trace=if i=j then 1 else 0) (nc : (n:ℝ)*c ≤ 1) :
    let E := ∑ i, Y i * (Y i)ᴴ
    let u := (E*E).trace.re
    u^2 ≤ n*c*(3*u + Real.sqrt ((u^2+4*u)*(n+u))) := by
  let E := ∑ i, Y i * (Y i)ᴴ
  let u := (E*E).trace.re
  have ep0 : E.PosSemidef := Matrix.posSemidef_sum _ fun i _ =>
    Matrix.posSemidef_self_mul_conjTranspose _
  have eh := ep0.isHermitian
  have en : energy E = u := by rw [energy,eh.eq]
  have ev (j : Fin n) : energy (Y j)=1 := by simp [energy,yg]
  have eh2 : ((((2:ℝ):ℂ) • (1:Mat r)) - E).PosSemidef := by
    have g := Matrix.posSemidef_sum (Finset.univ : Finset (Fin n))
      (fun j _ => observable_max h ha hc (yp j))
    simp only [ev,mul_one,sum_sub_distrib,← sum_smul,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Complex.ofReal_mul,Complex.ofReal_ofNat] at g
    have h0 : 0 ≤ 2-(n:ℝ)*(2*c) := by linarith
    have nh : (0:ℂ) ≤ ((2-(n:ℝ)*(2*c):ℝ):ℂ) := ⟨h0,rfl⟩
    convert g.add ((Matrix.PosSemidef.one (n:=Fin r) (R:=ℂ)).smul nh) using 1
    unfold E
    push_cast
    module
  have e2 := norm_bound eh ep0 eh2 (by norm_num)
  have e3 : (E*(E*E)).trace.re ≤ 2*u := by
    rw [← Matrix.mul_assoc]
    apply prod_bound (t:=2) _ eh2
    simpa only [eh.eq] using Matrix.posSemidef_conjTranspose_mul_self E
  have e4 : energy (E*E) ≤ 4*u := by
    simp only [energy,conjTranspose_mul,eh.eq,Matrix.mul_assoc]
    simp only [en,Matrix.mul_assoc] at e2
    linarith only [e2]
  have g : energy (part A E) ≤ u := by
    have a := ep (E-part A E)
    rw [projnorm ha hg,en] at a
    exact sub_nonneg.mp a
  have v := FlatIndef.indefinite h ha ht hg hc E eh Y yp yg
  have w : (∑ j, ((Y j)ᴴ * (E*Y j)).trace.re) = u := by
    change _ = (E*E).trace.re
    have k : (∑ i, Y i * (Y i)ᴴ) = E := rfl
    calc
      _ = ((∑ i, Y i * (Y i)ᴴ)*E).trace.re := by
        rw [Matrix.sum_mul,trace_sum,Complex.re_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_assoc,trace_mul_comm (Y i),Matrix.mul_assoc]
      _ = _ := by rw [k]
  change _ ≤ n*c*((E*(E*E)).trace.re + energy (part A E) +
      Real.sqrt (((energy E)^2+energy (E*E))*((n:ℝ)+energy E))) at v
  rw [w,en] at v
  apply v.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add (by linarith only [e3,g]) (Real.sqrt_le_sqrt ?_)
  have a : 0 ≤ u := en ▸ ep E
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl e4) (by positivity)
end
end FlatCeil

theorem flat_observable_single_code_additive_gap {r m k : ℕ} (hr : r=k^2) (hk : 64 ≤ k)
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (hc : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (P : Matrix (Fin r) (Fin r) ℂ) (ph : P.IsHermitian) (pp : P * P = P) (pk : P.trace = k)
    (hp : ∀ i, ∃ a : ℂ, P * A i * P = a • P) :
    (k:ℝ)*(r+1)-(m+r+1) < Real.sqrt k + 6 := by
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
  let g := k*(r+1)-(m+r+1)
  have gs : m+r+1+g=k*(r+1) := Nat.add_sub_of_le up
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le lower
  have kr : k ≤ r := by rw [hr]; nlinarith
  have sn : m+k*k=k*r+1+n := by
    rw [Nat.mul_sub] at hn
    have l := Nat.mul_le_mul_left k kr
    omega
  have ng : n+g+2=k := by
    rw [pow_two] at hr
    rw [Nat.mul_add,Nat.mul_one] at gs
    omega
  let t := c*(r:ℝ)
  have st : (m:ℝ) = t*(r+1) := by rw [QUniform.scale h ht hg]; unfold t; ring
  have er : (r:ℝ)=(k:ℝ)^2 := by exact_mod_cast hr
  have eg : (g:ℝ) = (r+1)*((k:ℝ)-1-t) := by
    have gr : (m:ℝ)+r+1+g=k*((r:ℝ)+1) := by exact_mod_cast gs
    linarith only [st,gr]
  have hk' : 64 ≤ (k:ℝ) := by exact_mod_cast hk
  have kp' : 0 < (k:ℝ) := by exact_mod_cast kp
  have q : t+1 ≤ (k:ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < (r:ℝ)+1 by positivity)
    linarith only [eg, show 0 ≤ (g:ℝ) by positivity]
  by_cases hp1 : m+r+1=k*(r+1)
  · have e : (m:ℝ)+r+1=k*((r:ℝ)+1) := by exact_mod_cast hp1
    rw [e,sub_self]
    positivity
  have l := lt_of_le_of_ne up hp1
  have hp0 := hp
  choose a ac using hp0
  obtain ⟨Y,yp,yg,yd⟩ := FlatKer.exists_family ha hg pp pk ac sn
  have v := (flat_observable_kernel_variance hr (by omega) A c hc ha ht hg hf P ph pp pk hp
    sn l Y yp yg yd).1
  have ck : c*k ≤ 1 := by
    apply le_of_mul_le_mul_right _ kp'
    unfold t at q
    rw [er] at q
    linarith only [q]
  have nn : (n:ℝ) ≤ k := by exact_mod_cast (by omega : n ≤ k)
  have nc : (n:ℝ)*c ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left nn hc.le,ck]
  have b := FlatCeil.purity_ineq h ha ht hg hc Y yp yg nc
  have z : (Real.sqrt k)^2=(k:ℝ) := Real.sq_sqrt kp'.le
  have hz : 8 ≤ Real.sqrt k := by nlinarith [Real.sqrt_nonneg (k:ℝ)]
  apply FlatCeil.number hz _ (by positivity : 0 ≤ (n:ℝ)) hc _ _ b
  · rw [z]
    have g' : (m:ℝ)+r+1+g=k*((r:ℝ)+1) := by exact_mod_cast gs
    have s : (n:ℝ)+g+2=k := by exact_mod_cast ng
    linarith only [s,g']
  · rwa [z]
  · rw [show (Real.sqrt k)^4 = (r:ℝ) by rw [er,show (4:ℕ)=2*2 by rfl,pow_mul,z], z]
    linarith only [v]
