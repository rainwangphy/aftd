import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableScalarCompressionBound
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.FlatObservableUnitarySymmetryTrace
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization

/-!
# flat_observable_family_covariance

Topic: quantum   Node: cf240734dcd5

Provenance: helper lemma. OP-4066. Joint test for an orthonormal family in the observable space. Derived from the polarized flatness identity.

Let r, m and n be nonnegative integers. Let A be m Hermitian complex r by r matrices with trace(A i times A j) equal to the Kronecker delta. Suppose that c is a positive real and that for every complex column x of length r, the sum over i of (xᴴ A i x)² equals c times (xᴴ x)². Let Y be n complex matrices with trace((Y i)ᴴ Y j) equal to the Kronecker delta, such that Y j equals the sum of trace(A i Y j) times A i over i for every j. Write E for the sum over i of (Y i)ᴴ Y i. Take any complex r by r matrix B, put L = B Bᴴ, and let H be the sum over i,j of the squared absolute value of trace(Y i L (Y j)ᴴ). Then H is at most c times the sum of the following three numbers. The first two are the real parts of trace(E L L) and trace(L L). The third is the real square root of (Re trace(L L) + |trace L|²) times (Re trace(E L E L) + H), with both factors inside the square root.
-/

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatCov
noncomputable section
open QUniform FlatCode FlatAction
set_option maxHeartbeats 1800000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
variable {r m n : ℕ} {A : Fam r m} {Y : Fam r n} {c : ℝ} {L : Mat r}
def mass (Y : Fam r n) := ∑ i, (Y i)ᴴ * Y i
def gram (Y : Fam r n) (L : Mat r) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (Y i * L * (Y j)ᴴ).trace
def channelE (A : Fam r m) (Z : Mat r) : ℝ := (avg A Z * Zᴴ).trace.re
def applyY (Y : Fam r n) (X : Mat r) := ∑ i, Y i * X * (Y i)ᴴ
def test (B : Mat r) (p : Fin r × Fin r) : Mat r := B * Matrix.single p.1 p.2 1 * Bᴴ

lemma cov_test_coeff (B X : Mat r) (p : Fin r × Fin r) :
    (test B p * X).trace = (Bᴴ * X * B) p.2 p.1 := by
  simp only [test, Matrix.mul_assoc]
  rw [trace_mul_comm B, Matrix.mul_assoc, trace_single_mul, one_smul, Matrix.mul_assoc]

lemma cov_test_star (B : Mat r) (p : Fin r × Fin r) :
    (test B p)ᴴ = test B (p.2,p.1) := by
  simp only [test, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_single, star_one, Matrix.mul_assoc]

lemma cov_test_pair (B X Y : Mat r) :
    ∑ p, (test B p * X).trace * ((test B p)ᴴ * Y).trace =
      (Bᴴ * X * B * (Bᴴ * Y * B)).trace := by
  simp only [cov_test_star, cov_test_coeff, Fintype.sum_prod_type]
  simp only [Matrix.trace,
    diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]

lemma cov_trace_cycle (X U T V : Mat r) :
    (X * (U * T * V)).trace = (T * (V * X * U)).trace := by
  rw [← Matrix.mul_assoc X, ← Matrix.mul_assoc X, trace_mul_cycle (X * U) T V,
    trace_mul_comm (V * (X * U)) T, Matrix.mul_assoc V X U]

lemma cov_trace_row (B U V C D X : Mat r) :
    ∑ p, (X * (C * test B p * D)).trace * ((U * test B p * V)ᴴ * X).trace =
      (X * (C * (B * Bᴴ) * Uᴴ) * X * (Vᴴ * (B * Bᴴ) * D)).trace := by
  have h (T : Mat r) : ((U * T * V)ᴴ * X).trace = (Tᴴ * (Uᴴ * X * Vᴴ)).trace := by
    rw [conjTranspose_mul, conjTranspose_mul, ← Matrix.mul_assoc Vᴴ,
      trace_mul_comm _ X, cov_trace_cycle]
  simp_rw [cov_trace_cycle X C, h]
  rw [cov_test_pair]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm Bᴴ, Matrix.mul_assoc D, trace_mul_comm D]
  simp only [Matrix.mul_assoc]

lemma mixed (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i * A j).trace = if i=j then 1 else 0) (B U V C D : Mat r) :
    ∑ p, ((part A (U * test B p * V))ᴴ * part A (C * test B p * D)).trace =
      (avg A (C * (B * Bᴴ) * Uᴴ) * (Vᴴ * (B * Bᴴ) * D)).trace := by
  have h (X Z : Mat r) : ((part A X)ᴴ * part A Z).trace = (Xᴴ * part A Z).trace := by
    rw [part_star ha, FlatAction.self, part_proj hg]
  simp_rw [h]
  simp only [part, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul,
    avg, Matrix.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => cov_trace_row B U V C D (A i)

lemma besselPart (ha : ∀ i, (A i).IsHermitian)
    (yp : ∀ v, part A (Y v)=Y v)
    (yg : ∀ v w, ((Y v)ᴴ*Y w).trace=if v=w then 1 else 0)
    (L : Mat r) :
    ∑ i, Complex.normSq ((Y i)ᴴ*L).trace ≤ energy (part A L) := by
  let Z := part A L
  let f := fun i => ((Y i)ᴴ * L).trace
  let D := ∑ i, f i • Y i
  have hz (i : Fin n) : ((Y i)ᴴ * Z).trace = f i := by
    unfold Z f
    rw [← FlatAction.self,← part_star ha,yp i]
  have hd (i : Fin n) : ((Y i)ᴴ * D).trace = f i := by
    simp [D,Matrix.mul_sum,trace_sum,trace_smul,yg]
  have lin (X : Mat r) : (Dᴴ * X).trace =
      ∑ i, conj (f i) * ((Y i)ᴴ * X).trace := by
    simp only [D,conjTranspose_sum,conjTranspose_smul,Matrix.sum_mul,Matrix.smul_mul,
      trace_sum,trace_smul,smul_eq_mul,Complex.star_def]
  have orth : (Dᴴ * (Z-D)).trace = 0 := by
    have aux (i : Fin n) : ((Y i)ᴴ * (Z-D)).trace = 0 := by
      rw [Matrix.mul_sub,trace_sub,hz,hd,sub_self]
    simp only [lin,aux,mul_zero,sum_const_zero]
  have rev : ((Z-D)ᴴ * D).trace = 0 := by
    have r := Matrix.trace_conjTranspose (Dᴴ * (Z-D))
    rw [conjTranspose_mul,conjTranspose_conjTranspose,orth,star_zero] at r
    exact r
  have normD : (Dᴴ * D).trace = ((∑ i, Complex.normSq (f i) : ℝ) : ℂ) := by
    simp only [lin,hd,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]
  have total : energy Z = energy (Z-D) + ∑ i, Complex.normSq (f i) := by
    apply Complex.ofReal_injective
    rw [ec,Complex.ofReal_add,ec,← normD]
    calc
      _ = (((Z-D)+D)ᴴ * ((Z-D)+D)).trace := by rw [sub_add_cancel]
      _ = _ := by
        rw [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,trace_add,
          trace_add,trace_add,orth,rev,zero_add,add_zero]
  change (∑ i, Complex.normSq (f i)) ≤ energy Z
  rw [total]
  exact le_add_of_nonneg_left (ep _)

lemma small (ha : ∀ i, (A i).IsHermitian)
    (_hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (yp : ∀ v, part A (Y v)=Y v)
    (yg : ∀ v w, ((Y v)ᴴ*Y w).trace=if v=w then 1 else 0)
    (L : Mat r) :
    ∑ i, Complex.normSq (Y i*L).trace ≤ energy (part A L) := by
  have h := besselPart ha yp yg Lᴴ
  rw [← part_star ha,es] at h
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) h
  rw [← conjTranspose_mul,trace_conjTranspose,Complex.star_def,Complex.normSq_conj,
    Matrix.trace_mul_comm]

lemma major (ha : ∀ i, (A i).IsHermitian)
    (_hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (yp : ∀ v, part A (Y v)=Y v)
    (yg : ∀ v w, ((Y v)ᴴ*Y w).trace=if v=w then 1 else 0)
    (L : Mat r) :
    gram Y L ≤ ∑ i, energy (part A (Y i*L)) := by
  unfold gram
  refine sum_le_sum fun i _ => ?_
  refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) (besselPart ha yp yg (Y i*L))
  rw [Matrix.trace_mul_comm (Y i * L)]

lemma cost (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0) (Z : Mat r) :
    channelE A Z = c*(energy Z + Complex.normSq Z.trace) - energy (part A Z) := by
  have e : avg A Z = (c:ℂ) • (Z + Z.trace • 1) - part A Z :=
    eq_sub_of_add_eq (channel h Z)
  have f : (avg A Z * Zᴴ).trace =
      ((c*(energy Z + Complex.normSq Z.trace) - energy (part A Z) : ℝ) : ℂ) := by
    rw [e,Matrix.sub_mul,Matrix.smul_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,
      trace_sub,trace_smul,trace_add,trace_smul,trace_conjTranspose,trace_mul_comm Z,
      trace_mul_comm (part A Z),project ha hg]
    simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_add,ec,
      Complex.normSq_eq_conj_mul_self,smul_eq_mul,Complex.star_def]
    ring
  rw [channelE,f,Complex.ofReal_re]

lemma hsq (Y : Fam r n) (lh : L.IsHermitian) :
    ∑ i, energy (Y i * L) = (mass Y * L * L).trace.re := by
  simp only [mass,Matrix.sum_mul,trace_sum,Complex.re_sum,energy]
  refine sum_congr rfl fun i _ => ?_
  simp only [conjTranspose_mul,lh.eq,Matrix.mul_assoc]
  rw [trace_mul_comm L]
  simp only [Matrix.mul_assoc]

lemma dsq (Y : Fam r n) (lh : L.IsHermitian) :
    ∑ j, ∑ i, energy (Y i * L * (Y j)ᴴ) =
      (mass Y * L * mass Y * L).trace.re := by
  simp only [mass,Matrix.sum_mul,Matrix.mul_sum,trace_sum,Complex.re_sum,energy]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [conjTranspose_mul,conjTranspose_mul,lh.eq,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (Y j)]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm L]
  simp only [Matrix.mul_assoc]

lemma pair_bound (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0) (Y : Fam r n) (lh : L.IsHermitian) :
    (∑ j, ∑ i, channelE A (Y i*L*(Y j)ᴴ)) ≤
      c*((mass Y*L*mass Y*L).trace.re+gram Y L) := by
  rw [← dsq Y lh,gram,sum_comm (f:=fun i j => Complex.normSq (Y i * L * (Y j)ᴴ).trace)]
  simp only [← sum_add_distrib,mul_sum]
  exact sum_le_sum fun j _ => sum_le_sum fun i _ => by
    rw [cost h ha hg]
    exact sub_le_self _ (ep _)

lemma cross_bound (h : flat A c) (hc : 0 < c) (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (yp : ∀ v, part A (Y v)=Y v) (yg : ∀ v w, ((Y v)ᴴ*Y w).trace=if v=w then 1 else 0)
    (lh : L.IsHermitian) :
    (∑ i, channelE A (Y i*L)) ≤
       c*((mass Y*L*L).trace.re+energy (part A L))-gram Y L := by
  simp_rw [cost h ha hg]
  rw [sum_sub_distrib,← mul_sum,sum_add_distrib,hsq Y lh]
  exact sub_le_sub (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (small ha hg yp yg L)) hc.le) (major ha hg yp yg L)

lemma family_bound {ι : Type} [Fintype ι] (X Z : ι → Mat r) {u v : ℝ}
    (hu : ∑ i, energy (X i) ≤ u) (hv : ∑ i, energy (Z i) ≤ v) :
    -Real.sqrt (u*v) ≤ ∑ i, ((X i)ᴴ*Z i).trace.re := by
  let f := (Fintype.equivFin ι).symm
  have e := FlatAction.cs (X ∘ f) (Z ∘ f)
  simp only [Function.comp_apply] at e
  rw [f.sum_comp (fun i => ((X i)ᴴ * Z i).trace), f.sum_comp (fun i => energy (X i)),
    f.sum_comp (fun i => energy (Z i))] at e
  have nu : 0 ≤ u := (sum_nonneg (fun i _ => ep (X i))).trans hu
  have nz : 0 ≤ ∑ i, energy (Z i) := sum_nonneg fun i _ => ep _
  have a := e.trans (mul_le_mul hu hv nz nu)
  rw [← Complex.re_sum]
  apply neg_le.mpr
  apply Real.le_sqrt_of_sq_le
  rw [neg_sq]
  exact le_trans (by rw [Complex.normSq_apply,sq];exact le_add_of_nonneg_right (mul_self_nonneg _)) a

lemma basic_estimate (h : flat A c) (hc : 0 < c) (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (yp : ∀ v, part A (Y v)=Y v) (yg : ∀ v w, ((Y v)ᴴ*Y w).trace=if v=w then 1 else 0)
    (B : Mat r) (bl : B*Bᴴ=L) :
    gram Y L ≤ c*((mass Y*L*L).trace.re+energy L +
       Real.sqrt ((energy L + Complex.normSq L.trace) *
         ((mass Y*L*mass Y*L).trace.re+gram Y L))) := by
  have lh : L.IsHermitian := by rw [← bl]; exact (posSemidef_self_mul_conjTranspose B).1
  let X := fun p => part A (test B p)
  let Z := fun p => part A (applyY Y (test B p))
  have lin (p : Fin r × Fin r) : Z p = ∑ i, part A (Y i * test B p * (Y i)ᴴ) := by
    simp only [Z,applyY,part,Matrix.mul_sum,trace_sum,Finset.sum_smul]
    rw [sum_comm]
  have mx (C D : Mat r) :
      ∑ p, ((X p)ᴴ * part A (C * test B p * D)).trace =
        (avg A (C * L) * (L * D)).trace := by
    simpa only [X,bl,conjTranspose_one,Matrix.one_mul,Matrix.mul_one] using
      mixed ha hg B 1 1 C D
  have ex : ∑ p, energy (X p) ≤ c*(energy L + Complex.normSq L.trace) := by
    have e : ∑ p, ((X p)ᴴ * X p).trace = (avg A L * Lᴴ).trace := by
      simpa only [X,Matrix.one_mul,Matrix.mul_one,lh.eq] using mx 1 1
    have g : ∑ p, energy (X p) = channelE A L := by
      unfold energy channelE
      rw [← Complex.re_sum,e]
    rw [g,cost h ha hg]
    exact sub_le_self _ (ep _)
  have ez : ∑ p, energy (Z p) ≤
      c*((mass Y*L*mass Y*L).trace.re+gram Y L) := by
    refine le_trans (le_of_eq ?_) (pair_bound h ha hg Y lh)
    rw [sum_comm (f:=fun j i => channelE A (Y i*L*(Y j)ᴴ))]
    simp only [energy,lin,conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum,trace_sum,
      Complex.re_sum,channelE]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← Complex.re_sum,mixed ha hg,bl,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,lh.eq]
    simp only [Matrix.mul_assoc,conjTranspose_conjTranspose]
  have corr : ∑ p, ((X p)ᴴ * Z p).trace.re = ∑ i, channelE A (Y i*L) := by
    simp only [lin,Matrix.mul_sum,trace_sum,Complex.re_sum,channelE]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← Complex.re_sum,mx,conjTranspose_mul,lh.eq]
  have cs := family_bound X Z ex ez
  rw [corr,show c * (energy L + Complex.normSq L.trace) *
        (c * ((mass Y * L * mass Y * L).trace.re + gram Y L)) =
      c^2*((energy L + Complex.normSq L.trace) *
        ((mass Y * L * mass Y * L).trace.re + gram Y L)) by ring,
    Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc.le] at cs
  have u := cs.trans (cross_bound h hc ha hg yp yg lh)
  have pl : energy (part A L) ≤ energy L := by
    rw [← sub_nonneg,← projnorm ha hg]
    exact ep _
  linarith only [u,mul_le_mul_of_nonneg_left pl hc.le]

lemma first_moment (Y : Fam r n) (L : Mat r) :
    (mass Y * L).trace.re^2 ≤ (n:ℝ)*gram Y L := by
  let f := fun i => (Y i * L * (Y i)ᴴ).trace.re
  have sumf : (mass Y * L).trace.re = ∑ i, f i := by
    simp only [mass,Matrix.sum_mul,trace_sum,Complex.re_sum,f]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_assoc, trace_mul_comm]
  rw [sumf]
  have e := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=f)
  rw [card_univ,Fintype.card_fin] at e
  unfold gram
  refine e.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg n))
  refine le_trans ?_ (single_le_sum (f:=fun j => Complex.normSq (Y i*L*(Y j)ᴴ).trace)
    (fun j _ => Complex.normSq_nonneg _) (mem_univ i))
  rw [Complex.normSq_apply]
  dsimp [f]
  nlinarith

lemma gram_le (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (yp : ∀ v, part A (Y v)=Y v) (yg : ∀ v w, ((Y v)ᴴ*Y w).trace=if v=w then 1 else 0)
    (lh : L.IsHermitian) :
    gram Y L ≤ (mass Y*L*L).trace.re := by
  rw [← hsq Y lh]
  refine (major ha hg yp yg L).trans (sum_le_sum fun i _ => ?_)
  rw [← sub_nonneg,← projnorm ha hg]
  exact ep _

lemma bound (h : flat A c) (hc : 0 < c) (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (yp : ∀ v, part A (Y v)=Y v) (yg : ∀ v w, ((Y v)ᴴ*Y w).trace=if v=w then 1 else 0)
    (nc : n*c ≤ 1) (B : Mat r) (bl : B*Bᴴ=L) :
    (n:ℝ)*gram Y L ≤ (mass Y*L*L).trace.re+energy L +
       Real.sqrt ((energy L + Complex.normSq L.trace) *
         ((mass Y*L*mass Y*L).trace.re+gram Y L)) := by
  have e := basic_estimate h hc ha hg yp yg B bl
  have g : 0 ≤ gram Y L :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have nn := nonneg_of_mul_nonneg_right (g.trans e) hc
  refine (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg n)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left nn nc

end
end FlatCov

theorem flat_observable_family_covariance {r m n : ℕ}
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (hc : 0 < c)
    (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (Y : Fin n → Matrix (Fin r) (Fin r) ℂ)
    (yp : ∀ j, (∑ i, (A i * Y j).trace • A i) = Y j)
    (yg : ∀ i j, ((Y i).conjTranspose * Y j).trace = if i=j then 1 else 0)
    (B : Matrix (Fin r) (Fin r) ℂ) :
    let L := B * B.conjTranspose
    let E := ∑ i, (Y i).conjTranspose * Y i
    let H := ∑ i, ∑ j, Complex.normSq (Y i * L * (Y j).conjTranspose).trace
    H ≤ c * ((E*L*L).trace.re + (L*L).trace.re +
      Real.sqrt (((L*L).trace.re + Complex.normSq L.trace) * ((E*L*E*L).trace.re+H))) := by
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using hf x
  have v := FlatCov.basic_estimate h hc ha hg (Y:=Y) yp yg B rfl
  rw [FlatAction.energy,(posSemidef_self_mul_conjTranspose B).1.eq] at v
  exact v
