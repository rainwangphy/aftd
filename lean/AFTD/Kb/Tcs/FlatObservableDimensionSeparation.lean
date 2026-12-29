import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableUniqueCompletion
import AFTD.Kb.Tcs.FlatObservableResidualStability
import AFTD.Kb.Tcs.FlatObservableSingleCodeSquareRootGap
import AFTD.Kb.Tcs.FlatObservableKernelTraceGap
import AFTD.Kb.Tcs.FlatObservableSingleCodeAdditiveGap
import AFTD.Kb.Tcs.FlatObservableSingleCodeSpectralFloor
import AFTD.Kb.Tcs.FlatObservableFamilyCovariance
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.FlatObservableTripleEnergy
import AFTD.Kb.Tcs.FlatObservableUnitarySymmetryTrace
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy

/-!
# flat_observable_dimension_separation

Topic: quantum   Node: cdfa170d20e0

Provenance: original. Related work: Original, OP-4066. This compares a hypothetical smaller solution with any equality example, including an arbitrary relative unitary rotation. The symmetric tensor criterion for equal fidelities in https://arxiv.org/abs/1102.0948 supplies background. The new bounds use orthogonality of the Kraus matrices, the flatness polarization and the centered two-sided energy estimate.

Let r be a positive integer, m and l natural numbers with l≤m, and 0<d≤c≤1/2. Let A and B be lists of m and l traceless Hermitian complex r by r matrices, with tr(X_i X_j) equal to the Kronecker delta within each list. Assume that for all complex columns x of length r, the sums of (xᴴ X_i x)² for the two lists equal c(xᴴ x)² and d(xᴴ x)² respectively. Write P_X(L)=∑_i tr(X_i L) X_i for X=A,B and use Hilbert–Schmidt norms. Put g=m−l, s=∑_i ‖A_i−P_B(A_i)‖². Then g(1−c+d)²≤4c(1+2cg)s. Moreover for any n orthonormal complex r by r matrices Y_i in the Hilbert–Schmidt inner product satisfying P_A(Y_i)=Y_i, set z=∑_i ‖Y_i−P_B(Y_i)‖². Then (n(c−d)−z)²≤4cs(n+min(2cn²,c(cr+1)n+n²/r)).
-/

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatDistance
noncomputable section
open QUniform FlatAction FlatCov FlatRec FlatKer
set_option maxHeartbeats 2200000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
variable {r m n l : ℕ} {A : Fam r m} {B : Fam r l} {Y : Fam r n} {c d : ℝ}

lemma difference (ha : ∀ i, (A i).IsHermitian)
    (ga : ∀ i j, (A i * A j).trace = if i=j then 1 else 0)
    (B : Fam r l) (nl : n+l ≤ m) :
    ∃ Y : Fam r n, (∀ j, part A (Y j) = Y j) ∧ ortho Y ∧
      ∀ j, part B (Y j) = 0 := by
  let F : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] (Fin l → ℂ) := {
    toFun := fun x j => (B j * synth A x).trace
    map_add' := by intros; ext j; simp [Matrix.mul_add]
    map_smul' := by intros; ext j; simp }
  have hdim := F.finrank_range_add_finrank_ker
  rw [finrank_euclideanSpace_fin] at hdim
  have hr := (LinearMap.range F).finrank_le
  rw [Module.finrank_pi ℂ,Fintype.card_fin] at hr
  have hn : n ≤ Module.finrank ℂ (LinearMap.ker F) := by omega
  let b := stdOrthonormalBasis ℂ (LinearMap.ker F)
  let u (i : Fin n) : EuclideanSpace ℂ (Fin m) := b (i.castLE hn)
  refine ⟨fun i => synth A (u i), ?_, ?_, ?_⟩
  · intro i
    change (∑ j, (A j * synth A (u i)).trace • A j) = ∑ j, u i j • A j
    simp only [synth_coeff ga]
  · intro i j
    rw [synth_inner ha ga]
    have e := b.inner_eq_ite (i.castLE hn) (j.castLE hn)
    simp only [Fin.castLE_inj] at e
    exact e
  · intro i
    have h : F (u i) = 0 := LinearMap.mem_ker.mp (b (i.castLE hn)).property
    have z (j : Fin l) : (B j * synth A (u i)).trace=0 := congrFun h j
    simp [part,z]

lemma cheap (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (hc : 0 < c) (yp : ∀ i, part A (Y i) = Y i) (yo : ortho Y) :
    purityVal Y ≤ 2*c*n^2 := by
  have un (i : Fin n) : energy (Y i)=1 := by simp [energy,yo i i]
  have m (i j : Fin n) : energy ((Y i)ᴴ*Y j) ≤ 2*c := by
    have v := FlatFloor.prod_bound (Matrix.posSemidef_self_mul_conjTranspose (Y j))
      (FlatCeil.observable_max h ha hc (yp i))
    rw [un i,trace_mul_comm (Y j) (Y j)ᴴ] at v
    change _ ≤ 2*c*1*energy (Y j) at v
    rw [un j,mul_one,mul_one] at v
    rw [energy,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      trace_mul_comm (Y j)ᴴ,← Matrix.mul_assoc,Matrix.mul_assoc (Y i*(Y i)ᴴ),
      trace_mul_comm]
    exact v
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, 2*c := sum_le_sum fun i _ => sum_le_sum fun j _ => m i j
    _ = _ := by simp; ring

lemma channel_size (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (yo : ortho Y) :
    ∑ i, energy (FlatCov.applyY Y (A i)) ≤ c*(purityVal Y+n) := by
  have turn (i : Fin m) (j l : Fin n) :
      (((Y j * A i * (Y j)ᴴ)ᴴ) * (Y l * A i * (Y l)ᴴ)).trace =
        (A i * ((Y j)ᴴ * Y l) * A i * ((Y j)ᴴ * Y l)ᴴ).trace := by
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,(ha i).eq, Matrix.mul_assoc]
    rw [trace_mul_comm (Y j)]
    simp only [Matrix.mul_assoc]
  have expand (i : Fin m) : energy (FlatCov.applyY Y (A i)) =
      ∑ l, ∑ j, (A i * ((Y j)ᴴ * Y l) * A i * ((Y j)ᴴ * Y l)ᴴ).trace.re := by
    simp only [energy,FlatCov.applyY,conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum,trace_sum,
      Complex.re_sum,turn]
  have combine (l : Fin n) :
      (∑ i, ∑ j, (A i * ((Y j)ᴴ * Y l) * A i * ((Y j)ᴴ * Y l)ᴴ).trace.re) =
        ∑ j, channelE A ((Y j)ᴴ * Y l) := by
    simp only [channelE,avg,Matrix.sum_mul,trace_sum,Complex.re_sum]
    rw [Finset.sum_comm]
  have pq (j l : Fin n) : channelE A ((Y j)ᴴ * Y l) ≤
      c*(energy ((Y j)ᴴ * Y l) + if j=l then 1 else 0) := by
    rw [cost h ha hg,yo j l]
    refine le_trans (sub_le_self _ (ep _)) (le_of_eq ?_)
    split <;> simp
  simp_rw [expand]
  rw [Finset.sum_comm]
  simp_rw [combine]
  refine le_trans (sum_le_sum (fun l _ => sum_le_sum (fun j _ => pq j l))) (le_of_eq ?_)
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum,sum_add_distrib,purityVal]

def sumPair (A B : Fam r m) := ∑ j, ((A j)ᴴ * B j).trace.re

lemma sumPair_le {s t : ℝ} (F G : Fam r m)
    (hf : sizeSq F ≤ s) (hg : sizeSq G ≤ t) :
    (sumPair F G)^2 ≤ s*t := by
  have hn : 0 ≤ s := (size_nn F).trans hf
  unfold sumPair
  rw [← Complex.re_sum,sq]
  exact (Complex.re_sq_le_normSq _).trans
    ((FlatAction.cs F G).trans (mul_le_mul hf hg (size_nn G) hn))

lemma pairing (h : flat A c) (g : flat B d) (ha : ∀ i,(A i).IsHermitian)
    (hb : ∀ i,(B i).IsHermitian) (ta : ∀ i,(A i).trace=0)
    (gb : ∀ i j,(B i*B j).trace=if i=j then 1 else 0)
    (yp : ∀ i, part A (Y i)=Y i) (yo : ortho Y) :
    sumPair (resid A B) (fun i => FlatCov.applyY (fun j => (Y j)ᴴ) (A i)) -
    sumPair (fun i => FlatCov.applyY Y (B i)) (resid B A) =
      (n:ℝ)*(c-d) - sizeSq (resid Y B) := by
  have yt (i : Fin n) : (Y i).trace=0 := zero_traces ta yp i
  have un (i : Fin n) : energy (Y i) = 1 := by simp [energy,yo i i]
  have first (U : Fam r m) :
      sumPair U (fun i => FlatCov.applyY (fun j => (Y j)ᴴ) (A i)) =
        ∑ j, ((Y j)ᴴ * contract A U (Y j)).trace.re := by
    simp only [sumPair,FlatCov.applyY,contract,conjTranspose_conjTranspose,
      Matrix.mul_sum,trace_sum,Complex.re_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [trace_mul_comm (U i)ᴴ]
    simp only [Matrix.mul_assoc]
  have second (U : Fam r l) :
      sumPair (fun i => FlatCov.applyY Y (B i)) U =
        ∑ j, ((Y j)ᴴ * contract U B (Y j)).trace.re := by
    simp only [sumPair,FlatCov.applyY,contract,conjTranspose_sum,conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.sum_mul,Matrix.mul_sum,trace_sum,Complex.re_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm (Y j),Matrix.mul_assoc ((B i)ᴴ),trace_mul_comm ((B i)ᴴ)]
    simp only [Matrix.mul_assoc]
  have atY (i : Fin n) :
      ((Y i)ᴴ * (FlatCov.applyY A (Y i)-FlatCov.applyY B (Y i))).trace.re =
        c-d - energy (resid Y B i) := by
    have a : FlatCov.applyY A (Y i)=avg A (Y i) := by
      simp only [FlatCov.applyY,avg,fun j => (ha j).eq]
    have b : FlatCov.applyY B (Y i)=avg B (Y i) := by
      simp only [FlatCov.applyY,avg,fun j => (hb j).eq]
    have e (Z : Mat r) : proj B Z=part B Z := by
      simp only [proj,part,fun j => (hb j).eq]
    have q := FlatAction.project hb gb (Y i)
    rw [a,b,eq_sub_of_add_eq (channel h _),eq_sub_of_add_eq (channel g _),
      yt,zero_smul,add_zero,yp]
    simp only [resid,e,projnorm hb gb,Matrix.mul_sub, Matrix.mul_smul, trace_sub,
      trace_smul,smul_eq_mul,q,← ec,un]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul]
    ring
  rw [first,second,← sum_sub_distrib]
  simp only [← Complex.sub_re,← trace_sub,← Matrix.mul_sub,← contract_sub,atY]
  simp only [sizeSq,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_sub]

lemma test (h : flat A c) (g : flat B d) (ha : ∀ i,(A i).IsHermitian)
    (hb : ∀ i,(B i).IsHermitian) (ta : ∀ i,(A i).trace=0)
    (ga : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (gb : ∀ i j,(B i*B j).trace=if i=j then 1 else 0)
    (hd : 0<d) (dc : d ≤ c) (lm : l ≤ m)
    (yp : ∀ i, part A (Y i)=Y i) (yo : ortho Y)
    {v : ℝ} (p : purityVal Y ≤ v) (q : purityVal (fun j => (Y j)ᴴ) ≤ v) :
    ((n:ℝ)*(c-d) - sizeSq (resid Y B))^2 ≤
      4*c*sizeSq (resid A B)*(n+v) := by
  have ao : ortho A := by intro i j; rw [(ha i).eq,ga]
  have bo : ortho B := by intro i j; rw [(hb i).eq,gb]
  have rev : sizeSq (resid B A) ≤ sizeSq (resid A B) := by
    rw [resid_eq ao bo]
    linarith only [show (l:ℝ) ≤ m by exact_mod_cast lm]
  have xv : 0 ≤ v := (show 0 ≤ purityVal Y from
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => ep _).trans p
  have x := sumPair_le (resid A B) (fun i => FlatCov.applyY (fun j => (Y j)ᴴ) (A i))
    (le_refl _) ((channel_size h ha ga (ortho_star yo)).trans
      (mul_le_mul_of_nonneg_left (show purityVal (fun j => (Y j)ᴴ) + n ≤ n+v by linarith only [q]) (hd.trans_le dc).le))
  have y := sumPair_le (fun i => FlatCov.applyY Y (B i)) (resid B A)
    ((channel_size g hb gb yo).trans
      (mul_le_mul_of_nonneg_left (show purityVal Y+n ≤ n+v by linarith only [p]) hd.le)) rev
  have y' := y.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right dc (show 0 ≤ (n:ℝ)+v by positivity)) (size_nn (resid A B)))
  rw [← pairing h g ha hb ta gb yp yo]
  linarith only [x,y',sq_nonneg (sumPair (resid A B)
    (fun i => FlatCov.applyY (fun j => (Y j)ᴴ) (A i)) +
    sumPair (fun i => FlatCov.applyY Y (B i)) (resid B A))]

lemma centered (h : flat A c) (ha : ∀ i,(A i).IsHermitian) (ta : ∀ i,(A i).trace=0)
    (ga : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (hc : 0<c) (hc2 : c ≤ 1/2) (hr : 0 < r)
    (yp : ∀ i, part A (Y i)=Y i) (yo : ortho Y) :
    purityVal Y ≤ c*(c*r+1)*n + (n:ℝ)^2/r := by
  let E := ∑ i, Y i * (Y i)ᴴ
  let Z := E - ((n:ℂ)/r) • (1:Mat r)
  have eh : Eᴴ=E := by simp [E,conjTranspose_sum]
  have et : E.trace=(n:ℂ) := by
    have f (i : Fin n) : (Y i * (Y i)ᴴ).trace=1 := by
      rw [trace_mul_comm,yo i i,if_pos rfl]
    simp [E,trace_sum,f]
  have zt : Z.trace=0 := by
    simp only [Z,trace_sub,trace_smul,et,trace_one,Fintype.card_fin,smul_eq_mul,
      div_mul_cancel₀ _ (by exact_mod_cast hr.ne' : (r:ℂ) ≠ 0),sub_self]
  have zh : Zᴴ=Z := by simp [Z,eh]
  have zz : (Z*E).trace = (energy Z:ℂ) := by
    rw [ec,zh]
    have f (s : ℂ) : (Z*(E-s • (1:Mat r))).trace=(Z*E).trace := by
      rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,trace_sub,trace_smul,zt,smul_zero,sub_zero]
    exact (f ((n:ℂ)/r)).symm
  have eq : purityVal Y = (E*E).trace.re := by
    have f := FlatCov.dsq (fun i => (Y i)ᴴ) (show (1:Mat r).IsHermitian from Matrix.isHermitian_one)
    simp only [mass,conjTranspose_conjTranspose,Matrix.mul_one] at f
    unfold purityVal
    rw [Finset.sum_comm]
    exact f
  have eu : purityVal Y = energy Z+(n:ℝ)^2/r := by
    rw [eq]
    have v : (E*E).trace = ((energy Z+(n:ℝ)^2/r:ℝ):ℂ) := by
      push_cast
      rw [← zz,show Z=E-((n:ℂ)/r) • (1:Mat r) by rfl,Matrix.sub_mul,Matrix.smul_mul,
        Matrix.one_mul,trace_sub,trace_smul,et,smul_eq_mul]
      ring
    rw [v,Complex.ofReal_re]
  have per (i : Fin n) : ((Y i)ᴴ * (Z*Y i)).trace =
      (Z*(Y i*(Y i)ᴴ)).trace := by rw [trace_mul_comm,Matrix.mul_assoc]
  have p : sumPair (FlatGap.aux A Y) (fun i => part A (Z*A i))=energy Z := by
    rw [sumPair,FlatGap.cross ha yp]
    simp_rw [per]
    rw [← Complex.re_sum,← trace_sum,← Matrix.mul_sum]
    have pr := congrArg Complex.re zz
    rw [Complex.ofReal_re] at pr
    exact pr
  have ub : sizeSq (fun i => part A (Z*A i)) ≤ c*(c*r+1)*energy Z := by
    rw [sizeSq,FlatAction.genR h ha ta ga,zt,map_zero,mul_zero,add_zero]
    exact add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hc2]) (ep _))
  have a := sumPair_le (FlatGap.aux A Y) (fun i => part A (Z*A i))
    (FlatGap.dot_norm ha yp yo).le ub
  rw [p] at a
  rw [eu]
  refine add_le_add ?_ le_rfl
  rcases (ep Z).eq_or_lt with hz | hp
  · rw [← hz]; positivity
  apply le_of_mul_le_mul_left _ hp
  linarith only [a]

lemma gap (h : flat A c) (g : flat B d) (ha : ∀ i,(A i).IsHermitian)
    (hb : ∀ i,(B i).IsHermitian) (ta : ∀ i,(A i).trace=0)
    (ga : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (gb : ∀ i j,(B i*B j).trace=if i=j then 1 else 0)
    (hd : 0<d) (dc : d ≤ c) (nl : n+l ≤ m) :
    (n:ℝ)*(1-c+d)^2 ≤ 4*c*(1+2*c*n)*sizeSq (resid A B) := by
  have hc := hd.trans_le dc
  by_cases h0 : n=0
  · rw [h0,Nat.cast_zero,zero_mul]
    exact mul_nonneg (by positivity) (size_nn _)
  obtain ⟨Y,yp,yo,yb⟩ := difference ha ga B nl
  have ey : sizeSq (resid Y B) = n := by
    have z (i : Fin n) : proj B (Y i)=0 := by
      simpa only [part,proj,fun j => (hb j).eq] using yb i
    have un (i : Fin n) : energy (Y i) = 1 := by simp [energy,yo i i]
    simp [sizeSq,resid,z,un]
  have q := FlatDistance.test h g ha hb ta ga gb hd dc (by omega) yp yo (cheap h ha hc yp yo)
    (cheap h ha hc (part_adjoint ha yp) (ortho_star yo))
  rw [ey] at q
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by exact_mod_cast Nat.pos_of_ne_zero h0)
  linarith only [q]

end
end FlatDistance

theorem flat_observable_dimension_separation {r m l : ℕ}
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (B : Fin l → Matrix (Fin r) (Fin r) ℂ)
    (c d : ℝ) (hr : 0 < r) (lm : l ≤ m) (hd : 0 < d) (dc : d ≤ c) (hc2 : c ≤ 1/2)
    (ha : ∀ i,(A i).IsHermitian) (hb : ∀ i,(B i).IsHermitian)
    (ta : ∀ i,(A i).trace=0) (_tb : ∀ i,(B i).trace=0)
    (ga : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (gb : ∀ i j,(B i*B j).trace=if i=j then 1 else 0)
    (fa : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose*A i*x) () ())^2 =
      (c:ℂ)*((x.conjTranspose*x) () ())^2)
    (fb : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose*B i*x) () ())^2 =
      (d:ℂ)*((x.conjTranspose*x) () ())^2) :
    let s := ∑ i, FlatAction.energy (A i - QUniform.part B (A i))
    let g := (m:ℝ)-l
    g*(1-c+d)^2 ≤ 4*c*(1+2*c*g)*s ∧
    ∀ (n : ℕ) (Y : Fin n → Matrix (Fin r) (Fin r) ℂ),
      (∀ i, QUniform.part A (Y i)=Y i) →
      (∀ i j, ((Y i)ᴴ * Y j).trace=if i=j then 1 else 0) →
      ((n:ℝ)*(c-d) - ∑ i, FlatAction.energy (Y i - QUniform.part B (Y i)))^2 ≤
        4*c*s*((n:ℝ)+min (2*c*n^2) (c*(c*r+1)*n+(n:ℝ)^2/r)) := by
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using fa x
  have f : QUniform.flat B d := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using fb x
  have hc := hd.trans_le dc
  have ss {p : ℕ} (V : Fin p → Matrix (Fin r) (Fin r) ℂ) :
      (∑ i, FlatAction.energy (V i - QUniform.part B (V i))) =
      FlatRec.sizeSq (FlatRec.resid V B) := by
    simp only [FlatRec.sizeSq,FlatRec.resid,FlatRec.proj,QUniform.part,fun i => (hb i).eq]
  dsimp only
  rw [ss]
  constructor
  · have p := FlatDistance.gap (n:=m-l) h f ha hb ta ga gb hd dc (by omega)
    rwa [Nat.cast_sub lm] at p
  · intro n Y yp yo
    rw [ss]
    have ap := FlatRec.part_adjoint ha yp
    have ao := FlatRec.ortho_star yo
    exact FlatDistance.test h f ha hb ta ga gb hd dc lm yp yo
      (le_min (FlatDistance.cheap h ha hc yp yo)
        (FlatDistance.centered h ha ta ga hc hc2 hr yp yo))
      (le_min (FlatDistance.cheap h ha hc ap ao)
        (FlatDistance.centered h ha ta ga hc hc2 hr ap ao))
