import AFTD.Prelude
import AFTD.Kb.Tcs.FlatTransverseSignedObstruction
import AFTD.Kb.Tcs.FlatTransverseSignedTriangle
import AFTD.Kb.Tcs.FlatTransverseSignedSplit
import AFTD.Kb.Tcs.FlatTransverseResponseOfCompression
import AFTD.Kb.Tcs.FlatTransversePair
import AFTD.Kb.Tcs.FlatTransverseCenteredBound
import AFTD.Kb.Tcs.FlatTransverseJordanEquality
import AFTD.Kb.Tcs.FlatTransverseEnergy
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.FlatObservableTripleEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.Weight

/-!
# flat_transverse_signed_share_residual

Topic: quantum   Node: 684c64751056

Provenance: helper lemma. Helper for the signed commuting margin in OP-4076. Uses the signed triangle estimate and the probe row of the signed obstruction.

For a signed flat transverse pair with r at least 2, cr at least 63, (cr+1)²=r and every doubled commuting share at least (cr+5)/r, write B as the sum of the trace-adjusted anticommutator of a Hermitian X and a centered Hermitian remainder C. If C is nonzero then its residual form plus the squared length of its projection strictly exceeds 4(1+2/r)(rc²+3c−1) times the squared norm of the projection of X. If C is zero then the projection of X vanishes.
-/

open scoped Matrix
open Matrix Finset QUniform FlatAction FlatResidual TransSigned
namespace ShareBound
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A B C U : Fam r m} {c : ℝ} {X : Mat r}

def slice (A : Fam r m) (X : Mat r) (f : Fin m → ℝ) : Mat r :=
  ∑ j, ((f j:ℂ) * (A j * X).trace) • A j

def row (A : Fam r m) (i : Fin m) := fun j => share A j i
def total (A : Fam r m) (j : Fin m) := ∑ i, share A j i

lemma row_nn (A : Fam r m) (i j : Fin m) : 0 ≤ row A i j := by
  unfold row share TransSigned.weight
  split_ifs
  · exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  · exact le_rfl

lemma total_le (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0) (j : Fin m) :
    total A j ≤ 2*(r*c^2+3*c-1) := by
  have e : ∑ i, ∑ k, TransSigned.weight A i j k = (r:ℝ)*c^2+3*c-1 := by
    simp_rw [fun i k => weight_rot A i j k]
    rw [sum_comm]
    exact FlatThird.energy h ha ht hg j
  rw [← e,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  unfold share
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => Complex.normSq_nonneg _)

lemma slice_mul (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hx : X.IsHermitian) (f : Fin m → ℝ) (g : Fin m → ℝ) :
    (slice A X f * slice A X g).trace.re =
      ∑ j, f j * g j * Complex.normSq (A j * X).trace := by
  have e (i : Fin m) : (A i * slice A X g).trace = (g i:ℂ)*(A i * X).trace := by
    simp [slice,Matrix.mul_sum,trace_sum,hg]
  unfold slice at *
  rw [Matrix.sum_mul,trace_sum,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul,e]
  have starj : star (A j * X).trace = (A j * X).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,hx.eq,(ha j).eq,trace_mul_comm]
  have ns : (A j * X).trace*(A j * X).trace = (Complex.normSq (A j * X).trace:ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self,← Complex.star_def,starj]
  rw [mul_mul_mul_comm,ns,← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]

lemma slice_star (ha : ∀ i, (A i).IsHermitian) (hx : X.IsHermitian)
    (f : Fin m → ℝ) : (slice A X f).IsHermitian := by
  have starj (j) : star (A j * X).trace = (A j * X).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,hx.eq,(ha j).eq,trace_mul_comm]
  change (slice A X f)ᴴ = _
  rw [slice,Matrix.conjTranspose_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [conjTranspose_smul,star_mul,starj,(ha j).eq,Complex.star_def,Complex.conj_ofReal,mul_comm]

lemma slice_one (A : Fam r m) (X : Mat r) :
    slice A X (fun _ => 1) = part A X := by simp [slice,part]

lemma slice_dot (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (f : Fin m → ℝ) : (slice A X f * X).trace = (slice A X f * part A X).trace := by
  simp only [slice,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,part_coeff hg]

lemma view (hr : 2 ≤ r) (hp : 0 < c) (h : flat A c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hs : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i))
    (X : Mat r) (g : ℝ) (i : Fin m) :
    A i * proj A (jac A (part A X) g) i = slice A X (row A i) := by
  have e (j : Fin m) := probe_row hr hp h ha ht hg hs j i g
  have pp (Y : Mat r) : part A (jac A Y g i) = part A (A i * Y + Y * A i) := by
    rw [jac,part_sub,part_scale,show part A (1:Mat r) = 0 by simp [part,ht],smul_zero,sub_zero]
  simp only [proj,pp] at *
  have add (f : Fin m → Mat r) : part A (∑ j, f j) = ∑ j, part A (f j) := by
    simp only [part,Matrix.mul_sum,trace_sum,sum_smul]
    rw [sum_comm]
  rw [show part A X = ∑ j, (A j * X).trace • A j from rfl,
    Matrix.mul_sum,Matrix.sum_mul,← sum_add_distrib,add,Matrix.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul,Matrix.smul_mul,← smul_add,part_scale,Matrix.mul_smul,e,smul_smul,mul_comm]
  rfl

lemma contract_view (he : ∀ i, A i * U i = slice A X (row A i)) :
    contract A U = slice A X (total A) := by
  simp only [contract,he,slice,row,total,Complex.ofReal_sum,Finset.sum_mul,sum_smul]
  rw [sum_comm]

lemma sign_bound (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hs : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i))
    (hx : X.IsHermitian) (hu : ∀ i, (U i).IsHermitian)
    (he : ∀ i, A i * U i = slice A X (row A i)) :
    -energy (contract A U) ≤ dotR U (act A U) := by
  have rev (i) : U i * A i = slice A X (row A i) := by
    have e := congrArg Matrix.conjTranspose (he i)
    rwa [conjTranspose_mul,(hu i).eq,(ha i).eq,(slice_star ha hx _).eq] at e
  have nn (i j) : 0 ≤ (U i * (A i * A j * U j)).trace.re := by
    rw [Matrix.mul_assoc (A i),← Matrix.mul_assoc,rev,he,slice_mul ha hg hx]
    exact sum_nonneg fun k _ => mul_nonneg (mul_nonneg (row_nn _ _ _) (row_nn _ _ _))
      (Complex.normSq_nonneg _)
  rw [energy,contract_star ha hu,contract,Matrix.sum_mul,trace_sum,Complex.re_sum,← sum_neg_distrib]
  simp only [dotR,act,Matrix.mul_sum,trace_sum,Complex.re_sum,← sum_neg_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (A i)]
  rcases hs j i with eq|eq
  · rw [eq]
    exact neg_le_self (nn i j)
  · rw [eq,Matrix.neg_mul,Matrix.mul_neg,trace_neg,Complex.neg_re]

lemma residual_data (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hx : X.IsHermitian) (g l : ℝ)
    (lower : ∀ j, l ≤ total A j)
    (he : contract A (proj A (jac A (part A X) g)) = slice A X (total A))
    (ho : ∀ i j, (A i * B j).trace = 0)
    (hj : B-C = jac A X g) :
    let U := proj A (jac A (part A X) g)
    dotR C U = -FlatResidual.cost U ∧
    2*l*energy (part A X) ≤ FlatResidual.cost U ∧
    energy (contract A U) ≤ (r*c^2+3*c-1)*FlatResidual.cost U := by
  intro U
  have hx' : (part A X).IsHermitian := by rw [Matrix.IsHermitian,part_star ha,hx.eq]
  have hu (i) : (U i).IsHermitian := by
    rw [Matrix.IsHermitian,show U i = part A (jac A (part A X) g i) from rfl,
      part_star ha,(jac_star ha hx' g i).eq]
  have hu0 (i) : (U i).trace=0 := part_trace ht _
  have hcost := jac_dot ha hu hu0 hx' g
  rw [dot_comm,proj_cost ha (jac_star ha hx' g) hg] at hcost
  change FlatResidual.cost U = 2*(contract A U * part A X).trace.re at hcost
  change contract A U = _ at he
  rw [he] at hcost
  refine ⟨?_,?_,?_⟩
  · have zero : dotR B U = 0 := by
      simp [dotR,U,proj,part,Matrix.mul_sum,trace_sum,fun i j => (trace_mul_comm (B j) (A i)).trans (ho i j)]
    have e := jac_dot ha hu hu0 hx g
    rw [dot_comm,← hj,dot_sub_l,zero,he,slice_dot hg,← hcost] at e
    exact by linarith only [e]
  · rw [hcost,energy,hx'.eq,← slice_one A X,slice_mul ha hg hx,slice_mul ha hg hx]
    simp only [mul_one,Finset.mul_sum]
    exact sum_le_sum fun j _ => by
      linarith only [mul_le_mul_of_nonneg_right (lower j) (Complex.normSq_nonneg (A j * X).trace)]
  · rw [he,energy,(slice_star ha hx _).eq,hcost,← slice_one A X,slice_mul ha hg hx,slice_mul ha hg hx]
    simp only [mul_one,Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    have hl : 0 ≤ total A j := sum_nonneg fun i _ => row_nn A i j
    have e := mul_le_mul_of_nonneg_right (total_le h ha ht hg j) hl
    have e' := mul_le_mul_of_nonneg_right e (Complex.normSq_nonneg (A j * X).trace)
    linarith only [e']

lemma act_cost_bound (hr : 2 ≤ r) (hp : 0 < c) (h : flat A c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hs : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i))
    (hc : ∀ i, (C i).IsHermitian) :
    FlatResidual.cost (act A C) ≤ (c+(r*c^2+3*c-1)/2)*FlatResidual.cost C +
      c*energy (contract A C) := by
  have eq (j) : act A (act A C) j = (c:ℂ) • (A j * contract A C + C j) - block A C j := by
    have e : act A (act A C) j = ∑ i, avg A (A j * A i) * C i := by
      simp only [act,avg,Matrix.mul_sum,Matrix.sum_mul]
      rw [sum_comm]
      simp only [Matrix.mul_assoc]
    rw [e,block]
    simp_rw [fun i => eq_sub_of_add_eq (channel h (A j * A i))]
    simp only [Matrix.sub_mul,Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,sum_sub_distrib,
      ← smul_sum,sum_add_distrib,hg,ite_smul,one_smul,zero_smul,ite_mul,Matrix.zero_mul,
      Finset.sum_ite_eq,mem_univ,if_true,Matrix.mul_assoc,← Matrix.mul_sum,contract]
  have bound := flat_transverse_signed_triangle hr hp h ha ht hg hs hc
  rw [act_cost ha hc,cost_eq hc]
  rw [cost_eq hc] at bound
  have e : energy (contract A C) =
      ∑ i, (C i * (A i * contract A C)).trace.re := by
    rw [energy,contract_star ha hc,Matrix.sum_mul,trace_sum,Complex.re_sum]
    simp only [Matrix.mul_assoc]
  rw [e]
  simp only [dotR,eq,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_add,trace_sub,trace_smul,trace_add,
    smul_eq_mul,Complex.sub_re,Complex.re_ofReal_mul,Complex.add_re,mul_add,sum_sub_distrib,
    sum_add_distrib,← Finset.mul_sum] at bound ⊢
  linarith only [bound]

lemma nine (B C : Fam r m) (hc : ∀ i, (C i).IsHermitian) :
    0 ≤ 81 * FlatResidual.cost C + 360 * dotR C B + 400 * FlatResidual.cost B := by
  simp only [FlatResidual.cost,dotR,Finset.mul_sum,← sum_add_distrib]
  refine sum_nonneg fun i _ => ?_
  have h := ep ((9:ℂ) • C i + (20:ℂ) • B i)
  have e : ((B i)ᴴ * C i).trace.re = (C i * B i).trace.re := by
    have h' := trace_conjTranspose (C i * B i)
    rw [conjTranspose_mul,(hc i).eq] at h'
    simp [h']
  simp only [energy,conjTranspose_add,conjTranspose_smul,(hc i).eq,star_ofNat,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,trace_add,trace_smul,
    smul_eq_mul,Complex.add_re,Complex.mul_re,e] at h ⊢
  norm_num at h
  linarith

lemma share_numeric {c p r M V N E D L K T Z : ℝ}
    (hc : 0 < c) (hc' : c ≤ 1/64) (hp : p ≤ c)
    (nz : 0 ≤ Z) (nN : 0 ≤ N) (nV : 0 ≤ V) (le : V ≤ N)
    (mv : V ≤ M) (cv : E ≤ p*V) (sg : -E ≤ D)
    (est : K ≤ (c+p/2)*N) (est' : T ≤ (c+p/2)*V+c*E)
    (squares : 0 ≤ 162*(N-V)+360*(L-D)+400*(K+T))
    (ml : 2*((c*r+5)/r)*Z ≤ V)
    (hn : N > 0) (hr : 0 < r) (hu : 63 ≤ c*r)
    (eq : (c*r+1)^2=r) (ep : p=(c*r-1)/r) :
    4*(1+2/r)*p*Z < (1-2*c)*N+2*L+M := by
  have e1 : E ≤ c*V := cv.trans (mul_le_mul_of_nonneg_right hp nV)
  have e2 : c*E ≤ (1/64)*(c*V) :=
    (mul_le_mul_of_nonneg_left e1 hc.le).trans (mul_le_mul_of_nonneg_right hc' (mul_nonneg hc.le nV))
  have e3 : 0 ≤ (1/64-c)*(N-V) := mul_nonneg (by linarith) (by linarith)
  have s1 := mul_le_mul_of_nonneg_right hp nN
  have s2 := mul_le_mul_of_nonneg_right hp nV
  have e4 : (2-11*c)*V < (1-2*c)*N+2*L+M := by
    have pos : 0 < (N-V)/60 + (c*V)/4 := by
      rcases le_or_gt V 0 with h|h
      · nlinarith only [hn,h,nV,show 0 ≤ c*V from mul_nonneg hc.le nV]
      · linarith only [le,mul_pos hc h]
    linarith only [pos,squares,est,est',s1,s2,e1,e2,e3,sg,mv,le,mul_nonneg hc.le nV]
  have hparam : 4*(1+2/r)*p ≤ (2-11*c)*(2*((c*r+5)/r)) := by
    rw [ep]
    field_simp
    nlinarith only [eq,show 0 ≤ c*r*(c*r-35) from mul_nonneg (by linarith) (by linarith)]
  apply lt_of_le_of_lt _ e4
  apply (mul_le_mul_of_nonneg_right hparam nz).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ml (by linarith)

lemma proj_compare (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hc : ∀ i, (C i).IsHermitian) (hu : ∀ i, (U i).IsHermitian)
    (hu' : ∀ i, part A (U i) = U i)
    (hd : dotR C U = -FlatResidual.cost U) :
    FlatResidual.cost U ≤ FlatResidual.cost (proj A C) := by
  have hc' (i) : (proj A C i).IsHermitian := by
    rw [Matrix.IsHermitian,proj,part_star ha,(hc i).eq]
  have hn : 0 ≤ FlatResidual.cost (proj A C + U) := sum_nonneg fun i _ => ep _
  have e : dotR (proj A C) U = dotR C U := by
    refine sum_congr rfl fun i _ => ?_
    rw [proj,self,hu']
  have plus (X Y Z : Fam r m) : dotR (X+Y) Z = dotR X Z + dotR Y Z := by
    simp only [dotR,Pi.add_apply,Matrix.add_mul,trace_add,Complex.add_re,sum_add_distrib]
  rw [cost_eq (B := proj A C + U) (fun i => (hc' i).add (hu i)),plus,dot_comm (proj A C),plus,dot_comm U (_+_),plus,
    dot_comm U (proj A C),e,hd,← cost_eq hc',← cost_eq hu] at hn
  linarith

lemma strict_gap (hr : 2 ≤ r) (hp : 0 < c) (h : flat A c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hs : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i))
    (hbig : 63 ≤ c*r) (hsq : (c*r+1)^2 = r)
    (hshare : ∀ j, (c*r+5)/r ≤ total A j)
    (ho : ∀ i j, (A i * B j).trace = 0)
    (hx : X.IsHermitian) (hc : ∀ i, (C i).IsHermitian) (hz : contract A C = 0)
    (hj : B-C = jac A X (2/r)) (hn : C ≠ 0) :
    4*(1+2/(r:ℝ))*(r*c^2+3*c-1)*energy (part A X) <
      form A C c + FlatResidual.cost (proj A C) := by
  let U := proj A (jac A (part A X) (2/r))
  have hx' : (part A X).IsHermitian := by rw [Matrix.IsHermitian,part_star ha,hx.eq]
  have hu (i) : (U i).IsHermitian := by
    rw [Matrix.IsHermitian,show U i = part A (jac A (part A X) (2/r) i) from rfl,
      part_star ha,(jac_star ha hx' _ _).eq]
  have hv (i) : A i*U i = slice A X (row A i) := view hr hp h ha ht hg hs X (2/r) i
  obtain ⟨hd,ml,cv⟩ := residual_data h ha ht hg hx (2/r) _ hshare (contract_view hv) ho hj
  have mv := proj_compare ha hg hc hu (fun i => part_proj hg _) hd
  have le := mv.trans (proj_le ha hg _)
  have sg := sign_bound ha hg hs hx hu hv
  let W := C+U
  have hw (i) : (W i).IsHermitian := (hc i).add (hu i)
  have plus (Y V Z : Fam r m) : dotR (Y+V) Z = dotR Y Z + dotR V Z := by
    simp only [dotR,Pi.add_apply,Matrix.add_mul,trace_add,Complex.add_re,sum_add_distrib]
  have w : FlatResidual.cost W = FlatResidual.cost C - FlatResidual.cost U := by
    rw [cost_eq hw,show W = C+U from rfl,plus,dot_comm C,plus,dot_comm U (C+U),plus,dot_comm U C,
      hd,← cost_eq hc,← cost_eq hu]
    ring
  have a := nine (act A C) W hw
  have b := nine (-(act A U)) W hw
  have neg : FlatResidual.cost (-act A U) = FlatResidual.cost (act A U) := by
    simp [FlatResidual.cost,energy]
  have neg' : dotR W (-act A U) = -dotR W (act A U) := by
    simp [dotR]
  rw [w,show W=C+U from rfl,plus,symm_act ha hu hc] at a
  rw [neg,neg',w,show W=C+U from rfl,plus] at b
  have est := act_cost_bound hr hp h ha ht hg hs hc
  rw [hz,show energy (0 : Mat r) = 0 by simp [energy],mul_zero,add_zero] at est
  have rr : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have small : c ≤ 1/64 := by
    apply le_of_mul_le_mul_right _ rr
    nlinarith only [hsq,show 0 ≤ (c*r-63)*(c*r+1) from mul_nonneg (by linarith) (by linarith)]
  have pp : (r:ℝ)*c^2+3*c-1=(c*r-1)/r := by
    rw [eq_div_iff rr.ne']
    linear_combination hsq
  have pc : (r:ℝ)*c^2+3*c-1 ≤ c := by rw [pp,div_le_iff₀ rr]; linarith
  unfold form
  exact share_numeric hp small pc (ep _) (cost_pos hn).le (show 0 ≤ FlatResidual.cost U from sum_nonneg fun i _ => ep _) le mv cv sg
    est (act_cost_bound hr hp h ha ht hg hs hu) (by linarith only [a,b]) ml (cost_pos hn) rr hbig hsq pp

end
end ShareBound

open ShareBound in
theorem flat_transverse_signed_share_residual {r m : ℕ} {A B : Fam r m} {c : ℝ}
    (hr : 2 ≤ r) (hbig : 63 ≤ c*r) (hsq : (c*r+1)^2 = r)
    (hab : flat_transverse_pair A B c)
    (hs : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i))
    (hshare : ∀ j, (c*r+5)/r ≤ ∑ i, TransSigned.share A j i)
    {X : Mat r} {C : Fam r m} (hx : X.IsHermitian) (hc : ∀ i, (C i).IsHermitian)
    (hz : contract A C = 0) (hj : B-C = jac A X (2/r)) :
    (C ≠ 0 → 4*(1+2/(r:ℝ))*(r*c^2+3*c-1)*energy (part A X) <
      form A C c + FlatResidual.cost (proj A C)) ∧
    (C = 0 → part A X = 0) := by
  have rr : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hp := pos_of_mul_pos_left (show 0 < c*r by linarith) rr.le
  obtain ⟨ha,ht,hg,hf,hb,hb0,ho,_⟩ := hab
  have h : flat A c := by intro x; simpa only [QUniform.f,Matrix.mul_one] using hf x
  refine ⟨strict_gap hr hp h ha ht hg hs hbig hsq hshare ho hx hc hz hj, ?_⟩
  intro hC
  have hv := view hr hp h ha ht hg hs X (2/r)
  obtain ⟨hd,ml,_⟩ := residual_data h ha ht hg hx (2/r) _ hshare (contract_view hv) ho hj
  rw [hC,show ∀ U : Fam r m, dotR 0 U = 0 by intro U; simp [dotR]] at hd
  by_contra ne
  have pp : 0 < (c*r+5)/r := div_pos (by linarith) rr
  exact (mul_pos (mul_pos (by norm_num) pp) (en ne)).not_ge (ml.trans (by linarith only [hd]))
