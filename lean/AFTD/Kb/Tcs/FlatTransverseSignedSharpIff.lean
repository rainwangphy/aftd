import AFTD.Prelude
import AFTD.Kb.Tcs.FlatTransverseSignedObstruction
import AFTD.Kb.Tcs.FlatTransverseSignedTriangle
import AFTD.Kb.Tcs.FlatObservableSignedDivisibility
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.FlatObservableTripleEnergy
import AFTD.Kb.Tcs.FlatSignedBinaryNegativeNorm
import AFTD.Kb.Tcs.FlatTransverseSignedShareCongruence
import AFTD.Kb.Tcs.FlatTransverseSignedCommutingMargin
import AFTD.Kb.Tcs.FlatTransversePair
import AFTD.Kb.Tcs.FlatTransverseEnergy
import AFTD.Kb.Tcs.FlatTransverseSignedShareResidual
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.FlatTransverseResponseOfCompression
import AFTD.Kb.Tcs.FlatTransverseJordanEquality
import AFTD.Kb.Tcs.FlatTransverseCenteredBound
import AFTD.Kb.Tcs.FlatTransverseSignedSplit

/-!
# flat_transverse_signed_sharp_iff

Topic: quantum   Node: c7dfd2f9f506

Provenance: original. Related work: OP-4076. Theorem 2 in arXiv:2610.36076 concerns flatness for fixed Pauli selections. The projection obstruction and sufficient margin for signed families in the knowledge base leave a narrow unclassified range.

Let k≥4, r=4^k≥2 and c>0 with cr=2^k−1. Suppose A is a flat family of m traceless trace-orthonormal Hermitian r by r matrices with constant c, with each pair commuting or anticommuting. The following are equivalent. For every B satisfying flat_transverse_pair A B c we have 2c∑ᵢ Re Tr(BᵢBᵢ) ≤ 4 flat_transverse_energy A B, with equality if and only if Bᵢ=AᵢX+XAᵢ for all i for a single traceless Hermitian matrix X trace-orthogonal to every Aᵢ and AᵢAⱼ+AⱼAᵢ. For every j the sum over i of TransSigned.share A j i is strictly greater than rc²+3c−1, where share is twice the sum over k of |Tr(AₖAᵢAⱼ)|² if i,j commute and zero otherwise.
-/

open scoped Matrix
open Matrix Finset QUniform FlatAction FlatResidual TransSigned ShareBound
namespace SignedSharper
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A B C U : Fam r m} {c : ℝ} {X : Mat r}

lemma plus (Y V Z : Fam r m) : dotR (Y+V) Z = dotR Y Z + dotR V Z := by
  simp only [dotR,Pi.add_apply,Matrix.add_mul,trace_add,Complex.add_re,sum_add_distrib]
lemma scale_l (x : ℝ) (Y Z : Fam r m) : dotR ((x:ℂ) • Y) Z = x*dotR Y Z := by
  simp [dotR,Matrix.smul_mul,trace_smul,Finset.mul_sum]
lemma scale_h (x : ℝ) (Y : Fam r m) (h : ∀ i, (Y i).IsHermitian) (i : Fin m) :
    (((x:ℂ) • Y) i).IsHermitian := by
  simp [Matrix.IsHermitian,conjTranspose_smul,(h i).eq]
lemma scale_r (x : ℝ) (Y Z : Fam r m) : dotR Y ((x:ℂ) • Z) = x*dotR Y Z := by
  rw [dot_comm,scale_l,dot_comm]

lemma square (t : ℝ) (B C : Fam r m) (hc : ∀ i, (C i).IsHermitian) :
    0 ≤ t^2 * FlatResidual.cost C + 2*t * dotR C B + FlatResidual.cost B := by
  simp only [FlatResidual.cost,dotR,Finset.mul_sum,← sum_add_distrib]
  refine sum_nonneg fun i _ => ?_
  have h := ep ((t:ℂ) • C i + B i)
  have e : ((B i)ᴴ * C i).trace.re = (C i * B i).trace.re := by
    have h' := trace_conjTranspose (C i * B i)
    rw [conjTranspose_mul,(hc i).eq] at h'
    simp [h']
  simp only [energy,conjTranspose_add,conjTranspose_smul,(hc i).eq,Complex.conj_ofReal,
    Complex.star_def,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,trace_add,trace_smul,
    smul_eq_mul,Complex.add_re,Complex.re_ofReal_mul,e] at h ⊢
  linarith

lemma coupled (hr : 2 ≤ r) (hp : 0 < c) (h : flat A c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hs : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i))
    (hc : ∀ i, (C i).IsHermitian) (hu : ∀ i, (U i).IsHermitian)
    (hz : contract A C = 0) (hd : dotR C U = -FlatResidual.cost U)
    (t x : ℝ) :
    0 ≤ t^2 * (FlatResidual.cost C + (x^2-2*x)*FlatResidual.cost U) +
      2*t * (dotR C (act A C)- x^2 * dotR U (act A U)) +
      (c+((r:ℝ)*c^2+3*c-1)/2)*(FlatResidual.cost C+(x^2+2*x)*FlatResidual.cost U) +
      c*x^2*energy (contract A U) := by
  let S := (x:ℂ) • U
  have h1 (i) : ((C+S) i).IsHermitian := (hc i).add (scale_h x U hu i)
  have h2 (i) : ((C-S) i).IsHermitian := (hc i).sub (scale_h x U hu i)
  have u1 : FlatResidual.cost (C+S) = FlatResidual.cost C + (x^2-2*x)*FlatResidual.cost U := by
    rw [cost_eq h1,cost_eq hc,cost_eq hu,plus,dot_comm C,plus,dot_comm S (C+S),
      plus,dot_comm S C]
    unfold S
    rw [scale_r,scale_l,scale_r,hd,← cost_eq hu]
    ring
  have u2 : FlatResidual.cost (C-S) = FlatResidual.cost C + (x^2+2*x)*FlatResidual.cost U := by
    rw [cost_eq h2,cost_eq hc,cost_eq hu,dot_sub_l,dot_sub_r,dot_sub_r,dot_comm S C]
    unfold S
    rw [scale_r,scale_l,scale_r,hd,← cost_eq hu]
    ring
  have hact : act A S = (x:ℂ) • act A U := by
    ext i : 1
    simp [act,S,Matrix.mul_smul,Finset.smul_sum]
  have mix : dotR (C+S) (act A (C-S)) = dotR C (act A C)- x^2 * dotR U (act A U) := by
    rw [act_sub,hact,plus,dot_sub_r,dot_sub_r]
    unfold S
    rw [scale_r,scale_l,scale_l,scale_r,symm_act ha hu hc]
    ring
  have adj : contract A (C-S) = -(x:ℂ) • contract A U := by
    unfold contract at hz ⊢
    simp only [Pi.sub_apply,Matrix.mul_sub,sum_sub_distrib,S,Pi.smul_apply,Matrix.mul_smul,hz,
      zero_sub,← Finset.smul_sum,neg_smul]
  have en : energy (contract A (C-S)) = x^2 * energy (contract A U) := by
    rw [adj]
    simp [energy,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul,Complex.star_def]
    <;> ring
  have a := square t (act A (C-S)) (C+S) h1
  have b := act_cost_bound (C:=C-S) hr hp h ha ht hg hs h2
  rw [u1,mix] at a
  rw [u2,en] at b
  linarith only [a,b]

lemma coefficients {c r p : ℝ} (hr : 0 < r) (hbig : 15 ≤ c*r) (hsq : (c*r+1)^2=r)
    (h : p=r*c^2+3*c-1) :
    let t := 1-4*c
    let x := 1-6*c
    let a := c+p/2
    let b := t+2*x*(t^2-a)-x^2*(t^2+a+(2*t+c)*p)
    0 < t ∧ 0 < t*(1-2*c)-t^2-a ∧ 0 < b ∧
    4*t*(1+2/r)*p ≤ 2*((c*r+5)/r)*b := by
  let w := c*r-15
  have hw : 0 ≤ w := by unfold w; linarith
  have rw' : r=(w+16)^2 := by rw [show w+16=c*r+1 by unfold w; ring,hsq]
  have cw : c=(w+15)/(w+16)^2 := by rw [← rw',eq_div_iff hr.ne']; unfold w; ring
  have pw : p=(w+14)/(w+16)^2 := by
    rw [← rw',eq_div_iff hr.ne',h]
    unfold w
    linear_combination hsq
  rw [pw,cw,rw']
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  all_goals try apply sub_nonneg.mp
  all_goals field_simp <;> ring_nf <;> positivity

lemma gain {c r p N V M L D E Z : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hbig : 15 ≤ c*r) (hsq : (c*r+1)^2=r)
    (h : p=r*c^2+3*c-1)
    (nN : 0 < N) (nz : 0 ≤ Z) (mv : V ≤ M)
    (hl : 2*((c*r+5)/r)*Z ≤ V) (ec : E ≤ p*V) (sg : -E ≤ D)
    (sq :
      let t := 1-4*c
      let x := 1-6*c
      0 ≤ t^2*(N+(x^2-2*x)*V) + 2*t*(L-x^2*D) + (c+p/2)*(N+(x^2+2*x)*V) + c*x^2*E) :
    4*(1+2/r)*p*Z < (1-2*c)*N+2*L+M := by
  let t := 1-4*c
  let x := 1-6*c
  let a := c+p/2
  let b := t+2*x*(t^2-a)-x^2*(t^2+a+(2*t+c)*p)
  obtain ⟨ht,hd,hb,he⟩ := coefficients hr hbig hsq h
  apply lt_of_mul_lt_mul_left _ ht.le
  have h1 := mul_le_mul_of_nonneg_right he nz
  have h2 := mul_le_mul_of_nonneg_right hl hb.le
  have h3 := mul_le_mul_of_nonneg_left mv ht.le
  have h4 := mul_pos hd nN
  have h5 := mul_le_mul_of_nonneg_left sg (show 0 ≤ 2*t*x^2 from mul_nonneg
    (mul_nonneg (by norm_num) ht.le) (sq_nonneg _))
  have h6 := mul_le_mul_of_nonneg_left ec (show 0 ≤ (2*t+c)*x^2 from mul_nonneg
    (add_nonneg (mul_nonneg (by norm_num) ht.le) hc.le) (sq_nonneg _))
  unfold t x at h5 h6
  dsimp only at sq
  linarith only [sq,h1,h2,h3,h4,h5,h6]


lemma sharper_gap (hr : 2 ≤ r) (hp : 0 < c) (h : flat A c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hs : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i))
    (hbig : 15 ≤ c*r) (hsq : (c*r+1)^2 = r)
    (hshare : ∀ j, (c*r+5)/r ≤ ShareBound.total A j)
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
  have hv (i) : A i*U i = slice A X (ShareBound.row A i) := view hr hp h ha ht hg hs X (2/r) i
  obtain ⟨hd,ml,cv⟩ := residual_data h ha ht hg hx (2/r) _ hshare (contract_view hv) ho hj
  have mv := proj_compare ha hg hc hu (fun i => part_proj hg _) hd
  have le := mv.trans (proj_le ha hg _)
  have sg := sign_bound ha hg hs hx hu hv
  have rr : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  unfold form
  exact gain rr hp hbig hsq rfl (cost_pos hn) (ep _) mv ml cv sg
    (coupled hr hp h ha ht hg hs hc hu hz hd (1-4*c) (1-6*c))


lemma sharper_residual {r m : ℕ} {A B : Fam r m} {c : ℝ}
    (hr : 2 ≤ r) (hbig : 15 ≤ c*r) (hsq : (c*r+1)^2 = r)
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
  refine ⟨sharper_gap hr hp h ha ht hg hs hbig hsq hshare ho hx hc hz hj, ?_⟩
  intro hC
  have hv := view hr hp h ha ht hg hs X (2/r)
  obtain ⟨hd,ml,_⟩ := residual_data h ha ht hg hx (2/r) _ hshare (contract_view hv) ho hj
  rw [hC,show ∀ U : Fam r m, dotR 0 U = 0 by intro U; simp [dotR]] at hd
  by_contra ne
  have pp : 0 < (c*r+5)/r := div_pos (by linarith) rr
  exact (mul_pos (mul_pos (by norm_num) pp) (en ne)).not_ge (ml.trans (by linarith only [hd]))

lemma sharper_margin {r m : ℕ} {A B : Fam r m} {c : ℝ}
    (hr : 2 ≤ r) (hbig : 15 ≤ c*r) (hsq : (c*r+1)^2 = r)
    (hab : flat_transverse_pair A B c)
    (hs : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i))
    (hshare : ∀ j, (c*r+5)/r ≤ ∑ i, TransSigned.share A j i) :
    2*c*(∑ i, (B i * B i).trace.re) ≤ 4 * flat_transverse_energy A B ∧
    (4 * flat_transverse_energy A B = 2*c*(∑ i, (B i * B i).trace.re) ↔
      ∃ X : Mat r, X.IsHermitian ∧ X.trace = 0 ∧ (∀ i, (A i * X).trace = 0) ∧
        (∀ i j, ((A i * A j + A j * A i) * X).trace = 0) ∧
        ∀ i, B i = A i * X + X * A i) := by
  have rr : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hp := pos_of_mul_pos_left (show 0 < c*r by linarith) rr.le
  have htc : 1 < c*r := by linarith
  obtain ⟨X,C,hx,hx0,hc,hz,hj,_,gap,_⟩ := flat_transverse_signed_split hr hp htc hsq hab hs
  obtain ⟨hpos,hzero⟩ := sharper_residual hr hbig hsq hab hs hshare hx hc hz hj
  obtain ⟨ha,ht,hg,hf,hb,hb0,ho,_⟩ := hab
  rw [form_energy ha hb hg ho] at gap
  have scale := (FlatResidual.params rr htc hsq).2.2.2
  have hstrict (hn : C ≠ 0) : 2*c*(∑ i, (B i * B i).trace.re) < 4 * flat_transverse_energy A B := by
    have scal := congrArg (· * energy (part A X)) scale
    linarith only [scal,gap,hpos hn]
  have hrepr (hn : C = 0) : (∀ i, (A i * X).trace = 0) ∧
      (∀ i j, ((A i * A j + A j * A i) * X).trace = 0) ∧
      ∀ i, B i = A i * X + X * A i := by
    have h0 (i) : (A i * X).trace = 0 := by rw [← part_coeff hg X i,hzero hn]; simp
    rw [hn,sub_zero] at hj
    have hjb (i) : B i = A i * X + X * A i := by rw [hj,jac,h0]; simp
    refine ⟨h0,fun i j => ?_,hjb⟩
    rw [← FlatJordan.test,← hjb,ho]
  have back (Y : Mat r) (hy : Y.IsHermitian) (hy0 : Y.trace = 0)
      (h0 : ∀ i, (A i * Y).trace = 0)
      (htest : ∀ i j, ((A i * A j + A j * A i) * Y).trace = 0)
      (he : ∀ i, B i = A i * Y + Y * A i) :
      4 * flat_transverse_energy A B = 2*c*(∑ i, (B i * B i).trace.re) := by
    rw [funext he]
    exact (flat_transverse_jordan_equality A ha ht hg hf Y hy hy0 h0 htest).2.2
  refine ⟨?_,fun eq => ?_,?_⟩
  · by_cases hn : C = 0
    · obtain ⟨h0,hj',hb'⟩ := hrepr hn
      exact (back X hx hx0 h0 hj' hb').ge
    exact (hstrict hn).le
  · exact ⟨X,hx,hx0,hrepr (by by_contra hn; exact (hstrict hn).ne eq.symm)⟩
  · rintro ⟨Y,hy,hy0,h0,hj',hb'⟩
    exact back Y hy hy0 h0 hj' hb'

end
end SignedSharper

open Matrix Finset QUniform

theorem flat_transverse_signed_sharp_iff {r m k : ℕ} {A : Fam r m} {c : ℝ}
    (hk : 4 ≤ k) (hr : 2 ≤ r) (hr' : r=4^k) (hp : 0 < c) (hc : c*r=2^k-1)
    (h : flat A c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hs : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i)) :
    (∀ B : Fam r m, flat_transverse_pair A B c →
      2*c*(∑ i, (B i * B i).trace.re) ≤ 4 * flat_transverse_energy A B ∧
      (4 * flat_transverse_energy A B = 2*c*(∑ i, (B i * B i).trace.re) ↔
        ∃ X : Mat r, X.IsHermitian ∧ X.trace = 0 ∧ (∀ i, (A i * X).trace = 0) ∧
          (∀ i j, ((A i * A j + A j * A i) * X).trace = 0) ∧
          ∀ i, B i = A i * X + X * A i)) ↔
    ∀ j, r*c^2+3*c-1 < ∑ i, TransSigned.share A j i := by
  have large : 15 ≤ c*r := by
    rw [hc]
    have a := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hk
    norm_num at a
    linarith
  have sq : (c*r+1)^2=r := by
    rw [hc,sub_add_cancel,← pow_mul,mul_comm k 2,pow_mul,hr']
    norm_num
  have rr : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  constructor
  · intro H j
    by_contra! g
    obtain ⟨B,hB,s⟩ := flat_transverse_signed_obstruction hr hp (by linarith) sq h ha ht hg hs j g
    exact s.not_ge (H B hB).1
  · intro lower B hB
    apply SignedSharper.sharper_margin hr large sq hB hs
    intro j
    obtain ⟨z,hz⟩ := flat_transverse_signed_share_congruence (show 3 ≤ k by omega) hr hr' hp hc
      h ha ht hg hs j
    have he : (r:ℝ)*(r*c^2+3*c-1) = c*r-1 := by linear_combination sq
    have h1 := mul_lt_mul_of_pos_left (lower j) rr
    rw [he,hz,hc] at h1
    have a : (8:ℤ) ∣ (2:ℤ)^k := pow_dvd_pow 2 (show 3 ≤ k by omega)
    obtain ⟨v,hv⟩ := a
    have e : (2:ℝ)^k = 8*(v:ℝ) := by exact_mod_cast hv
    rw [e] at h1
    have a' : 8*v-1-1 < 8*z+4 := by exact_mod_cast h1
    have le : v ≤ z := by omega
    rw [div_le_iff₀ rr,mul_comm (∑ i, TransSigned.share A j i) (r:ℝ),hz,hc,e]
    linarith only [show (v:ℝ) ≤ z by exact_mod_cast le]
