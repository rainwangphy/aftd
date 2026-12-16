import AFTD.Prelude
import AFTD.Kb.Physics.CradleNegativeKernelRowIncrement
import AFTD.Kb.Physics.SpringChainNegativeKernelRecursion
import AFTD.Kb.Physics.SpringChainQuadraticBandPolynomials
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainQuadraticOffGridResponse
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_negative_response_rows

Topic: classical_mechanics   Node: d2cf7ef59f66

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Use the negative prefix recursion on every row and the dimensionless off-grid bounds. The kernel and next displacement increments are controlled by complementary factors t and y. On the unshifted high set use the exact flux energy and row norm.

Consider normalized quadratic data B≥16, snB=1 on nonnegative injective squared nodes x starting at zero and interpolating rows p with their degree bounds. For t>0 each pᵢ(−t²) is positive and one can take D₀=0 and for i>0 Dᵢ of lower degree reproducing normalized evaluation at −t² with t² times its squared norm bounded by the preceding stiffness. With H=d₀² one has (t+y)|Dᵢ(y²)|≤512H for y∈[0,1]. For 0≤z≤16 V.p and index sets P,J assume 0≤Y≤1, j≤20nY and nHz≤1024 on J, and Y²=x≥1/4 on P minus J. Then the rows Aᵢ=z pᵢ(Y²) Dᵢ(Y²) start at zero, have increments bounded by 10¹²/n and entries by 10¹²/(j+nt) on J, with sum of absolute values ≤10⁶ on P minus J.
-/

open Finset CradleScale Polynomial
set_option maxHeartbeats 3000000
namespace CradleResponse
open CradleCuts hiding P
variable {n : ℕ} {H t : ℝ} {x w : Vec n} {p D : ℝ[X]}

lemma mass (ph : 0 < H) (pw : ∀ j, 0 ≤ w j) (px : ∀ j, 0 ≤ x j)
    (ep : H * E w (ev x p) ≤ 4)
    (ed : ∑ j, w j*x j*(D.eval (x j))^2 ≤ H)
    (Y z : Vec n) (scale : ∀ j, 0 ≤ z j ∧ z j ≤ 16*w j)
    (R : Finset (Fin (n+1))) (high : ∀ j ∈ R, 1/4 ≤ x j ∧ Y j^2=x j) :
    ∑ j ∈ R, |z j*p.eval (Y j^2)*D.eval (Y j^2)| ≤ 10^6 := by
  have a := sum_le_sum_of_subset_of_nonneg (f:=fun j => w j*(p.eval (x j))^2)
    (subset_univ R) (fun j _ _ => mul_nonneg (pw j) (sq_nonneg _))
  have b := sum_le_sum_of_subset_of_nonneg (f:=fun j => w j*x j*(D.eval (x j))^2)
    (subset_univ R) (fun j _ _ => mul_nonneg (mul_nonneg (pw j) (px j)) (sq_nonneg _))
  have small := (mul_le_mul_of_nonneg_left a ph.le).trans ep
  apply le_of_mul_le_mul_left _ ph
  rw [mul_sum]
  calc
    _ ≤ ∑ j ∈ R, (8*H^2*(w j*p.eval (x j)^2)+32*(w j*x j*D.eval (x j)^2)) := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨l,r⟩ := high j hj
      rw [r,abs_mul,abs_mul,abs_of_nonneg (scale j).1]
      have sq := mul_nonneg (pw j) (sq_nonneg (H*|p.eval (x j)|-|D.eval (x j)|))
      rw [sub_sq,mul_pow,sq_abs,sq_abs] at sq
      linarith only [sq,mul_le_mul_of_nonneg_right l (mul_nonneg (pw j)
        (sq_nonneg (D.eval (x j)))),mul_le_mul_of_nonneg_right (scale j).2
          (show 0 ≤ H*|p.eval (x j)| * |D.eval (x j)| by positivity)]
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      linarith only [mul_le_mul_of_nonneg_left small ph.le,b.trans ed,ph]

lemma point {y p D z n j : ℝ} (_ph : 0 < H) (pt : 0 < t) (pn : 0 < n) (py : 0 ≤ y)
    (jn : j ≤ 20*n*y) (pz : 0 ≤ z) (sz : n*(H*z) ≤ 1024)
    (sp : |p| ≤ 128) (sd : (t+y)*|D| ≤ 512*H) :
    (j+n*t)*|z*p*D| ≤ 10^12 := by
  rw [abs_mul,abs_mul,abs_of_nonneg pz]
  calc
    _ ≤ (20*n*(t+y))*(z*128*|D|) := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · linarith only [jn,mul_nonneg pn.le pt.le]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sp pz) (abs_nonneg _)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left sd (mul_nonneg pn.le pz),sz]
end CradleResponse

theorem spring_chain_negative_response_rows {n : ℕ} {B s t : ℝ} {b d : ℕ → ℝ}
    (pn : 1 ≤ n) (pb : 16 ≤ B) (c : CradleSegment.Chain (2*n) b)
    (g : CradleSegment.Flat n B b) (f : CradleSegment.Profile n b d) (ps : 0 < s)
    (ns : s*((n:ℝ)*B)=1) {x : Fin (n+1) → ℝ} (hx : Function.Injective x)
    (px : ∀ j, 0 ≤ x j) (x0 : x 0=0)
    (V : CradleCuts.Spectral x (fun i => d i.val^2)
      (fun i => (s*CradleSegment.edge b d i.val)^2))
    {p : Fin (n+1) → Polynomial ℝ}
    (dp : ∀ i, (p i).natDegree ≤ i.val) (vp : ∀ i j, (p i).eval (x j)=V.v i j) (pt : 0 < t) :
    ∃ D : Fin (n+1) → Polynomial ℝ, D 0=0 ∧
      (∀ i : Fin n, 0 < (p i.succ).eval (-(t^2)) ∧ (D i.succ).natDegree < i.succ.val ∧
        (∀ r : Polynomial ℝ, r.natDegree < i.succ.val →
          CradleScale.proj x V.p r (D i.succ)=r.eval (-(t^2))/(p i.succ).eval (-(t^2))) ∧
        t^2*CradleScale.E V.p (CradleScale.ev x (D i.succ)) ≤ (s*CradleSegment.edge b d i.val)^2) ∧
      (∀ y : ℝ, 0 ≤ y → y ≤ 1 → ∀ i, (t+y)*|(D i).eval (y^2)| ≤ 512*d 0^2) ∧
      ∀ (P J : Finset (Fin (n+1))) (Y z : Fin (n+1) → ℝ),
        (∀ j, 0 ≤ z j ∧ z j ≤ 16*V.p j) →
        (∀ j ∈ J, 0 ≤ Y j ∧ Y j ≤ 1 ∧ (j.val:ℝ) ≤ 20*n*Y j ∧ n*(d 0^2*z j) ≤ 1024) →
        (∀ j ∈ P \ J, 1/4 ≤ x j ∧ Y j^2=x j) →
        let A := fun i j => z j*(p i).eval (Y j^2)*(D i).eval (Y j^2)
        (∀ j, A 0 j=0) ∧
        (∀ i : Fin n, ∀ j ∈ J, (n:ℝ)*|A i.succ j-A i.castSucc j| ≤ 10^12) ∧
        (∀ i, ∀ j ∈ J, ((j.val:ℝ)+n*t)*|A i j| ≤ 10^12) ∧
        (∀ i, ∑ j ∈ P \ J, |A i j| ≤ 10^6) := by
  let H := d 0^2
  let m := fun i : Fin (n+1) => d i.val^2
  let k := fun i : Fin n => (s*CradleSegment.edge b d i.val)^2
  have ph : 0 < H := pow_pos (f.pos _ (by omega)) 2
  have np : 0 < (n:ℝ) := by exact_mod_cast pn
  obtain ⟨mm,kk,band⟩ := spring_chain_quadratic_band_polynomials pn pb c g f ps ns hx V dp vp
  obtain ⟨D,a,zero,pos,ker,step,sz⟩ := spring_chain_negative_kernel_recursion V hx px x0 dp vp pt ph
    (fun i => (mm i).2) (fun i => (kk i).2)
  have size (y : ℝ) (py : 0 ≤ y) (uy : y ≤ 1) (i) :
      (t+y)*|(D i).eval (y^2)| ≤ 512*H := by
    cases i using Fin.cases with
    | zero => rw [zero,eval_zero,abs_zero,mul_zero];positivity
    | succ i => exact sz i y py ((band y py uy).1 _) ((band y py uy).2 _)
  refine ⟨D,zero,fun i => ⟨(pos i.succ).1,(ker i).1,(ker i).2.1,(ker i).2.2.1⟩,
    size,?_⟩
  intro P J Y z scale low high A
  refine ⟨fun j => by simp [A,zero],?_,?_,?_⟩
  · intro i j hj
    obtain ⟨py,uy,_,w⟩ := low j hj
    obtain ⟨sp,sf⟩ := band _ py uy
    have h := cradle_negative_kernel_row_increment pt ph py (V.hm i.castSucc).le (mm _).2
      (kk i).1 (sp i.castSucc) (sp i.succ) (sf i) (size _ py uy i.castSucc)
      (pos i.succ).2.1 (pos i.succ).2.2 rfl (step i).1
      ((CradleOff.exact_row V hx dp vp).2 i (Y j^2)) ((step i).2 _ (sq_nonneg (Y j)))
    unfold A
    rw [mul_assoc,mul_assoc (z j),←mul_sub,abs_mul,abs_of_nonneg (scale j).1]
    change (n:ℝ)*(H*z j) ≤ 1024 at w
    linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg np.le (scale j).1),w]
  · intro i j hj
    obtain ⟨py,uy,jy,w⟩ := low j hj
    exact CradleResponse.point ph pt np py jy (scale j).1 w ((band _ py uy).1 _) (size _ py uy _)
  intro i
  have ep : E V.p (ev x (p i))=1/m i := by
    simp only [E,ev,vp,pow_two,←mul_assoc,V.orth,if_true,m]
  have h : H * E V.p (ev x (p i)) ≤ 4 := by
    rw [ep,mul_one_div,div_le_iff₀ (V.hm i)]
    have l : H/4 ≤ m i := (mm i).1
    linarith only [l]
  apply CradleResponse.mass ph (fun j => (V.pp j).le) px h _ Y z scale _ high
  cases i using Fin.cases with
  | zero => simp [zero];exact ph.le
  | succ i => exact (ker i).2.2.2.trans (kk i).2
