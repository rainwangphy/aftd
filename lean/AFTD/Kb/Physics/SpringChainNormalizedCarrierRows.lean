import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainQuadraticCarrierRows
import AFTD.Kb.Physics.CradleQuadraticWavePhase
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_normalized_carrier_rows

Topic: classical_mechanics   Node: 924c3b93b937

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Scale the squared frequency by (nB)² and normalize the spectral weights by the first site mass. At the origin the wave estimate bounds the amplitude correction by 10⁶/n. Divide it out using n≥10¹¹.

For a quadratic segment with n≥10¹¹ and B≥16 use dimensionless frequencies Yⱼ=uⱼ/(nB) and weights d₀²V.pⱼ summing to one. There are displacement polynomials pᵢ of degree ≤i taking the spectral row values at Yⱼ². For each i<n the displacement and flux polynomials Rᵢ,Tᵢ of degree ≤2i+1 are even and odd. For |x|≤1 they approximate the cosine and sine of the i-prefix phase with total absolute error ≤E=10⁶(1/n+|x|), and pᵢ(x²) approximates the cosine to 4E. On that interval |Rᵢ|+|Tᵢ|≤3·10⁶ and |pᵢ(x²)|≤10⁷. The weighted sums of the squared pair and of the squared displacement are at most 8 and 32 respectively.
-/

open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 3400
namespace CradlePrepared
open Polynomial

lemma normalize {h x c e : ℝ} (pe : 0 ≤ e) (b : |c| ≤ 1) (a : |h-1| ≤ 1/2)
    (d : |h-1| ≤ e) (w : |h*x-c| ≤ e) : |x-c| ≤ 4*e := by
  have h1 : 1/2 ≤ h := by linarith [(abs_le.mp a).1]
  have r := mul_le_mul d b (abs_nonneg _) pe
  rw [mul_one,←abs_mul] at r
  have m := (abs_sub _ _).trans (add_le_add w r)
  rw [show h*x-c-(h-1)*c=h*(x-c) by ring,abs_mul,abs_of_nonneg (by linarith : 0 ≤ h)] at m
  linarith only [m,mul_le_mul_of_nonneg_right h1 (abs_nonneg (x-c))]

lemma rescale (p : ℝ[X]) (L x : ℝ) :
    (p.comp (C (L^2)*X)).eval x = p.eval (L^2*x) := by simp

end CradlePrepared

theorem spring_chain_normalized_carrier_rows {n : ℕ} {B : ℝ} {b d : ℕ → ℝ}
    (pn : 10^11 ≤ n) (pb : 16 ≤ B) (c : CradleSegment.Chain (2*n) b)
    (g : CradleSegment.Flat n B b) (f : CradleSegment.Profile n b d)
    {u : Fin (n+1) → ℝ} (inj : Function.Injective (fun j => u j^2)) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2)) :
    let L := (n:ℝ)*B
    let P := fun (i : ℕ) (x : ℝ) => ∑ j ∈ Finset.range i, 2*Real.arcsin (L/(2*b (2*j+1))*x)
    let E := fun x : ℝ => 1000000*(1/(n:ℝ)+|x|)
    let w := fun j => d 0^2*V.p j
    let y := fun j => u j/L
    (∑ j, w j)=1 ∧
    ∃ (p : Fin (n+1) → Polynomial ℝ) (R T : ℕ → Polynomial ℝ),
      (∀ i, (p i).natDegree ≤ i.val) ∧ (∀ i j, (p i).eval (y j^2)=V.v i j) ∧
      ∀ i : Fin n,
        (R i.val).natDegree ≤ 2*i.val+1 ∧ (T i.val).natDegree ≤ 2*i.val+1 ∧
        (∀ x : ℝ, (R i.val).eval (-x)=(R i.val).eval x ∧ (T i.val).eval (-x) = -(T i.val).eval x) ∧
        (∀ x : ℝ, |x| ≤ 1 →
          |(R i.val).eval x-Real.cos (P i.val x)|+|(T i.val).eval x-Real.sin (P i.val x)| ≤ E x ∧
          |(p i.castSucc).eval (x^2)-Real.cos (P i.val x)| ≤ 4*E x ∧
          |(R i.val).eval x|+|(T i.val).eval x| ≤ 3000000 ∧ |(p i.castSucc).eval (x^2)| ≤ 10^7) ∧
        (∑ j, w j*(((R i.val).eval (y j))^2+((T i.val).eval (y j))^2)) ≤ 8 ∧
        (∑ j, w j*((p i.castSucc).eval (y j^2))^2) ≤ 32 := by
  intro L P E w y
  have n1 : 1 ≤ n := by omega
  have np : 10^11 ≤ (n:ℝ) := by exact_mod_cast pn
  have lp : 0 < L := by unfold L;positivity
  have pd := f.pos 0 (by omega)
  have pw (j) : 0 ≤ w j := mul_nonneg (sq_nonneg _) (V.pp j).le
  have le : 1000000*(1/(n:ℝ)) ≤ 1/2 := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨p,R,T,dp,vp,row⟩ := spring_chain_quadratic_carrier_rows n1 pb c g f inj u0 V
  let q := fun j => (p j).comp (Polynomial.C (L^2)*Polynomial.X)
  have qx (i) (x : ℝ) : (q i).eval (x^2)=(p i).eval ((L*x)^2) := by
    unfold q
    rw [CradlePrepared.rescale,mul_pow L x]
  have val (i j) : (q i).eval (y j^2)=V.v i j := by
    rw [qx,show L*y j=u j by unfold y;field_simp,vp]
  constructor
  · have h := V.orth 0 0
    simp only [V.init,mul_one,if_true,Fin.val_zero] at h
    unfold w
    rw [←mul_sum,h,mul_one_div_cancel (by positivity : d 0^2 ≠ 0)]
  refine ⟨q,R,T,?_,val,?_⟩
  · intro i
    unfold q
    have z : (Polynomial.C (L^2)*Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    exact Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul (dp i) z).trans (by simp))
  intro i
  let h := Real.sqrt (b (2*i.val+1)/b 1)*(1/d 0)*d i.val
  obtain ⟨dr,dt,ev,small,approx,mass⟩ := row i
  change |h-1| ≤ 1000000*(1/(n:ℝ)) at small
  have bound := small.trans le
  have norm (x : ℝ) : (R i.val).eval x=h*(q i.castSucc).eval (x^2) := by
    rw [qx]
    exact (ev x).1
  have e : (∑ j, w j*(((R i.val).eval (y j))^2+((T i.val).eval (y j))^2)) ≤ 8 := by
    apply mass.le.trans
    have a := c.p (2*i.val+1) (by omega) (by omega)
    have a0 := c.p 1 (by omega) (by omega)
    rw [Real.sq_sqrt (by positivity),←mul_div_assoc,div_le_iff₀ a0]
    have l := (CradlePhase.range_a n1 pb c g 1 (by omega) (by omega)).1
    have t := (CradlePhase.range_a n1 pb c g (2*i.val+1) (by omega) (by omega)).2
    unfold CradlePhase.a at l t
    rw [le_div_iff₀ lp] at l
    rw [div_le_iff₀ lp] at t
    linarith
  refine ⟨dr,dt,?_,?_,e,?_⟩
  · intro x
    exact ⟨by rw [norm,norm,neg_sq],(ev x).2⟩
  · intro x sx
    have err : |(R i.val).eval x-Real.cos (P i.val x)|+|(T i.val).eval x-Real.sin (P i.val x)| ≤ E x :=
      approx x sx
    have dm : |h-1| ≤ E x := small.trans (by unfold E;linarith [abs_nonneg x])
    have pq : |(q i.castSucc).eval (x^2)-Real.cos (P i.val x)| ≤ 4*E x :=
      CradlePrepared.normalize ((abs_nonneg _).trans dm) (Real.abs_cos_le_one _) bound dm
        (by rw [←norm];exact (le_add_of_nonneg_right (abs_nonneg _)).trans err)
    refine ⟨err,pq,?_,?_⟩
    · unfold E at err
      linarith only [err,Real.abs_cos_le_one (P i.val x),Real.abs_sin_le_one (P i.val x),sx,le,
        abs_sub_abs_le_abs_sub ((R i.val).eval x) (Real.cos (P i.val x)),
        abs_sub_abs_le_abs_sub ((T i.val).eval x) (Real.sin (P i.val x))]
    · unfold E at pq
      linarith only [pq,Real.abs_cos_le_one (P i.val x),le,sx,
        abs_sub_abs_le_abs_sub ((q i.castSucc).eval (x^2)) (Real.cos (P i.val x))]
  · apply le_trans _ (show 4*(∑ j, w j*(((R i.val).eval (y j))^2+((T i.val).eval (y j))^2)) ≤ 32 by linarith)
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [norm,mul_pow,←mul_assoc 4,mul_comm 4 (w j),mul_assoc (w j) 4]
    apply mul_le_mul_of_nonneg_left _ (pw j)
    have hh : 1 ≤ 4*h^2 := by nlinarith [(abs_le.mp bound).1]
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ((q i.castSucc).eval (y j^2))),
      sq_nonneg ((T i.val).eval (y j))]
