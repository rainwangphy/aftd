import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainDiscrepancyStability
import AFTD.Kb.Physics.SpringChainMomentStability
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_relative_moment_transport

Topic: classical_mechanics   Node: eba7306f41d4

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Let V and W be spectral data of free chains on n+1 sites for n≥1 with strictly increasing squared frequency lists x,y starting at zero. Let z have the same moments through n on x as c times W.p on y, with c>0 and c times W.p at zero times the product of nonzero y values equal to the analogous product for V. Suppose for each i the sum over j≠i of (|yᵢ−xᵢ|+|yⱼ−xⱼ|)/|yᵢ−yⱼ| is at most one half. The j=i summand in Lean is zero. Then there is a matrix B with all row and column sums of absolute values at most three. For any vector h, z+V.p·(Bh) on x and c W.p·(1+h) on y have identical moments through degree n. Here multiplication by an endpoint weight vector is componentwise.
-/

namespace CradleTransfer
open CradleScale CradleCuts Finset Polynomial
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ} {x y z m M : Vec n} {k K : Fin n → ℝ} {c : ℝ}
  {V : Spectral x m k} {W : Spectral y M K}

def size (x y : Vec n) (i j : Fin (n+1)) :=
  (|y i-x i|+|y j-x j|)/|y i-y j|

theorem pos (x y : Vec n) (i j) : 0 ≤ size x y i j := by unfold size; positivity

theorem ratio (V : Spectral x m k) (W : Spectral y M K) (hn : 0 < n)
    (hx : StrictMono x) (hy : StrictMono y) (x0 : x 0 = 0) (y0 : y 0 = 0)
    (pc : 0 < c) (scale : c*(W.p 0*CradleWave.P y) = V.p 0*CradleWave.P x) (i j) :
    |c*W.p i*(Lagrange.basis univ x j).eval (y i)/V.p j| =
      (∏ l ∈ univ.erase j, |y i-x l|) / ∏ l ∈ univ.erase i, |y i-y l| := by
  have u : c*W.p i*scaleP y i = V.p j*scaleP x j := by
    rw [mul_assoc,product_identity W hn y0 hy,product_identity V hn x0 hx,scale]
  have dp (l) (s : Vec n) (e : StrictMono s) : 0 < scaleP s l := prod_pos fun r hr =>
    abs_pos.mpr (sub_ne_zero.mpr (e.injective.ne (Ne.symm (mem_erase.mp hr).1)))
  have a : |(Lagrange.basis univ x j).eval (y i)| =
      (scaleP x j)⁻¹ * ∏ l ∈ univ.erase j, |y i-x l| := by
    simp only [Lagrange.basis,Lagrange.basisDivisor,eval_prod,eval_mul,eval_C,eval_sub,eval_X,
      abs_prod,abs_mul,abs_inv,prod_mul_distrib,prod_inv_distrib,scaleP]
  rw [abs_div,abs_mul,abs_of_pos (mul_pos pc (W.pp i)),abs_of_pos (V.pp j),a]
  let A := ∏ l ∈ univ.erase j, |y i-x l|
  change c*W.p i*((scaleP x j)⁻¹*A)/V.p j = A/scaleP y i
  field_simp [(V.pp j).ne',(dp j x hx).ne',(dp i y hy).ne']
  linarith only [congrArg (fun q => q*A) u]

theorem estimates (i) (hy : StrictMono y)
    (small : ∑ j, size x y i j ≤ 1/2) (j) :
    (∏ l ∈ univ.erase j, |y i-x l|) / (∏ l ∈ univ.erase i, |y i-y l|) ≤
      (if i=j then 2 else 0) + 2*size x y i j := by
  have bd (S : Finset (Fin (n+1))) (le : S ⊆ univ.erase i) :
      (∏ l ∈ S, |y i-x l|)/(∏ l ∈ S, |y i-y l|) ≤ 2 := by
    have t : ∑ l ∈ S, size x y i l ≤ 1/2 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun l _ _ => pos x y i l)).trans small
    rw [←prod_div_distrib]
    calc
      _ ≤ ∏ l ∈ S, (1+size x y i l) := by
        apply prod_le_prod (fun _ _ => by positivity)
        intro l hl
        have h := abs_pos.mpr (sub_ne_zero.mpr (hy.injective.ne (Ne.symm (mem_erase.mp (le hl)).1)))
        unfold size
        rw [div_le_iff₀ h,add_mul,div_mul_cancel₀ _ h.ne']
        linarith only [abs_sub_le (y i) (y l) (x l), abs_nonneg (y i-x i)]
      _ ≤ Real.exp (∑ l ∈ S, size x y i l) := Real.prod_one_add_le_exp_sum S (pos x y i)
      _ ≤ Real.exp (1/2) := Real.exp_le_exp.mpr t
      _ ≤ 2 := (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2)
           (by norm_num)).trans (by norm_num)
  by_cases h : i=j
  · subst j
    simp only [if_true]
    exact (bd _ (Subset.refl _)).trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (pos x y _ _)))
  rw [if_neg h,zero_add]
  let S := (univ.erase i).erase j
  rw [←prod_erase_mul _ _ (show i ∈ univ.erase j by simp [h]),
    ←prod_erase_mul (univ.erase i) (fun l => |y i-y l|) (by simp [Ne.symm h] : j ∈ univ.erase i),
    Finset.erase_right_comm (a:=j) (b:=i),mul_div_mul_comm]
  apply mul_le_mul (bd S (erase_subset _ _)) _ (by positivity) (by norm_num)
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _)

end
end CradleTransfer
open Finset Polynomial
set_option maxHeartbeats 1600000

theorem spring_chain_relative_moment_transport {n : ℕ} (hn : 0 < n)
    {x y z m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ} {c : ℝ}
    (V : CradleCuts.Spectral x m k) (W : CradleCuts.Spectral y M K)
    (hx : StrictMono x) (hy : StrictMono y) (x0 : x 0 = 0) (y0 : y 0 = 0)
    (pc : 0 < c) (scale : c*(W.p 0*CradleWave.P y) = V.p 0*CradleWave.P x)
    (mom : CradleScale.moments n x z y (CradleScale.wf W c))
    (small : ∀ i, (∑ j, (|y i-x i|+|y j-x j|)/|y i-y j|) ≤ 1/2) :
    ∃ B : Fin (n+1) → Fin (n+1) → ℝ,
      (∀ j, ∑ i, |B j i| ≤ 3) ∧ (∀ i, ∑ j, |B j i| ≤ 3) ∧
      ∀ h : Fin (n+1) → ℝ, CradleScale.moments n x
        (fun j => z j + V.p j * ∑ i, B j i*h i)
        y (fun i => c*W.p i*(1+h i)) := by
  let B := fun j i => c*W.p i*(Lagrange.basis univ x j).eval (y i)/V.p j
  have hf (i j) : |B j i| ≤ (if i=j then 2 else 0) + 2*CradleTransfer.size x y i j := by
    unfold B
    rw [CradleTransfer.ratio V W hn hx hy x0 y0 pc scale]
    exact CradleTransfer.estimates i hy (small i) j
  have hs (i j) : CradleTransfer.size x y i j = CradleTransfer.size x y j i := by
    unfold CradleTransfer.size;rw [add_comm,abs_sub_comm (y i) (y j)]
  refine ⟨B,?_,?_,?_⟩
  · intro j
    refine (sum_le_sum fun i _ => hf i j).trans ?_
    simp only [sum_add_distrib,←mul_sum,hs _ j]
    have h : ∑ i, CradleTransfer.size x y j i ≤ 1/2 := small j
    rw [sum_ite_eq',if_pos (mem_univ _)]
    linarith
  · intro i
    refine (sum_le_sum fun j _ => hf i j).trans ?_
    rw [sum_add_distrib,←mul_sum,sum_ite_eq,if_pos (mem_univ _)]
    have h : ∑ j, CradleTransfer.size x y i j ≤ 1/2 := small i
    linarith
  intro h f df
  have d : f.degree < (univ : Finset (Fin (n+1))).card :=
    (degree_le_natDegree).trans_lt (by simp only [card_univ,Fintype.card_fin,Nat.cast_withBot,WithBot.coe_lt_coe];omega)
  have rep (i) : (∑ j, f.eval (x j)*(Lagrange.basis univ x j).eval (y i)) = f.eval (y i) := by
    have w := congrArg (Polynomial.eval (y i)) (Lagrange.eq_interpolate hx.injective.injOn d).symm
    simpa only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C] using w
  simp only [add_mul,sum_add_distrib]
  rw [mom f df]
  have eq : (∑ j, V.p j*(∑ i, B j i*h i)*f.eval (x j)) = ∑ i, c*W.p i*h i*f.eval (y i) := by
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [←rep,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold B
    field_simp [(V.pp j).ne']
  rw [eq,←sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold CradleScale.wf;ring
