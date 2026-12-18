import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiBackgroundForestRigidity
import AFTD.Kb.Tcs.BonsaiForestOmissions
import AFTD.Kb.Tcs.BonsaiOmissionIntegral
import AFTD.Kb.Tcs.BonsaiFiniteTransportPrefixes
import AFTD.Kb.Tcs.BonsaiForestTransform
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_forest_omission_ray

Topic: combinatorics   Node: 37b361cc76b9

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 and the hook formulation of Corollary 7.7. Used for the uniform high hook window when branch orders are bounded. Experiments 66613 and 66649.

For nonempty equal-size repeated forests U,Y and equal-size backgrounds V,Z inside two rooted ancestor orders, suppose that for every natural number m of repetitions the omission integrals of the two products with parameter N equal to the total forest size plus one agree in every row below N. Then the transforms of the backgrounds are equal for every real z.
-/

open Polynomial
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
namespace BonsaiOmit
open Polynomial Finset
noncomputable section
local notation "R" => Polynomial ℚ
local notation "S" => Polynomial (Polynomial ℚ)
local notation "σ" => (Bivariate.swap : (Polynomial (Polynomial ℚ)) ≃ₐ[ℚ] (Polynomial (Polynomial ℚ)))
variable {n : ℕ} {A B : Fin n → Fin n → Prop} {U V Y Z : Finset (Fin n)}
local notation "om" => bonsai_forest_omissions
def realZ (z : ℝ) : R →+* ℝ := eval₂RingHom (algebraMap ℚ ℝ) z⁻¹

lemma bounds (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :
    (om A U).natDegree ≤ U.card ∧ (σ (om A U)).natDegree ≤ U.card := by
  classical
  unfold bonsai_forest_omissions
  constructor
  · apply natDegree_sum_le_of_forall_le
    intro T _
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.sub_le _ _))
  rw [map_sum]
  apply natDegree_sum_le_of_forall_le
  intro T _
  simp only [map_mul,map_pow,Bivariate.swap_Y,Bivariate.swap_X]
  rw [←C_pow]
  exact (natDegree_mul_C_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.sub_le _ _))

lemma reflect_sum {ι : Type} (s : Finset ι) (f : ι → Polynomial ℝ) (m : ℕ) :
    reflect m (∑ i ∈ s, f i) = ∑ i ∈ s, reflect m (f i) := by
  apply Polynomial.ext
  intro i
  simp only [coeff_reflect,finsetSum_coeff]

lemma one_block (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) (z : ℝ) (hz : z ≠ 0) :
    reflect U.card ((om A U).map (realZ z)) =
      C ((z⁻¹)^U.card) * bonsai_forest_transform A U z := by
  classical
  rw [bonsai_forest_omissions,Polynomial.map_sum,reflect_sum,bonsai_forest_transform,mul_sum]
  refine sum_congr rfl fun T h => ?_
  have l := Finset.card_le_card (mem_powerset.mp h)
  have hq : (realZ z) ((X:R)^(U.card-T.card)) = (z⁻¹)^U.card * z^T.card := by
    rw [map_pow,show realZ z X = z⁻¹ by simp [realZ]]
    conv => rhs; rw [←Nat.sub_add_cancel l,pow_add]
    rw [mul_assoc,←mul_pow,inv_mul_cancel₀ hz,one_pow,mul_one]
  rw [Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,reflect_C_mul_X_pow,revAt_le (Nat.sub_le _ _),
    Nat.sub_sub_self (card_filter_le _ _),←mul_assoc,hq,map_mul]

lemma pow_rev (p : Polynomial ℝ) {d : ℕ} (h : p.natDegree ≤ d) (m : ℕ) :
    reflect (m*d) (p^m) = (reflect d p)^m := by
  induction m with
  | zero => simp [show reflect 0 (1:Polynomial ℝ) = 1 by simpa using reflect_C (1:ℝ) 0]
  | succ m ih =>
    rw [Nat.succ_mul,pow_succ,reflect_mul _ _ (natDegree_pow_le_of_le m h) h,ih,pow_succ]

lemma read_int (p : S) (z : ℝ) (d : ℕ) (deg : p.natDegree ≤ d) :
    realZ z (bonsai_omission_integral (d+1) p) =
      ∫ x in (0:ℝ)..1, (reflect d (p.map (realZ z))).eval x := by
  have eq : p = ∑ i ∈ range (d+1), C (p.coeff i)*X^i :=
    p.as_sum_range_C_mul_X_pow' (by omega)
  conv => rhs; rw [eq,Polynomial.map_sum,reflect_sum]
  simp only [Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,reflect_C_mul_X_pow,
    eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  rw [intervalIntegral.integral_finsetSum]
  · rw [bonsai_omission_integral,_root_.map_sum]
    refine sum_congr rfl fun i hi => ?_
    have id : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [revAt_le id,intervalIntegral.integral_const_mul,integral_pow,_root_.map_mul]
    have e (x : ℚ) : realZ z (C x) = (x:ℝ) := by simp [realZ]
    have f : ((d+1:ℕ):ℚ)-i = ((d-i:ℕ):ℚ)+1 := by rw [Nat.cast_sub id,Nat.cast_succ]; ring
    rw [e,f]
    simp [div_eq_mul_inv]
  intro i _
  exact (by fun_prop : Continuous (fun x : ℝ => realZ z (p.coeff i) * x^revAt d i)).intervalIntegrable _ _

lemma weight_integral (A : Fin n → Fin n → Prop) (U V : Finset (Fin n)) (z : ℝ)
    (hz : z ≠ 0) (m : ℕ) :
    realZ z (bonsai_omission_integral (V.card+m*U.card+1) (om A V * (om A U)^m)) =
      (z⁻¹)^(V.card+m*U.card) * BonsaiRig.integral A U V z m := by
  have d := (bounds A U).1
  have b := (bounds A V).1
  rw [read_int _ _ _ (natDegree_mul_le_of_le b (natDegree_pow_le_of_le m d)),
    Polynomial.map_mul,Polynomial.map_pow,
    reflect_mul _ _ (natDegree_map_le.trans b) (natDegree_pow_le_of_le m (natDegree_map_le.trans d)),
    pow_rev _ (natDegree_map_le.trans d),one_block _ _ _ hz,one_block _ _ _ hz]
  simp only [eval_mul,eval_C,eval_pow,BonsaiRig.integral]
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [pow_add,mul_pow,←pow_mul,mul_comm m]
  ring

lemma recover (p q : S) (d : ℕ) (dp : (σ p).natDegree ≤ d) (dq : (σ q).natDegree ≤ d)
    (h : ∀ j < d+1, (bonsai_omission_integral (d+1) p).coeff j =
        (bonsai_omission_integral (d+1) q).coeff j) :
    bonsai_omission_integral (d+1) p = bonsai_omission_integral (d+1) q := by
  have bound (r : S) (e : (σ r).natDegree ≤ d) :
      (bonsai_omission_integral (d+1) r).natDegree ≤ d := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    refine (natDegree_mul_C_le _ _).trans (natDegree_le_iff_coeff_eq_zero.mpr ?_)
    intro j hj
    rw [←BonsaiJet.transpose,coeff_eq_zero_of_natDegree_lt (e.trans_lt hj),coeff_zero]
  apply Polynomial.ext
  intro j
  by_cases v : j < d+1
  · exact h _ v
  rw [coeff_eq_zero_of_natDegree_lt ((bound _ dp).trans_lt (by omega)),
    coeff_eq_zero_of_natDegree_lt ((bound _ dq).trans_lt (by omega))]

lemma bound (A : Fin n → Fin n → Prop) (U V : Finset (Fin n)) (m : ℕ) :
    (σ (om A V * (om A U)^m)).natDegree ≤ V.card+m*U.card := by
  rw [map_mul,map_pow]
  exact natDegree_mul_le_of_le (bounds A V).2 (natDegree_pow_le_of_le m (bounds A U).2)
end
end BonsaiOmit

theorem bonsai_forest_omission_ray {n : ℕ} {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    {U V Y Z : Finset (Fin n)} (hu : U.Nonempty) (d : U.card = Y.card) (b : V.card = Z.card)
    (same : ∀ m : ℕ, ∀ j < V.card+m*U.card+1,
        (bonsai_omission_integral (V.card+m*U.card+1)
          (bonsai_forest_omissions A V * (bonsai_forest_omissions A U)^m)).coeff j =
        (bonsai_omission_integral (V.card+m*U.card+1)
          (bonsai_forest_omissions B Z * (bonsai_forest_omissions B Y)^m)).coeff j) :
    ∀ z : ℝ, bonsai_forest_transform A V z = bonsai_forest_transform B Z z := by
  have aff : BonsaiRig.affine A B U V Y Z := by
    intro z hz
    refine ⟨0,0,?_⟩
    intro m
    have bd := BonsaiOmit.bound B Y Z m
    rw [←b,←d] at bd
    have v := congrArg (BonsaiOmit.realZ z)
      (BonsaiOmit.recover _ _ _ (BonsaiOmit.bound A U V m) bd (same m))
    rw [BonsaiOmit.weight_integral A U V z hz.ne',d,b,BonsaiOmit.weight_integral B Y Z z hz.ne'] at v
    rw [mul_zero,add_zero,sub_eq_zero]
    exact mul_left_cancel₀ (by positivity) v
  exact (BonsaiRig.separate hA hB hu d b aff).2
