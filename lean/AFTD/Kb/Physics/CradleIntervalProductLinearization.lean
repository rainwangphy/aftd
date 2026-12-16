import AFTD.Prelude
import AFTD.Kb.Physics.CradleIntervalPoleBound
import AFTD.Kb.Physics.CradlePairedProductLinearization
import AFTD.Kb.Physics.CradleCauchyDifferenceBound
import AFTD.Kb.Physics.CradleLogNormFirstVariation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cradle_interval_product_linearization

Topic: classical_mechanics   Node: c5da78034955

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Apply the interval pole bound at x and −x, and reuse the squared reciprocal estimate and logarithmic Taylor argument of cradle_paired_product_linearization. Only the linear part needs cancellation. Absorb C into the smallness threshold for exponentiation.

Let y be n+1 nonnegative frequencies spaced by G≥3200C per index, C≥1. Let x≥0 have distance ≥G from each frequency. Shift y to v by at most four at each index with signed shift sum of magnitude ≤C√m on every interval of m indices. For p=∏ |x²−yᵢ²|/|x²−vᵢ²| one has |p−1|≤48C/G and the difference between p−1 and ∑(vᵢ−yᵢ)(1/(x−yᵢ)+1/(−x−yᵢ)) has magnitude ≤5000(C/G)².
-/

open Finset
set_option maxHeartbeats 3600000
namespace CradleIntervalProduct
variable {n : ℕ} {y v : Fin (n+1) → ℝ} {x G : ℝ}

theorem single (pg : 3200 ≤ G) (far : ∀ i, G ≤ |x-y i|)
    (sep : ∀ i j, i ≠ j → G ≤ |y i-y j|)
    (short : ∀ i, |v i-y i| ≤ 4) :
    (∀ i, x ≠ y i ∧ x ≠ v i) ∧
    |∑ i, ((Real.log |x-y i|-Real.log |x-v i|) - (v i-y i)*(1/(x-y i)))| ≤ 128/G^2 := by
  have pG : 0 < G := by linarith
  have d (r s : ℝ) (h : G ≤ |r-s|) : 1 ≤ |r/G-s/G| := by
    rw [←sub_div,abs_div,abs_of_pos pG,le_div_iff₀ pG,one_mul];exact h
  have bd : ∑ i, (1/(x-y i))^2 ≤ 4/G^2 := by
    rw [le_div_iff₀ (by positivity),sum_mul]
    have s := CradleResponse.decay (x:=fun i => y i/G) (z:=x/G)
      (fun i j h => d _ _ (sep i j h)) (fun j => d _ _ (by rw [abs_sub_comm];exact far _))
    refine le_trans (le_of_eq ?_) s
    refine sum_congr rfl fun i _ => ?_
    rw [←sub_div,div_div_eq_mul_div,←neg_sub (x) (y i),div_neg,neg_sq]
    ring
  have z (i) : x ≠ y i ∧ x ≠ v i := by
    refine ⟨sub_ne_zero.mp (abs_pos.mp (pG.trans_le (far i))),?_⟩
    intro eq
    have t := far i
    rw [eq] at t
    linarith only [pg,t,short i]
  refine ⟨z,?_⟩
  have step (i) :
      |(Real.log |x-y i|-Real.log |x-v i|) - (v i-y i)*(1/(x-y i))| ≤ 32*(1/(x-y i))^2 := by
    let q := 4/|x-y i|
    have pa : 0 < |x-y i| := pG.trans_le (far i)
    have nq := sub_ne_zero.mpr (z i).1
    have qb : q ≤ 1/2 := by unfold q; rw [div_le_iff₀ pa];linarith only [pg,far i]
    have eq : (x-v i)/(x-y i)-1 = -(v i-y i)*(1/(x-y i)) := by field_simp;ring
    have h : |(x-v i)/(x-y i)-1| ≤ q := by
      rw [eq,abs_mul,abs_neg,abs_div,abs_one,←mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (short _) pa.le
    have t := CradleDrift.taylor (by unfold q;positivity) qb h
    rw [Real.log_div (sub_ne_zero.mpr (z i).2) nq,eq] at t
    rw [Real.log_abs,Real.log_abs,←abs_neg]
    refine le_trans (le_of_eq (congrArg abs (by ring))) (t.trans_eq ?_)
    unfold q;rw [div_pow,sq_abs,div_pow (1:ℝ) (x-y i)];ring
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => step i)).trans ?_)
  rw [←mul_sum]
  linarith only [bd,show 128/G^2=32*(4/G^2) by ring]


end CradleIntervalProduct

theorem cradle_interval_product_linearization {n : ℕ} {y v : Fin (n+1) → ℝ} {x G C : ℝ}
    (pc : 1 ≤ C) (pg : 3200*C ≤ G) (px : 0 ≤ x) (py : ∀ i, 0 ≤ y i)
    (sep : ∀ i j : Fin (n+1), i ≤ j → G*((j.val:ℝ)-i.val) ≤ y j-y i)
    (far : ∀ i, G ≤ |x-y i|) (short : ∀ i, |v i-y i| ≤ 4)
    (cost : ∀ i j : Fin (n+1), i ≤ j →
      |∑ k ∈ Finset.Icc i j, (v k-y k)| ≤ C*Real.sqrt ((j.val:ℝ)+1-i.val)) :
    let p := ∏ i, (|x^2-y i^2|/|x^2-v i^2|)
    |p-1| ≤ 48/(G/C) ∧
      |p-1-∑ i, (v i-y i)*(1/(x-y i)+1/(-x-y i))| ≤ 5000/(G/C)^2 := by
  have t : 0 < G := by linarith
  have cp : 0 < C := by linarith
  have hG : 3200 ≤ G/C := (le_div_iff₀ cp).mpr pg
  have pG : 0 < G/C := by positivity
  have le : G/C ≤ G := div_le_self t.le pc
  have dist (i j : Fin (n+1)) (h : i < j) : G ≤ y j-y i := by
    apply le_trans _ (sep i j h.le)
    apply le_mul_of_one_le_right t.le
    have ge : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    linarith
  have spacing (i j) (h : i ≠ j) : G/C ≤ |y i-y j| := by
    rcases lt_or_gt_of_ne h with a|a
    · rw [abs_sub_comm]
      exact le.trans ((dist _ _ a).trans (le_abs_self _))
    exact le.trans ((dist _ _ a).trans (le_abs_self _))
  have lf (i) : G ≤ |-x-y i| := by
    refine (far i).trans (abs_le.mpr ?_)
    constructor <;> linarith only [px,py i,neg_le_abs (-x-y i)]
  obtain ⟨pos,r⟩ := CradleIntervalProduct.single hG (x:=x) (fun i => le.trans (far i)) spacing short
  obtain ⟨neg,s⟩ := CradleIntervalProduct.single hG (x:= -x) (fun i => le.trans (lf i)) spacing short
  have pa (z : ℝ) (p : x ≠ z) (q : -x ≠ z) : 0 < |x^2-z^2| := by
    rw [sq_sub_sq,abs_pos]
    exact mul_ne_zero (by intro h;apply q;linarith only [h]) (sub_ne_zero.mpr p)
  have a (i) := pa (y i) (pos i).1 (neg i).1
  have b (i) := pa (v i) (pos i).2 (neg i).2
  have pp : 0 < ∏ i, (|x^2-y i^2|/|x^2-v i^2|) := prod_pos fun i _ => div_pos (a i) (b i)
  dsimp only
  apply CradleBalance.back hG pp
  · have h := cradle_interval_pole_bound t le_rfl cp.le y (fun i => v i-y i) sep far cost
    have l := cradle_interval_pole_bound t le_rfl cp.le y (fun i => v i-y i) sep lf cost
    rw [div_self t.ne',Real.sqrt_one,mul_one] at h l
    simp only [mul_add,sum_add_distrib]
    apply (abs_add_le _ _).trans
    apply (add_le_add h l).trans
    field_simp
    linarith
  have lg (z : ℝ) (p : x ≠ z) (q : -x ≠ z) :
      Real.log |x^2-z^2| = Real.log |x-z|+Real.log |-x-z| := by
    rw [Real.log_abs,Real.log_abs,Real.log_abs,sq_sub_sq,
      Real.log_mul (show x+z ≠ 0 by intro h;apply q;linarith only [h]) (sub_ne_zero.mpr p),
      show -x-z=-(x+z) by ring,Real.log_neg_eq_log,add_comm]
  rw [Real.log_prod (fun i _ => (div_pos (a i) (b i)).ne'),←sum_sub_distrib]
  have eq (i) : Real.log (|x^2-y i^2|/|x^2-v i^2|) - (v i-y i)*(1/(x-y i)+1/(-x-y i)) =
      (Real.log |x-y i|-Real.log |x-v i| - (v i-y i)*(1/(x-y i))) +
      (Real.log |-x-y i|-Real.log |-x-v i| - (v i-y i)*(1/(-x-y i))) := by
    rw [Real.log_div (a i).ne' (b i).ne',lg _ (pos i).1 (neg i).1,lg _ (pos i).2 (neg i).2]
    ring
  simp_rw [eq,sum_add_distrib]
  exact (abs_add_le _ _).trans ((add_le_add r s).trans_eq (by ring))
