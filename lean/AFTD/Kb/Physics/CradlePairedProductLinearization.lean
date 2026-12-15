import AFTD.Prelude
import AFTD.Kb.Physics.CradleBalancedPoleRounding
import AFTD.Kb.Physics.CradleLogNormFirstVariation
import AFTD.Kb.Physics.CradleCauchyDifferenceBound
import AFTD.Kb.Physics.SpringChainDiscrepancyStability
import AFTD.Kb.Physics.CradleCumulativeResponseRounding
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G

/-!
# cradle_paired_product_linearization

Topic: classical_mechanics   Node: 6ed16b44d7a5

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Let G≥3200 and x≥0. Let y be a nondecreasing list of n+1 nonnegative real entries with pairwise distances at least G, each also at distance at least G from x. Assume every prefix sum of v−y has absolute value at most two. Put p=∏ᵢ |x²−yᵢ²|/|x²−vᵢ²|. Then |p−1|≤48/G and the absolute difference of p−1 and ∑ᵢ(vᵢ−yᵢ)(1/(x−yᵢ)+1/(−x−yᵢ)) is at most 5000/G².
-/

namespace CradleBalance
open Finset CradleResponse
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {v y : Fin (n+1) → ℝ} {x G : ℝ}

theorem prev_sum (p : Fin (n+1) → ℝ) :
    ∃ t : Fin (n+1) → ℝ, (∀ i, t i = ∑ j ∈ Iic i, p j) ∧ (∀ i, CradleBalance.diff t i=p i) := by
  let t := fun i => ∑ j ∈ Iic i, p j
  refine ⟨t,fun _ => rfl,?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    have s : Iic (0:Fin (n+1)) = {0} := by ext; simp
    rw [CradleBalance.diff,pr0];simp [t,s]
  | succ i =>
    have h : Iic i.succ = insert i.succ (Iic i.castSucc) := by
      ext j;rw [mem_Iic,mem_insert,mem_Iic,Fin.le_def,Fin.ext_iff,Fin.le_def,Fin.val_succ,Fin.val_castSucc];omega
    rw [CradleBalance.diff,prs]
    unfold t;rw [h,sum_insert (by simp),add_sub_cancel_right]

theorem linear (pG : 0 < G) (far : ∀ i, G ≤ |x-y i|) (hy : Monotone y)
    (cost : ∀ i, |∑ j ∈ Iic i, (v j-y j)| ≤ 2) :
    |∑ i, (v i-y i)*(1/(x-y i))| ≤ 10/G := by
  let Y := fun i => y i/G
  let w := fun i => pole (x/G) (Y i)
  have fg (i) : 1 ≤ |x/G-Y i| := by
    unfold Y;rw [←sub_div,abs_div,abs_of_pos pG,le_div_iff₀ pG,one_mul];exact far _
  have h := CradleResponse.row fg (show Monotone Y from
    fun _ _ hh => div_le_div_of_nonneg_right (hy hh) pG.le)
  have b : ∑ i, |tail w i| ≤ 5 := by
    have z (i : Fin n) : tail w i.castSucc = entry (x/G) Y i := by
      rw [tail,dif_pos (show i.castSucc.val<n from i.isLt)]
      rfl
    have f : |tail w (Fin.last n)| ≤ 1 := by
      have t : |1/(x/G-Y (Fin.last n))| ≤ 1 := by
        rw [abs_div,abs_one];exact one_div_le_one_div_of_le one_pos (fg _) |>.trans (by norm_num)
      simpa [tail,w,pole] using t
    rw [Fin.sum_univ_castSucc]
    simp only [z]
    linarith only [h,f]
  obtain ⟨t,eq,dt⟩ := prev_sum (fun i => v i-y i)
  have k : G*(∑ i, (v i-y i)*(1/(x-y i))) = ∑ i, t i*tail w i := by
    rw [←link,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [dt]
    unfold w Y pole
    rw [←sub_div,div_div_eq_mul_div];ring
  rw [le_div_iff₀ pG,mul_comm,←abs_of_pos pG,←abs_mul,k]
  calc
    _ ≤ ∑ i, |t i*tail w i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, 2*|tail w i| := by
      apply sum_le_sum;intro i _
      rw [abs_mul,eq]
      exact mul_le_mul_of_nonneg_right (cost _) (abs_nonneg _)
    _ ≤ _ := by rw [←mul_sum];linarith only [b]

theorem short (cost : ∀ i, |∑ j ∈ Iic i, (v j-y j)| ≤ 2) (i) :
    |v i-y i| ≤ 4 := by
  obtain ⟨t,eq,dt⟩ := prev_sum (fun i => v i-y i)
  have c (l) : |t l| ≤ 2 := by rw [eq];exact cost l
  rw [←dt,CradleBalance.diff]
  have u : |prev t i| ≤ 2 := by
    cases i using Fin.cases with
    | zero => rw [pr0];norm_num
    | succ l => rw [prs];exact c _
  linarith only [abs_sub (t i) (prev t i),c i,u]

theorem single (pg : 3200 ≤ G) (far : ∀ i, G ≤ |x-y i|)
    (sep : ∀ i j, i ≠ j → G ≤ |y i-y j|)
    (cost : ∀ i, |∑ j ∈ Iic i, (v j-y j)| ≤ 2) :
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
    linarith only [pg,t,short cost i]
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
      exact div_le_div_of_nonneg_right (short cost _) pa.le
    have t := CradleDrift.taylor (by unfold q;positivity) qb h
    rw [Real.log_div (sub_ne_zero.mpr (z i).2) nq,eq] at t
    rw [Real.log_abs,Real.log_abs,←abs_neg]
    refine le_trans (le_of_eq (congrArg abs (by ring))) (t.trans_eq ?_)
    unfold q;rw [div_pow,sq_abs,div_pow (1:ℝ) (x-y i)];ring
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => step i)).trans ?_)
  rw [←mul_sum]
  linarith only [bd,show 128/G^2=32*(4/G^2) by ring]

theorem back {p f : ℝ} (pg : 3200 ≤ G) (pp : 0 < p)
    (small : |f| ≤ 20/G) (c : |Real.log p-f| ≤ 256/G^2) :
    |p-1| ≤ 48/G ∧ |p-1-f| ≤ 5000/G^2 := by
  have t : 0 < G := by linarith
  have a : 256/G^2 ≤ 4/G := by
    rw [div_le_div_iff₀ (by positivity) t]
    nlinarith only [t,pg]
  have d : |Real.log p| ≤ 24/G := by
    rw [abs_le] at c small ⊢
    constructor <;> linarith only [c.1,c.2,small.1,small.2,a,show 24/G=20/G+4/G by ring]
  have g : 48/G ≤ 1/2 := by rw [div_le_iff₀ t];linarith
  have h : 0 ≤ 24/G := by positivity
  have e := Real.exp_bound_div_one_sub_of_interval h (show 24/G < 1 by rw [div_lt_iff₀ t];linarith)
  have u : 1/(1-24/G) ≤ 1+48/G := by
    have w : 24/G ≤ 1/2 := by rw [div_le_iff₀ t];linarith
    rw [div_le_iff₀ (by linarith only [w]),show 48/G = 2*(24/G) by ring]
    nlinarith only [h,w]
  have r : |p-1| ≤ 48/G := by
    have b := Real.exp_le_exp.mpr (abs_le.mp d).2
    rw [Real.exp_log pp] at b
    have v := Real.add_one_le_exp (Real.log p)
    rw [Real.exp_log pp] at v
    rw [abs_le]
    constructor <;> linarith only [b.trans (e.trans u),v,(abs_le.mp d).1,
      show 48/G=2*(24/G) by ring,h]
  have l := CradleDrift.taylor (by positivity) g r
  refine ⟨r,?_⟩
  rw [abs_le] at l c ⊢
  have ub : 256/G^2+2*(48/G)^2 ≤ 5000/G^2 := by
    rw [div_pow,←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  constructor <;> linarith only [l.1,l.2,c.1,c.2,ub]

end
end CradleBalance
open Finset
set_option maxHeartbeats 2000000

theorem cradle_paired_product_linearization {n : ℕ} {y v : Fin (n+1) → ℝ} {x G : ℝ}
    (pg : 3200 ≤ G) (px : 0 ≤ x) (py : ∀ i, 0 ≤ y i) (hy : Monotone y)
    (sep : ∀ i j, i ≠ j → G ≤ |y i-y j|) (far : ∀ i, G ≤ |x-y i|)
    (cost : ∀ i, |∑ j ∈ Iic i, (v j-y j)| ≤ 2) :
    let p := ∏ i, (|x^2-y i^2|/|x^2-v i^2|)
    |p-1| ≤ 48/G ∧
      |p-1-∑ i, (v i-y i)*(1/(x-y i)+1/(-x-y i))| ≤ 5000/G^2 := by
  have t : 0 < G := by linarith
  have lf (i) : G ≤ |-x-y i| := by
    refine (far i).trans (abs_le.mpr ?_)
    constructor <;> linarith only [px,py i,neg_le_abs (-x-y i)]
  obtain ⟨pos,r⟩ := CradleBalance.single pg far sep cost
  obtain ⟨neg,s⟩ := CradleBalance.single pg lf sep cost
  have pa (z : ℝ) (p : x ≠ z) (q : -x ≠ z) : 0 < |x^2-z^2| := by
    rw [sq_sub_sq,abs_pos]
    exact mul_ne_zero (by intro h;apply q;linarith only [h]) (sub_ne_zero.mpr p)
  have a (i) := pa (y i) (pos i).1 (neg i).1
  have b (i) := pa (v i) (pos i).2 (neg i).2
  have pp : 0 < ∏ i, (|x^2-y i^2|/|x^2-v i^2|) := prod_pos fun i _ => div_pos (a i) (b i)
  dsimp only
  apply CradleBalance.back pg pp
  · have h := CradleBalance.linear t far hy cost
    have l := CradleBalance.linear t lf hy cost
    simp only [mul_add,sum_add_distrib]
    linarith only [abs_add_le (∑ i, (v i-y i)*(1/(x-y i))) (∑ i, (v i-y i)*(1/(-x-y i))),
       h,l,show 20/G=10/G+10/G by ring]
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
