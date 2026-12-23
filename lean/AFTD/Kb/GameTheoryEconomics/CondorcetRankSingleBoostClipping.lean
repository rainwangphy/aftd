import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankSingleBoostHigh
import AFTD.Kb.GameTheoryEconomics.CondorcetRankHighSaturationObstruction
import AFTD.Kb.GameTheoryEconomics.CondorcetRankRedrawGrid
import AFTD.Kb.GameTheoryEconomics.CondorcetRankFixedRedrawObstruction
import AFTD.Kb.GameTheoryEconomics.CondorcetRankRedrawExcess
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# condorcet_rank_single_boost_clipping

Topic: social_choice   Node: e4e429b64840

Provenance: helper lemma. OP-4157, IN-2651. Four-seat opposition in https://hexagonmath.org/pdf/2611.00898v1. The rank calculations continue state/campaigns/condorcet_four_tools/redraw_gain.md.

On n equal bins with n at least 100 million start with two shared and two private uniform ranks. Apply four saturated transitions with redraw probabilities .08, .115, .08, .08. After each of the first three redraws the next input is the maximum of four independent copies conditional on the shared maximum. For the final committee of both shared ranks and two conditionally independent final copies, clip every bin probability at h = 1/n. The sum over all bins at or above floor(.66 n) is at least the uniform tail mass minus .00024. Fallback assignments may depend arbitrarily on the shared maximum.
-/

open Finset RankHigh RankCooling RankCold RankBoost
namespace RankBoostClip
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000

def slow (R : Grid) (j : ℕ) := (post 8000000 8000000 R j).l
def Test (R : Grid) (j : ℕ) : Prop :=
  50*K^3 ≤ 36*left j*K^2 + 59*(left j)^2*slow R j
instance (R : Grid) (j : ℕ) : Decidable (Test R j) := by unfold Test; infer_instance

noncomputable section

variable {n i j x m : ℕ} {h : ℝ} {A Y : RankHigh.Profile} {R : Grid}

def mixed (h : ℝ) (Y : RankHigh.Profile) := RankCooling.mix h (2/25) Y
def jointCDF (h : ℝ) (Y : RankHigh.Profile) (i : ℕ) :=
  ∑ x ∈ range i, prob h x * (mixed h Y x i)^2
def debt (n : ℕ) (h : ℝ) (A Y : RankHigh.Profile) (x : ℕ) :=
  ∑ i ∈ Ico (cut n 660) n, if x < i then RankBoost.loss n h A Y i x else 0

lemma loss_nn (hh : 0<h) (sat : Saturates n h A Y) (inn : i<n) (xn : x<n) :
    0 ≤ RankBoost.loss n h A Y i x := by
  let D := max 1 (density n h A i)
  have dp : 0< D := zero_lt_one.trans_le (le_max_left _ _)
  have e : h*D = max h (mass n h A i) := by
    unfold D density
    rw [mul_max_of_nonneg _ _ hh.le,mul_one,mul_div_cancel₀ _ hh.ne']
  apply sub_nonneg.mpr
  apply (div_le_iff₀ dp).mpr
  apply le_of_mul_le_mul_left _ hh
  rw [mul_comm (RankHigh.delta Y x i),← mul_assoc,e]
  exact sat.keep i inn x xn

lemma debt_nn (hh : 0<h) (sat : Saturates n h A Y) (xn : x<n) :
    0 ≤ debt n h A Y x := by
  apply sum_nonneg
  intro i hi
  split
  · exact loss_nn hh sat (mem_Ico.mp hi).2 xn
  exact le_rfl

lemma budget (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (sat : Saturates n h A Y) (before : highBox n h A R)
    (s : RankHigh.tail (waste R) 660*100001*5000 ≤ K^2) :
    ∑ x ∈ range n, prob h x * debt n h A Y x ≤ 1/5000 := by
  let T : RankHigh.Table := fun k => ⟨0,waste R k,0,0⟩
  simp only [debt,mul_sum]
  rw [sum_comm]
  refine le_trans (over_sum hh full hs T 660 (by decide) _ ?_) (waste_bound le_rfl (by decide) s)
  intro k lo hi i p
  have inn := (index_bounds hh full hs lo hi p).1
  rw [← sum_range_add_sum_Ico _ inn.le]
  simp only [mul_ite,mul_zero]
  rw [sum_eq_zero (s:=Ico i n) (fun x hx => if_neg (not_lt.mpr (mem_Ico.mp hx).1)),add_zero]
  apply le_trans _ (RankBoost.leftover hh sat inn before full hs lo hi p i le_rfl)
  exact sum_le_sum fun x hx => (if_pos (mem_range.mp hx)).le

lemma slopes (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (sat : Saturates n h A Y) (before : highBox n h A R) (tab : Bit (EndTest R) 340=true)
    (lo : 660≤ j) (hi : j<1000) (p : i ∈ Ico (cut n j) (cut n (j+1))) (xi : x < i) :
    h*r (slow R j) ≤ RankHigh.delta (mixed h Y) x i ∧
    RankHigh.delta (mixed h Y) x i ≤ r (highU R j)*h + RankBoost.loss n h A Y i x := by
  obtain ⟨inn,ti,v⟩ := index_bounds hh full hs lo hi p
  obtain ⟨s,g,sh,ls,su,bg,gb,ec,ex⟩ := before j lo hi i p
  obtain ⟨sp,ld,_⟩ := rows tab j lo hi
  have lp : 0< r (R j).box.l := by unfold r;positivity
  have s0 := lp.trans_le ls
  have z := RankCold.upper_ratio (nn _) (s0.trans_le su) (nn _) (nn (rawU R j)) ti hh s0.le su bg
    (nn _) ec (raw_rate _ _ _ _ ld)
  have ce := high_cost (R:=R) hh full hs lo hi p ex
  have w := RankCold.lower_ratio (nn _) lp (nn (raw R j).l) (point_nn hh i) hh v ls
    ((nn _).trans bg) gb ((nn _).trans ec) ce (floor_rate _ _ _ _ _).2
  rw [← actual_density hh inn sh] at z w
  let D := max 1 (density n h A i)
  have dp : 0< D := zero_lt_one.trans_le (le_max_left _ _)
  have ub : h*s/D≤ h*r (rawU R j) := by
    rw [div_le_iff₀ dp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (z.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (nn _))) hh.le
  have lb : h*r (raw R j).l ≤ h*s/D := by
    rw [le_div_iff₀ dp,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hh.le
    unfold D
    rcases le_total 1 (density n h A i) with b|b
    · rwa [max_eq_right b]
    rw [max_eq_left b,mul_one]
    exact (floor_rate _ _ _ _ _).1.trans ls
  have a : 2/25+(1-2/25)*r (rawU R j) ≤ r (highU R j) := by
    unfold highU
    simpa only [max_self] using upper_blend (rawU R j) 8000000 8000000 le_rfl (by decide)
      (ρ:=2/25) (by norm_num [r]) (by norm_num [r])
  have b : r (slow R j) ≤ 2/25+(1-2/25)*r (raw R j).l :=
    low_blend _ 8000000 8000000 le_rfl (by decide) (by norm_num [r]) (by norm_num [r])
  have l := loss_nn hh sat inn (xi.trans inn)
  unfold mixed
  unfold D at ub lb
  rw [diff_mix]
  unfold RankBoost.loss at l ⊢
  rw [sh.1 x xi] at l ⊢
  constructor
  · linarith only [lb,l,mul_le_mul_of_nonneg_left b hh.le]
  linarith only [ub,l,mul_le_mul_of_nonneg_left a hh.le]

lemma floor_cdf (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (sat : Saturates n h A Y) (before : highBox n h A R) (tab : Bit (EndTest R) 340=true)
    (cost : RankHigh.tail (highU R) 660*100001*5 ≤ 2*K^2)
    (cm : cut n 660 ≤ m) (mn : m ≤ n) (xm : x < m) :
    3/5 - debt n h A Y x ≤ mixed h Y x m := by
  let f : ℕ → ℝ := fun i => if m ≤ i then
    RankHigh.delta (mixed h Y) x i - RankBoost.loss n h A Y i x else 0
  let T : RankHigh.Table := fun k => ⟨0,highU R k,0,0⟩
  have b := over_sum hh full hs T 660 (by decide) f (by
    intro k lo hi i p
    unfold f
    change _ ≤ r (highU R k)*h
    split
    · exact sub_le_iff_le_add.mpr (slopes hh full hs sat before tab lo hi p
        (xm.trans_le ‹m ≤ i›)).2
    exact mul_nonneg (nn _) hh.le)
  have e : uppSum T 660 ≤ 2/5 := by
    have a := (Nat.cast_le (α:=ℝ)).mpr cost
    unfold K at a
    change r (RankHigh.tail (highU R) 660)*r 100001 ≤ _
    unfold r
    push_cast at a
    linarith only [a]
  rw [← sum_Ico_consecutive _ cm mn,sum_eq_zero (s:=Ico (cut n 660) m)
    (fun i hi => if_neg (not_le.mpr (mem_Ico.mp hi).2)),zero_add] at b
  have le : ∑ i ∈ Ico m n, RankBoost.loss n h A Y i x ≤ debt n h A Y x := by
    unfold debt
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico cm le_rfl)
      (fun i hi _ => show 0 ≤ (if x < i then RankBoost.loss n h A Y i x else 0) from by
        split
        · exact loss_nn hh sat (mem_Ico.mp hi).2 (xm.trans_le mn)
        exact le_rfl))
    exact sum_le_sum fun i hi => (if_pos (xm.trans_le (mem_Ico.mp hi).1)).ge
  have eq : ∑ i ∈ Ico m n, f i = (1-mixed h Y x m) - ∑ i ∈ Ico m n, RankBoost.loss n h A Y i x := by
    rw [← tail_eq (Y:=mixed h Y) (full_mix sat full) mn (xm.trans_le mn),← sum_sub_distrib]
    exact sum_congr rfl fun i hi => if_pos (mem_Ico.mp hi).1
  linarith only [b,e,le,eq]

lemma smooth (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (sat : Saturates n h A Y) (before : highBox n h A R) (tab : Bit (EndTest R) 340=true)
    (cost : RankHigh.tail (highU R) 660*100001*5 ≤ 2*K^2)
    (s : RankHigh.tail (waste R) 660*100001*5000 ≤ K^2)
    (lo : 660≤ j) (hi : j<1000) (p : i ∈ Ico (cut n j) (cut n (j+1))) :
    59/50*h*r (slow R j)*(point h i)^2 ≤
      (∑ x ∈ range i, prob h x * (mixed h Y x (i+1))^2) - jointCDF h Y i := by
  obtain ⟨inn,ti,_⟩ := index_bounds hh full hs lo hi p
  have ci := (cut_mono n lo).trans (mem_Ico.mp p).1
  have a : 1/2 ≤ point h i := by
    have g := (position n h hh full 660).1
    have u := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr ci) hh.le
    unfold point at g ⊢
    norm_num at g
    linarith only [u,g,hs]
  have e : (∑ x ∈ range i, prob h x * debt n h A Y x) ≤ 1/5000 :=
    le_trans (sum_le_sum_of_subset_of_nonneg (range_mono inn.le)
      (fun x hx _ => mul_nonneg (prob_pos hh x).le (debt_nn hh sat (mem_range.mp hx))))
      (budget hh full hs sat before s)
  have u : (∑ x ∈ range i, prob h x * (3/5 - debt n h A Y x)) ≤
      ∑ x ∈ range i, prob h x * mixed h Y x i := by
    exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
      (floor_cdf hh full hs sat before tab cost ci inn.le (mem_range.mp hx)) (prob_pos hh _).le
  simp only [mul_sub,sum_sub_distrib,← sum_mul,RankHigh.total] at u
  have v : 59/100 * (point h i)^2 ≤ ∑ x ∈ range i, prob h x * mixed h Y x i := by
    linarith only [u,e,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) a 2]
  have w := mul_le_mul_of_nonneg_left v (mul_nonneg hh.le (nn (slow R j)))
  calc
    _ ≤ ∑ x ∈ range i, 2*(h*r (slow R j))*(prob h x*mixed h Y x i) := by
      rw [← mul_sum]
      linarith only [w]
    _ ≤ _ := by
      unfold jointCDF
      rw [← sum_sub_distrib]
      apply sum_le_sum
      intro x hx
      have lb := (slopes hh full hs sat before tab lo hi p (mem_range.mp hx)).1
      have nnz : 0 ≤ mixed h Y x i := pos_mix hh (by norm_num) (by norm_num)
        sat x i ((mem_range.mp hx).trans inn) inn.le
      have eq : 2*(h*r (slow R j))*mixed h Y x i ≤ (mixed h Y x (i+1))^2 - (mixed h Y x i)^2 := by
        unfold RankHigh.delta at lb
        linarith only [mul_le_mul_of_nonneg_right lb nnz,sq_nonneg (mixed h Y x (i+1)-mixed h Y x i)]
      linarith only [mul_le_mul_of_nonneg_left eq (prob_pos hh x).le]

lemma column (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (sat : Saturates n h A Y) (before : highBox n h A R) (tab : Bit (EndTest R) 340=true)
    (cost : RankHigh.tail (highU R) 660*100001*5 ≤ 2*K^2)
    (s : RankHigh.tail (waste R) 660*100001*5000 ≤ K^2)
    (test : Bit (Test R) 340=true) (ci : cut n 660 ≤ i) (inn : i < n) :
    h-6/5*(prob h i*debt n h A Y i) ≤ min h (jointCDF h Y (i+1)-jointCDF h Y i) := by
  have pi := (prob_pos hh i).le
  apply le_min (sub_le_self _ (mul_nonneg (by norm_num) (mul_nonneg pi (debt_nn hh sat inn))))
  obtain ⟨j,lo,hi,p⟩ := RankBoost.cell ci inn
  have ti := (index_bounds hh full hs lo hi p).2.1
  have cert : 1 ≤ 18/25 * point h i + 59/50 * (point h i)^2*r (slow R j) := by
    have o : 1 ≤ 18/25 * r (left j) + 59/50 * (r (left j))^2*r (slow R j) := by
      have q : 50*K^3 ≤ 36*left j*K^2 + 59*(left j)^2*slow R j := rows test j lo hi
      have z := (Nat.cast_le (α:=ℝ)).mpr q
      unfold K at z
      unfold r
      push_cast at z
      linarith only [z]
    linarith only [o,ti,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (nn _) ti 2) (nn (slow R j))]
  have a := smooth hh full hs sat before tab cost s lo hi p
  have b := floor_cdf hh full hs sat before tab cost (ci.trans (Nat.le_succ _)) inn (Nat.lt_succ_self i)
  have u : 9/25 - 6/5*debt n h A Y i ≤ (mixed h Y i (i+1))^2 := by
    linarith only [b,sq_nonneg (mixed h Y i (i+1)-3/5)]
  have d : 2*h*point h i ≤ prob h i := by
    rw [prob,point_step]
    linarith only [sq_nonneg h]
  rw [jointCDF,sum_range_succ]
  linarith only [a,mul_le_mul_of_nonneg_left u pi,d,mul_le_mul_of_nonneg_left cert hh.le]

lemma clipped (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (sat : Saturates n h A Y) (before : highBox n h A R) (tab : Bit (EndTest R) 340=true)
    (cost : RankHigh.tail (highU R) 660*100001*5 ≤ 2*K^2)
    (s : RankHigh.tail (waste R) 660*100001*5000 ≤ K^2)
    (test : Bit (Test R) 340=true) :
    1-point h (cut n 660)-3/12500 ≤
      ∑ i ∈ Ico (cut n 660) n, min h (jointCDF h Y (i+1)-jointCDF h Y i) := by
  have cn := cut_mono n (show 660 ≤ 1000 by decide)
  rw [cut_full] at cn
  have e : (∑ x ∈ Ico (cut n 660) n, prob h x * debt n h A Y x) ≤ 1/5000 :=
    le_trans (sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
      (fun x hx _ => mul_nonneg (prob_pos hh x).le (debt_nn hh sat (mem_range.mp hx))))
      (budget hh full hs sat before s)
  apply le_trans _ (sum_le_sum (s:=Ico (cut n 660) n) fun i hi =>
    column hh full hs sat before tab cost s test (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub cn]
  unfold point
  linarith only [full,e]

lemma table : Bit (Test r4) 340=true := by decide +kernel
lemma upper_cost : RankHigh.tail (highU r4) 660*100001*5 ≤ 2*K^2 := by decide +kernel

end
end RankBoostClip
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem condorcet_rank_single_boost_clipping (n : ℕ) (h : ℝ) (hh : 0<h)
    (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (A B C D : RankHigh.Profile)
    (a : RankHigh.Saturates n h (RankHigh.start h) A)
    (b : RankHigh.Saturates n h (RankHigh.power (RankCooling.mix h (2/25) A)) B)
    (c : RankHigh.Saturates n h (RankHigh.power (RankCooling.mix h (23/200) B)) C)
    (d : RankHigh.Saturates n h (RankHigh.power (RankCooling.mix h (2/25) C)) D) :
    let G := fun i => ∑ x ∈ Finset.range i,
      RankHigh.prob h x*(RankCooling.mix h (2/25) D x i)^2
    1-RankHigh.point h (RankHigh.cut n 660)-3/12500 ≤
      ∑ i ∈ Finset.Ico (RankHigh.cut n 660) n, min h (G (i+1)-G i) := by
  obtain ⟨a2,t2⟩ := RankBoost.boost hh full hs RankBoost.rateA a
    (RankCold.base hh full hs) (RankBoost.initLow hh full hs) RankBoost.ok1
  obtain ⟨a3,t3⟩ := RankBoost.boost hh full hs RankBoost.rateB b a2 t2 RankBoost.ok2
  obtain ⟨a4,_⟩ := RankBoost.boost hh full hs RankBoost.rateA c a3 t3 RankBoost.ok3
  exact RankBoostClip.clipped hh full hs d a4 RankBoost.ok4 RankBoostClip.upper_cost
    RankBoost.spare RankBoostClip.table
