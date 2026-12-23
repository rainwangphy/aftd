import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankReplicationCharge
import AFTD.Kb.GameTheoryEconomics.CondorcetRankReplicationClipped
import AFTD.Kb.GameTheoryEconomics.CondorcetRankTwoStepGuard
import AFTD.Kb.GameTheoryEconomics.CondorcetRankDirectProfiles
import AFTD.Kb.GameTheoryEconomics.CondorcetRankClippedProfile

/-!
# condorcet_rank_two_step_clipped

Topic: social_choice   Node: ea5a5bfcde3e

Provenance: helper lemma. OP-4157, IN-2610. Testing uniform rank rules for condorcet_four_opposition_of_rank_calibration in the four-seat election problem of https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/clipped_recurrence.md.

Take 2000m ordered ranks, with two shared and two private inputs independent uniform. A downward gate at their maximum uniformizes its law, and is replaced with probability rho by a uniform redraw. The diagonal probability of its pure part times one minus rho, plus rho/5, is at least .501. Apply any uniformizing downward gate to the maximum of four such outputs conditionally independent given the shared maximum. Form a committee of the shared pair and two conditionally independent copies of this final response. The sum over ranks of the mass of the committee maximum at each rank clipped at the uniform bin mass is at least .501.
-/

open RankTransport SharedEnvelope RankCubic RankLow Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 3000
namespace RankTrimming
noncomputable section
variable {n : ℕ} {h ρ : ℝ} {d : ℕ → ℝ}
def output (Q : RankTransport.Gate n h d) (p : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ range n, p i*Q.low i j

lemma rise (Q : RankTransport.Gate n h d) (p : ℕ → ℝ) (j : ℕ) :
    output Q p (j+1)-output Q p j = ∑ i ∈ range n, p i*Q.R i j := by
  simp only [output,RankTransport.Gate.low,sum_range_succ,mul_add,sum_add_distrib,add_sub_cancel_left]

lemma complete (Q : RankTransport.Gate n h d) (p : ℕ → ℝ) :
    output Q p n = ∑ i ∈ range n, p i := by
  exact sum_congr rfl fun i hi => by rw [Q.sure i n (mem_range.mp hi) le_rfl,mul_one]

lemma branch_full (P : RankTransport.Gate n h (SharedEnvelope.inc 4 h)) (full : SharedEnvelope.cell h n=1) :
    ∑ i ∈ range n, RankTransport.branch P ρ 0 i = 1 := by
  unfold RankTransport.branch
  rw [sum_range_sub (fun i => RankTransport.cumulative P ρ 0 i^4)]
  have a : RankTransport.cumulative P ρ 0 n=1 := by
    rw [cum_eq,RankTransport.pure,sum_congr rfl (g:=SharedEnvelope.inc 2 h) (fun i hi => by
      rw [P.sure i n (mem_range.mp hi) le_rfl,mul_one]),RankTransport.cells,full]
    ring
  have b : RankTransport.cumulative P ρ 0 0=0 := by simp [RankTransport.cumulative,SharedEnvelope.cell,RankTransport.Gate.low]
  rw [a,b]
  norm_num

lemma expression (P : RankTransport.Gate n h (SharedEnvelope.inc 4 h)) (Q : RankTransport.Gate n h (RankTransport.density P ρ)) (full : SharedEnvelope.cell h n=1)
    (j : ℕ) (hj : j ≤ n) :
    RankTransport.finalMass P ρ Q j = SharedEnvelope.cell h j^2*output Q (RankTransport.branch P ρ 0) j^2 := by
  rw [RankTransport.factor P ρ Q j hj]
  have a : output Q (RankTransport.branch P ρ 0) j +
      (∑ i ∈ range n, RankTransport.branch P ρ 0 i*Q.high i j)=1 := by
    refine Eq.trans ?_ (branch_full (ρ:=ρ) P full)
    rw [output,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_add,Q.split i j (mem_range.mp hi) hj,mul_one]
  rw [← sum_range_add_sum_Ico _ hj,sum_eq_zero (s:=range j)
    (fun i hi => by rw [Q.lt_zero i j (mem_range.mp hi) hj,mul_zero]),zero_add] at a
  rw [show 1-(∑ i ∈ Ico j n, RankTransport.branch P ρ 0 i * Q.high i j) =
    output Q (RankTransport.branch P ρ 0) j by linarith only [a]]

lemma product (u v x y X Y : ℝ)
    (u0 : 0 ≤ u) (uv : u ≤ v) (x0 : 0 ≤ x) (xy : x ≤ y)
    (lo : x ≤ X) (di : y-x ≤ Y-X) :
    v^2*y^2-u^2*x^2 ≤ v^2*Y^2-u^2*X^2 := by
  have hi : y ≤ Y := by linarith only [lo,di]
  have h1 := mul_le_mul (add_le_add hi lo) di (sub_nonneg.mpr xy)
    (add_nonneg (x0.trans (xy.trans hi)) (x0.trans lo))
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x0 lo 2)
    (sub_nonneg.mpr (pow_le_pow_left₀ u0 uv 2))
  linarith only [h2,mul_le_mul_of_nonneg_left h1 (sq_nonneg v)]

lemma transfer (m : ℕ) (h : ℝ) (d : ℕ → ℝ) (Q : RankTransport.Gate (2000*m) h d)
    (hm : 0 < m) (hh : 0 < h) (mh : (m:ℝ)*h=1/2000)
    (p r : ℕ → ℝ) (pr : ∀ i < 2000*m, 0 ≤ p i ∧ p i ≤ r i ∧ RankCubic.weight (i/m)*p i ≤ d i)
    (last : 97074/100000 ≤ ∑ i ∈ range (2000*m), p i) :
    501/1000 ≤ ∑ i ∈ range (2000*m),
      min h (SharedEnvelope.cell h (i+1)^2*output Q r (i+1)^2-SharedEnvelope.cell h i^2*output Q r i^2) := by
  have cap (j : ℕ) (jl : j < 2000*m) :
      0 ≤ output Q p j ∧ output Q p j ≤ output Q p (j+1) ∧
      RankCubic.weight (j/m)*(output Q p (j+1)-output Q p j) ≤ h := by
    rw [← sub_nonneg (a:=output Q p (j+1)),rise]
    refine ⟨sum_nonneg (fun i hi => mul_nonneg (pr i (mem_range.mp hi)).1
        (Q.low_pos i j (mem_range.mp hi) jl.le)),
      sum_nonneg (fun i hi => mul_nonneg (pr i (mem_range.mp hi)).1 (Q.pos i (mem_range.mp hi) j jl)),?_⟩
    refine le_trans ?_ (Q.unif j jl).le
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have il := mem_range.mp hi
    rcases lt_or_ge i j with l|l
    · simp [Q.down i il j jl l]
    have w := RankLow.weight_inc _ _ (Nat.div_le_div_right l) ((Nat.div_lt_iff_lt_mul hm).mpr il)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right w (pr i il).1).trans (pr i il).2.2) (Q.pos i il j jl)
  refine le_trans (condorcet_rank_replication_clipped m h (output Q p) hm hh mh cap
    (by rw [complete];exact last)) ?_
  refine sum_le_sum fun j hj => min_le_min le_rfl ?_
  have jl := mem_range.mp hj
  obtain ⟨a,b,_⟩ := cap j jl
  have c : output Q p j ≤ output Q r j := by
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (pr i (mem_range.mp hi)).2.1
      (Q.low_pos i j (mem_range.mp hi) jl.le)
  rw [show ((j:ℝ)+1)*h=SharedEnvelope.cell h (j+1) by simp [SharedEnvelope.cell]]
  refine product (SharedEnvelope.cell h j) _ _ _ _ _ (by unfold SharedEnvelope.cell;positivity)
    (RankTransport.cell_mono hh.le (Nat.le_succ _)) a b c ?_
  rw [rise,rise]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (pr i (mem_range.mp hi)).2.1
    (Q.pos i (mem_range.mp hi) j jl)
end
end RankTrimming
open RankTrimming

theorem condorcet_rank_two_step_clipped (m : ℕ) (h ρ : ℝ)
    (hm : 0 < m) (hh : 0 < h) (mh : (m:ℝ)*h=1/2000) (hp : 0 ≤ ρ) (hr : ρ ≤ 1)
    (P : RankTransport.Gate (2000*m) h (SharedEnvelope.inc 4 h))
    (Q : RankTransport.Gate (2000*m) h (RankTransport.density P ρ))
    (win : 501/1000 ≤ RankTransport.mixCost P ρ) :
    501/1000 ≤ ∑ i ∈ Finset.range (2000*m),
      min h (RankTransport.finalMass P ρ Q (i+1)-RankTransport.finalMass P ρ Q i) := by
  have full : SharedEnvelope.cell h (2000*m)=1 := by unfold SharedEnvelope.cell;push_cast;linarith only [mh]
  let p (i : ℕ) := max 0 (RankTransport.branch P ρ 0 i-RankLow.charge P ρ i)
  have pr (i : ℕ) (il : i < 2000*m) :
      0 ≤ p i ∧ p i ≤ RankTransport.branch P ρ 0 i ∧ RankCubic.weight (i/m)*p i ≤ RankTransport.density P ρ i := by
    have ha := RankTransport.branch_pos P hh hp hr 0 i il
    have hb := RankLow.charge_pos P hh hp i il
    refine ⟨le_max_left _ _,max_le ha (sub_le_self _ hb),?_⟩
    unfold p
    rw [mul_max_of_nonneg _ _ (RankLow.weight_nonneg _),mul_zero]
    exact max_le (RankTransport.density_pos P hh hp hr i il)
      (condorcet_rank_replication_charge m h ρ hm hh mh hp hr P win i il)
  have last : 97074/100000 ≤ ∑ i ∈ range (2000*m), p i := by
    have e := sum_le_sum (s:=range (2000*m)) (fun i _ =>
      le_max_right (0:ℝ) (RankTransport.branch P ρ 0 i-RankLow.charge P ρ i))
    rw [sum_sub_distrib,RankTrimming.branch_full P full] at e
    exact le_trans (by linarith only [RankLow.charge_sum P hm hh mh hp hr win]) e
  refine le_trans (RankTrimming.transfer m h _ Q hm hh mh p (RankTransport.branch P ρ 0) pr last) ?_
  refine le_of_eq (sum_congr rfl fun i hi => ?_)
  have il := mem_range.mp hi
  rw [RankTrimming.expression P Q full (i+1) il,RankTrimming.expression P Q full i il.le]
