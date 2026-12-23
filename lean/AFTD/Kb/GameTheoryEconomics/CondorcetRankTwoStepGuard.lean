import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankReplicationEnvelope
import AFTD.Kb.GameTheoryEconomics.CondorcetRankDirectProfiles
import AFTD.Kb.GameTheoryEconomics.CondorcetRankConditionalSquare
import AFTD.Kb.GameTheoryEconomics.CondorcetRankDiagonalBudget
import AFTD.Kb.GameTheoryEconomics.CondorcetRankClippedProfile

/-!
# condorcet_rank_two_step_guard

Topic: social_choice   Node: 2a6f401c5b76

Provenance: helper lemma. OP-4157, IN-2610. Testing uniform rank rules for condorcet_four_opposition_of_rank_calibration in the four-seat election problem of https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/diagonal_dual.md.

Use 2000m uniform ranks and two shared and two private independent inputs. The first gate uses a downward kernel mapping the maximum of four uniforms to uniform, with probability rho of an independent uniform redraw. Take the maximum of four such outputs independent given the shared maximum, then apply any downward kernel mapping its actual law to uniform. Let the committee consist of the shared pair and two final outputs independent given the shared maximum. Assume the first pure diagonal times one minus rho, plus rho divided by five, reaches .501. For every threshold j the probability the committee maximum is below j plus one minus the uniform mass below j is at least .501. All probabilities are given by finite sums.
-/

open Finset SharedEnvelope
set_option maxHeartbeats 3800000
set_option maxRecDepth 3800
noncomputable section
namespace RankTransport

structure Gate (n : ℕ) (h : ℝ) (d : ℕ → ℝ) where
  R : ℕ → ℕ → ℝ
  pos : ∀ i < n, ∀ j < n, 0 ≤ R i j
  unit : ∀ i < n, ∑ j ∈ range n, R i j = 1
  down : ∀ i < n, ∀ j < n, i < j → R i j=0
  unif : ∀ j < n, ∑ i ∈ range n, d i*R i j = h

variable {n : ℕ} {h ρ : ℝ} {d : ℕ → ℝ}
variable (P : Gate n h (inc 4 h))

def Gate.low (Q : Gate n h d) (r j : ℕ) := ∑ i ∈ range j, Q.R r i
def Gate.high (Q : Gate n h d) (r j : ℕ) := ∑ i ∈ Ico j n, Q.R r i
def input (h : ℝ) (x r : ℕ) :=
  if x < r then inc 2 h r else if x=r then cell h (r+1)^2 else 0
def cumulative (ρ : ℝ) (x j : ℕ) :=
  ρ*cell h j + (1-ρ)*∑ r ∈ range n, input h x r * P.low r j
def branch (ρ : ℝ) (x i : ℕ) :=
  cumulative P ρ x (i+1)^4-cumulative P ρ x i^4
def density (ρ : ℝ) (i : ℕ) := ∑ x ∈ range n, inc 2 h x * branch P ρ x i
def diag (i : ℕ) := inc 4 h i * P.R i i
def shortfall (i : ℕ) := (min h (inc 4 h i) - diag P i)/h

lemma cell_mono (hh : 0 ≤ h) {a b : ℕ} (he : a ≤ b) : cell h a ≤ cell h b :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) hh

lemma cells (j : ℕ) (h : ℝ) : ∑ i ∈ range j, inc 2 h i = cell h j^2 := by
  unfold inc
  rw [sum_range_sub (fun i => cell h i^2)]
  simp [cell]

lemma Gate.lt_zero (Q : Gate n h d) (i j : ℕ) (il : i < j) (jn : j ≤ n) :
    Q.high i j=0 := by
  refine sum_eq_zero fun k hk => ?_
  obtain ⟨a,b⟩ := mem_Ico.mp hk
  exact Q.down i (il.trans_le jn) k b (il.trans_le a)

lemma Gate.split (Q : Gate n h d) (i j : ℕ) (inn : i < n) (jn : j ≤ n) :
    Q.low i j + Q.high i j=1 := by
  rw [Gate.low,Gate.high,sum_range_add_sum_Ico _ jn,Q.unit i inn]

lemma Gate.sure (Q : Gate n h d) (i j : ℕ) (il : i < j) (jn : j ≤ n) :
    Q.low i j=1 := by
  have a := Q.split i j (il.trans_le jn) jn
  rw [Q.lt_zero i j il jn,add_zero] at a
  exact a

lemma Gate.low_pos (Q : Gate n h d) (i j : ℕ) (inn : i < n) (jn : j ≤ n) :
    0 ≤ Q.low i j := sum_nonneg fun k hk => Q.pos i inn k ((mem_range.mp hk).trans_le jn)
lemma Gate.high_pos (Q : Gate n h d) (i j : ℕ) (inn : i < n) :
    0 ≤ Q.high i j := sum_nonneg fun k hk => Q.pos i inn k (mem_Ico.mp hk).2

lemma Gate.low_le (Q : Gate n h d) (i j : ℕ) (inn : i < n) (jn : j ≤ n) :
    Q.low i j ≤ 1 := by linarith only [Q.split i j inn jn,Q.high_pos i j inn]
lemma Gate.high_le (Q : Gate n h d) (i j : ℕ) (inn : i < n) (jn : j ≤ n) :
    Q.high i j ≤ 1 := by linarith only [Q.split i j inn jn,Q.low_pos i j inn jn]

lemma Gate.project (Q : Gate n h d) (j : ℕ) (jn : j ≤ n) :
    (∑ i ∈ range n, d i*Q.low i j) = cell h j := by
  simp only [Gate.low,mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _i ∈ range j, h := sum_congr rfl fun i hi => Q.unif i ((mem_range.mp hi).trans_le jn)
    _ = _ := by simp [cell]

lemma Gate.prefix (Q : Gate n h d) (hd : ∀ i < n, 0 ≤ d i)
    (j k : ℕ) (jl : j ≤ k) (kn : k ≤ n) :
    (∑ i ∈ Ico j k, d i * Q.high i j) ≤ ((k:ℝ)-j)*h := by
  let block := fun i => ∑ z ∈ Ico j k, Q.R i z
  have eq (i : ℕ) (hi : i ∈ Ico j k) : Q.high i j = block i := by
    unfold Gate.high block
    rw [← sum_Ico_consecutive _ jl kn]
    exact add_eq_left.mpr (Q.lt_zero i k (mem_Ico.mp hi).2 kn)
  calc
    _ = ∑ i ∈ Ico j k, d i*block i := sum_congr rfl fun i hi => by rw [eq i hi]
    _ ≤ ∑ i ∈ range n, d i*block i := by
      refine sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr
        ((mem_Ico.mp hi).2.trans_le kn)) ?_
      intro i hi _
      have a := mem_range.mp hi
      exact mul_nonneg (hd i a) (sum_nonneg fun z hz =>
        Q.pos i a z ((mem_Ico.mp hz).2.trans_le kn))
    _ = _ := by
      simp only [block,mul_sum]
      rw [sum_comm]
      calc
        _ = ∑ _z ∈ Ico j k, h :=
          sum_congr rfl fun z hz => Q.unif z ((mem_Ico.mp hz).2.trans_le kn)
        _ = _ := by rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub jl]

lemma input_zero (h : ℝ) (i : ℕ) : input h 0 i = inc 2 h i := by
  cases i with
  | zero => simp [input,inc,cell]
  | succ i => simp [input]
lemma input_pos (hh : 0 ≤ h) (x r : ℕ) : 0 ≤ input h x r := by
  unfold input
  split
  · exact inc_pos _ _ hh
  split <;> positivity

lemma input_sum (h : ℝ) (x j : ℕ) (xj : x < j) :
    ∑ r ∈ range j, input h x r = cell h j^2 := by
  have u : ∑ r ∈ range x, input h x r = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have ii := mem_range.mp hi
    simp [input,not_lt.mpr ii.le,ii.ne']
  have e : ∑ r ∈ range (x+1), input h x r = ∑ r ∈ range (x+1), inc 2 h r := by
    rw [sum_range_succ,u,cells]
    simp [input]
  rw [← cells,← sum_range_add_sum_Ico _ xj,← sum_range_add_sum_Ico (inc 2 h) xj,e]
  congr 1
  exact sum_congr rfl fun r hr => by simp [input,show x < r from (mem_Ico.mp hr).1]

lemma input_cut (ρ : ℝ) (x j : ℕ) (xj : x < j) (jn : j ≤ n) :
    cumulative P ρ x j = cumulative P ρ 0 j := by
  suffices t : (∑ i ∈ range n, input h x i*P.low i j) =
      ∑ i ∈ range n, input h 0 i*P.low i j by rw [cumulative,cumulative,t]
  have e (z : ℕ) (l : z < j) : ∑ i ∈ range j, input h z i*P.low i j = cell h j^2 := by
    rw [← input_sum h z j l]
    exact sum_congr rfl fun i hi => by rw [P.sure i j (mem_range.mp hi) jn,mul_one]
  rw [← sum_range_add_sum_Ico _ jn,← sum_range_add_sum_Ico
    (fun i => input h 0 i*P.low i j) jn,e x xj,e 0 (by omega)]
  congr 1
  exact sum_congr rfl fun i hi => by
    rw [input_zero,input,if_pos (xj.trans_le (mem_Ico.mp hi).1)]

lemma first_pos (hh : 0 < h) (hp : 0 ≤ ρ) (hr : ρ ≤ 1) (x i : ℕ) (il : i ≤ n) :
    0 ≤ cumulative P ρ x i := by
  refine add_nonneg (by unfold cell; positivity) (mul_nonneg (sub_nonneg.mpr hr) ?_)
  exact sum_nonneg fun j hj =>
    mul_nonneg (input_pos hh.le _ _) (P.low_pos j i (mem_range.mp hj) il)

lemma first_step (ρ : ℝ) (x i : ℕ) :
    cumulative P ρ x (i+1) - cumulative P ρ x i =
      ρ*h + (1-ρ)*∑ r ∈ range n, input h x r*P.R r i := by
  simp only [cumulative,cs,Gate.low,sum_range_succ,mul_add,sum_add_distrib]
  ring

lemma first_mono (hh : 0 < h) (hp : 0 ≤ ρ) (hr : ρ ≤ 1) (x i : ℕ) (il : i < n) :
    cumulative P ρ x i ≤ cumulative P ρ x (i+1) := by
  rw [← sub_nonneg,first_step]
  refine add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hr) ?_)
  exact sum_nonneg fun j hj =>
    mul_nonneg (input_pos hh.le _ _) (P.pos j (mem_range.mp hj) i il)

lemma branch_pos (hh : 0 < h) (hp : 0 ≤ ρ) (hr : ρ ≤ 1) (x i : ℕ) (il : i < n) :
    0 ≤ branch P ρ x i := sub_nonneg.mpr
      (pow_le_pow_left₀ (first_pos P hh hp hr _ _ il.le) (first_mono P hh hp hr x i il) _)
lemma density_pos (hh : 0 < h) (hp : 0 ≤ ρ) (hr : ρ ≤ 1) (i : ℕ) (il : i < n) :
    0 ≤ density P ρ i := sum_nonneg fun x _ =>
      mul_nonneg (inc_pos 2 x hh.le) (branch_pos P hh hp hr _ _ il)

lemma density_lead (hh : 0 < h) (hp : 0 ≤ ρ) (hr : ρ ≤ 1) (i : ℕ) (il : i < n) :
    cell h i ^2 * branch P ρ 0 i + inc 2 h i *
      (cumulative P ρ 0 (i+1)^4-cumulative P ρ i i^4) ≤ density P ρ i := by
  have a (x : ℕ) (hx : x < i) : branch P ρ x i = branch P ρ 0 i := by
    rw [branch,input_cut P ρ x i hx il.le,input_cut P ρ x (i+1) (by omega) il,branch]
  have e : ∑ x ∈ range i, inc 2 h x*branch P ρ x i = cell h i^2*branch P ρ 0 i := by
    rw [← cells,Finset.sum_mul]
    exact sum_congr rfl fun x hx => by rw [a x (mem_range.mp hx)]
  unfold density
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (range_mono il)
    (fun x _ _ => mul_nonneg (inc_pos 2 x hh.le) (branch_pos P hh hp hr x i il)))
  rw [sum_range_succ,e]
  congr 2
  rw [branch,input_cut P ρ i (i+1) (by omega) il]

lemma hit (hh : 0 < h) (hp : 0 ≤ ρ) (hr : ρ ≤ 1) (i : ℕ) (il : i < n) :
    inc 4 h i * (cumulative P ρ 0 (i+1)-cumulative P ρ i i) ≥
      (1-ρ)*cell h (i+1)^2*diag P i := by
  rw [← input_cut P ρ i (i+1) (by omega) il,first_step]
  have q := single_le_sum (f:=fun r => input h i r * P.R r i)
    (fun r hr => mul_nonneg (input_pos hh.le _ _) (P.pos r (mem_range.mp hr) i il))
    (mem_range.mpr il)
  rw [input,if_neg (by omega : ¬ i < i),if_pos rfl] at q
  have w := mul_le_mul_of_nonneg_left q (sub_nonneg.mpr hr)
  unfold diag
  linarith only [mul_le_mul_of_nonneg_left w (inc_pos 4 i hh.le),
    mul_nonneg (inc_pos 4 i hh.le) (mul_nonneg hp hh.le)]

def pure (i : ℕ) := ∑ r ∈ range n, inc 2 h r * P.low r i

lemma cum_eq (ρ : ℝ) (i : ℕ) :
    cumulative P ρ 0 i = ρ*cell h i + (1-ρ)*pure P i := by
  simp only [cumulative,input_zero,pure]

lemma pure_square (hh : 0 < h) (i : ℕ) (il : i ≤ n) :
    pure P i ^ 2 ≤ cell h i := by
  have b := condorcet_rank_conditional_square n (fun r => cell h r^2) (fun r => P.low r i)
    (by simp [cell]) (fun r _ => sub_nonneg.mp (inc_pos 2 r hh.le))
    (fun r hr => ⟨P.low_pos r i hr il,P.low_le r i hr il⟩)
  simp only [← pow_mul,show 2*2=(4:ℕ) by decide] at b
  exact b.trans (P.project i il).le

lemma first_square (hh : 0 < h) (hp : 0 ≤ ρ) (hr : ρ ≤ 1) (full : cell h n=1)
    (i : ℕ) (il : i ≤ n) : cumulative P ρ 0 i ^ 2 ≤ cell h i := by
  rw [cum_eq]
  have a := cell_mono hh.le il
  rw [full] at a
  have e : cell h i ^2 ≤ cell h i := by nlinarith only [a, show 0 ≤ cell h i by unfold cell; positivity]
  have w := sub_nonneg.mpr hr
  linarith only [mul_le_mul_of_nonneg_left e hp,
    mul_le_mul_of_nonneg_left (pure_square P hh i il) w,
    mul_nonneg (mul_nonneg hp w) (sq_nonneg (pure P i-cell h i))]

lemma pure_growth (hh : 0 < h) (i : ℕ) (il : i < n) :
    (cell h i ^ 2 + cell h (i+1)^2) * (pure P (i+1) - pure P i) ≤ h ∧
    0 ≤ pure P (i+1) - pure P i := by
  have e : pure P (i+1)-pure P i = ∑ r ∈ range n, inc 2 h r*P.R r i := by
    simp only [pure,Gate.low,sum_range_succ,mul_add,sum_add_distrib,add_sub_cancel_left]
  rw [e]
  constructor
  · refine le_trans ?_ (P.unif i il).le
    rw [mul_sum]
    refine sum_le_sum fun r hr => ?_
    have rn := mem_range.mp hr
    rcases lt_or_ge r i with lt|ge
    · simp [P.down r rn i il lt]
    have v : cell h i^2 + cell h (i+1)^2 ≤ cell h r^2 + cell h (r+1)^2 := by
      apply add_le_add
      · exact pow_le_pow_left₀ (by unfold cell; positivity) (cell_mono hh.le ge) _
      exact pow_le_pow_left₀ (by unfold cell; positivity) (cell_mono hh.le (Nat.succ_le_succ ge)) _
    have z := mul_le_mul_of_nonneg_right v (mul_nonneg (inc_pos 2 r hh.le) (P.pos r rn i il))
    refine le_trans z (le_of_eq ?_)
    unfold inc
    ring
  exact sum_nonneg fun r hr => mul_nonneg (inc_pos 2 r hh.le) (P.pos r (mem_range.mp hr) i il)

lemma first_growth (hh : 0 < h) (hr : ρ ≤ 1) (i : ℕ) (il : i < n) :
    cell h i^2 * (cumulative P ρ 0 (i+1)-cumulative P ρ 0 i) ≤
      h*((1-ρ)/2+ρ*cell h i^2) := by
  obtain ⟨u,v⟩ := pure_growth P hh i il
  have w := sub_nonneg.mpr hr
  have a := mul_nonneg (inc_pos 2 i hh.le) v
  unfold inc at a
  have m : cell h i ^ 2 * (pure P (i+1)-pure P i) ≤ h/2 := by linarith only [u,a]
  rw [cum_eq,cum_eq,cs]
  linarith only [mul_le_mul_of_nonneg_left m w]

lemma pure_tail (hh : 0 < h) (full : cell h n=1) (i : ℕ) (ip : 0 < i) (il : i ≤ n) :
    (3*cell h i-1)/(2*cell h i) ≤ pure P i := by
  have t (j : ℕ) (hj : j ∈ Ico i n) :
      pure P (j+1)-pure P j ≤ 1/(2*cell h j)-1/(2*cell h (j+1)) := by
    obtain ⟨a,b⟩ := mem_Ico.mp hj
    have q := ip.trans_le a
    have x : 0 < cell h j := by unfold cell; positivity
    have y : 0 < cell h (j+1) := by unfold cell; positivity
    obtain ⟨u,v⟩ := pure_growth P hh j b
    have p := mul_nonneg (sq_nonneg (cell h j-cell h (j+1))) v
    have s := cs h j
    field_simp
    linarith only [u,p,s]
  have su := sum_le_sum t
  rw [sum_Ico_eq_sub _ il,sum_Ico_eq_sub _ il,sum_range_sub,sum_range_sub] at su
  have q : ∑ j ∈ range n, (1/(2*cell h j)-1/(2*cell h (j+1))) =
      1/(2*cell h 0)-1/(2*cell h n) := by
    simpa only [neg_sub_neg] using (sum_range_sub (fun j => -(1/(2*cell h j))) n)
  have r : ∑ j ∈ range i, (1/(2*cell h j)-1/(2*cell h (j+1))) =
      1/(2*cell h 0)-1/(2*cell h i) := by
    simpa only [neg_sub_neg] using (sum_range_sub (fun j => -(1/(2*cell h j))) i)
  have p : pure P n=1 := by
    unfold pure
    rw [sum_congr rfl (g:=inc 2 h) (fun j hj => by
      rw [P.sure j n (mem_range.mp hj) le_rfl,mul_one]),cells,full]
    norm_num
  rw [q,r,p,full] at su
  have x : 0 < cell h i := by unfold cell; positivity
  have eq : (3*cell h i-1)/(2*cell h i) = 3/2-1/(2*cell h i) := by
    field_simp
    <;> ring
  rw [eq]
  linarith only [su]

lemma first_tail (hh : 0 < h) (hp : 0 ≤ ρ) (hr : ρ ≤ 1) (full : cell h n=1)
    (i : ℕ) (ip : 0 < i) (il : i < n) :
    (1-ρ)*((3*cell h i-1)/(2*cell h i))+ρ*cell h i ≤ cumulative P ρ 0 (i+1) := by
  refine le_trans ?_ (first_mono P hh hp hr 0 i il)
  rw [cum_eq]
  linarith only [mul_le_mul_of_nonneg_left (pure_tail P hh full i ip il.le) (sub_nonneg.mpr hr)]

lemma diag_le (hh : 0 < h) (i : ℕ) (il : i < n) :
    diag P i ≤ min h (inc 4 h i) := by
  unfold diag
  refine le_min (le_trans ?_ (P.unif i il).le) (mul_le_of_le_one_right (inc_pos 4 i hh.le) ?_)
  · exact single_le_sum (f:=fun j => inc 4 h j*P.R j i)
      (fun j hj => mul_nonneg (inc_pos 4 j hh.le) (P.pos j (mem_range.mp hj) i il))
      (mem_range.mpr il)
  refine le_trans ?_ (P.unit i il).le
  exact single_le_sum (f:=P.R i) (fun j hj => P.pos i il j (mem_range.mp hj)) (mem_range.mpr il)

lemma loss_eq (hh : 0 < h) (i : ℕ) :
    min h (inc 4 h i)-diag P i = h * shortfall P i := by
  unfold shortfall
  field_simp

def mixCost (P : Gate n h (inc 4 h)) (ρ : ℝ) :=
  (1-ρ)*(∑ i ∈ range n, diag P i)+ρ/5

lemma budget_all (m : ℕ) (P : Gate (2000*m) h (inc 4 h))
    (hh : 0 < h) (mh : (m:ℝ)*h=1/2000) (hp : 0 ≤ ρ) (hr : ρ ≤ 1)
    (win : 501/1000 ≤ mixCost P ρ) :
    ρ ≤ 82/1000 ∧ (∑ i ∈ range (2000*m), h*shortfall P i) ≤ 266/10000-301/1000*ρ := by
  have cap (i) (hi : i < 2000*m) :
      diag P i ≤ min h ((((i:ℝ)+1)*h)^4-((i:ℝ)*h)^4) := by
    simpa [inc,cell] using diag_le P hh i hi
  have q := condorcet_rank_diagonal_budget (2000*m) (1260*m) (by omega) h ρ hh
    (by push_cast;linarith only [mh]) (by push_cast;linarith only [mh]) _ cap hp hr win
  refine ⟨q.1, le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) q.2⟩
  simpa [inc,cell] using (loss_eq P hh i).symm

def finalMass (P : Gate n h (inc 4 h)) (ρ : ℝ) (Q : Gate n h (density P ρ)) (j : ℕ) :=
  ∑ x ∈ range j, inc 2 h x*
    (1-(∑ i ∈ range n, branch P ρ x i*Q.high i j))^2

lemma factor (P : Gate n h (inc 4 h)) (ρ : ℝ) (Q : Gate n h (density P ρ)) (j : ℕ)
    (hj : j ≤ n) :
    finalMass P ρ Q j = cell h j^2*(1-∑ i ∈ Ico j n, branch P ρ 0 i * Q.high i j)^2 := by
  have same (x : ℕ) (xj : x < j) : (∑ i ∈ range n, branch P ρ x i*Q.high i j) =
      ∑ i ∈ Ico j n, branch P ρ 0 i*Q.high i j := by
    rw [← sum_range_add_sum_Ico _ hj,sum_eq_zero (s:=range j)
      (fun i hi => by rw [Q.lt_zero i j (mem_range.mp hi) hj,mul_zero]),zero_add]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨a,b⟩ := mem_Ico.mp hi
    rw [branch,input_cut P ρ x i (by omega) b.le,input_cut P ρ x (i+1) (by omega) b,branch]
  rw [finalMass,← cells,Finset.sum_mul]
  exact sum_congr rfl fun x hx => by rw [same x (mem_range.mp hx)]

end RankTransport
end

open RankTransport SharedEnvelope

theorem condorcet_rank_two_step_guard (m : ℕ) (h ρ : ℝ)
    (hm : 0 < m) (hh : 0 < h) (mh : (m:ℝ)*h=1/2000) (hp : 0 ≤ ρ) (hr : ρ ≤ 1)
    (P : RankTransport.Gate (2000*m) h (SharedEnvelope.inc 4 h))
    (Q : RankTransport.Gate (2000*m) h (RankTransport.density P ρ))
    (win : 501/1000 ≤ RankTransport.mixCost P ρ) (j : ℕ) (hj : j ≤ 2000*m) :
    501/1000 ≤ 1-(j:ℝ)*h+RankTransport.finalMass P ρ Q j := by
  have full : cell h (2000*m)=1 := by unfold cell;push_cast;linarith only [mh]
  obtain ⟨cap,cost⟩ := budget_all m P hh mh hp hr win
  rw [factor P ρ Q j hj]
  refine condorcet_rank_replication_envelope m j h ρ hm hh mh hj hp cap
    (cumulative P ρ 0) (fun i => cumulative P ρ i i) (density P ρ) (diag P)
    (shortfall P) (fun i => Q.high i j) ?_ cost ?_ ?_ ?_
  · intro i hi
    exact div_nonneg (sub_nonneg.mpr (diag_le P hh i (mem_range.mp hi))) hh.le
  · intro i hi
    exact ⟨Q.high_pos i j (mem_Ico.mp hi).2,Q.high_le i j (mem_Ico.mp hi).2 hj⟩
  · exact fun k => Q.prefix (density_pos P hh hp hr) j k
  intro i hi l
  have il := (mem_Ico.mp hi).2
  have top := first_mono P hh hp hr i i il
  rw [input_cut P ρ i (i+1) (by omega) il] at top
  have u := first_square P hh hp hr full (i+1) il
  have e := loss_eq P hh i
  have d := hit P hh hp hr i il
  have g := density_lead P hh hp hr i il
  simp only [inc,branch,cs] at e d g
  have x : ((i:ℝ)+1)*h = cell h (i+1) := by simp [cell]
  rw [← x] at u
  exact ⟨first_pos P hh hp hr 0 i il.le,first_mono P hh hp hr 0 i il,
    first_pos P hh hp hr i i il.le,top,u,first_tail P hh hp hr full i (by omega) il,
    first_growth P hh hr i il,e.le,d,g⟩
