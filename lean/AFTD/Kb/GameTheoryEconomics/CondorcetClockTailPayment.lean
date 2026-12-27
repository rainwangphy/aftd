import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTailOrdered
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTailTerminal
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementContinuous
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementDistribution
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementKernel
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementMoments
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementTransfer
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTailBudget
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCompression
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints

/-!
# condorcet_clock_tail_payment

Topic: social_choice   Node: 5620de4dc95f

Provenance: helper lemma. OP-4157, harvest IN-2926. IN-2737, experiment 77904, state/campaigns/condorcet_four_tools/clock_tail.md. Existing comparison for condorcet_clock_private_drift.

For four valid retirement streams with final survivals at least 0.58, common survival at most one and positive tick at most 10⁻¹², each branch cost plus 1/50000 is at most the branch gain times the difference of common survival times 0.58³ and the branch offset.
-/

namespace ClockTail
open ClockExit ClockPrivate Finset
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 25000

def markMean (n : ℕ) (w : ℕ → ℝ) (f : ℕ → Mark) : Mark :=
  ⟨mean n w (fun i => (f i).s), mean n w (fun i => (f i).x),
    mean n w (fun i => (f i).y), mean n w (fun i => (f i).z)⟩

lemma mean_right (n : ℕ) (w f : ℕ → ℝ) (c : ℝ) :
    mean n w (fun m => f m*c) = mean n w f * c := by
  simp only [mean,sum_mul,mul_assoc]

lemma mean_div (n : ℕ) (w f : ℕ → ℝ) (c : ℝ) :
    mean n w (fun m => f m/c) = mean n w f / c := by
  simp only [div_eq_mul_inv,mean_right]

lemma sym_rotate (i j k : Mark → ℝ) (a b c : Mark) : sym i j k a b c = sym i j k b c a := by
  unfold sym
  ring
lemma sym_flip (i j k : Mark → ℝ) (a b c : Mark) : sym i j k a b c = sym i j k b a c := by
  unfold sym
  ring

lemma offer_avg (n : ℕ) (w : ℕ → ℝ) (f : ℕ → Mark) (b c : Mark)
    (B side : Bool) (t : ℝ) :
    mean n w (fun i => offer B side 1 t (f i) b c) =
      offer B side 1 t (markMean n w f) b c := by
  have i : mean n w (fun m => (f m).s) = (markMean n w f).s := rfl
  have j : mean n w (fun m => (f m).x) = (markMean n w f).x := rfl
  have k : mean n w (fun m => (f m).y) = (markMean n w f).y := rfl
  have l : mean n w (fun m => (f m).z) = (markMean n w f).z := rfl
  cases B <;> cases side <;>
    simp only [offer,list00,list01,list10,list11,Bool.false_eq_true,if_true,if_false,
      mean_plus,mean_smul,mean_div,sym,mean_right,i,j,k,l]

lemma price_avg (n : ℕ) (w : ℕ → ℝ) (f : ℕ → Mark) (b c : Mark)
    (B : Bool) (Y t : ℝ) :
    mean n w (fun i => price B Y t (f i) b c) =
      price B Y t (markMean n w f) b c := by
  simp only [price,mix,mean_div,mean_plus,mean_smul,offer_avg]

lemma price_rotate (B : Bool) (Y t : ℝ) (a b c : Mark) :
    price B Y t a b c = price B Y t b c a := by
  have v (i j k : Mark → ℝ) := sym_rotate i j k a b c
  cases B <;> simp only [price,offer,list00,list01,list10,list11,Bool.false_eq_true,
    if_true,if_false,v]
lemma price_flip (B : Bool) (Y t : ℝ) (a b c : Mark) :
    price B Y t a b c = price B Y t b a c := by
  have v (i j k : Mark → ℝ) := sym_flip i j k a b c
  cases B <;> simp only [price,offer,list00,list01,list10,list11,Bool.false_eq_true,
    if_true,if_false,v]

lemma triple_eval (n : ℕ) (wa wb wc : ℕ → ℝ) (f : ℕ → Mark) (B : Bool) (Y t : ℝ) :
    triple n wa wb wc (fun i j k => price B Y t (f i) (f j) (f k)) =
      price B Y t (markMean n wa f) (markMean n wb f) (markMean n wc f) := by
  have step (a b : Mark) (w : ℕ → ℝ) : mean n w (fun i => price B Y t a b (f i)) =
      price B Y t (markMean n w f) a b := by
    rw [← price_avg]
    exact mean_congr (fun _ _ => price_rotate _ _ _ _ _ _ |>.trans (price_rotate _ _ _ _ _ _))
  simp only [triple,step]

lemma mean_offer_time (n : ℕ) (w f : ℕ → ℝ) (p : ∑ m ∈ range (n+2), w m = 1)
    (B side : Bool) (a b c : Mark) :
    mean n w (fun m => offer B side 1 (f m) a b c) =
      offer B side 1 (mean n w f) a b c := by
  rw [offer_lin _ _ _ _ _ (mean n w f)]
  calc
    _ = mean n w (fun m => offer B side 1 0 a b c +
        f m*(offer B side 1 1 a b c-offer B side 1 0 a b c)) :=
      mean_congr (fun _ _ => offer_lin _ _ _ _ _ _)
    _ = _ := by rw [mean_plus,const_mean p,mean_right]

lemma mean_stamp {h : ℝ} {n : ℕ} {s : Stream} {w : ℕ → ℝ} (p : Law h n s w) :
    mean n w (stamp h n) = 1-s.a n := by
  unfold stamp
  rw [mean_minus,const_mean p.mass,p.surv n le_rfl]

lemma stamp_range {h : ℝ} (hp : 0 < h) (hs : h < 1) (n m : ℕ) :
    0 ≤ stamp h n m ∧ stamp h n m ≤ 1-(1-h)^n := by
  have p := (sub_pos.mpr hs).le
  have r : 1-h ≤ 1 := by linarith
  exact ⟨sub_nonneg.mpr (pow_le_one₀ p r),
    sub_le_sub_left (pow_le_pow_of_le_one p r (min_le_left _ _)) 1⟩

def marks (h : ℝ) (n i : ℕ) := powers (stamp h n i)

lemma moments_good {h : ℝ} {n : ℕ} {s : Stream} {w : ℕ → ℝ} (p : Law h n s w)
    (hp : 0 < h) (hs : h < 1) (l : 58/100 ≤ s.a n) :
    let a := markMean n w (marks h n)
    feasible a ∧ a.x = 1-s.a n := by
  have h1 := mean_stamp p
  dsimp only [feasible,markMean,marks,powers]
  refine ⟨⟨const_mean p.mass 1,show mean n w (stamp h n) ≤ _ by linarith,
    mean_mono p ?_,mean_mono p ?_,?_⟩,h1⟩
  · intro i _
    obtain ⟨u,v⟩ := stamp_range hp hs n i
    have m : stamp h n i ≤ 1 := v.trans (sub_le_self _ (pow_nonneg (sub_pos.mpr hs).le _))
    simpa only [pow_one] using pow_le_pow_of_le_one u m (by decide : 1 ≤ 2)
  · intro i _
    have m := (stamp_range hp hs n i).2.trans (sub_le_self _ (pow_nonneg (sub_pos.mpr hs).le _))
    exact pow_le_pow_of_le_one (stamp_range hp hs n i).1 m (by decide : 2 ≤ 3)
  · exact sum_nonneg fun i hi => mul_nonneg (p.pos i (mem_range.mp hi))
      (pow_nonneg (stamp_range hp hs n i).1 3)

lemma bound_atoms (h : ℝ) (hp : 0 < h) (hs : 1000000000000*h ≤ 1) (B : Bool)
    (Y : ℝ) (yl : 58/100 ≤ Y) (yh : Y ≤ 1) (n d a b c : ℕ) :
    Y*cost h n Y (gamma B) (atom h d) (atom h a) (atom h b) (atom h c) + eps/2 ≤
      price B Y (stamp h n d) (marks h n a) (marks h n b) (marks h n c) := by
  let R (i j k : ℕ) := Y*cost h n Y (gamma B) (atom h d) (atom h i) (atom h j) (atom h k) + eps/2 ≤
      price B Y (stamp h n d) (marks h n i) (marks h n j) (marks h n k)
  have cyc (i j k) : R i j k → R j k i := by
    unfold R
    rw [cost_cycle h n Y _ _ (atom h i),price_rotate B Y _ (marks h n i)]
    exact id
  have fl (i j k) : R i j k → R j i k := by
    have eq (u v w : Stream) :
        cost h n Y (gamma B) (atom h d) u v w = cost h n Y (gamma B) (atom h d) v u w := by
      refine sum_congr rfl fun j _ => ?_
      dsimp only [inst,ClockPrivate.I,ClockPrivate.A,ClockPrivate.B]
      ring
    unfold R
    rw [eq (atom h i),price_flip B Y _ (marks h n i)]
    exact id
  have h1 : h < 1 := by linarith
  have ordered (i j k : ℕ) (ij : i ≤ j) (jk : j ≤ k) : R i j k := by
    have r := (sub_pos.mpr h1).le
    have gl : |gamma B| ≤ 2 := by cases B <;> norm_num [gamma]
    have m (s t : ℕ) (st : s ≤ t) : stamp h n s ≤ stamp h n t :=
      sub_le_sub_left (pow_le_pow_of_le_one r (by linarith) (min_le_min_left n st)) 1
    obtain ⟨tl,tz⟩ := stamp_range hp h1 n d
    have realP := condorcet_clock_tail_ordered B Y _ _ _ _ _ yl yh tl
      (stamp_range hp h1 n i).1 (m i j ij) (m j k jk) (stamp_range hp h1 n k).2 tz
      (sub_le_self _ (pow_nonneg r _))
    have discrete := condorcet_clock_retirement_continuous h hp h1 Y (gamma B) (by linarith)
      gl d i j k n ij jk
    unfold R marks
    refine le_trans ?_ realP
    unfold eps
    linarith only [mul_le_mul_of_nonneg_left discrete (show 0 ≤ Y by linarith),
      mul_le_mul_of_nonneg_right yh hp.le,hs]
  change R a b c
  rcases le_total a b with ab|ba
  · rcases le_total b c with bc|cb
    · exact ordered a b c ab bc
    · rcases le_total a c with ac|ca
      · exact cyc _ _ _ (fl _ _ _ (ordered a c b ac cb))
      · exact cyc _ _ _ (ordered c a b ca ab)
  · rcases le_total a c with ac|ca
    · exact fl _ _ _ (ordered b a c ba ac)
    · rcases le_total b c with bc|cb
      · exact cyc _ _ _ (cyc _ _ _ (ordered b c a bc ca))
      · exact fl _ _ _ (cyc _ _ _ (ordered c b a cb ba))

end
end ClockTail

open ClockTail ClockExit ClockPrivate Finset
set_option maxHeartbeats 8000000

theorem condorcet_clock_tail_payment
    (h : ℝ) (hp : 0 < h) (hs : 1000000000000*h ≤ 1) (n : ℕ)
    (d a b c : Stream) (pd : valid h n d) (pa : valid h n a)
    (pb : valid h n b) (pc : valid h n c)
    (ld : 58/100 ≤ d.a n) (ud : d.a n ≤ 1)
    (la : 58/100 ≤ a.a n) (lb : 58/100 ≤ b.a n) (lc : 58/100 ≤ c.a n)
    (B : Bool) :
    cost h n (d.a n) (gamma B) d a b c + 1/50000 ≤
      gain B*(d.a n*(58/100)^3-ClockEcho.delta B) := by
  have h1 : h < 1 := by linarith
  obtain ⟨wd,pd'⟩ := condorcet_clock_retirement_distribution h hp h1 n d pd
  obtain ⟨wa,pa'⟩ := condorcet_clock_retirement_distribution h hp h1 n a pa
  obtain ⟨wb,pb'⟩ := condorcet_clock_retirement_distribution h hp h1 n b pb
  obtain ⟨wc,pc'⟩ := condorcet_clock_retirement_distribution h hp h1 n c pc
  let Y := d.a n
  let f := marks h n
  let X (w) := markMean n w f
  have bound (m : ℕ) : Y*cost h n Y (gamma B) (atom h m) a b c + eps/2 ≤
      price B Y (stamp h n m) (X wa) (X wb) (X wc) := by
    have t := triple_mono pa' pb' pc' fun i _ j _ k _ =>
      bound_atoms h hp hs B Y ld ud n m i j k
    rw [triple_eval] at t
    rw [← mean_triple pa' pb' pc']
    unfold triple at *
    simp only [mean_plus,mean_smul,const_mean pc'.mass,const_mean pb'.mass,const_mean pa'.mass] at t
    exact t
  have t := mean_mono pd' (fun m _ => bound m)
  rw [mean_plus,mean_smul,const_mean pd'.mass,mean_common pd'] at t
  unfold price mix at t
  rw [mean_div,mean_plus,mean_smul,mean_smul,mean_offer_time _ _ _ pd'.mass,
    mean_offer_time _ _ _ pd'.mass,mean_stamp pd'] at t
  obtain ⟨u,x⟩ := moments_good pa' hp h1 la
  obtain ⟨v,y⟩ := moments_good pb' hp h1 lb
  obtain ⟨w,z⟩ := moments_good pc' hp h1 lc
  have m := condorcet_clock_tail_terminal B Y ld ud _ _ _ u v w

  change Y*cost h n Y (gamma B) d a b c + eps/2 ≤
    price B Y (1-Y) (X wa) (X wb) (X wc) at t
  change price B Y (1-Y) (X wa) (X wb) (X wc) + eps ≤ _ at m
  apply le_of_mul_le_mul_left _ (show 0 < Y by unfold Y; linarith)
  unfold Y at *
  unfold eps at *
  linarith only [t,m,ud]
