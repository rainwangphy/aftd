import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockWaitingComparison
import AFTD.Kb.GameTheoryEconomics.CondorcetClockForwardGap
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSpreadSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMinimumCredit
import AFTD.Kb.GameTheoryEconomics.CondorcetClockProductComparison
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# condorcet_clock_waiting_gain

Topic: social_choice   Node: 91aebc849501

Provenance: helper lemma. OP-4157, IN-2737. Forward payment for condorcet_clock_private_drift. See state/campaigns/condorcet_four_tools/clock_duration.md, experiments 77793, 77798 and 77804.

Improve the stopping credit estimate from the spread comparison by a finite sum of gains from common inactive mass above the speed floor. This payment is uniform over all histories and all prefix lengths used to compute the gain.
-/

open ClockQuad ClockRace ClockMean ClockBand Finset
namespace ClockWait
open ClockBand ClockRace ClockMean ClockEcho Finset
noncomputable section
set_option maxHeartbeats 8000000

def triple (x : Profile) := x 1 * x 2 * x 3
def extra (x : Profile) := L^2*((x 1-L)+(x 2-L)+(x 3-L))
def bonus (Y B t : ℝ) := recovery Y B t * (1-12/5*t)
def gain (h B : ℝ) (x : Profile) (j : ℕ) :=
  extra x * max 0 (if (j:ℝ)*h ≤ 2/5 then bonus (x 0) B (j*h) else 0)

lemma split_prod (x : Profile) : ∏ i, x i = x 0 * triple x := by
  rw [ClockMean.four,triple]
  ring

lemma triple_order {x y : Profile} (p : ∀ i, 0 ≤ x i) (le : x ≤ y) :
    triple x ≤ triple y :=
  mul_le_mul (mul_le_mul (le 1) (le 2) (p 2) ((p 1).trans (le 1))) (le 3) (p 3)
    (mul_nonneg ((p 1).trans (le 1)) ((p 2).trans (le 2)))

lemma frange {x : Profile} (l : low ≤ x) (u : x ≤ 1) :
    (∀ i, 0 ≤ ClockRace.floor x i) ∧ ClockRace.floor x ≤ low := by
  constructor
  · exact fun i => (ClockRace.goodInput _ (l i) (u i)).1
  · intro i
    have t := (ClockRace.order L (x i) le_rfl (u i) (l i)).1
    rw [show ClockRace.inactive (ClockRace.norm L) = L by
      norm_num [ClockRace.inactive,ClockRace.norm,L,state,shape,H]] at t
    exact t

lemma triple_gap {x : Profile} (l : low ≤ x) (u : x ≤ 1) :
    extra x ≤ triple x - triple (ClockRace.floor x) := by
  have f := frange l u
  have a : 0 ≤ x 1-L := sub_nonneg.mpr (l 1)
  have b : 0 ≤ x 2-L := sub_nonneg.mpr (l 2)
  have c : 0 ≤ x 3-L := sub_nonneg.mpr (l 3)
  have p : 0 ≤ L := by norm_num [L]
  have d := triple_order f.1 f.2
  change triple (ClockRace.floor x) ≤ L*L*L at d
  unfold extra
  change _ ≤ x 1*x 2*x 3 - _
  linarith only [d,mul_nonneg (mul_nonneg a b) (p.trans (show L ≤ x 3 from l 3)),
    mul_nonneg (mul_nonneg a c) p,mul_nonneg (mul_nonneg b c) p]

lemma extra_nn {x : Profile} (l : low ≤ x) : 0 ≤ extra x :=
  mul_nonneg (sq_nonneg _) (add_nonneg (add_nonneg (sub_nonneg.mpr (l 1))
    (sub_nonneg.mpr (l 2))) (sub_nonneg.mpr (l 3)))

lemma fast0 (x : Profile) (i : Fin 4) :
    ClockRace.floor x i = x i - ClockEcho.cap (1-x i) := by
  unfold ClockRace.floor ClockRace.inactive
  rw [fact]
  unfold ClockEcho.cap ClockRace.norm shape
  ring

lemma shift_fast (h : ℝ) (x : Profile) (i : Fin 4) :
    shift h x (ClockRace.floor x) i = x i - h*ClockEcho.cap (1-x i) := by
  rw [shift,fast0]
  ring

lemma max_speed (a : ℝ) (lo : L ≤ a) (hi : a ≤ 1) :
    ClockEcho.cap (1-a) ≤ 12/5*(a-L) := by
  unfold ClockEcho.cap H L
  unfold L at lo
  linarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi),lo]

variable {h B : ℝ} {x : Profile}

lemma remains (hp : 0 < h) (hs : 4*h ≤ 1) (l : low ≤ x) (u : x ≤ 1) (j : ℕ) :
    (1-12/5*(j*h))*extra x ≤
    triple (path h ClockRace.floor x j) - triple (ClockRace.floor (path h ClockRace.floor x j)) := by
  have D := ClockRace.law h hp hs
  have t (n : ℕ) (i : Fin 4) : (1-12/5*(n*h))*(x i-L) ≤ path h ClockRace.floor x n i - L := by
    induction n with
    | zero => simp [path]
    | succ n ih =>
      obtain ⟨lm,um⟩ := box D l u n
      have r := max_speed _ (lm i) ((um.trans u) i)
      have e : ClockEcho.cap (1-path h ClockRace.floor x n i) ≤ 12/5*(x i-L) :=
        r.trans (by linarith only [um i])
      rw [path,shift_fast,Nat.cast_succ]
      linarith only [ih,mul_le_mul_of_nonneg_left e hp.le]
  obtain ⟨lm,um⟩ := box D l u j
  refine le_trans ?_ (triple_gap lm (um.trans u))
  unfold extra
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (add_le_add (t j 1) (t j 2)) (t j 3))
      (sq_nonneg L)]

lemma same_private (h B : ℝ) (x : Profile) (j : ℕ) :
    let a := path h (restrict B) x j
    let b := path h ClockRace.floor x j
    triple a = triple b ∧ triple (restrict B a) = triple (ClockRace.floor b) := by
  have aux (i : Fin 4) (e : i ≠ 0) (k : ℕ) : path h (restrict B) x k i =
      path h ClockRace.floor x k i := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [path,shift,restrict,if_neg e,ClockRace.floor,ih]
  dsimp only
  have a := fun k => aux 1 (by decide) k
  have b := fun k => aux 2 (by decide) k
  have c := fun k => aux 3 (by decide) k
  simp only [triple,restrict,ClockRace.floor,if_neg (show (1:Fin 4) ≠ 0 by decide),
    if_neg (show (2:Fin 4) ≠ 0 by decide),if_neg (show (3:Fin 4) ≠ 0 by decide),a j,b j,c j,and_self]

lemma gap_nn (hp : 0 < h) (hs : 4*h ≤ 1) (hb : B ≤ L)
    (l : low ≤ x) (u : x ≤ 1) (j : ℕ) :
    path h ClockRace.floor x j ≤ path h (restrict B) x j := by
  have D := ClockRace.law h hp hs
  have W := good hp hs hb
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    obtain ⟨lm,um⟩ := box D l u j
    obtain ⟨ln,un⟩ := box W l u j
    simp only [path]
    refine (ClockBand.mono D lm ih (un.trans u)).2.trans ?_
    exact fun i => add_le_add le_rfl (mul_le_mul_of_nonneg_left (raised _ _ i) hp.le)

lemma paid (hp : 0 < h) (hs : 4*h ≤ 1) (hb : B ≤ L)
    (l : low ≤ x) (u : x ≤ 1) (bp : ClockRace.floor x 0 ≤ B) (j : ℕ) :
    let a := path h (restrict B) x j
    let b := path h ClockRace.floor x j
    gain h B x j ≤ (a 0-b 0)*(triple b - triple (ClockRace.floor b)) := by
  intro a b
  have D := ClockRace.law h hp hs
  have z : 0 ≤ a 0-b 0 := sub_nonneg.mpr (gap_nn hp hs hb l u j 0)
  obtain ⟨lm,um⟩ := box D l u j
  have pos : 0 ≤ triple b - triple (ClockRace.floor b) :=
    (extra_nn lm).trans (triple_gap lm (um.trans u))
  have nn := mul_nonneg z pos
  have diff : recovery (x 0) B (j*h) ≤ a 0-b 0 := by
    rw [fast0] at bp
    refine condorcet_clock_forward_gap h j (fun n => path h (restrict B) x n 0)
      (fun n => path h ClockRace.floor x n 0) B hp D.small rfl bp ?_ ?_ ?_
    · intro k _
      obtain ⟨lk,uk⟩ := box D l u k
      exact ⟨lk 0,(uk.trans u) 0⟩
    · intro k _
      rw [path,shift]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _) hp.le)
    · intro k _
      rw [path,shift_fast]
  unfold gain
  rw [mul_max_of_nonneg _ _ (extra_nn l)]
  apply max_le
  · simpa using nn
  · split_ifs with m
    · have s : 0 ≤ 1-12/5*(j*h) := by linarith
      have t := mul_le_mul diff (remains hp hs l u j) (mul_nonneg s (extra_nn l)) z
      unfold bonus
      linarith only [t]
    · simpa using nn

lemma price_step (hp : 0 < h) (hs : 4*h ≤ 1) (hb : B ≤ L)
    (l : low ≤ x) (u : x ≤ 1) (bp : ClockRace.floor x 0 ≤ B) (j : ℕ) :
    let X := path h (restrict B) x
    let F := path h ClockRace.floor x
    let M := fun t => (X t 0-F t 0)*triple (ClockRace.floor (F t))
    M j + h*gain h B x j + h*((∏ i, F j i)-∏ i, ClockRace.floor (F j) i) ≤
      h*((∏ i, X j i)-∏ i, restrict B (X j) i) + M (j+1) := by
  intro X F M
  have D := ClockRace.law h hp hs
  obtain ⟨lm,um⟩ := box D l u j
  have a := (ClockBand.between D lm (um.trans u)).2
  have b := (ClockBand.mono D (D.keep _ lm (um.trans u)) a (um.trans u)).1
  have v : triple (ClockRace.floor (F j)) ≤ triple (ClockRace.floor (F (j+1))) :=
    triple_order (frange lm (um.trans u)).1 b
  have s : 0 ≤ X (j+1) 0 - F (j+1) 0 := sub_nonneg.mpr (gap_nn hp hs hb l u _ 0)
  have w := mul_le_mul_of_nonneg_left v s
  have k : h*gain h B x j ≤ h*((X j 0-F j 0)*(triple (F j)-triple (ClockRace.floor (F j)))) :=
    mul_le_mul_of_nonneg_left (paid hp hs hb l u bp j) hp.le
  have start : X (j+1) 0 - F (j+1) 0 =
      (1-h)*(X j 0-F j 0) + h*(restrict B (X j) 0 - ClockRace.floor (F j) 0) := by
    change shift h (X j) (restrict B (X j)) 0 - shift h (F j) (ClockRace.floor (F j)) 0 = _
    unfold shift
    ring
  have t : triple (X j) = triple (F j) := (same_private h B x j).1
  have v2 : triple (restrict B (X j)) = triple (ClockRace.floor (F j)) := (same_private h B x j).2
  dsimp only [M]
  rw [split_prod,split_prod,split_prod,split_prod,t,v2]
  linarith only [k,w,congrArg (· * triple (ClockRace.floor (F j))) start]

lemma advantage (hp : 0 < h) (hs : 4*h ≤ 1) (hb : B ≤ L)
    (l : low ≤ x) (u : x ≤ 1) (bp : ClockRace.floor x 0 ≤ B) (n : ℕ) :
    credit h ClockRace.floor n x + (∑ j ∈ range n, h*gain h B x j) ≤
      credit h (restrict B) n x := by
  let X := path h (restrict B) x
  let F := path h ClockRace.floor x
  let M := fun t => (X t 0-F t 0)*triple (ClockRace.floor (F t))
  let raw := fun (a : Profile → Profile) (g : ℕ → Profile) t =>
    h*((∏ i, g t i) - ∏ i, a (g t) i)
  have prefix_bound (m : ℕ) :
      (∑ j ∈ range m, raw ClockRace.floor F j) + (∑ j ∈ range m, h*gain h B x j) ≤
        (∑ j ∈ range m, raw (restrict B) X j) + M m := by
    induction m with
    | zero => simp [M,X,F,path]
    | succ j ih =>
      have r : M j + h*gain h B x j + raw ClockRace.floor F j ≤
          raw (restrict B) X j + M (j+1) := price_step hp hs hb l u bp j
      rw [sum_range_succ,sum_range_succ,sum_range_succ]
      linarith only [ih,r]
  obtain ⟨lm,um⟩ := box (ClockRace.law h hp hs) l u n
  have a : triple (ClockRace.floor (F n)) ≤ triple (F n) :=
    ((extra_nn lm).trans (triple_gap lm (um.trans u))) |> sub_nonneg.mp
  have t : triple (X n) = triple (F n) := (same_private h B x n).1
  have sn : 0 ≤ X n 0 - F n 0 := sub_nonneg.mpr (gap_nn hp hs hb l u n 0)
  have b : M n + (∏ i, F n i) ≤ ∏ i, X n i := by
    rw [split_prod,split_prod,t]
    dsimp only [M]
    linarith only [mul_le_mul_of_nonneg_left a sn]
  rw [← stream_eq,← stream_eq h (restrict B)]
  change ((∑ j ∈ range n, raw ClockRace.floor F j) + ∏ i, F n i) +
    (∑ j ∈ range n, h*gain h B x j) ≤ (∑ j ∈ range n, raw (restrict B) X j) + ∏ i, X n i
  linarith only [b,prefix_bound n]

end
end ClockWait
open ClockWait ClockRace ClockBand ClockMean Finset
set_option maxHeartbeats 6000000

theorem condorcet_clock_waiting_gain
    (h B : ℝ) (hp : 0 < h) (hs : 1000000000000*h ≤ 1) (hb : B ≤ L)
    (x z : ℕ → Profile) (n m : ℕ)
    (xl : ∀ j ≤ n, low ≤ x j) (xu : ∀ j ≤ n, x j ≤ 1)
    (zt : ∀ j < n, z j ≤ x j) (bound : ∀ j < n, ClockRace.floor (x j) ≤ z j)
    (off : ∀ j < n, B ≤ z j 0)
    (step : ∀ j < n, x (j+1) = shift h (x j) (z j))
    (init : ClockRace.floor (x 0) 0 ≤ B) :
    spreadPred (x 0) + (∑ j ∈ range m, h * ClockWait.gain h B (x 0) j) ≤
      stream h x z n := by
  have sh : 4*h ≤ 1 := by linarith
  have l := xl 0 (Nat.zero_le _)
  have u := xu 0 (Nat.zero_le _)
  have w := condorcet_clock_waiting_comparison h B hp sh hb x z n m xl xu zt bound off step
  dsimp only at w
  rw [ClockWait.stream_eq] at w
  have e := ClockWait.advantage hp sh hb l u init (n+m)
  have m1 : ∑ j ∈ range m, h*ClockWait.gain h B (x 0) j ≤
      ∑ j ∈ range (n+m), h*ClockWait.gain h B (x 0) j := by
    refine sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ => ?_
    exact mul_nonneg hp.le (mul_nonneg (extra_nn l) (le_max_left _ _))
  exact (add_le_add (spread_fast h hp hs (n+m) _ l u) m1).trans (e.trans w)
