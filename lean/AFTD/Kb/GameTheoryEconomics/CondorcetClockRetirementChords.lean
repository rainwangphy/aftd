import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementMoments
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementDistribution
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCompression

/-!
# condorcet_clock_retirement_chords

Topic: social_choice   Node: e28092b97577

Provenance: helper lemma. OP-4157, IN-2737. See state/campaigns/condorcet_four_tools/clock_duration.md and clock_moving.md, experiment 77871.

For a quartic with nonnegative degree-two Bernstein controls of its second derivative, lower bounds on the expected minimum with finitely many cut dates give an explicit upper bound on its mean at a normalized retirement time. The dates need not be ticks.
-/

namespace ClockExit
open Finset ClockPrivate
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
def quart (a b c u : ℝ) := a*u^2+b*u^3+c*u^4
def qder (a b c u : ℝ) := 2*a*u+3*b*u^2+4*c*u^3
def sec (a b c l r : ℝ) :=
  a*(l+r)+b*(l^2+l*r+r^2)+c*(l^3+l^2*r+l*r^2+r^3)
def twice (a b c l t r : ℝ) :=
  a+b*(l+t+r)+c*(l^2+t^2+r^2+l*t+l*r+t*r)
def pot (a b c t s : ℝ) := min t s * qder a b c s - quart a b c (min t s)
def piece (a b c l r x y : ℝ) :=
  (sec a b c l r-qder a b c l)*x + (qder a b c r-sec a b c l r)*y

lemma twice_pos {a b c l t r : ℝ} (fa : 0 ≤ a) (fb : 0 ≤ a + 3*b/2) (fc : 0 ≤ a+3*b+6*c)
    (ll : 0 ≤ l) (lu : l ≤ 1) (tl : 0 ≤ t) (tu : t ≤ 1) (rl : 0 ≤ r) (ru : r ≤ 1) :
    0 ≤ twice a b c l t r := by
  let u := 1-l
  let v := 1-t
  let w := 1-r
  have ul : 0 ≤ u := sub_nonneg.mpr lu
  have vl : 0 ≤ v := sub_nonneg.mpr tu
  have wl : 0 ≤ w := sub_nonneg.mpr ru
  have e : twice a b c l t r =
      (a*(u^2+v^2+w^2+u*v+u*w+v*w) +
       (a+3*b/2)*(2*(l*u+t*v+r*w)+l*v+t*u+l*w+r*u+t*w+r*v) +
       (a+3*b+6*c)*(l^2+t^2+r^2+l*t+l*r+t*r))/6 := by
    unfold twice u v w
    ring
  rw [e]
  positivity

lemma piece_bound {a b c l r : ℝ} (fa : 0 ≤ a) (fb : 0 ≤ a+3*b/2) (fc : 0 ≤ a+3*b+6*c)
    (ll : 0 ≤ l) (lr : l ≤ r) (ru : r ≤ 1) (t : ℝ) :
    piece a b c l r (min t l) (min t r) ≤ pot a b c t r - pot a b c t l := by
  unfold piece pot
  rcases le_total t l with tl|lt
  · rw [min_eq_left tl,min_eq_left (tl.trans lr)]
    exact le_of_eq (by ring)
  rw [min_eq_right lt]
  rcases le_total r t with rt|tr
  · rw [min_eq_right rt]
    unfold qder quart sec
    exact le_of_eq (by ring)
  rw [min_eq_left tr]
  apply sub_nonneg.mp
  have n := twice_pos fa fb fc ll (lr.trans ru) (ll.trans lt) (tr.trans ru) (ll.trans lr) ru
  convert mul_nonneg (mul_nonneg (sub_nonneg.mpr lt) (sub_nonneg.mpr tr)) n using 1 <;> try rfl
  unfold qder quart sec twice
  ring

lemma piece_coefs {a b c l r : ℝ} (fa : 0 ≤ a) (fb : 0 ≤ a+3*b/2) (fc : 0 ≤ a+3*b+6*c)
    (ll : 0 ≤ l) (lr : l ≤ r) (ru : r ≤ 1) :
    0 ≤ sec a b c l r-qder a b c l ∧ 0 ≤ qder a b c r-sec a b c l r := by
  have t := sub_nonneg.mpr lr
  constructor
  · convert mul_nonneg t (twice_pos fa fb fc ll (lr.trans ru) ll (lr.trans ru) (ll.trans lr) ru) using 1 <;> try rfl
    unfold twice sec qder
    ring
  · convert mul_nonneg t (twice_pos fa fb fc ll (lr.trans ru) (ll.trans lr) ru (ll.trans lr) ru) using 1 <;> try rfl
    unfold twice sec qder
    ring
end
end ClockExit

open ClockExit ClockPrivate Finset
set_option maxHeartbeats 5000000

theorem condorcet_clock_retirement_chords
    (h : ℝ) (hp : 0 < h) (hs : h < 1) (n : ℕ) (hn : 0 < n)
    (s : Stream) (w : ℕ → ℝ) (p : Law h n s w)
    (a b c : ℝ) (fa : 0 ≤ a) (fb : 0 ≤ a+3*b/2) (fc : 0 ≤ a+3*b+6*c)
    (N : ℕ) (z f : ℕ → ℝ) (start : z 0 = 0) (finish : z N = 1)
    (box : ∀ j < N, 0 ≤ z j ∧ z j ≤ z (j+1) ∧ z (j+1) ≤ 1)
    (gap : ∀ j ≤ N, f j ≤ mean n w (fun m => min (ratio h n m) (z j))) :
    let A := (1-s.a n)/(1-(1-h)^n)
    mean n w (fun m => quart a b c (ratio h n m)) ≤
      A*qder a b c 1-∑ j ∈ range N, piece a b c (z j) (z (j+1)) (f j) (f (j+1)) := by
  intro A
  let V (t : ℝ) := mean n w (fun m => pot a b c (ratio h n m) t)
  have startV : V (z 0) = 0 := by
    rw [start]
    unfold V
    refine Eq.trans ?_ (const_mean p.mass 0)
    apply congrArg (mean n w)
    funext m
    simp only [pot,min_eq_right (ratio_box hp hs hn m).1,quart,qder]
    ring
  have endV : V (z N) = A*qder a b c 1-mean n w (fun m => quart a b c (ratio h n m)) := by
    rw [finish]
    have e (m : ℕ) : pot a b c (ratio h n m) 1 =
        qder a b c 1*ratio h n m-quart a b c (ratio h n m) := by
      rw [pot,min_eq_left (ratio_box hp hs hn m).2.1,mul_comm]
    unfold V
    simp only [e,mean_minus,mean_smul,(condorcet_clock_retirement_moments h hp hs n hn s w p).1]
    unfold A; ring
  have localP (j) (hj : j < N) :
      piece a b c (z j) (z (j+1)) (f j) (f (j+1)) ≤ V (z (j+1)) - V (z j) := by
    obtain ⟨hl,he,hr⟩ := box j hj
    obtain ⟨u,v⟩ := piece_coefs fa fb fc hl he hr
    have t := mean_mono p (fun m _ => piece_bound fa fb fc hl he hr (ratio h n m))
    unfold piece at t ⊢
    rw [mean_plus,mean_smul,mean_smul,mean_minus] at t
    exact (add_le_add (mul_le_mul_of_nonneg_left (gap _ hj.le) u)
      (mul_le_mul_of_nonneg_left (gap _ hj) v)).trans t
  have k := sum_le_sum fun j hj => localP j (mem_range.mp hj)
  rw [sum_range_sub (fun j => V (z j)),startV,endV] at k
  linarith only [k]
