import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementMoments
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoBox
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementDistribution
import AFTD.Kb.GameTheoryEconomics.CondorcetClockElapsedFloor
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCompression
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration

/-!
# condorcet_clock_retirement_five

Topic: social_choice   Node: 106082478baa

Provenance: helper lemma. OP-4157, IN-2737. Private drift with a third moment of the retirement times. See state/campaigns/condorcet_four_tools/clock_five.md and experiments 77978, 77983, 78024.

The linear, live, quadratic and cubic retirement moments of one clock with the quadratic readiness cap are a convex combination of five explicit vectors, at every positive observation time.
-/

namespace ClockFive
open ClockExit ClockEcho ClockPrivate Finset
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 18000

def scale (q : ℝ) := 21/50 / elapsed q

def peak (q : ℝ) := 29/50+21/50*q

def top (q x : ℝ) := min (bar q) ((x-29/50)*(269/500+461/1000*q)/(21/50))

abbrev Row := Fin 5 → ℝ

def obs (u v a b : ℝ) : Row := ![1,u,v,a,b]

def point (q : ℝ) (i : Fin 5) : Row :=
  ![obs 0 0 0 0, obs (dg q) (dg q) 0 0, obs (scale q) 0 0 0,
    obs (scale q) 0 (scale q) 0, obs (scale q) 0 0 (scale q)] i

def wt (q A V N R : ℝ) : Row :=
  ![1-V/dg q-(A-V)/scale q, V/dg q, (A-V-N-R)/scale q, N/scale q, R/scale q]

def cubicMass (h : ℝ) (n j : ℕ) := ratio h n j * bendMass h n j

def atomRow (h : ℝ) (n j : ℕ) :=
  obs (ratio h n j) (indicator n j) (bendMass h n j) (cubicMass h n j)

def means (h : ℝ) (n : ℕ) (w : ℕ → ℝ) : Row :=
  fun i => mean n w (fun j => atomRow h n j i)

lemma limits {q : ℝ} (ql : 0 < q) (qh : q < 1) :
    0 < dg q ∧ 0 < elapsed q ∧ elapsed q < 1 ∧ 0 < scale q ∧
    elapsed q*dg q = 21/50*(1-q) ∧ (1-elapsed q)*dg q = bar q := by
  have dp : 0 < dg q := lt_of_lt_of_le (by norm_num) (dg_bound ql.le qh.le).1
  have e : elapsed q*dg q = 21/50*(1-q) := div_mul_cancel₀ _ dp.ne'
  have t : (1-elapsed q)*dg q = bar q := by
    rw [sub_mul,e,one_mul]; unfold dg bar; ring
  have z : 0 < elapsed q := div_pos (mul_pos (by norm_num) (sub_pos.mpr qh)) dp
  have a : 0 < bar q := by unfold bar; positivity
  exact ⟨dp,z,sub_pos.mp (pos_of_mul_pos_left (show 0 < (1-elapsed q)*dg q by rw [t]; exact a) dp.le),
    div_pos (by norm_num) z,e,t⟩

lemma roof {q x r : ℝ} (ql : 0 < q) (qh : q < 1) (xl : 29/50 ≤ x)
    (speed : r ≤ cap (1-x)) (past : r/(1-elapsed q) ≤ (1-x)/elapsed q) :
    r ≤ top q x := by
  obtain ⟨dp,z,zu,_,eq1,eq2⟩ := limits ql qh
  have s : 0 < 1-elapsed q := sub_pos.mpr zu
  have t : 0 ≤ 269/500+461/1000*q := by positivity
  unfold top
  rcases le_total x (peak q) with a|a
  · have e : r ≤ (x-29/50)*(269/500+461/1000*q)/(21/50) := by
      apply speed.trans
      unfold cap ClockQuad.H
      unfold peak at a
      linarith only [mul_nonneg (sub_nonneg.mpr xl) (sub_nonneg.mpr a)]
    refine le_min (e.trans ?_) e
    unfold bar; unfold peak at a
    linarith only [mul_le_mul_of_nonneg_right a t]
  · have e : r ≤ bar q := by
      have u : (1-x)/elapsed q ≤ dg q := by
        apply (div_le_iff₀ z).mpr
        rw [mul_comm,eq1]
        unfold peak at a
        linarith
      rw [← eq2, mul_comm]
      exact (div_le_iff₀ s).mp (past.trans u)
    refine le_min e (e.trans ?_)
    unfold bar; unfold peak at a
    linarith only [mul_le_mul_of_nonneg_right a t]

lemma simplex {q x r A V N R : ℝ} (ql : 0 < q) (qh : q < 1)
    (xp : A = (1-x)/elapsed q) (vp : V = r/(1-elapsed q))
    (nn : 0 ≤ V) (n0 : 0 ≤ N) (r0 : 0 ≤ R) (last : N+R ≤ A-V)
    (up : r ≤ top q x) :
    (∀ i, 0 ≤ wt q A V N R i) ∧ (∑ i, wt q A V N R i) = 1 ∧
      ∀ j, ∑ i, wt q A V N R i * point q i j = obs A V N R j := by
  obtain ⟨dp,z,zu,sp,eq1,eq2⟩ := limits ql qh
  have t : 0 < 1-elapsed q := sub_pos.mpr zu
  have ve := (eq_div_iff t.ne').mp vp
  have ae := (eq_div_iff z.ne').mp xp
  have e : V/dg q*bar q = r := by
    rw [← eq2,mul_comm (1-elapsed q),← mul_assoc,div_mul_cancel₀ _ dp.ne',ve]
  have vv : V/dg q*(21/50*q) ≤ x-29/50 := by
    have pos : 0 < 269/500+461/1000*q := by positivity
    apply le_of_mul_le_mul_right _ pos
    have v := (le_min_iff.mp up).2
    unfold bar at e
    linarith only [e,v]
  have diff : (A-V)/scale q = (A-V)*elapsed q/(21/50) := by
    unfold scale; field_simp
  have ve' : V/dg q*(21/50*(1-q)) = V*elapsed q := by
    rw [← eq1,mul_comm (elapsed q),← mul_assoc,div_mul_cancel₀ _ dp.ne']
  have zero : 0 ≤ 1-V/dg q-(A-V)/scale q := by
    rw [diff]
    linarith only [vv,ve',ae]
  have n1 : 0 ≤ A-V-N-R := by linarith only [last]
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact zero
    · exact div_nonneg nn dp.le
    · exact div_nonneg n1 sp.le
    · exact div_nonneg n0 sp.le
    · exact div_nonneg r0 sp.le
  · simp [Fin.sum_univ_succ, wt]
    <;> ring
  · intro j
    fin_cases j <;> simp [Fin.sum_univ_succ, wt, point, obs, div_mul_cancel₀ _ sp.ne',
      div_mul_cancel₀ _ dp.ne'] <;> ring

end
end ClockFive

open ClockExit ClockPrivate ClockFive ClockEcho Finset
set_option maxHeartbeats 6500000
set_option maxRecDepth 20000

theorem condorcet_clock_retirement_five
    (h : ℝ) (hp : 0 < h) (hs : h < 1) (n : ℕ) (hn : 0 < n)
    (s : Stream) (w : ℕ → ℝ) (p : Law h n s w)
    (q : ℝ) (ql : 0 < q) (qh : q < 1) (e : elapsed q = 1-(1-h)^n)
    (xl : 29/50 ≤ s.a n) (speed : s.a n-s.b n ≤ cap (1-s.a n)) :
    let u := means h n w
    let f := wt q (u 1) (u 2) (u 3) (u 4)
    u 1 = (1-s.a n)/elapsed q ∧ u 2 = (s.a n-s.b n)/(1-elapsed q) ∧
      s.a n-s.b n ≤ top q (s.a n) ∧ (∀ i, 0 ≤ f i) ∧ (∑ i, f i) = 1 ∧
      ∀ j, ∑ i, f i * point q i j = u j := by
  intro u f
  have m := condorcet_clock_retirement_moments h hp hs n hn s w p
  have a : u 1 = (1-s.a n)/elapsed q := by rw [e]; exact m.1
  have v : u 2 = (s.a n-s.b n)/(1-elapsed q) := by rw [e,sub_sub_cancel]; exact m.2.1
  have nn : 0 ≤ u 2 := sum_nonneg fun j hj =>
    mul_nonneg (p.pos j (mem_range.mp hj)) (by change 0 ≤ indicator n j; unfold indicator; split <;> norm_num)
  have bn : 0 ≤ u 3 := m.2.2.1
  have rn : 0 ≤ u 4 := sum_nonneg fun j hj => mul_nonneg (p.pos j (mem_range.mp hj))
    (mul_nonneg (ratio_box hp hs hn j).1 (ratio_box hp hs hn j).2.2.1)
  have mix : u 3+u 4 ≤ u 1-u 2 := by
    change mean n w (bendMass h n) + mean n w (cubicMass h n) ≤
      mean n w (ratio h n) - mean n w (indicator n)
    rw [← mean_plus,← mean_minus]
    apply mean_mono p
    intro j _
    have t := ratio_box hp hs hn j
    by_cases hj : n < j
    · have y : ratio h n j = 1 := by
        have g : 0 < 1-(1-h)^n := by rw [← e]; exact (limits ql qh).2.1
        simp only [ClockExit.ratio,stamp,ClockExit.atom,min_eq_left hj.le,div_self g.ne']
      simp [cubicMass,bendMass,indicator,y,hj]
    · simp only [indicator,if_neg hj,sub_zero,cubicMass,bendMass]
      linarith only [pow_nonneg t.1 3]
  have h0 := roof ql qh xl speed (by rw [← v,← a]; linarith only [mix,bn,rn])
  have hm : obs (u 1) (u 2) (u 3) (u 4) = u := by
    funext j
    fin_cases j
    · exact (const_mean p.mass 1).symm
    all_goals rfl
  have r := simplex ql qh a v nn bn rn mix h0
  exact ⟨a,v,h0,r.1,r.2.1,fun i => (r.2.2 i).trans (congrFun hm i)⟩
