import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMixedEnvelope
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoBox
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSpreadSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivatePast
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrefixPrices
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration
import AFTD.Kb.GameTheoryEconomics.CondorcetClockElapsedFloor
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMinimumCredit
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCompression
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrefixCompression
import AFTD.Kb.GameTheoryEconomics.CondorcetClockEndpointPrices
import AFTD.Kb.GameTheoryEconomics.CondorcetClockProductComparison

/-!
# condorcet_clock_observation

Topic: social_choice   Node: 954157e404ed

Provenance: helper lemma. IN-2737, OP-4157. For condorcet_clock_private_drift and the companion shared echo estimate. See state/campaigns/condorcet_four_tools/clock_residual.md, experiments 77748, 77758 and 77759.

For any observation k in the four-history clock comparison, full and prefix credit obey the fixed floor and unadjusted cap, and both lower estimates on the remaining credit apply with every inactive lower bound at k. At positive k the same four marks give the cubic survival box, current inactive bounds and an upper estimate for the private prefix with a two-tick error.
-/

open Finset ClockQuad ClockRace ClockBand ClockMean
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem condorcet_clock_observation
    (h : ℝ) (pos : 0 < h) (small : 1000000000000*h ≤ 1) (n k : ℕ) (kn : k ≤ n)
    (x z : ℕ → Fin 4 → ℝ)
    (start : ∀ i, x 0 i = 1)
    (bounds : ∀ j ≤ n, ∀ i, 1 - ClockReserve.cap ≤ x j i ∧ x j i ≤ 1 ∧
      0 ≤ z j i ∧ z j i ≤ x j i ∧ x j i - z j i ≤ ClockReserve.allowed (1 - x j i))
    (inactive : ∀ j < n, ∀ i, z j i ≤ z (j+1) i)
    (nextTick : ∀ j < n, ∀ i, x (j+1) i = (1-h)*x j i + h*z j i) :
    let W := ClockReserve.fast h x z n + ∏ i, x n i
    let F := ClockReserve.fast h x z k
    let input := fun i : Fin 4 =>
      ClockPrivate.Stream.mk (fun j => x j i) (fun j => z j i)
    let I := ClockPrivate.total h k (input 1) (input 2) (input 3)
    let Z := 1-(1-h)^k
    62711768229/125000000000 ≤ W ∧ 0 ≤ F ∧ ClockQuad.β / W * F ≤ 21/50 ∧
      (∀ d : Fin 4 → ℝ, d ≤ z k →
        ClockMean.fee (x k) d ≤ W-F+1/100000 ∧
        ClockMean.fee (x k) d + (∏ i, ClockMean.sc (d i)) *
          ClockMean.correction (ClockMean.res d (x k)) ≤ W-F+1/50000000) ∧
      (0 < k → ∃ (r : ℝ) (b : Bool) (c : Fin 4 → ℝ), ClockMean.Param Z r b ∧
        (∀ i, ClockEcho.rangeOK (1-r) (c i) ∧ x k i = ClockMean.base Z (c i) ∧
          ClockMean.off Z (c i) ≤ z k i) ∧
        I ≤ ClockEcho.past Z (1-c 1) (1-c 2) (1-c 3)+2*h) := by
  intro W F input I Z
  have l (j) (hj : j ≤ n) (i) : 58/100 ≤ x j i := by
    have t := (bounds j hj i).1
    unfold ClockReserve.cap at t
    linarith only [t]
  have m (j) (hj : j ≤ n) (i) : x j i-z j i ≤ shape ((1-x j i)/H) 1 := by
    have t := (bounds j hj i).2.2.2.2
    unfold ClockReserve.allowed ClockReserve.cap at t
    unfold shape H
    linarith only [t]
  have g (j) (hj : j ≤ n) : ClockRace.floor (x j) ≤ z j := by
    intro i
    unfold ClockRace.floor ClockRace.inactive
    rw [fact]
    unfold ClockRace.norm
    linarith only [m j hj i]
  have minw : 62711768229/125000000000 ≤ W :=
    condorcet_clock_minimum_credit h pos (by linarith) n x z start
      (fun j hj i => ⟨l j hj i,(bounds j hj i).2.1,(bounds j hj i).2.2.1,
        (bounds j hj i).2.2.2.1,m j hj i⟩) nextTick
  have wp : 0 < W := by linarith
  have prefixBound (a) (ha : a ≤ n) := condorcet_clock_prefix_prices h pos (by linarith) a x z start
    (fun j hj i => ⟨(bounds j (hj.trans ha) i).2.2.1,(bounds j (hj.trans ha) i).2.2.2.1,
      (bounds j (hj.trans ha) i).2.1⟩) (fun j hj => inactive j (hj.trans_le ha))
      (fun j hj => nextTick j (hj.trans_le ha))
  have nn (j) (hj : j < n) : 0 ≤ h*((∏ i, x j i) - ∏ i, z j i) :=
    mul_nonneg pos.le (sub_nonneg.mpr (prod_le_prod (fun i _ => (bounds j hj.le i).2.2.1)
      (fun i _ => (bounds j hj.le i).2.2.2.1)))
  have fn : 0 ≤ F := sum_nonneg fun j hj => nn j ((mem_range.mp hj).trans_le kn)
  have fg : F ≤ ClockReserve.fast h x z n := by
    exact sum_le_sum_of_subset_of_nonneg (range_mono kn) fun j hj _ => nn j (mem_range.mp hj)
  have pb : β / W * F ≤ 21/50 := by
    apply le_trans (mul_le_mul_of_nonneg_left fg (show 0 ≤ β/W by unfold β; positivity))
    exact le_trans ((prefixBound n le_rfl).2 (l n le_rfl)) (by norm_num)
  refine ⟨minw,fn,pb,?_,?_⟩
  · intro d hd
    have cm (j) (hj : j ≤ n-k) : d ≤ z (k+j) := by
      induction j with
      | zero => exact hd
      | succ j ih => exact (ih (by omega)).trans (fun i => inactive (k+j) (by omega) i)
    have hbs (j) (hj : j ≤ n-k) (i) :
        ClockMean.L ≤ x (k+j) i ∧ x (k+j) i ≤ 1 ∧ 0 ≤ z (k+j) i ∧
        z (k+j) i ≤ x (k+j) i ∧ ClockRace.floor (x (k+j)) i ≤ z (k+j) i ∧ d i ≤ z (k+j) i :=
      ⟨l _ (by omega) i,(bounds _ (by omega) i).2.1,(bounds _ (by omega) i).2.2.1,
        (bounds _ (by omega) i).2.2.2.1,g _ (by omega) i,cm j hj i⟩
    have eq : stream h (fun j => x (k+j)) (fun j => z (k+j)) (n-k) = W-F := by
      have a := sum_range_add (fun j => h*((∏ i, x j i) - ∏ i, z j i)) k (n-k)
      rw [Nat.add_sub_of_le kn] at a
      unfold W F ClockReserve.fast stream
      dsimp only
      rw [Nat.add_sub_of_le kn,a]
      ring
    rw [← eq]
    exact ⟨condorcet_clock_scaled_suffix h pos small (n-k)
        (fun j => x (k+j)) (fun j => z (k+j)) d hbs (fun j hj i => nextTick (k+j) (by omega) i),
      condorcet_clock_spread_suffix h pos small (n-k)
        (fun j => x (k+j)) (fun j => z (k+j)) d hbs (fun j hj i => nextTick (k+j) (by omega) i)⟩
  · intro kp
    have hp : 0 ≤ 1-h := by linarith
    have zp : 0 < Z := sub_pos.mpr (pow_lt_one₀ hp (by linarith) kp.ne')
    have zu : Z ≤ 1 := sub_le_self _ (pow_nonneg hp k)
    obtain ⟨r,b,par⟩ := ClockMean.param zp zu
    obtain ⟨c,hc,_⟩ := (prefixBound k kn).1
    obtain ⟨time,ql,qh⟩ := ClockEcho.from_param par
    have ce (i) : x k i = base Z (c i) := by rw [(hc i).2.2]; unfold ClockPrefix.line base Z; ring
    have cu (i) : c i ≤ 1 := (hc i).2.1.trans ((bounds k kn i).2.2.2.1.trans (bounds k kn i).2.1)
    refine ⟨r,b,c,par,fun i => ⟨⟨?_,cu i⟩,ce i, max_le (hc i).2.1 ?_⟩,?_⟩
    · have et : Z*ClockEcho.dg (1-r) = 21/50*(1-(1-r)) :=
        ((div_eq_iff (show ClockEcho.dg (1-r) ≠ 0 from ne_of_gt
          (lt_of_lt_of_le (by norm_num) (ClockEcho.dg_bound ql qh.le).1))).mp time).symm
      have floor := condorcet_clock_elapsed_floor h k (fun j => x j i) pos small (start i)
        (fun j hj => (bounds j (hj.trans kn) i).2.1) (fun j hj => by
          have v : x j i-z j i ≤ ClockEcho.cap (1-x j i) := by
            have a := m j (hj.le.trans kn) i
            unfold ClockEcho.cap H
            unfold shape H at a
            linarith only [a]
          rw [nextTick j (hj.trans_le kn)]
          linarith only [mul_le_mul_of_nonneg_left v pos.le])
        (1-r) ql qh.le et
      rw [← ClockEcho.first par,ce] at floor
      exact le_of_mul_le_mul_left (by unfold base at floor; linarith only [floor]) zp
    · rw [← ce]
      have e : C (x k i) 1 = ClockRace.floor (x k) i := by
        unfold ClockRace.floor ClockRace.inactive C ClockMean.V; rw [fact,mul_one]; rfl
      rw [e]
      exact g k kn i
    · have good (i) : ClockPrivate.valid h k (input i) :=
        ⟨start i,fun j hj => ⟨(bounds j (hj.trans kn) i).2.2.1,
          (bounds j (hj.trans kn) i).2.2.2.1,(bounds j (hj.trans kn) i).2.1⟩,
          fun j hj => inactive j (hj.trans_le kn) i,fun j hj => nextTick j (hj.trans_le kn) i⟩
      obtain ⟨a,d,e,ha,hd,he,ub⟩ := condorcet_clock_private_compression h k pos
        (by linarith) _ _ _ (good 1) (good 2) (good 3)
      have uniq (i) (v : ℝ) (hv : (input i).a k = ClockPrefix.line h v k) : v = c i := by
        change x k i = _ at hv
        rw [(hc i).2.2] at hv
        unfold ClockPrefix.line at hv
        exact (mul_left_cancel₀ zp.ne' (add_left_cancel hv)).symm
      rw [uniq 1 a ha.2.2,uniq 2 d hd.2.2,uniq 3 e he.2.2] at ub
      exact ub.trans (condorcet_clock_private_past h k pos (by linarith) _ _ _
        ⟨(hc 1).1,cu 1⟩ ⟨(hc 2).1,cu 2⟩ ⟨(hc 3).1,cu 3⟩)
