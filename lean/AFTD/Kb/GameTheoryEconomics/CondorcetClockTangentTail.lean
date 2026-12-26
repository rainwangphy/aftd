import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTangentBudget
import AFTD.Kb.GameTheoryEconomics.CondorcetClockWaitingSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMixedEnvelope
import AFTD.Kb.GameTheoryEconomics.CondorcetClockWaitingGain
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMinimumCredit
import AFTD.Kb.GameTheoryEconomics.CondorcetClockProductComparison
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSpreadSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFiveBudget
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTangentVertices
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSpreadPerspective

/-!
# condorcet_clock_tangent_tail

Topic: social_choice   Node: 58fc8da87372

Provenance: helper lemma. OP-4157, IN-2762. Private drift for one shared input. See state/campaigns/condorcet_four_tools/tangent.md and experiments 78712, 78723, 78792.

On four clock histories, combine the suffix estimate scaled only by the common inactive mass with the unscaled estimate paying for waiting at the smaller of .58 and that inactive mass. Every convex combination bounds the suffix after a fixed allowance of 21 billionths.
-/

namespace ClockTangent
open ClockEcho ClockFive ClockMean Finset
noncomputable section
set_option maxHeartbeats 6000000

lemma wait_tail (h : ℝ) (pos : 0 < h) (small : 1000000000000*h ≤ 1) (n k : ℕ) (kn : k ≤ n)
    (x z : ℕ → Fin 4 → ℝ) (d : ℝ) (dp : 0 ≤ d) (du : d ≤ 2/5)
    (bounds : ∀ j ≤ n, ∀ i, 1 - ClockReserve.cap ≤ x j i ∧ x j i ≤ 1 ∧
      0 ≤ z j i ∧ z j i ≤ x j i ∧ x j i - z j i ≤ ClockReserve.allowed (1 - x j i))
    (inactive : ∀ j < n, ∀ i, z j i ≤ z (j+1) i)
    (nextTick : ∀ j < n, ∀ i, x (j+1) i = (1-h)*x j i + h*z j i) :
    ClockMean.spreadPred (x k) + ClockWait.extra (x k)*ClockWait.area (x k 0) (min (z k 0) ClockMean.L) d ≤
      ClockReserve.fast h x z n + ∏ i, x n i - ClockReserve.fast h x z k + 4*h := by
  have l (j) (hj : j ≤ n) (i) : 58/100 ≤ x j i := by
    have t := (bounds j hj i).1
    unfold ClockReserve.cap at t
    linarith only [t]
  have g (j) (hj : j ≤ n) : ClockRace.floor (x j) ≤ z j := by
    intro i
    have t := (bounds j hj i).2.2.2.2
    unfold ClockReserve.allowed ClockReserve.cap at t
    unfold ClockRace.floor ClockRace.inactive
    rw [ClockRace.fact]
    unfold ClockRace.norm ClockQuad.shape ClockQuad.H
    linarith only [t]
  have cm (j) (hj : j ≤ n-k) : z k ≤ z (k+j) := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (ih (by omega)).trans (fun i => inactive (k+j) (by omega) i)
  have eq : ClockBand.stream h (fun j => x (k+j)) (fun j => z (k+j)) (n-k) =
      ClockReserve.fast h x z n + ∏ i, x n i - ClockReserve.fast h x z k := by
    have a := sum_range_add (fun j => h*((∏ i, x j i) - ∏ i, z j i)) k (n-k)
    rw [Nat.add_sub_of_le kn] at a
    unfold ClockReserve.fast ClockBand.stream
    dsimp only
    rw [Nat.add_sub_of_le kn,a]
    ring
  rw [← eq]
  have top : ClockRace.floor (x k) 0 ≤ ClockMean.L := by
    have a := (ClockRace.order ClockMean.L (x k 0) le_rfl (bounds k kn 0).2.1 (l k kn 0)).1
    have t : ClockRace.inactive (ClockRace.norm ClockMean.L) = ClockMean.L := by
      norm_num [ClockRace.inactive,ClockRace.norm,ClockRace.state,ClockQuad.shape,ClockQuad.H,ClockMean.L]
    rw [t] at a
    exact a
  exact condorcet_clock_waiting_suffix h (min (z k 0) ClockMean.L) d pos small (min_le_right _ _) dp du
    (fun j => x (k+j)) (fun j => z (k+j)) (n-k)
    (fun j hj i => l _ (by omega) i) (fun j hj i => (bounds _ (by omega) i).2.1)
    (fun j hj i => (bounds _ (by omega) i).2.2.2.1)
    (fun j hj => g _ (by omega))
    (fun j hj => (min_le_left _ _).trans (cm j hj.le 0))
    (fun j hj => funext fun i => nextTick (k+j) (by omega) i) (le_min (g k kn 0) top)

end
end ClockTangent
open ClockTangent ClockEcho ClockFive ClockMean Finset
set_option maxHeartbeats 6500000

theorem condorcet_clock_tangent_tail (h : ℝ) (pos : 0 < h) (small : 1000000000000*h ≤ 1) (n k : ℕ) (kn : k ≤ n)
    (x z : ℕ → Fin 4 → ℝ) (d : ℝ) (dp : 0 ≤ d) (du : d ≤ 2/5)
    (bounds : ∀ j ≤ n, ∀ i, 1 - ClockReserve.cap ≤ x j i ∧ x j i ≤ 1 ∧
      0 ≤ z j i ∧ z j i ≤ x j i ∧ x j i - z j i ≤ ClockReserve.allowed (1 - x j i))
    (inactive : ∀ j < n, ∀ i, z j i ≤ z (j+1) i)
    (nextTick : ∀ j < n, ∀ i, x (j+1) i = (1-h)*x j i + h*z j i)
    (θ : ℝ) (tl : 0 ≤ θ) (tu : θ ≤ 1)
    (scale : ∀ c : Fin 4 → ℝ, c ≤ z k →
      ClockMean.fee (x k) c + (∏ i, ClockMean.sc (c i))*ClockMean.correction (ClockMean.res c (x k)) ≤
        ClockReserve.fast h x z n + ∏ i, x n i - ClockReserve.fast h x z k + 1/50000000) :
    x k 0*(x k 1*x k 2*x k 3) -
      ClockTangent.bill (z k 0) (x k 0) θ (ClockWait.area (x k 0) (min (z k 0) ClockMean.L) d)
        (x k 1) (x k 2) (x k 3) - 21/1000000000 ≤
      ClockReserve.fast h x z n + ∏ i, x n i - ClockReserve.fast h x z k := by
  have corr (y : Fin 4 → ℝ) : ClockMean.R (ClockMean.avg y) 1 - ClockMean.correction y =
      ClockFive.loss (y 0) (y 1) (y 2) (y 3) := by
    have av : ClockMean.avg y = (y 0+y 1+y 2+y 3)/4 := by
      simp [ClockMean.avg,Fin.sum_univ_succ]
      <;> ring
    simp only [ClockMean.correction,ClockMean.spread,ClockMean.varWeight,av,ClockFive.loss,
      ClockMean.strength]
    simp [Fin.sum_univ_succ]
    <;> ring
  let W := ClockReserve.fast h x z n + ∏ i, x n i - ClockReserve.fast h x z k
  let Y := x k 0
  let a := x k 1
  let b := x k 2
  let c := x k 3
  let e := ClockWait.area Y (min (z k 0) ClockMean.L) d
  let S := ClockMean.sc (z k 0)
  let v : Fin 4 → ℝ := ![z k 0,0,0,0]
  have vs : v ≤ z k := by
    intro i
    fin_cases i
    · exact le_rfl
    · exact (bounds k kn 1).2.2.1
    · exact (bounds k kn 2).2.2.1
    · exact (bounds k kn 3).2.2.1
  have sc0 : ClockMean.sc 0 = 1 := by norm_num [ClockMean.sc]
  have prod : ∏ i, ClockMean.sc (v i) = S := by simp [Fin.prod_univ_four,v,S,sc0]
  have f := scale v vs
  unfold ClockMean.fee at f
  rw [prod,ClockMean.four] at f
  have k0 := congrArg (fun t => S*t) (corr (res v (x k)))
  have sr : S*ClockFive.loss (Y/S) a b c =
      S*(R (avg (res v (x k))) 1-correction (res v (x k))) := by
    rw [k0]
    simp [ClockMean.res, v, sc0, S,Y,a,b,c]
  have p : Y*(a*b*c)-S*ClockFive.loss (Y/S) a b c-21/1000000000 ≤ W := by
    rw [sr]
    unfold Y a b c W
    linarith only [f]
  have t := ClockTangent.wait_tail h pos small n k kn x z d dp du bounds inactive nextTick
  rw [spreadPred,ClockMean.four,corr] at t
  have u : avg (x k) ≤ 1 := by
    rw [av]
    linarith only [(bounds k kn 0).2.1,(bounds k kn 1).2.1,(bounds k kn 2).2.1,(bounds k kn 3).2.1]
  have q : Y*(a*b*c)-(ClockFive.loss Y a b c-e*L^2*((a-L)+(b-L)+(c-L)))-21/1000000000 ≤ W := by
    unfold Y a b c e W
    unfold ClockWait.extra at t
    linarith only [t,small,u]
  change Y*(a*b*c)-ClockTangent.bill (z k 0) Y θ e a b c-21/1000000000 ≤ W
  unfold ClockTangent.bill ClockTangent.mix
  unfold S at p
  linarith only [mul_le_mul_of_nonneg_left p (sub_nonneg.mpr tu),mul_le_mul_of_nonneg_left q tl]
