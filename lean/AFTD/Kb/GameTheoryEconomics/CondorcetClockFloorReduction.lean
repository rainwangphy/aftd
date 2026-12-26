import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFloorVectors
import AFTD.Kb.GameTheoryEconomics.CondorcetClockWaitedBudget
import AFTD.Kb.GameTheoryEconomics.CondorcetClockWaitingScaled
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFiveReduction
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementArc
import AFTD.Kb.GameTheoryEconomics.CondorcetClockElapsedFloor
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCutoff
import AFTD.Kb.GameTheoryEconomics.CondorcetClockObservation
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetainedParameters
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCharge
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementDistribution
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementMoments
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementTransfer
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementContinuous
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockEndpointPrices
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFiveBudget
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementFive
import AFTD.Kb.GameTheoryEconomics.CondorcetClockForwardGap
import AFTD.Kb.GameTheoryEconomics.CondorcetClockProductComparison
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFivePrice
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCompression
import AFTD.Kb.GameTheoryEconomics.CondorcetClockWaitingSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoBox
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSpreadSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMinimumCredit
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMixedEnvelope
import AFTD.Kb.GameTheoryEconomics.CondorcetClockReverseArc
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSignalPrefix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockWaitingGain
import AFTD.Kb.GameTheoryEconomics.CondorcetClockReverseBound
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSpreadPerspective

/-!
# condorcet_clock_floor_reduction

Topic: social_choice   Node: 4adbf0ed163b

Provenance: helper lemma. Serves OP-4157 (IN-2762). See state/campaigns/condorcet_four_tools/clock_floor.md, experiments 78627-78662.

Consider four independent clock histories and an observation after k ticks whose elapsed time 1-(1-h)^k equals Z = .42(1-q)/(.42+.118q+.461q^2) for some q strictly between 0 and 1. Suppose that at this q a price rule exists for every common survival Y between .58+.42 q^2(1.999-.999q) and 1, every common inactive mass C between 0 and Y with Y-C at most top(q,Y) and (Y-C)/(1-Z) at most (1-Y)/Z, every fast mass w between min(.24,(Z+.002)/2.9) and .42, and each of the two retention branches. A price rule consists of a multiplier of absolute value at most two with nonnegative sign coefficient, four prices G, P, U, V that are functions of three moment vectors symmetric under all permutations, with G, U, V linear in each argument, two times c, d in [0,1] with values e, f such that e and f are lower bounds, from the common arc, of the mean of the duration capped at c and at d, and a waiting time between 0 and .4 that is zero unless C is at most .58. U and V are nonnegative at all triples of the sixteen listed moment vectors, which are the vectors of the elapsed survival floor on the two sides of inactive mass .58. The retirement cost plus 77/10^12 is at most G + (t-(1-Y)/Z)P - (min(t,c)-e)U - (min(t,d)-f)V for ordered private durations, and the terminal budget with the scaled tail loss and the waiting payment is nonnegative at all triples of these vectors. Then the private term of the clock comparison is nonnegative at this observation. The conclusion is the displayed inequality of condorcet_clock_private_drift.
-/

namespace ClockFloor
open ClockFive ClockExit ClockEcho ClockPrivate Finset
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 20000

/-- The two lists of condorcet_clock_floor_vectors: inactive mass at least .58, then at most .58. -/
def upper (q : ℝ) : Fin 8 → Row :=
  let k := dg q
  let F := k*(1+q-999/1000*q^2)
  let g := k*(q*(1999/1000-999/1000*q))
  let h := g*(21/50)/(269/500+461/1000*q)
  ![obs 0 0 0 0,obs (21/50) (21/50) 0 0,obs F h 0 0,obs F h (F-h) 0,obs F h 0 (F-h),
    obs F 0 0 0,obs F 0 (F-0) 0,obs F 0 0 (F-0)]
def lower (q : ℝ) : Fin 8 → Row :=
  let k := dg q
  let F := k*(1+q-999/1000*q^2)
  let g := k*(q*(1999/1000-999/1000*q))
  let h := g*(21/50)/(269/500+461/1000*q)
  ![obs (21/50) (21/50) 0 0,obs k k 0 0,obs F h 0 0,obs F h (F-h) 0,obs F h 0 (F-h),
    obs F g 0 0,obs F g (F-g) 0,obs F g 0 (F-g)]
def points (q : ℝ) : Set Row := Set.range (upper q) ∪ Set.range (lower q)

/-- `e` is a lower bound for the mean of min(duration, c) of the common input, in units of the elapsed time. -/
def early (q Y c e : ℝ) : Prop :=
  0 ≤ c ∧ c ≤ 1 ∧ (1-c)*elapsed q/(1-elapsed q) ≤ 4 ∧
    1/2 ≤ 1-coeff Y*((1-c)*elapsed q/(1-elapsed q)) ∧
    e*elapsed q+1/1000000000000 ≤ 1-arcTop Y ((1-c)*elapsed q/(1-elapsed q))

structure FloorRule (q Y C w : ℝ) (br : Bool) where
  γ : ℝ
  G : Plane
  P : Plane
  U : Plane
  V : Plane
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  norm : |γ| ≤ 2
  sign : 0 ≤ K w*cap w+J w*w*(1-γ)
  linG : straight G
  linU : straight U
  linV : straight V
  cycG : cycles G
  cycP : cycles P
  cycU : cycles U
  cycV : cycles V
  swG : ∀ a b c, G a b c = G b a c
  swP : ∀ a b c, P a b c = P b a c
  swU : ∀ a b c, U a b c = U b a c
  swV : ∀ a b c, V a b c = V b a c
  posU : ∀ a ∈ points q, ∀ b ∈ points q, ∀ c ∈ points q, 0 ≤ U a b c
  posV : ∀ a ∈ points q, ∀ b ∈ points q, ∀ c ∈ points q, 0 ≤ V a b c
  cutU : early q Y c e
  cutV : early q Y d f
  ordered : ∀ (t : ℝ) (a b s : Row), 0 ≤ t → t ≤ 1 → pin a → pin b → pin s → a 1 ≤ b 1 → b 1 ≤ s 1 →
    kernel Y γ (elapsed q*t) (elapsed q*a 1) (elapsed q*b 1) (elapsed q*s 1) (elapsed q)+77/1000000000000 ≤
      G a b s+(t-(1-Y)/elapsed q)*P a b s-(min t c-e)*U a b s-(min t d-f)*V a b s
  stay : ℝ
  stay0 : 0 ≤ stay
  stay1 : stay ≤ 2/5
  early : stay = 0 ∨ C ≤ 29/50
  terminal : ∀ a ∈ points q, ∀ b ∈ points q, ∀ s ∈ points q,
    0 ≤ waitedBudget q C Y w ((Y-C)/Y) (credit w γ br) (delta br) (ClockWait.area Y C stay) G a b s

/-- Price rules at one time parameter, for every fast mass not settled by the cutoff. -/
def tables (q : ℝ) : Prop :=
  ∀ (Y C w : ℝ) (br : Bool), slow q ≤ Y → Y ≤ 1 → 0 ≤ C → C ≤ Y → Y-C ≤ top q Y →
    (Y-C)/(1-elapsed q) ≤ (1-Y)/elapsed q → min (6/25) ((elapsed q+1/500)/(29/10)) ≤ w → w ≤ 21/50 →
    Nonempty (FloorRule q Y C w br)

lemma points_ok {q : ℝ} (ql : 0 < q) (qh : q < 1) :
    (∀ i, ClockMean.L ≤ ClockFive.B q (upper q i)) ∧ (∀ i, ClockFive.B q (lower q i) ≤ ClockMean.L) ∧
      ∀ p ∈ points q, ClockMean.L ≤ X q p ∧ X q p ≤ 1 ∧ ClockFive.B q p ≤ X q p := by
  obtain ⟨kp,ks,kF,hp,hg,gF,line,cp⟩ := data ql qh
  obtain ⟨_,z,zu,_,e1,_⟩ := limits ql qh
  have z' : 0 < 1-elapsed q := sub_pos.mpr zu
  have Fz : elapsed q*most q ≤ 21/50 := by nlinarith [mul_pos z' hp]
  have kz : elapsed q*dg q ≤ 21/50 := by rw [e1]; linarith
  have Lv : ClockMean.L = 29/50 := by norm_num [ClockMean.L]
  have gz : (1-elapsed q)*mid q ≤ (1-elapsed q)*high q := mul_le_mul_of_nonneg_left hg.le z'.le
  have m0 : 0 ≤ (1-elapsed q)*mid q := (mul_pos z' hp).le
  have g0 : 0 ≤ (1-elapsed q)*high q := m0.trans gz
  have F0 : 0 ≤ elapsed q*most q := (mul_pos z (kp.trans kF)).le
  have k0 : 0 ≤ elapsed q*dg q := (mul_pos z kp).le
  have k1 : 0 ≤ (1-elapsed q)*dg q := (mul_pos z' kp).le
  have up : upper q = ![obs 0 0 0 0,obs (21/50) (21/50) 0 0,obs (most q) (mid q) 0 0,
    obs (most q) (mid q) (most q-mid q) 0,obs (most q) (mid q) 0 (most q-mid q),
    obs (most q) 0 0 0,obs (most q) 0 (most q-0) 0,obs (most q) 0 0 (most q-0)] := rfl
  have lo : lower q = ![obs (21/50) (21/50) 0 0,obs (dg q) (dg q) 0 0,obs (most q) (mid q) 0 0,
    obs (most q) (mid q) (most q-mid q) 0,obs (most q) (mid q) 0 (most q-mid q),
    obs (most q) (high q) 0 0,obs (most q) (high q) (most q-high q) 0,obs (most q) (high q) 0 (most q-high q)] := rfl
  refine ⟨?_,?_,?_⟩
  · intro i; rw [up,Lv]; fin_cases i <;> simp [ClockFive.B,X,obs] <;> linarith
  · intro i; rw [lo,Lv]; fin_cases i <;> simp [ClockFive.B,X,obs] <;> linarith
  · rintro p (⟨i,rfl⟩|⟨i,rfl⟩)
    · rw [up,Lv]; fin_cases i <;> simp [ClockFive.B,X,obs] <;> (try constructor) <;> (try constructor) <;> linarith
    · rw [lo,Lv]; fin_cases i <;> simp [ClockFive.B,X,obs] <;> (try constructor) <;> (try constructor) <;> linarith

lemma hull_nonneg {q : ℝ} {S : Set Row} {F : Plane} (lin : straight F) (cy : cycles F)
    (check : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, 0 ≤ F a b c) {a b c : Row}
    (pa : sideHull q S a) (pb : sideHull q S b) (pc : sideHull q S c) : 0 ≤ F a b c := by
  have ext {u : Row} (pu : sideHull q S u) (b c : Row) (h : ∀ p ∈ S, 0 ≤ F p b c) : 0 ≤ F u b c := by
    obtain ⟨n,f,p,nn,_,mem,rep,_⟩ := pu
    obtain ⟨v,eq⟩ := lin b c
    have s1 : ∑ i, f i*F (p i) b c = F u b c := by
      simp only [eq,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← rep j,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [← s1]; exact sum_nonneg fun i _ => mul_nonneg (nn i) (h _ (mem i))
  refine ext pa _ _ fun i hi => ?_
  rw [cy]
  refine ext pb _ _ fun j hj => ?_
  rw [cy]
  refine ext pc _ _ fun k hk => ?_
  exact check k hk i hi j hj

lemma floor_atom {q Y C w : ℝ} {br : Bool} (p : FloorRule q Y C w br)
    (h : ℝ) (hp : 0 < h) (hs : 1000000000000*h ≤ 1) (n : ℕ) (hn : 0 < n)
    (yl : 1/2 ≤ Y) (eq : elapsed q = 1-(1-h)^n) (d a b c : ℕ) :
    cost h n Y p.γ (ClockExit.atom h d) (ClockExit.atom h a) (ClockExit.atom h b) (ClockExit.atom h c) ≤
      p.G (atomRow h n a) (atomRow h n b) (atomRow h n c) +
      (ratio h n d-(1-Y)/elapsed q)*p.P (atomRow h n a) (atomRow h n b) (atomRow h n c)+
      (-(min (ratio h n d) p.c-p.e))*p.U (atomRow h n a) (atomRow h n b) (atomRow h n c)+
      (-(min (ratio h n d) p.d-p.f))*p.V (atomRow h n a) (atomRow h n b) (atomRow h n c) := by
  let s := atomRow h n
  let R (i j k : ℕ) := cost h n Y p.γ (ClockExit.atom h d) (ClockExit.atom h i) (ClockExit.atom h j) (ClockExit.atom h k) ≤
    p.G (s i) (s j) (s k) + (ratio h n d-(1-Y)/elapsed q)*p.P (s i) (s j) (s k)+
      (-(min (ratio h n d) p.c-p.e))*p.U (s i) (s j) (s k)+(-(min (ratio h n d) p.d-p.f))*p.V (s i) (s j) (s k)
  have cyc (i j k : ℕ) : R i j k → R j k i := by
    unfold R
    rw [cost_cycle h n Y _ _ (ClockExit.atom h i),p.cycG (s i),p.cycP (s i),p.cycU (s i),p.cycV (s i)]
    exact id
  have fl (i j k : ℕ) : R i j k → R j i k := by
    have flip : cost h n Y p.γ (ClockExit.atom h d) (ClockExit.atom h i) (ClockExit.atom h j) (ClockExit.atom h k) =
        cost h n Y p.γ (ClockExit.atom h d) (ClockExit.atom h j) (ClockExit.atom h i) (ClockExit.atom h k) := by
      refine sum_congr rfl fun l _ => ?_
      dsimp only [inst,ClockPrivate.I,ClockPrivate.A,ClockPrivate.B]
      ring
    unfold R
    rw [flip,p.swG (s i),p.swP (s i),p.swU (s i),p.swV (s i)]
    exact id
  have h1 : h < 1 := by linarith
  have sorted (i j k : ℕ) (ij : i ≤ j) (jk : j ≤ k) : R i j k := by
    have e := ratio_box hp h1 hn d
    have m := p.ordered _ _ _ _ e.1 e.2.1 (pinned hp h1 hn i)
      (pinned hp h1 hn j) (pinned hp h1 hn k) (increasing hp h1 hn ij)
      (increasing hp h1 hn jk)
    have zp := sub_pos.mpr (pow_lt_one₀ (sub_pos.mpr h1).le (show 1-h<1 by linarith) hn.ne')
    have u (l) : elapsed q*ratio h n l = stamp h n l := by
      rw [eq,ClockExit.ratio,mul_div_cancel₀ _ zp.ne']
    have v (l) : elapsed q*atomRow h n l 1 = stamp h n l := u l
    rw [u,v,v,v] at m
    have c0 := condorcet_clock_retirement_continuous h hp h1 _ _ yl p.norm d i j k n ij jk
    rw [← eq] at c0
    change _ ≤ _
    linarith only [hs,c0,m]
  change R a b c
  rcases le_total a b with ab|ba
  · rcases le_total b c with bc|cb
    · exact sorted a b c ab bc
    · rcases le_total a c with ac|ca
      · exact cyc _ _ _ (fl _ _ _ (sorted a c b ac cb))
      · exact cyc _ _ _ (sorted c a b ca ab)
  · rcases le_total a c with ac|ca
    · exact fl _ _ _ (sorted b a c ba ac)
    · rcases le_total b c with bc|cb
      · exact cyc _ _ _ (cyc _ _ _ (sorted b c a bc ca))
      · exact fl _ _ _ (cyc _ _ _ (sorted c b a cb ba))

lemma early_mean {q Y c e h : ℝ} (ec : early q Y c e) (hp : 0 < h) (hs : 1000000000000*h ≤ 1) (n : ℕ)
    (hn : 0 < n) (eq : elapsed q = 1-(1-h)^n) (z : 0 < elapsed q) (s : Stream) (w : ℕ → ℝ) (p : Law h n s w)
    (sy : s.a n = Y) (yl : 58/100 ≤ Y) (up : ∀ j ≤ n, s.a j ≤ 1)
    (step : ∀ j < n, s.a j-h*cap (1-s.a j) ≤ s.a (j+1)) :
    mean n w (fun m => -(min (ratio h n m) c-e)) ≤ 0 := by
  obtain ⟨c0,c1,v4,v2,ee⟩ := ec
  have r := condorcet_clock_retirement_arc h hp hs n hn s w p (by rw [sy]; exact yl) up step c c0 c1
  dsimp only at r
  rw [sy,← eq,show (1-h)^n = 1-elapsed q by rw [eq]; ring] at r
  have r := r v4 v2
  have a : e ≤ mean n w (fun m => min (ratio h n m) c) := by
    refine le_trans ?_ r
    rw [le_div_iff₀ z]; linarith
  have b : mean n w (fun m => -(min (ratio h n m) c-e)) = e-mean n w (fun m => min (ratio h n m) c) := by
    have := mean_minus n w (fun _ => e) (fun m => min (ratio h n m) c)
    rw [const_mean p.mass] at this
    rw [← this]
    exact sum_congr rfl fun _ _ => by ring
  rw [b]; linarith

lemma scaled_fee (x c : Fin 4 → ℝ) (S e : ℝ)
    (fee : ClockMean.fee x c + (∏ i, ClockMean.sc (c i)) *
      (ClockMean.correction (ClockMean.res c x)+ClockWait.extra (ClockMean.res c x)*e) ≤ S + 1/50000000)
    (one : e = 0 ∨ ClockMean.sc (c 0) = 1) :
    x 0*(x 1*x 2*x 3)-scaledLoss (c 0) (x 0) (x 1) (x 2) (x 3) (c 1) (c 2) (c 3)+
      waitPay e (x 1) (x 2) (x 3) (c 1) (c 2) (c 3)-21/1000000000 ≤ S := by
  have corr (y : Fin 4 → ℝ) : ClockMean.R (ClockMean.avg y) 1 - ClockMean.correction y =
      ClockFive.loss (y 0) (y 1) (y 2) (y 3) := by
    have av : ClockMean.avg y = (y 0+y 1+y 2+y 3)/4 := by
      simp [ClockMean.avg,Fin.sum_univ_succ]
      <;> ring
    simp only [ClockMean.correction,ClockMean.spread,ClockMean.varWeight,av,ClockFive.loss,
      ClockMean.strength]
    simp [Fin.sum_univ_succ]
    <;> ring
  have c0 := corr (ClockMean.res c x)
  have q0 : ∏ i, ClockMean.sc (c i) = ClockMean.sc (c 0)*(ClockMean.sc (c 1)*ClockMean.sc (c 2)*ClockMean.sc (c 3)) := by
    simp only [Fin.prod_univ_four]; ring
  have q1 : ∏ i, x i = x 0*(x 1*x 2*x 3) := by simp only [Fin.prod_univ_four]; ring
  have w0 : (∏ i, ClockMean.sc (c i))*(ClockWait.extra (ClockMean.res c x)*e) =
      waitPay e (x 1) (x 2) (x 3) (c 1) (c 2) (c 3) := by
    rcases one with h|h
    · rw [h]; unfold waitPay; ring
    · rw [q0,h]; unfold waitPay ClockWait.extra ClockMean.res ClockMean.L; ring
  have k := congrArg (fun t => (∏ i, ClockMean.sc (c i))*t) c0
  simp only [ClockMean.fee,q1] at fee
  rw [mul_add (∏ i, ClockMean.sc (c i)),w0] at fee
  unfold scaledLoss
  rw [← q0]
  change _-(∏ i, ClockMean.sc (c i))*ClockFive.loss (ClockMean.res c x 0) (ClockMean.res c x 1)
    (ClockMean.res c x 2) (ClockMean.res c x 3)+_-_ ≤ _
  linarith only [fee,k]

lemma area_zero (Y B : ℝ) : ClockWait.area Y B 0 = 0 := by unfold ClockWait.area; ring

/-- The waiting payment for the credit after observation k. -/
lemma wait_tail (h : ℝ) (pos : 0 < h) (small : 1000000000000*h ≤ 1) (n k : ℕ) (kn : k ≤ n)
    (x z : ℕ → Fin 4 → ℝ) (d : ℝ) (dp : 0 ≤ d) (du : d ≤ 2/5) (cu : z k 0 ≤ 29/50)
    (bounds : ∀ j ≤ n, ∀ i, 1 - ClockReserve.cap ≤ x j i ∧ x j i ≤ 1 ∧
      0 ≤ z j i ∧ z j i ≤ x j i ∧ x j i - z j i ≤ ClockReserve.allowed (1 - x j i))
    (inactive : ∀ j < n, ∀ i, z j i ≤ z (j+1) i)
    (nextTick : ∀ j < n, ∀ i, x (j+1) i = (1-h)*x j i + h*z j i) :
    ClockMean.fee (x k) (z k) + (∏ i, ClockMean.sc (z k i)) *
      (ClockMean.correction (ClockMean.res (z k) (x k))+
        ClockWait.extra (ClockMean.res (z k) (x k))*ClockWait.area (x k 0) (z k 0) d) ≤
      ClockReserve.fast h x z n + ∏ i, x n i - ClockReserve.fast h x z k + 1/50000000 := by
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
  exact condorcet_clock_waiting_scaled h pos small (n-k) (fun j => x (k+j)) (fun j => z (k+j)) (z k) d
    dp du (g k kn 0) (by unfold ClockMean.L; linarith only [cu])
    (fun j hj i => ⟨l _ (by omega) i,(bounds _ (by omega) i).2.1,(bounds _ (by omega) i).2.2.1,
      (bounds _ (by omega) i).2.2.2.1,g _ (by omega) i,cm j hj i⟩)
    (fun j hj i => nextTick (k+j) (by omega) i)
end
end ClockFloor

open ClockFive ClockFloor ClockExit ClockPrivate Finset
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000

theorem condorcet_clock_floor_reduction
    (q : ℝ) (ql : 0 < q) (qt : q < 1) (rules : tables q)
    (h : ℝ) (pos : 0 < h) (small : 1000000000000*h ≤ 1) (n k : ℕ) (kn : k ≤ n)
    (e : ClockEcho.elapsed q = 1-(1-h)^k)
    (x z : ℕ → Fin 4 → ℝ)
    (start : ∀ i, x 0 i = 1)
    (bounds : ∀ j ≤ n, ∀ i, 1 - ClockReserve.cap ≤ x j i ∧ x j i ≤ 1 ∧
      0 ≤ z j i ∧ z j i ≤ x j i ∧ x j i - z j i ≤ ClockReserve.allowed (1 - x j i))
    (inactive : ∀ j < n, ∀ i, z j i ≤ z (j+1) i)
    (nextTick : ∀ j < n, ∀ i, x (j+1) i = (1-h)*x j i + h*z j i) :
    let W := ClockReserve.fast h x z n + ∏ i, x n i
    let B := (1-ClockReserve.target)^4
    let p := max ((ClockReserve.target-249/1000*B)/W) ((ClockReserve.target-B)/(W-B))
    let L := ClockReserve.fast h x z k
    let w := p*L
    let y := 1-w-ClockReserve.allowed w
    let J := 4*((1-w)^2+(1-w)*y+y^2)-56/25
    let K := (1-w)^2+2*(1-w)*y+3*y^2
    let P := fun i => x i 1*x i 2*x i 3
    let Q := fun i => z i 1*z i 2*z i 3
    let E := P k-Q k
    let input := fun i : Fin 4 =>
      ClockPrivate.Stream.mk (fun j => x j i) (fun j => z j i)
    let T := fun i => P i-ClockPrivate.I (input 1) (input 2) (input 3) i
    let I := ClockPrivate.total h k (input 1) (input 2) (input 3)
    let M := ∑ j ∈ Finset.range k, h*z j 0*(T j-Q j)
    let r := (x k 0-z k 0)/x k 0
    0 ≤ K*(ClockReserve.allowed w/p-E)+J*(L-I-M/x k 0) +
      r*(28/25*(4/5*(T k-Q k)-4/25*E)-(4/5+13/10*w)*Q k) := by
  intro W B0 p F w y J K P Q E input T I M r
  obtain ⟨dp,zp,zu,sp,eq1,eq2⟩ := ClockFive.limits ql qt
  by_cases low : w ≤ 6/25 ∧ 29/10*w-1/500 ≤ 1-(1-h)^k
  · exact condorcet_clock_private_cutoff h pos small n k kn x z start bounds inactive nextTick low.1 low.2
  have wl : min (6/25) ((ClockEcho.elapsed q+1/500)/(29/10)) ≤ w := by
    by_contra! g
    rw [lt_min_iff,lt_div_iff₀ (by norm_num)] at g
    exact low ⟨by linarith [g.1],by rw [← e]; linarith [g.2]⟩
  have kp : 0 < k := by
    by_contra! hk
    rw [show k = 0 by omega,pow_zero] at e
    linarith
  obtain ⟨minw,fn,fhi,lo,_⟩ := condorcet_clock_observation h pos small n k kn
    x z start bounds inactive nextTick
  obtain ⟨pp,wp,wh,_,br,sat⟩ := condorcet_clock_retained_parameters W F minw fn fhi
  change 0 < p at pp
  change 0 ≤ w at wp
  change w ≤ 21/50 at wh
  change p*(W-ClockEcho.delta br) = ClockQuad.β-ClockEcho.cut br at sat
  have h1 : h < 1 := by linarith
  have bds (j) (hj : j ≤ k) := bounds j (hj.trans kn)
  have xl (i) : 29/50 ≤ x k i := by
    have a := (bds k le_rfl i).1
    unfold ClockReserve.cap at a
    linarith only [a]
  have xu (i) := (bds k le_rfl i).2.1
  have rate (j) (hj : j ≤ k) (i) : x j i-z j i ≤ ClockEcho.cap (1-x j i) := by
    rw [← allowed_eq]
    exact (bds j hj i).2.2.2.2
  have step (i) (j) (hj : j < k) : x j i-h*ClockEcho.cap (1-x j i) ≤ x (j+1) i := by
    rw [nextTick j (hj.trans_le kn) i]
    linarith [mul_le_mul_of_nonneg_left (rate j hj.le i) pos.le]
  have val (i) : ClockPrivate.valid h k (input i) :=
    ⟨start i,fun j hj => ⟨(bds j hj i).2.2.1,(bds j hj i).2.2.2.1,(bds j hj i).2.1⟩,
      fun j hj => inactive j (hj.trans_le kn) i,fun j hj => nextTick j (hj.trans_le kn) i⟩
  choose a law using fun i => condorcet_clock_retirement_distribution h pos h1 k (input i) (val i)
  let t (i) := means h k (a i)
  have ok (i) := condorcet_clock_retirement_five h pos h1 k kp (input i) (a i) (law i)
    q ql qt e (xl i) (rate k le_rfl i)
  have was (i) : X q (t i) = x k i := by
    have v : (t i) 1 = (1-x k i)/ClockEcho.elapsed q := (ok i).1
    rw [X,v,mul_div_cancel₀ _ zp.ne',sub_sub_cancel]
  have off (i) : ClockFive.B q (t i) = z k i := by
    have v : (t i) 2 = (x k i-z k i)/(1-ClockEcho.elapsed q) := (ok i).2.1
    rw [ClockFive.B,was,v,mul_div_cancel₀ _ (sub_pos.mpr zu).ne',sub_sub_cancel]
  have floor (i) : ClockMean.L ≤ x k i := by unfold ClockMean.L; linarith only [xl i]
  have okr (i) : okRow q (t i) := by
    refine ⟨?_,?_⟩
    · rw [band,was]; exact ⟨floor i,xu i⟩
    · rw [was,off]; exact (bds k le_rfl i).2.2.2.1
  have lowx (i) : ClockEcho.slow q ≤ x k i :=
    condorcet_clock_elapsed_floor h k (fun j => x j i) pos small (start i) (fun j hj => (bds j hj i).2.1)
      (step i) q ql.le qt.le (by rw [← e]; exact eq1)
  obtain ⟨su,sl,sok⟩ := points_ok ql qt
  have hull (i) : sideHull q (points q) (t i) := by
    have m := condorcet_clock_retirement_moments h pos h1 k kp (input i) (a i) (law i)
    have nn := (ok i).2.2.2.1
    have t0 : t i 0 = 1 := by
      change mean k (a i) (fun _ => 1) = 1
      exact const_mean (law i).mass 1
    have g1 : 0 ≤ 1-t i 2/ClockEcho.dg q-(t i 1-t i 2)/scale q := nn 0
    have g2 : 0 ≤ t i 2/ClockEcho.dg q := nn 1
    have g3 : 0 ≤ (t i 1-t i 2-t i 3-t i 4)/scale q := nn 2
    have g4 : 0 ≤ t i 3/scale q := nn 3
    have g5 : 0 ≤ t i 4/scale q := nn 4
    have pos' {v : ℝ} {s : ℝ} (hs : 0 < s) (g : 0 ≤ v/s) : 0 ≤ v := by
      have := mul_nonneg g hs.le; rwa [div_mul_cancel₀ _ hs.ne'] at this
    have ss : scale q*(1-q) = ClockEcho.dg q := by
      unfold scale; rw [div_mul_eq_mul_div,← eq1]; field_simp
    have speed : t i 2+(t i 1-t i 2)*(1-q) ≤ ClockEcho.dg q := by
      have q1 : t i 2/ClockEcho.dg q*ClockEcho.dg q = t i 2 := div_mul_cancel₀ _ dp.ne'
      have q2 : (t i 1-t i 2)/scale q*scale q = t i 1-t i 2 := div_mul_cancel₀ _ sp.ne'
      have q3 := mul_nonneg g1 dp.le
      have q4 : (t i 1-t i 2)/scale q*ClockEcho.dg q = (t i 1-t i 2)*(1-q) := by
        rw [← ss,← mul_assoc,q2]
      linarith
    have least : t i 1 ≤ ClockEcho.dg q*(1+q-999/1000*q^2) := by
      have v : t i 1 = (1-x k i)/ClockEcho.elapsed q := (ok i).1
      rw [v,div_le_iff₀ zp]
      have l := lowx i
      unfold ClockEcho.slow ClockEcho.phi at l
      have u : ClockEcho.dg q*(1+q-999/1000*q^2)*ClockEcho.elapsed q =
          21/50*(1-q)*(1+q-999/1000*q^2) := by rw [← eq1]; ring
      rw [u]; linarith
    have fv := condorcet_clock_floor_vectors q (t i 1) (t i 2) (t i 3) (t i 4) ql qt (pos' dp g2)
      (pos' sp g4) (pos' sp g5) (by linarith [pos' sp g3]) least speed
    have ob : obs (t i 1) (t i 2) (t i 3) (t i 4) = t i := by
      funext j; fin_cases j
      · exact t0.symm
      all_goals rfl
    rw [ob] at fv
    rcases le_total (ClockEcho.elapsed q*t i 1+(1-ClockEcho.elapsed q)*t i 2) (21/50) with c|c
    · obtain ⟨f,f0,f1,f2⟩ := fv.1 c
      exact ⟨8,f,upper q,f0,f1,fun j => Or.inl ⟨j,rfl⟩,f2,Or.inr su⟩
    · obtain ⟨f,f0,f1,f2⟩ := fv.2 c
      exact ⟨8,f,lower q,f0,f1,fun j => Or.inr ⟨j,rfl⟩,f2,Or.inl sl⟩
  have past : (x k 0-z k 0)/(1-ClockEcho.elapsed q) ≤ (1-x k 0)/ClockEcho.elapsed q := by
    have v := condorcet_clock_retirement_moments h pos h1 k kp (input 0) (a 0) (law 0)
    rw [e,sub_sub_cancel]
    change (x k 0-z k 0)/(1-h)^k ≤ (1-x k 0)/(1-(1-h)^k)
    have v1 : 0 ≤ mean k (a 0) (bendMass h k) := v.2.2.1
    have v2 : mean k (a 0) (bendMass h k) ≤ (1-x k 0)/(1-(1-h)^k)-(x k 0-z k 0)/(1-h)^k := v.2.2.2.1
    exact sub_nonneg.mp (v1.trans v2)
  obtain ⟨s⟩ := rules (x k 0) (z k 0) w br (lowx 0) (xu 0) (bds k le_rfl 0).2.2.1 (bds k le_rfl 0).2.2.2.1
    (ok 0).2.2.1 past wl wh
  have price : I+M/x k 0-s.γ*F ≤ s.G (t 1) (t 2) (t 3) := by
    refine (cost_id h k x z s.γ).symm.le.trans ?_
    have m0 : mean k (a 0) (fun i => ratio h k i-(1-x k 0)/ClockEcho.elapsed q) = 0 := by
      rw [mean_minus,const_mean (law 0).mass,e,
        (condorcet_clock_retirement_moments h pos h1 k kp (input 0) (a 0) (law 0)).1,sub_self]
    have nz : mean k (a 0) (fun _ => 0) ≤ 0 := by simp [mean]
    have mu := early_mean s.cutU pos small k kp e zp (input 0) (a 0) (law 0) rfl
      (by linarith [xl 0]) (fun j hj => (bds j hj 0).2.1) (step 0)
    have mv := early_mean s.cutV pos small k kp e zp (input 0) (a 0) (law 0) rfl
      (by linarith [xl 0]) (fun j hj => (bds j hj 0).2.1) (step 0)
    rw [← triple_mean h k (a 1) (a 2) (a 3) s.G s.cycG s.linG]
    refine condorcet_clock_retirement_transfer h k (x k 0) s.γ (input 0) (input 1) (input 2) (input 3)
      (a 0) (a 1) (a 2) (a 3) (law 0) (law 1) (law 2) (law 3) _ _ _ _ m0 mu mv nz _
      (fun i j l => s.P (atomRow h k i) (atomRow h k j) (atomRow h k l))
      (fun i j l => s.U (atomRow h k i) (atomRow h k j) (atomRow h k l))
      (fun i j l => s.V (atomRow h k i) (atomRow h k j) (atomRow h k l)) (fun _ _ _ => 0) ?_ ?_ ?_ ?_
    · rw [triple_mean h k (a 1) (a 2) (a 3) s.U s.cycU s.linU]
      exact hull_nonneg s.linU s.cycU s.posU (hull 1) (hull 2) (hull 3)
    · rw [triple_mean h k (a 1) (a 2) (a 3) s.V s.cycV s.linV]
      exact hull_nonneg s.linV s.cycV s.posV (hull 1) (hull 2) (hull 3)
    · simp [triple,mean]
    · intro m _ i _ j _ l _
      have g := floor_atom s h pos small k kp (by linarith [xl 0]) e m i j l
      simp only [mul_zero,add_zero]
      exact g
  have fp := scaled_fee (x k) (z k) (W-F) (ClockWait.area (x k 0) (z k 0) s.stay) (by
      rcases s.early with e0|e0
      · rw [e0,area_zero,mul_zero,add_zero]; exact (lo (z k) le_rfl).2
      · exact wait_tail h pos small n k kn x z s.stay s.stay0 s.stay1 e0 bounds inactive nextTick)
    (by
      rcases s.early with e0|e0
      · left; rw [e0,area_zero]
      · right
        unfold ClockMean.sc
        exact max_eq_left ((div_le_one (by norm_num [ClockMean.L])).mpr (by unfold ClockMean.L; linarith only [e0])))
  have cg : 0 ≤ credit w s.γ br := div_nonneg s.sign (ClockEcho.budget br wh).le
  have budgetOk := condorcet_clock_waited_budget q (z k 0) (x k 0) w r (credit w s.γ br) (ClockEcho.delta br)
    (ClockWait.area (x k 0) (z k 0) s.stay)
    s.G (points q) (floor 0) (xu 0) (bds k le_rfl 0).2.2.2.1 cg s.linG s.cycG sok s.terminal (t 1) (t 2) (t 3)
    (okr 1) (okr 2) (okr 3) (hull 1) (hull 2) (hull 3)
  simp only [waitedBudget,scaledBudget,was,off,charge] at budgetOk
  have jk : J = ClockEcho.J w ∧ K = ClockEcho.K w := by
    unfold J K y
    rw [allowed_eq]
    exact ⟨rfl,rfl⟩
  let sig := r*(28/25*(4/5*(T k-Q k)-4/25*E)-(4/5+13/10*w)*Q k)
  have jn := (ClockEcho.gains w wp wh).1
  have a0 : 0 ≤ credit w s.γ br*(W-F-ClockEcho.delta br) - ClockEcho.K w*E + sig -
      ClockEcho.J w*(I+M/x k 0-s.γ*F) := by
    have te : T k = ClockEcho.joint (x k 1) (x k 2) (x k 3) (z k 1) (z k 2) (z k 3) :=
      ClockEcho.trigger_repr x z k
    unfold sig E
    rw [te]
    unfold P Q
    linarith only [budgetOk,mul_le_mul_of_nonneg_left fp cg,mul_le_mul_of_nonneg_left price jn]
  have a1 := condorcet_clock_private_charge W F (I+M/x k 0) p w s.γ E sig (W-F) br
    pp wh rfl sat le_rfl s.sign
  rw [mul_div_right_comm] at a1
  have a2 := a0.trans a1
  rw [jk.1,jk.2,allowed_eq,sub_sub F I]
  exact a2
