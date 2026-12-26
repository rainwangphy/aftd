import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFiveBudget
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementContinuous
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementTransfer
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementMoments
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementDistribution
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCompression
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementFive
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration

/-!
# condorcet_clock_five_price

Topic: social_choice   Node: 28241cc8747b

Provenance: helper lemma. OP-4157, IN-2737. Private drift with a third moment of the retirement times. See state/campaigns/condorcet_four_tools/clock_five.md and experiments 77978, 77983, 78024.

A price with a centered first moment of the common duration bounds the discrete prefix cost of four histories by a trilinear function of the three private moment vectors.
-/

namespace ClockFive
open ClockExit ClockPrivate ClockEcho Finset
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 20000

def pin (u : Row) : Prop :=
  0 ≤ u 1 ∧ u 1 ≤ 1 ∧ (u 2 = 0 ∨ u 1 = 1 ∧ u 2 = 1) ∧
    u 0 = 1 ∧ u 3 = u 1*(1-u 1) ∧ u 4 = u 1*u 3

def credit (w γ : ℝ) (br : Bool) :=
  (K w*cap w+J w*w*(1-γ))/(ClockQuad.β-cut br-w)

def test (q Y γ : ℝ) (G P : Plane) :=
  ∀ (t : ℝ) (a b c : Row), 0 ≤ t → t ≤ 1 → pin a → pin b → pin c →
    a 1 ≤ b 1 → b 1 ≤ c 1 →
    let Z := elapsed q
    kernel Y γ (Z*t) (Z*a 1) (Z*b 1) (Z*c 1) Z + 77/1000000000000 ≤
      G a b c + (t-(1-Y)/Z) * P a b c

structure Rule (q Y w r : ℝ) (br : Bool) where
  γ : ℝ
  G : Plane
  P : Plane
  norm : |γ| ≤ 2
  sign : 0 ≤ K w*cap w+J w*w*(1-γ)
  linear : straight G
  cycleG : cycles G
  cycleP : cycles P
  swapG : ∀ a b c, G a b c = G b a c
  swapP : ∀ a b c, P a b c = P b a c
  ordered : test q Y γ G P
  terminal : ∀ i j k, 0 ≤ budget q Y w r (credit w γ br) (delta br) G
    (point q i) (point q j) (point q k)

lemma pinned {h : ℝ} {n : ℕ} (hp : 0 < h) (hs : h < 1) (hn : 0 < n) (m : ℕ) :
    pin (atomRow h n m) := by
  have r := ratio_box hp hs hn m
  refine ⟨r.1,r.2.1,?_,rfl,rfl,rfl⟩
  change indicator n m = 0 ∨ ratio h n m = 1 ∧ indicator n m = 1
  by_cases e : n < m
  · have zp := sub_pos.mpr (pow_lt_one₀ (sub_pos.mpr hs).le (show 1-h < 1 by linarith) hn.ne')
    simp only [ClockExit.ratio,stamp,ClockExit.atom,indicator,if_pos e,min_eq_left e.le,div_self zp.ne',
      and_self,or_true]
  · exact Or.inl (if_neg e)

lemma increasing {h : ℝ} {n : ℕ} (hp : 0 < h) (hs : h < 1) (hn : 0 < n) {i j : ℕ}
    (ij : i ≤ j) : atomRow h n i 1 ≤ atomRow h n j 1 := by
  have hi : 1-h < 1 := by linarith
  have zp := sub_pos.mpr (pow_lt_one₀ (sub_pos.mpr hs).le hi hn.ne')
  change ratio h n i ≤ ratio h n j
  apply div_le_div_of_nonneg_right _ zp.le
  exact sub_le_sub_left (pow_le_pow_of_le_one (sub_pos.mpr hs).le hi.le
    (min_le_min_left n ij)) 1

lemma price_atom {q Y w r : ℝ} {br : Bool} (p : Rule q Y w r br)
    (h : ℝ) (hp : 0 < h) (hs : 1000000000000*h ≤ 1) (n : ℕ) (hn : 0 < n)
    (yl : 1/2 ≤ Y) (eq : elapsed q = 1-(1-h)^n) (d a b c : ℕ) :
    cost h n Y p.γ (ClockExit.atom h d) (ClockExit.atom h a) (ClockExit.atom h b) (ClockExit.atom h c) ≤
      p.G (atomRow h n a) (atomRow h n b) (atomRow h n c) +
      (ratio h n d-(1-Y)/elapsed q)*p.P (atomRow h n a) (atomRow h n b) (atomRow h n c) := by
  let s := atomRow h n
  let R (i j k : ℕ) := cost h n Y p.γ (ClockExit.atom h d) (ClockExit.atom h i) (ClockExit.atom h j) (ClockExit.atom h k) ≤
    p.G (s i) (s j) (s k) + (ratio h n d-(1-Y)/elapsed q)*p.P (s i) (s j) (s k)
  have cyc (i j k : ℕ) : R i j k → R j k i := by
    unfold R
    rw [cost_cycle h n Y _ _ (ClockExit.atom h i),p.cycleG (s i),p.cycleP (s i)]
    exact id
  have fl (i j k : ℕ) : R i j k → R j i k := by
    have flip : cost h n Y p.γ (ClockExit.atom h d) (ClockExit.atom h i) (ClockExit.atom h j) (ClockExit.atom h k) =
        cost h n Y p.γ (ClockExit.atom h d) (ClockExit.atom h j) (ClockExit.atom h i) (ClockExit.atom h k) := by
      refine sum_congr rfl fun l _ => ?_
      dsimp only [inst,ClockPrivate.I,ClockPrivate.A,ClockPrivate.B]
      ring
    unfold R
    rw [flip,p.swapG (s i),p.swapP (s i)]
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
    dsimp only at m
    rw [u,v,v,v] at m
    apply le_trans _ m
    apply le_trans (condorcet_clock_retirement_continuous h hp h1 _ _ yl p.norm d i j k n ij jk)
    rw [eq]
    linarith only [hs]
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

lemma triple_mean (h : ℝ) (n : ℕ) (wa wb wc : ℕ → ℝ) (G : Plane) (cy : cycles G)
    (lin : straight G) :
    triple n wa wb wc (fun i j k => G (atomRow h n i) (atomRow h n j) (atomRow h n k)) =
      G (means h n wa) (means h n wb) (means h n wc) := by
  have av (w : ℕ → ℝ) (b c : Row) :
      mean n w (fun i => G (atomRow h n i) b c) = G (means h n w) b c := by
    obtain ⟨v,eq⟩ := lin b c
    simp only [eq,means,mean,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have last (w : ℕ → ℝ) (a b : Row) :
      mean n w (fun i => G a b (atomRow h n i)) = G (means h n w) a b := by
    have e (i : ℕ) : G a b (atomRow h n i) = G (atomRow h n i) a b :=
      (cy a b _).trans (cy b _ _)
    simp only [e]
    exact av w a b
  simp only [triple,last]

end
end ClockFive
open ClockFive ClockExit ClockPrivate
set_option maxHeartbeats 7000000

theorem condorcet_clock_five_price
    (h : ℝ) (hp : 0 < h) (hs : 1000000000000*h ≤ 1) (n : ℕ) (hn : 0 < n)
    (q w r : ℝ) (br : Bool) (e : ClockEcho.elapsed q = 1-(1-h)^n)
    (d a b c : Stream) (wd wa wb wc : ℕ → ℝ)
    (pd : Law h n d wd) (pa : Law h n a wa) (pb : Law h n b wb) (pc : Law h n c wc)
    (yl : 1/2 ≤ d.a n) (p : Rule q (d.a n) w r br) :
    cost h n (d.a n) p.γ d a b c ≤ p.G (means h n wa) (means h n wb) (means h n wc) := by
  have h1 : h < 1 := by linarith
  have eq : mean n wd (fun i => ratio h n i-(1-d.a n)/ClockEcho.elapsed q) = 0 := by
    rw [mean_minus,const_mean pd.mass,e,(condorcet_clock_retirement_moments h hp h1 n hn d wd pd).1,sub_self]
  let empty : ℕ → ℕ → ℕ → ℝ := fun _ _ _ => 0
  have nn : 0 ≤ triple n wa wb wc empty := by simp [triple,empty,mean]
  have nz : mean n wd (fun _ => 0) ≤ 0 := by simp [mean]
  rw [← triple_mean h n wa wb wc p.G p.cycleG p.linear]
  apply condorcet_clock_retirement_transfer h n (d.a n) p.γ d a b c wd wa wb wc pd pa pb pc
    _ _ _ _ eq nz nz nz _ (fun i j k => p.P (atomRow h n i) (atomRow h n j) (atomRow h n k))
      empty empty empty nn nn nn
  intro m _ i _ j _ k _
  simp only [zero_mul,add_zero]
  exact price_atom p h hp hs n hn yl e m i j k
