import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementQuote
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementKnots
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementTensor
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementTransfer
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementDistribution
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementMoments
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCompression
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints

/-!
# condorcet_clock_retirement_book

Topic: social_choice   Node: 161cb44a0a53

Provenance: helper lemma. OP-4157, harvest IN-2926. IN-2737, existing retirement argument for condorcet_clock_private_drift in CD2737BTransfer.lean. See state/campaigns/condorcet_four_tools/clock_duration.md and clock_tail.md. This is conditional on the stated hypotheses and supplies no coverage data.

For a valid common history satisfying the speed and survival conditions and three valid private histories, there are moment vectors for the three private histories that work simultaneously for every certified symmetric family with the three required nonnegative coefficients. Its constant tensor bounds the cost.
-/

namespace ClockOffer
open ClockExit ClockPrivate Finset
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def moment (Z x b : ℝ) (u : Vec) :=
  let A := (1-x)/Z
  let V := (x-b)/(1-Z)
  u 0 = 1 ∧ u 1 = A ∧ u 2 = V ∧ 0 ≤ u 3 ∧ u 3 ≤ A-V ∧
    ∀ t : ℝ, u 3 ≤ t^2 + (1-2*t)*A - (1-t)^2*V

def obs (h : ℝ) (n : ℕ) (w : ℕ → ℝ) : Vec :=
  fun r => mean n w (fun i => seed h n i r)

lemma obs_ok {h : ℝ} {n : ℕ} {s : Stream} {w : ℕ → ℝ}
    (hp : 0 < h) (hs : h < 1) (hn : 0 < n) (p : Law h n s w) :
    moment (1-(1-h)^n) (s.a n) (s.b n) (obs h n w) := by
  unfold moment
  dsimp only
  rw [sub_sub_cancel]
  exact ⟨const_mean p.mass 1,condorcet_clock_retirement_moments h hp hs n hn s w p⟩

structure Book (Z Y : ℝ) where
  g : Grid Z Y
  rate : ℝ
  rows : Rows
  bound : |rate| ≤ 2
  symm : symmetric rows
  test : ordered Z Y rate rows (shift g)

def nonneg (T : Rows) (a b c : Vec) :=
  0 ≤ tensor (T 2) a b c ∧ 0 ≤ tensor (T 3) a b c ∧ 0 ≤ tensor (T 4) a b c

end
end ClockOffer

open ClockExit ClockOffer ClockPrivate
set_option maxHeartbeats 8000000
set_option maxRecDepth 22000

theorem condorcet_clock_retirement_book
    (h : ℝ) (hp : 0 < h) (hs : 1000000000000*h ≤ 1) (n : ℕ) (hn : 0 < n)
    (d a b c : Stream)
    (pd : valid h n d) (pa : valid h n a) (pb : valid h n b) (pc : valid h n c)
    (yl : 58/100 ≤ d.a n) (up : ∀ j ≤ n, d.a j ≤ 1)
    (step : ∀ j < n, d.a j - h*ClockEcho.cap (1-d.a j) ≤ d.a (j+1)) :
    let Z := 1-(1-h)^n
    ∃ u v w : Vec, moment Z (a.a n) (a.b n) u ∧ moment Z (b.a n) (b.b n) v ∧
      moment Z (c.a n) (c.b n) w ∧
      ∀ p : Book Z (d.a n), ClockOffer.nonneg p.rows u v w →
        cost h n (d.a n) p.rate d a b c ≤ tensor (p.rows 0) u v w := by
  intro Z
  have h1 : h < 1 := by linarith
  obtain ⟨wd,ld⟩ := condorcet_clock_retirement_distribution h hp h1 n d pd
  obtain ⟨wa,la⟩ := condorcet_clock_retirement_distribution h hp h1 n a pa
  obtain ⟨wb,lb⟩ := condorcet_clock_retirement_distribution h hp h1 n b pb
  obtain ⟨wc,lc⟩ := condorcet_clock_retirement_distribution h hp h1 n c pc
  refine ⟨_,_,_,obs_ok hp h1 hn la,obs_ok hp h1 hn lb,obs_ok hp h1 hn lc,?_⟩
  intro p pos
  let F (j : Fin 5) (r s t : ℕ) := tensor (p.rows j) (seed h n r) (seed h n s) (seed h n t)
  have eq (j) : triple n wa wb wc (F j) =
      tensor (p.rows j) (obs h n wa) (obs h n wb) (obs h n wc) :=
    condorcet_clock_retirement_tensor n wa wb wc (seed h n) (seed h n) (seed h n) (p.rows j)
  obtain ⟨mx,my,mz,mr⟩ := condorcet_clock_retirement_knots h hp hs n hn d wd ld yl up step p.g
  rw [← eq]
  apply condorcet_clock_retirement_transfer h n (d.a n) p.rate d a b c wd wa wb wc ld la lb lc
    _ _ _ _ mx my mz mr _ (F 1) (F 2) (F 3) (F 4)
  · rw [eq]; exact pos.1
  · rw [eq]; exact pos.2.1
  · rw [eq]; exact pos.2.2
  · intro m _ i _ j _ k _
    exact condorcet_clock_retirement_quote h hp hs n hn _ _ yl p.bound p.rows (shift p.g)
      p.symm p.test m i j k
