import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementKnots
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementTensor
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementContinuous
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementKernel
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementMoments
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementDistribution
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementTransfer
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCompression

/-!
# condorcet_clock_retirement_quote

Topic: social_choice   Node: fcafb1908bcb

Provenance: helper lemma. OP-4157, harvest IN-2926. IN-2737, existing retirement argument for condorcet_clock_private_drift in CD2737BTransfer.lean. See state/campaigns/condorcet_four_tools/clock_duration.md and clock_tail.md. This is conditional on the stated hypotheses and supplies no coverage data.

A symmetric tensor estimate for the continuous kernel with margin 77 times 10⁻¹² on ordered private endpoints bounds the cost on arbitrary deterministic retirement indices under the specified step size, multiplier and survival restrictions.
-/

namespace ClockOffer
open ClockExit ClockPrivate Finset
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

abbrev Vec := Fin 4 → ℝ
abbrev Rows := Fin 5 → Fin 4 → Fin 4 → Fin 4 → ℝ

def mark (z v r : ℝ) : Vec := ![1,z,v,r]
def endpoint (x : Vec) : Prop :=
  0 ≤ x 1 ∧ x 1 ≤ 1 ∧ (x 2 = 0 ∨ x 1 = 1 ∧ x 2 = 1) ∧
  x 0 = 1 ∧ x 3 = x 1*(1-x 1)
def seed (h : ℝ) (n m : ℕ) : Vec := mark (ratio h n m) (indicator n m) (bendMass h n m)

lemma seed_valid {h : ℝ} {n : ℕ} (hp : 0 < h) (hs : h < 1) (hn : 0 < n) (m : ℕ) :
    endpoint (seed h n m) := by
  have r := ratio_box hp hs hn m
  refine ⟨r.1,r.2.1,?_,rfl,rfl⟩
  change indicator n m = 0 ∨ ratio h n m = 1 ∧ indicator n m = 1
  by_cases e : n < m
  · have zp := sub_pos.mpr (pow_lt_one₀ (sub_pos.mpr hs).le (show 1-h < 1 by linarith) hn.ne')
    simp only [ratio,stamp,atom,indicator,if_pos e,min_eq_left e.le,div_self zp.ne',
      and_self,or_true]
  · exact Or.inl (if_neg e)

def quote (T : Rows) (r : Shifts) (t : ℝ) (a b c : Vec) :=
  tensor (T 0) a b c + (t-r.m)*tensor (T 1) a b c +
    (q0 t-r.a)*tensor (T 2) a b c + (q1 t-r.b)*tensor (T 3) a b c +
    (q2 t-r.c)*tensor (T 4) a b c

def ordered (Z Y γ : ℝ) (T : Rows) (r : Shifts) :=
  ∀ (t : ℝ) (a b c : Vec), 0 ≤ t → t ≤ 1 → endpoint a → endpoint b → endpoint c →
    a 1 ≤ b 1 → b 1 ≤ c 1 →
    kernel Y γ (Z*t) (Z*a 1) (Z*b 1) (Z*c 1) Z + 77/1000000000000 ≤ quote T r t a b c

def symmetric (T : Rows) :=
  ∀ (j : Fin 5) (a b c : Vec), tensor (T j) a b c = tensor (T j) b c a ∧
    tensor (T j) a b c = tensor (T j) b a c

lemma quote_sym {T : Rows} (s : symmetric T) (r : Shifts) (t : ℝ) (a b c : Vec) :
    quote T r t a b c = quote T r t b c a ∧ quote T r t a b c = quote T r t b a c := by
  have rot := fun j => (s j a b c).1
  have fl := fun j => (s j a b c).2
  constructor
  · simp only [quote,rot]
  · simp only [quote,fl]

lemma flip_cost (h : ℝ) (n : ℕ) (Y γ : ℝ) (d a b c : Stream) :
    cost h n Y γ d a b c = cost h n Y γ d b a c := by
  refine sum_congr rfl fun j _ => ?_
  dsimp only [inst,I,A,B]
  ring

lemma seed_scale {h : ℝ} {n : ℕ} (hp : 0 < h) (hs : h < 1) (hn : 0 < n) (m : ℕ) :
    (1-(1-h)^n)*ratio h n m = stamp h n m := by
  have zp := sub_pos.mpr (pow_lt_one₀ (sub_pos.mpr hs).le (show 1-h < 1 by linarith) hn.ne')
  exact mul_div_cancel₀ _ zp.ne'

lemma seed_mono {h : ℝ} {n : ℕ} (hp : 0 < h) (hs : h < 1) (hn : 0 < n) {i j : ℕ}
    (ij : i ≤ j) : seed h n i 1 ≤ seed h n j 1 := by
  have hi : 1-h < 1 := by linarith
  have zp := sub_pos.mpr (pow_lt_one₀ (sub_pos.mpr hs).le hi hn.ne')
  change ratio h n i ≤ ratio h n j
  apply div_le_div_of_nonneg_right _ zp.le
  exact sub_le_sub_left (pow_le_pow_of_le_one (sub_pos.mpr hs).le hi.le
    (min_le_min_left n ij)) 1
end
end ClockOffer

open ClockExit ClockOffer
set_option maxHeartbeats 6000000

theorem condorcet_clock_retirement_quote
    (h : ℝ) (hp : 0 < h) (hs : 1000000000000*h ≤ 1) (n : ℕ) (hn : 0 < n)
    (Y γ : ℝ) (yl : 58/100 ≤ Y) (gl : |γ| ≤ 2)
    (T : Rows) (r : Shifts) (symm : symmetric T) (test : ordered (1-(1-h)^n) Y γ T r)
    (d a b c : ℕ) :
    cost h n Y γ (atom h d) (atom h a) (atom h b) (atom h c) ≤
      quote T r (ratio h n d) (seed h n a) (seed h n b) (seed h n c) := by
  let R (i j k : ℕ) := cost h n Y γ (atom h d) (atom h i) (atom h j) (atom h k) ≤
      quote T r (ratio h n d) (seed h n i) (seed h n j) (seed h n k)
  have cyc (i j k) : R i j k → R j k i := by
    unfold R
    rw [cost_cycle h n Y _ _ (atom h i),(quote_sym symm r _ (seed h n i) _ _).1]
    exact id
  have fl (i j k) : R i j k → R j i k := by
    unfold R
    rw [flip_cost h n Y _ _ (atom h i),(quote_sym symm r _ (seed h n i) _ _).2]
    exact id
  have h1 : h < 1 := by linarith
  have sorted (i j k : ℕ) (ij : i ≤ j) (jk : j ≤ k) : R i j k := by
    have e := ratio_box hp h1 hn d
    have m := test _ _ _ _ e.1 e.2.1 (seed_valid hp h1 hn i)
      (seed_valid hp h1 hn j) (seed_valid hp h1 hn k) (seed_mono hp h1 hn ij)
      (seed_mono hp h1 hn jk)
    have u (l) : (1-(1-h)^n)*seed h n l 1 = stamp h n l := seed_scale hp h1 hn l
    simp only [u,seed_scale hp h1 hn] at m
    unfold R
    apply le_trans _ m
    apply le_trans (condorcet_clock_retirement_continuous h hp h1 _ _ (by linarith : 1/2 ≤ Y)
      gl d i j k n ij jk)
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
