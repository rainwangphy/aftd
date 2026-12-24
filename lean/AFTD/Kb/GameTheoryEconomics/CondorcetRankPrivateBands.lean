import AFTD.Prelude

/-!
# condorcet_rank_private_bands

Topic: social_choice   Node: 8348411cd8c3

Provenance: helper lemma. OP-4157, IN-2670. Private-rank approach to condorcet_dimension_le_four. The opposition question is motivated by https://hexagonmath.org/pdf/2611.00898v1 and the upper bound https://arxiv.org/abs/2506.22133. See state/campaigns/condorcet_four_tools/private_closure.md.

For RankBandMix the mean of any function averaged over the four positions of the specified five weighted tuples equals its mean with the prescribed five masses. At each δ between zero and .62⁴−.12, the five entries of target δ are nondecreasing and the weighted product of the four values on each tuple, summed over the tuples, is strictly below .12+δ−.00045.
-/

open Finset

namespace RankBandMix
noncomputable section
set_option maxHeartbeats 1000000
-- The upper bands come first, then the low band.
def mass : ℕ → ℝ
  | 0 => (3/4)^4-3/25
  | 1 => (41/50)^4-(3/4)^4
  | 2 => (179/200)^4-(41/50)^4
  | 3 => 1-(179/200)^4
  | _ => 3/25

def slots : ℕ → ℝ
  | 0 => 3/4-31/50
  | 1 => 41/50-3/4
  | 2 => 179/200-41/50
  | 3 => 1-179/200
  | _ => 31/50

def orbits (f : ℕ → ℕ → ℕ → ℕ → ℝ) : ℝ :=
   (1404132825*f 4 0 1 3 + 3395867175*f 4 0 2 2 + 3056250000*f 0 3 3 3 +
    1880737575*f 1 1 3 3 + 263012425*f 1 2 2 2)/10000000000

def joint (v : ℕ → ℝ) : ℝ := orbits fun a b c d => v a*v b*v c*v d
def mean (f : ℕ → ℝ) : ℝ := orbits fun a b c d => (f a+f b+f c+f d)/4
def rowWin (J : ℕ → ℕ → ℝ) : ℝ :=
  J 0 0+J 0 1+J 0 2+J 0 3+J 1 1+J 1 2+J 1 3+J 2 2+J 2 3+J 3 3+mass 4

def Input (δ : ℝ) (J : ℕ → ℕ → ℝ) : Prop :=
  0≤δ ∧ δ≤(31/50)^4-3/25 ∧ (∀ i<5, ∀ j<5, 0 ≤ J i j) ∧
    (∀ i<5, (∑ j ∈ range 5, J i j)=mass i) ∧
    (∀ j<5, (∑ i ∈ range 5, J i j)=slots j) ∧ 1/2 ≤ rowWin J+δ

def JointInput (K : ℕ → ℕ → ℝ) : Prop :=
  (∀ i<5, ∀ j<5, 0 ≤ K i j) ∧ (∀ i<5, (∑ j ∈ range 5, K i j)=1) ∧
    ∀ j<5, mean (fun i => K i j)=mass j

def result (J K : ℕ → ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range 5, K i j*(J j 4/mass j)

def target (δ : ℝ) : ℕ → ℝ
  | 0 => ((3/4)^4-3/4+1/2+δ)/mass 0
  | 1 => (mass 1-slots 1)/mass 1
  | 2 => (mass 2-slots 2)/mass 2
  | 3 => (mass 3-slots 3)/mass 3
  | _ => (3/25-δ)/mass 4

lemma mass_pos (i : ℕ) (h : i<5) : 0 < mass i := by
  interval_cases i <;> norm_num [mass]
lemma balance (f : ℕ → ℝ) : mean f=∑ i ∈ range 5, mass i*f i := by
  norm_num [mean,orbits,sum_range_succ,mass]
  ring
lemma incr {δ : ℝ} (h : δ≤(31/50)^4-3/25) :
    ∀ i j, i≤j → j<5 → target δ i ≤ target δ j := by
  intro i j ij hj
  have hi : i<5 := ij.trans_lt hj
  norm_num at h
  interval_cases i <;> interval_cases j <;> first | omega | rfl | (norm_num [target,mass,slots] <;> linarith)

lemma target_loss {δ : ℝ} (h : 0≤δ) :
    joint (target δ) < 3/25+δ-9/20000 := by
  norm_num [joint,orbits,target,mass,slots]
  linarith only [sq_nonneg δ,h]

end
end RankBandMix

open RankBandMix

theorem condorcet_rank_private_bands :
    (∀ f : ℕ → ℝ, RankBandMix.mean f=∑ i ∈ range 5, RankBandMix.mass i*f i) ∧
    (∀ δ : ℝ, 0≤δ → δ≤(31/50)^4-3/25 →
      (∀ i j, i≤j → j<5 → RankBandMix.target δ i ≤ RankBandMix.target δ j) ∧
      RankBandMix.joint (RankBandMix.target δ) < 3/25+δ-9/20000) := by
  exact ⟨RankBandMix.balance, fun _ h l => ⟨RankBandMix.incr l, RankBandMix.target_loss h⟩⟩
