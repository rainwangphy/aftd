import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankReplicationMesh

/-!
# condorcet_rank_three_interval_obstruction

Topic: social_choice   Node: ceca20c6d60d

Provenance: helper lemma. OP-4157, IN-2610. Testing uniform rank rules for condorcet_four_opposition_of_rank_calibration in the four-seat election problem of https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/clipped_recurrence.md.

There is an integer profile on 2000 bins from zero to .97074 in units of 1/200000000, with all increments after the first respecting the caps in RankGaps.step. These allow a rate of 1/t² below .39, then 1/(t²(1+85t³/64)) until .49, then the table price. The sum of the increments of t² times the profile squared each clipped at 1/2000 is below .501. This is a test of the scalar relaxation only.
-/

set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

namespace RankGaps

def whole : ℕ := 2000*100000
def step (i : ℕ) :=
  if i < 780 then 2000^2*100000/i^2
  else if i < 980 then 64*2000^5*100000/(i^2*(64*2000^3+85*i^3))
  else RankDual.rr i

def possible (A : ℕ → ℕ) (i : ℕ) :=
  A i ≤ A (i+1) ∧ (i=0 ∨ A (i+1)-A i ≤ step i)

instance possDec (A : ℕ → ℕ) (i : ℕ) : Decidable (possible A i) := by
  unfold possible
  infer_instance

def clipped (A : ℕ → ℕ) (i : ℕ) :=
  min (2000*whole^2) (((i+1)*A (i+1))^2 - (i*A i)^2)

def paths (A : ℕ → ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => paths A k && decide (possible A k)

lemma legal {A : ℕ → ℕ} {n : ℕ} (g : paths A n=true) (i : ℕ) (hi : i<n) :
    possible A i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [paths,Bool.and_eq_true] at g
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|l
    · subst i
      exact of_decide_eq_true g.2
    exact ih g.1 l

def cost (A : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => cost A k + clipped A k

def rise (i : ℕ) : ℕ :=
  if i = 0 then 85754426 else
  if 760 ≤ i ∧ i < 780 ∨ 961 ≤ i ∧ i < 980 ∨ 1195 ≤ i then step i else 0
def sample : ℕ → ℕ
  | 0 => 0
  | i+1 => sample i + rise i

lemma checked : paths sample 2000=true := by decide +kernel
lemma ending : sample 2000=97074*2000 := by decide +kernel
lemma tiny : 1000*cost sample 2000 < 501*2000^2*whole^2 := by decide +kernel

end RankGaps

theorem condorcet_rank_three_interval_obstruction :
    ∃ A : ℕ → ℕ, A 0 = 0 ∧ A 2000 = 97074*2000 ∧
      (∀ i < 2000, RankGaps.possible A i) ∧
      1000*RankGaps.cost A 2000 < 501*2000^2*RankGaps.whole^2 := by
  exact ⟨RankGaps.sample, rfl, RankGaps.ending, RankGaps.legal RankGaps.checked, RankGaps.tiny⟩
