import AFTD.Prelude

/-!
# condorcet_oblivious_rotation_fails

Topic: social_choice   Node: 09ceeb067fc2

Provenance: helper lemma. OP-4157, IN-2930. Step for the one-voter sampling question in state/campaigns/condorcet_oblivious_sampling_ceiling.md. Tests a proposed coupling or association principle for condorcet_oblivious_sampling_ceiling.

For nonnegative t and b with 4t³ = 1 and b⁴ = 1−3t/4, at u=.618 we have u²(u−3t/4)+u³(1−b³) < u−3t/4−19/1000000. This is the failed cut for a single shared parent in the simple maximum rotation model.
-/

open Finset
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem condorcet_oblivious_rotation_fails (t b : ℝ) (ht : 0 ≤ t) (hb : 0 ≤ b) (hc : 4*t^3=1) (he : b^4=1-3*t/4) :
    let u : ℝ := 618/1000
    u^2*(u-3*t/4) + u^3*(1-b^3) < u-3*t/4-19/1000000 := by
  dsimp only
  have ht' : 3*t/4 ≤ 4724704/10000000 := by
    by_contra! hh
    have h : 4*(4724704/10000000:ℝ)/3 < t := by linarith
    have h' := pow_le_pow_left₀ (by positivity) h.le 3
    linarith only [hc,h']
  have hb' : 8522395/10000000 ≤ b := by
    by_contra! hh
    have h' := pow_le_pow_left₀ hb hh.le 4
    linarith only [he,h',ht']
  have h' := pow_le_pow_left₀ (by positivity) hb' 3
  linarith only [h',ht']
