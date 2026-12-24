import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankCappedPrice

/-!
# condorcet_rank_reserve_floor

Topic: social_choice   Node: 876b22d99ff1

Provenance: helper lemma. OP-4157, IN-2670. For condorcet_rank_shared_reserve in the independent attempt on condorcet_dimension_le_four. See state/campaigns/condorcet_four_tools/capped_schedule.md and the opposition problem in https://hexagonmath.org/pdf/2611.00898v1.

For real t≥0 and v≥t⁴ the smaller of the six-line polygon P(v) and v/4+.251 is at least t−.499. Also t≤3(.611)/4+v/(4(.611)³).
-/

theorem condorcet_rank_reserve_floor (t v : ℝ) (ht : 0 ≤ t) (hv : t^4 ≤ v) :
    t-499/1000 ≤ min (RankSlab.P v) (v/4+251/1000) ∧ t ≤ RankSlab.top v := by
  have tangent (a : ℝ) (ha : 0 ≤ a) : 4*a^3*t - 3*a^4 ≤ v := by
    have e : 0 ≤ (t-a)^2*(t^2+2*t*a+3*a^2) := by positivity
    linarith only [e,hv]
  have h0 := le_trans (by positivity : 0≤t^4) hv
  constructor
  · unfold RankSlab.P
    repeat' apply le_min
    · linarith only [tangent (4*(499/1000)/3) (by norm_num), h0]
    · linarith only [tangent (4*(499/1000+612/10000)/3) (by norm_num), h0]
    · linarith only [tangent (4*(499/1000+777/10000)/3) (by norm_num), h0]
    · linarith only [tangent (4*(499/1000+963/10000)/3) (by norm_num), h0]
    · linarith only [tangent (4*(499/1000+1176/10000)/3) (by norm_num), h0]
    · linarith only [tangent (4*(499/1000+1423/10000)/3) (by norm_num), h0]
    · linarith only [tangent 1 (by norm_num)]
  unfold RankSlab.top
  norm_num
  linarith only [tangent (611/1000) (by norm_num)]
