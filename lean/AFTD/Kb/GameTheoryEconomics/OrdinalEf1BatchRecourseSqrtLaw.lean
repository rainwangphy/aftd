import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchRecourse
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchSharpLower
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchSharpUpper

/-!
# ordinal_ef1_batch_recourse_sqrt_law

Topic: fair_division   Node: bd3a029fe3b8

Provenance: original. Related work: OP-4259, IN-2620. The lottery variant proposed here uses the owner-change distance of arXiv:2612.18859 §2. Theorem 3 there studies repairs of deterministic allocations. Here both laws are prescribed and each pair of rankings can have its own coupling.

For every fixed natural number h at least one, as the natural number k tends to infinity, ordinal_ef1_batch_recourse h (2*k) divided by the square root of 2k tends to the square root of h minus one half, with the subtraction inside the square root.
-/

theorem ordinal_ef1_batch_recourse_sqrt_law :
  ∀ h : ℕ, 1 ≤ h →
    Filter.Tendsto (fun k : ℕ => ordinal_ef1_batch_recourse h (2*k) / Real.sqrt (2*(k:ℝ)))
      Filter.atTop (nhds (Real.sqrt ((h:ℝ)-1/2))) := by
  intro h hh
  apply tendsto_order.2
  constructor
  · intro c hc
    obtain ⟨b,cb,bl⟩ := exists_between hc
    exact (ordinal_ef1_batch_sharp_lower h hh b bl).mono fun _ e => cb.trans_le e
  intro c hc
  obtain ⟨b,lb,bc⟩ := exists_between hc
  exact (ordinal_ef1_batch_sharp_upper h hh b lb).mono fun _ e => e.trans_lt bc
