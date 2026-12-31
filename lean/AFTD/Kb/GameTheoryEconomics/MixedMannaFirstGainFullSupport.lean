import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstPeakCredit
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstThresholdObstruction
import AFTD.Kb.GameTheoryEconomics.MixedMannaGainOrderIff
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary

/-!
# mixed_manna_first_gain_full_support

Topic: fair_division   Node: 93e7908a7508

Provenance: helper lemma. OP-13, IN-3693. First step on the common order criterion, using mixed_manna_first_threshold_obstruction and the split argument from mixed_manna_first_gain_chores. Compare arXiv:1807.10684 Theorem 2 and arXiv:2607.17811 Theorem 4.3.

Three agents have additive real values for finitely many items. Every item positive to any agent is positive to all three. Chores may have zero entries. Suppose there is no assignment giving all agents nonnegative utility. Every nonempty family of Pareto efficient assignments failing EF1 then has a first gain test. A move reaches an efficient assignment strictly improving the source of a failed EF1 comparison while weakly preserving the third agent. Some threshold on one agent's utility is newly reached on a move from the family, and from each member there is a move avoiding loss of this threshold.
-/

theorem mixed_manna_first_gain_full_support :
    ∀ (m : ℕ) (v : Fin 3 → Fin m → ℝ), (∀ t i j, 0 < v i t → 0 < v j t) →
      (¬ ∃ D, ∀ i, 0 ≤ MannaGain.Utility v D i) →
      ∀ S : Finset (MannaSplit.Assignment m), S.Nonempty →
        (∀ A ∈ S, MannaGain.bad v A) → MannaFirst.opening v S := by
  intro m v support nn S ne s
  classical
  have same : MannaCycle.same v := by
    refine ⟨fun t => decide (0 < v 0 t),fun i t => ?_⟩
    by_cases h : 0 < v 0 t
    · simpa [h] using (support t 0 i h).le
    simpa [h] using le_of_not_gt (fun q => h (support t i 0 q))
  by_contra closed
  obtain ⟨L,k,_,_,⟨D,_,a,top⟩,q⟩ :=
    mixed_manna_first_peak_credit v same nn S ne s closed
  obtain ⟨t,e,h⟩ := q D a top
  exact (support t (D t) k h).ne e.symm
