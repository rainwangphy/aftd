import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaGainOrderIff
import AFTD.Kb.GameTheoryEconomics.MixedMannaTransferCycle
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType

/-!
# mixed_manna_interleaving_obstruction

Topic: fair_division   Node: 62bcb95d4daa

Provenance: helper lemma. IN-3546, OP-13. A new sufficient condition for ef1_po_mixed_manna_three_agents. Compare arXiv:1807.10684 section 4, where an ordered list of transfers works for two agents. The obstruction to fractional efficiency in arXiv:2607.17811 Theorem 4.3 permits integral improvements. The earlier mixed_manna_transfer_cycle motivates allowing the third agent to gain.

There are three weakly common-sign real rows on seven items with no simultaneous nonnegative allocation and with an EF1 Pareto optimum, for which no monotone real scales of the three own utilities work as follows. From every efficient unfair allocation some violated comparison permits an efficient reassignment strictly improving its source, preserving or improving the third agent, and leaving the target strictly above the old source on these scales.
-/

open Finset MixedManna MannaSplit MannaGain

theorem mixed_manna_interleaving_obstruction :
    ∃ v : Fin 3 → Fin 7 → ℝ, MannaCycle.same v ∧
      (¬ ∃ D, ∀ i, 0 ≤ Utility v D i) ∧ (∃ E, fair v E ∧ efficient v E) ∧
      ¬ ∃ r : Fin 3 → ℝ → ℝ, (∀ i, Monotone (r i)) ∧
        ∀ A, bad v A → ∃ (B : Assignment 7) (i j : Fin 3),
          efficient v B ∧ fails v A i j ∧ Utility v A i < Utility v B i ∧
          (∀ k, k ≠ i → k ≠ j → Utility v A k ≤ Utility v B k) ∧
          r i (Utility v A i) < r j (Utility v B j) := by
  obtain ⟨v,A,same,yes,H⟩ := mixed_manna_transfer_cycle
  refine ⟨v,same,?_,yes,?_⟩
  · rintro ⟨D,h⟩
    obtain ⟨p,x,y,z,_⟩ := H 0
    apply p
    refine ⟨D,fun a => ?_,0,?_⟩
    · fin_cases a
      · exact x.le.trans (le_trans (by norm_num) (h 0))
      · exact y.le.trans (h 1)
      · exact z.le.trans (h 2)
    exact x.le.trans_lt (lt_of_lt_of_le (by norm_num) (h 0))
  rintro ⟨r,m,adv⟩
  have step (i : Fin 3) : r i (-2) < r (i+1) (-2) := by
    obtain ⟨p,x,y,z,only,_,_,_,next⟩ := H i
    have badA : bad v (A i) := by
      refine ⟨p,fun f => ?_⟩
      have fail := (only i (i+1)).mpr ⟨rfl,rfl⟩
      rcases f i (i+1) with le|⟨g,hg,ok⟩
      · exact fail.1.not_ge le
      exact (fail.2 g hg).not_ge ok
    obtain ⟨B,l,j,po,e,up,stay,lt⟩ := adv _ badA
    obtain ⟨rfl,rfl⟩ := (only l j).mp e
    unfold Utility at lt up stay
    rw [x] at lt up
    have high := stay (l+2) (by exact (show ∀ i : Fin 3, i+2 ≠ i by decide) l) (by exact (show ∀ i : Fin 3, i+2 ≠ i+1 by decide) l)
    rw [z] at high
    have low : value v B (l+1) (l+1) ≤ -2 := by
      by_contra! rev
      have eq := next B po up rev.le high
      rw [eq,(H (l+1)).2.1] at rev
      exact lt_irrefl _ rev
    exact lt.trans_le (m _ low)
  exact lt_irrefl (r 0 (-2)) ((step 0).trans ((step 1).trans (step 2)))
