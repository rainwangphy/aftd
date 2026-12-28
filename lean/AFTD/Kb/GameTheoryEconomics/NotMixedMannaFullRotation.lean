import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowOfSelectingBuyer
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowOfRemaining
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowSmallItems
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowSmallResidual
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowPayer
import AFTD.Kb.GameTheoryEconomics.MixedMannaEqualTotalWelfareGap

/-!
# not_mixed_manna_full_rotation

Topic: fair_division   Node: e9f1c1972e16

Provenance: helper lemma. OP-13, arXiv:1807.10684 (two-agent EF1 and integral efficiency). IN-3215, testing joint utility thresholds with a floor on the center of the price square. Full rotation conjecture for the remaining price window. Experiments 86554, 86590, 86599, 86623. In the reverse case the ratio of minimum loss to the swap loss appears to approach one.

Use any three additive real rows on a finite item set and a residual square MannaBuyer.residual v g c A, with the four exclusions. Let X,Y,Z be the fixed portions at 0,1,2 and let W be the sum of own utilities at corner 00. Keep g,c at 2. If 1 fails EF1 toward 0 in 11, exchange X,Y and keep Z at 2. Otherwise assign Y to 0, Z to 1 and X to 2. Write R for the sum of own utilities after this change. The following claim fails on at least one such residual square. There is a complete EF1 Pareto-efficient allocation meeting the three price window floors (the original own levels at 00 for 0, 11 for 1, and 10 for 2) and having sum of own utilities at least R.
-/

theorem not_mixed_manna_full_rotation :
    ¬ (∀ (m : ℕ) (v : Fin 3 → Fin m → ℝ) (g c : Fin m) (A : MannaWindow.Corners m),
      MannaBuyer.residual v g c A →
      let d := A false false
      let u := MixedManna.value v d
      let R := @ite ℝ (MannaSplit.fails v (A true true) 1 0) (Classical.propDecidable _) ( u 0 1 + u 1 0 + u 2 2)
        (u 0 1 + MannaPayer.residual v g c A 1 2 + u 2 0 + v 2 g + v 2 c)
      ∃ B, MixedManna.fair v B ∧ MixedManna.efficient v B ∧
        u 0 0 ≤ MixedManna.value v B 0 0 ∧
        MixedManna.value v (A true true) 1 1 ≤ MixedManna.value v B 1 1 ∧
        MixedManna.value v (A true false) 2 2 ≤ MixedManna.value v B 2 2 ∧
        R ≤ ∑ i, MixedManna.value v B i i) := by
  intro hyp
  obtain ⟨w,A,hr,rev,_,_,_,hR,_,_,upper⟩ := mixed_manna_equal_total_welfare_gap 7 (by norm_num)
  obtain ⟨B,hf,hp,_,_,_,bound⟩ := hyp 9 w 0 1 A hr
  simp only [if_pos rev] at bound
  linarith only [bound,hR,(upper B hf).2 hp]
