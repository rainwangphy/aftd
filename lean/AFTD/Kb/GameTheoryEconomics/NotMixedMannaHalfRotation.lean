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
import AFTD.Kb.GameTheoryEconomics.MixedMannaRotationLossFamily

/-!
# not_mixed_manna_half_rotation

Topic: fair_division   Node: 5ccc7616a377

Provenance: helper lemma. OP-13, IN-3215. Price window for arXiv:1807.10684. Welfare-loss experiments 86440, 86483, 86485, 86492, 86494, 86498 and 86499. Follow-up J-3187.

Use any three additive real rows on a finite item set and a residual square MannaBuyer.residual v g c A, with the four exclusions. Let X,Y,Z be the fixed portions at 0,1,2 and let W be the sum of own utilities at corner 00. Keep g,c at 2. If 1 fails EF1 toward 0 in 11, exchange X,Y and keep Z at 2. Otherwise assign Y to 0, Z to 1 and X to 2. Write R for the sum of own utilities after this change. The following claim fails on at least one such residual square. There is a complete EF1 Pareto-efficient allocation meeting the three price window floors (the original own levels at 00 for 0, 11 for 1, and 10 for 2) and having sum of own utilities at least (W+R)/2.
-/

theorem not_mixed_manna_half_rotation :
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
        u 0 0 + u 1 1 + u 2 2 + R ≤ 2 * ∑ i, MixedManna.value v B i i) := by
  intro hyp
  obtain ⟨w,A,hr,rev,_,_,hW,hR,_,upper⟩ := mixed_manna_rotation_loss_family 5 (by norm_num)
  obtain ⟨B,hf,hp,_,_,_,bound⟩ := hyp 8 w 0 1 A hr
  simp only [if_pos rev] at bound
  rw [Fin.sum_univ_three] at hW
  linarith only [bound,hW,hR,upper B hf hp]
