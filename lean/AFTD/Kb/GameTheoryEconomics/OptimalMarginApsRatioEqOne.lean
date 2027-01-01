import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OptimalMarginApsRatio
import AFTD.Kb.GameTheoryEconomics.Op4637QuarterGuarantee
import AFTD.Kb.GameTheoryEconomics.IsXos
import AFTD.Kb.GameTheoryEconomics.MarginApsGuarantee
import AFTD.Kb.GameTheoryEconomics.IsMarginMaximizing
import AFTD.Kb.GameTheoryEconomics.AnypriceShare

/-!
# optimal_margin_aps_ratio_eq_one

Topic: fair_division   Node: 0d900ee06408

Provenance: helper lemma. step towards op_4637_optimal_margin_aps_ratio

Under the KB's definitions, `optimal_margin_aps_ratio = 1`: the set of ratio ρ in (0, 1] satisfying the guarantee is all of (0, 1], whose supremum is 1.
-/

/-- `optimal_margin_aps_ratio = 1` under the KB definitions. -/
lemma optimal_margin_aps_ratio_eq_one : optimal_margin_aps_ratio = 1 := by
  have h : margin_aps_guarantee 1 := by
    intro M N _ _ _ b _ _ v hv A p _ i
    rw [one_mul]
    exact (op_4637_quarter_guarantee_helper_anyprice_le_zero (v i) (b i)).trans
      (op_4637_quarter_guarantee_helper_is_xos_nonneg (hv i) (A i))
  unfold optimal_margin_aps_ratio
  exact IsGreatest.csSup_eq ⟨⟨zero_lt_one, le_rfl, h⟩, fun _ hx => hx.2.1⟩
