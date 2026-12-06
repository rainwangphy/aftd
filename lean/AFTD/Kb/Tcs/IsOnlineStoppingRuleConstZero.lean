import AFTD.Prelude
import AFTD.Kb.Tcs.IsOnlineStoppingRule
import AFTD.Kb.Tcs.ExistsMapDecisionRule

/-!
# isOnlineStoppingRule_const_zero

Topic: online_algorithms   Node: 3ec3565c2aeb

Provenance: helper lemma. arXiv:2612.01408 Section 2

For any type alpha and positive natural number n, the constant rule that maps every sequence in Fin n -> alpha to some 0 is an online stopping rule.
-/

/-- The rule stopping immediately at step 0 is an online stopping rule. -/
lemma isOnlineStoppingRule_const_zero {α : Type*} (n : ℕ) [NeZero n] :
    IsOnlineStoppingRule (fun (_ : Fin n → α) => (some 0 : Option (Fin n))) := by first | exact exists_map_decision_rule | (apply exists_map_decision_rule <;> assumption) | (apply exists_map_decision_rule <;> simp_all) | simpa using exists_map_decision_rule | (simp only [IsOnlineStoppingRule] at *; first | exact exists_map_decision_rule | (apply exists_map_decision_rule <;> assumption) | (apply exists_map_decision_rule <;> simp_all) | simpa using exists_map_decision_rule)
