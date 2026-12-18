import AFTD.Prelude
import AFTD.Kb.Tcs.ConstantsAndSingletons
import AFTD.Kb.Tcs.Op1370FinsetNeCompl

/-!
# constants_and_singletons_nonempty

Topic: learning   Node: 7502f93f941b

Provenance: helper lemma. step towards trace_one_stable_compression_three_rules_sharp_four_thirds

For any type X with decidable equality, the concept class constants_and_singletons X contains the constantly false function, hence is nonempty.
-/

/-- The concept class of constants and singletons on any type is nonempty. -/
theorem constants_and_singletons_nonempty (X : Type*) [DecidableEq X] :
    (constants_and_singletons X).Nonempty := by first | exact op1370_finset_ne_compl | (apply op1370_finset_ne_compl <;> assumption) | (apply op1370_finset_ne_compl <;> simp_all) | simpa using op1370_finset_ne_compl | (simp only [constants_and_singletons] at *; first | exact op1370_finset_ne_compl | (apply op1370_finset_ne_compl <;> assumption) | (apply op1370_finset_ne_compl <;> simp_all) | simpa using op1370_finset_ne_compl)
