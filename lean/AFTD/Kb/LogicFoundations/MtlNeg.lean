import AFTD.Prelude
import AFTD.Kb.LogicFoundations.MtlFormula

/-!
# mtl_neg

Topic: proof_theory   Node: cc8cf4442230

Provenance: formalization of a published result. Source: arXiv:2612.36986, Section 2.1

Negation in propositional MTL: mtl_neg A is defined as MtlFormula.imp A MtlFormula.bot (that is, A → 0).
-/

/-- Negation of a formula in propositional MTL: ¬A := A → 0. -/
def mtl_neg (A : MtlFormula) : MtlFormula := MtlFormula.imp A MtlFormula.bot
