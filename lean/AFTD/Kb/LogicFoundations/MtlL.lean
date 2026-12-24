import AFTD.Prelude
import AFTD.Kb.LogicFoundations.MtlFormula
import AFTD.Kb.LogicFoundations.MtlNeg

/-!
# mtl_l

Topic: proof_theory   Node: a1554ff9de5c

Provenance: formalization of a published result. Source: arXiv:2612.36986, Section 2.3

The Low operator in propositional MTL: mtl_l A is defined as MtlFormula.imp A (mtl_neg A) (that is, A → ¬A).
-/

/-- The operator L(A) := A → ¬A in propositional MTL. -/
def mtl_l (A : MtlFormula) : MtlFormula := MtlFormula.imp A (mtl_neg A)
