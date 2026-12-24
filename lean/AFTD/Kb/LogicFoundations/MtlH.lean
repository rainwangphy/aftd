import AFTD.Prelude
import AFTD.Kb.LogicFoundations.MtlFormula
import AFTD.Kb.LogicFoundations.MtlNeg

/-!
# mtl_h

Topic: proof_theory   Node: 64592a8be06d

Provenance: formalization of a published result. Source: arXiv:2612.36986, Section 2.3

The High operator in propositional MTL: mtl_h A is defined as MtlFormula.imp (mtl_neg A) A (that is, ¬A → A).
-/

/-- The operator H(A) := ¬A → A in propositional MTL. -/
def mtl_h (A : MtlFormula) : MtlFormula := MtlFormula.imp (mtl_neg A) A
