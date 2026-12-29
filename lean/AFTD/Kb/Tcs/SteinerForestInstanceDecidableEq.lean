import AFTD.Prelude
import AFTD.Kb.Tcs.SteinerForestInstance

/-!
# steiner_forest_instance_decidable_eq

Topic: approximation   Node: 6007632b0e8f

Provenance: formalization of a published result. Source: Jain, Combinatorica 21(1):39-60 (2001)

For every SteinerForestInstance I, its vertex type I.V has an instance of DecidableEq given by I.decEqV.
-/

/-- The vertex type of any SteinerForestInstance has decidable equality. -/
instance steiner_forest_instance_decidable_eq (I : SteinerForestInstance) : DecidableEq I.V := I.decEqV
