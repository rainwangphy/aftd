import AFTD.Prelude
import AFTD.Kb.Tcs.SteinerForestInstance

/-!
# steiner_forest_instance_fintype

Topic: approximation   Node: 6c04f3462a2a

Provenance: formalization of a published result. Source: Jain, Combinatorica 21(1):39-60 (2001)

For every SteinerForestInstance I, its vertex type I.V has an instance of Fintype given by I.fintypeV.
-/

/-- The vertex type of any SteinerForestInstance is finite. -/
instance steiner_forest_instance_fintype (I : SteinerForestInstance) : Fintype I.V := I.fintypeV
