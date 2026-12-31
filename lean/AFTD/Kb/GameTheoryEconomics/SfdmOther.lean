import AFTD.Prelude

/-!
# sfdm_other

Topic: fair_division   Node: 6b159ac50b56

Provenance: helper lemma. step towards op_4761_partial_two_agents

The other agent: `sfdm_other 0 = 1` and `sfdm_other 1 = 0`.
-/

/-- The other one of the two agents. -/
def sfdm_other (s : Fin 2) : Fin 2 := if s = 0 then 1 else 0
