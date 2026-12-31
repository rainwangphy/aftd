import AFTD.Prelude

/-!
# he_tao_cost

Topic: fair_division   Node: c3bc7c0ff82d

Provenance: helper lemma. step towards op_4781_four_agents_bivalued_chores_incompatible

The He-Tao cost profile with 4 agents and 9 chores: chores 0..2 cost 4 to all agents; chores 3..5 cost 1 to agents 0,1 and 4 to agents 2,3; chores 6..8 cost 4 to agents 0,1 and 1 to agents 2,3.
-/

/-- The He-Tao personalized bivalued chore cost profile for 4 agents and 9 chores. -/
def he_tao_cost : Fin 4 → Fin 9 → ℝ := fun i g =>
  if g.val < 3 then 4
  else if g.val < 6 then (if i.val < 2 then 1 else 4)
  else (if i.val < 2 then 4 else 1)
