import AFTD.Prelude
import AFTD.Kb.Tcs.In1261SevenGraph
import AFTD.Kb.Tcs.IsKFactorCritical
import AFTD.Kb.Tcs.In1261SevenForbiddenOrdered

/-!
# in1277_seven_block_3_factorcritical

Topic: graphs   Node: f68a165fc586

Provenance: helper lemma. OP-1957 seven-block control, experiment 43349

The displayed seven-vertex block 3 in the explicit control graph is 1-factor-critical.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.all false
local instance  aftdLocal_1e75cd5d219cec78_0 : DecidableRel in1261_seven_graph.Adj := by
  unfold in1261_seven_graph in1261_seven_forbidden_ordered
  infer_instance

private theorem in1277_block_3_perfect_matching_of_adjacency_involution {V : Type*} (G : SimpleGraph V) (f : V → V)
    (hinv : Function.Involutive f) (hadj : ∀ x, G.Adj x (f x)) :
    ∃ P : G.Subgraph, P.IsPerfectMatching := by
  classical
  let P : G.Subgraph := ⟨Set.univ, fun x y => y = f x,
    by intro x y h; subst y; exact hadj x,
    by intro x y h; exact Set.mem_univ x,
    by
      constructor
      intro x y h
      subst y
      exact (hinv x).symm⟩
  refine ⟨P, ?_⟩
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro x
  exact ⟨f x, rfl, fun y h => h⟩

private theorem in1277_block_3_factor_block_from_table (A : Finset (Fin 28)) (f : Fin 28 → Fin 28 → Fin 28)
 (h : ∀ r x, r ∈ A → x ∈ A → x ≠ r →
   f r x ∈ A ∧ f r x ≠ r ∧ f r (f r x) = x ∧ in1261_seven_graph.Adj x (f r x)) :
 is_k_factor_critical (in1261_seven_graph.induce {v | v ∈ A}) 1 := by
  classical
  intro S hS
  obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hS
  let H := (in1261_seven_graph.induce {v | v ∈ A}).induce ((↑({r} : Finset {v // v ∈ A}) : Set {v // v ∈ A})ᶜ)
  let blockPartner : {x : {v // v ∈ A} // x ∈ (↑({r} : Finset {v // v ∈ A}) : Set {v // v ∈ A})ᶜ} →
      {x : {v // v ∈ A} // x ∈ (↑({r} : Finset {v // v ∈ A}) : Set {v // v ∈ A})ᶜ} := fun x =>
    ⟨⟨f r.val x.val.val, (h r.val x.val.val r.property x.val.property (by
       intro e; apply x.property; simp only [Finset.coe_singleton, Set.mem_singleton_iff]; exact Subtype.ext e)).1⟩, by
       simp only [Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff]
       intro e
       have he := congrArg Subtype.val e
       exact (h r.val x.val.val r.property x.val.property (by
         intro ee; apply x.property; simp only [Finset.coe_singleton, Set.mem_singleton_iff]; exact Subtype.ext ee)).2.1 he⟩
  apply in1277_block_3_perfect_matching_of_adjacency_involution H blockPartner
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    exact (h r.val x.val.val r.property x.val.property (by
      intro e; apply x.property; simp only [Finset.coe_singleton, Set.mem_singleton_iff]; exact Subtype.ext e)).2.2.1
  · intro x
    exact (h r.val x.val.val r.property x.val.property (by
      intro e; apply x.property; simp only [Finset.coe_singleton, Set.mem_singleton_iff]; exact Subtype.ext e)).2.2.2

private def in1277_block_3_table (r x : Fin 28) : Fin 28 :=
  if r = 21 ∧ x = 22 then 23 else if r = 21 ∧ x = 23 then 22 else
  if r = 21 ∧ x = 24 then 25 else if r = 21 ∧ x = 25 then 24 else
  if r = 21 ∧ x = 26 then 27 else if r = 21 ∧ x = 27 then 26 else
  if r = 22 ∧ x = 21 then 23 else if r = 22 ∧ x = 23 then 21 else
  if r = 22 ∧ x = 24 then 25 else if r = 22 ∧ x = 25 then 24 else
  if r = 22 ∧ x = 26 then 27 else if r = 22 ∧ x = 27 then 26 else
  if r = 23 ∧ x = 21 then 22 else if r = 23 ∧ x = 22 then 21 else
  if r = 23 ∧ x = 24 then 25 else if r = 23 ∧ x = 25 then 24 else
  if r = 23 ∧ x = 26 then 27 else if r = 23 ∧ x = 27 then 26 else
  if r = 24 ∧ x = 21 then 22 else if r = 24 ∧ x = 22 then 21 else
  if r = 24 ∧ x = 23 then 25 else if r = 24 ∧ x = 25 then 23 else
  if r = 24 ∧ x = 26 then 27 else if r = 24 ∧ x = 27 then 26 else
  if r = 25 ∧ x = 21 then 22 else if r = 25 ∧ x = 22 then 21 else
  if r = 25 ∧ x = 23 then 24 else if r = 25 ∧ x = 24 then 23 else
  if r = 25 ∧ x = 26 then 27 else if r = 25 ∧ x = 27 then 26 else
  if r = 26 ∧ x = 21 then 22 else if r = 26 ∧ x = 22 then 21 else
  if r = 26 ∧ x = 23 then 24 else if r = 26 ∧ x = 24 then 23 else
  if r = 26 ∧ x = 25 then 27 else if r = 26 ∧ x = 27 then 25 else
  if r = 27 ∧ x = 21 then 22 else if r = 27 ∧ x = 22 then 21 else
  if r = 27 ∧ x = 23 then 24 else if r = 27 ∧ x = 24 then 23 else
  if r = 27 ∧ x = 25 then 26 else if r = 27 ∧ x = 26 then 25 else
  x

private theorem in1277_block_3_table_valid : ∀ r x : Fin 28, r ∈ ({21,22,23,24,25,26,27} : Finset (Fin 28)) → x ∈ ({21,22,23,24,25,26,27} : Finset (Fin 28)) → x ≠ r → in1277_block_3_table r x ∈ ({21,22,23,24,25,26,27} : Finset (Fin 28)) ∧ in1277_block_3_table r x ≠ r ∧ in1277_block_3_table r (in1277_block_3_table r x) = x ∧ in1261_seven_graph.Adj x (in1277_block_3_table r x) := by
  decide

theorem in1277_seven_block_3_factorcritical : is_k_factor_critical (in1261_seven_graph.induce {v | v ∈ ({21,22,23,24,25,26,27} : Finset (Fin 28))}) 1 := by
  exact in1277_block_3_factor_block_from_table _ in1277_block_3_table in1277_block_3_table_valid
