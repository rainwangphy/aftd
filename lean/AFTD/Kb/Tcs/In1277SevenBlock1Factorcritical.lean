import AFTD.Prelude
import AFTD.Kb.Tcs.In1261SevenGraph
import AFTD.Kb.Tcs.IsKFactorCritical
import AFTD.Kb.Tcs.In1261SevenForbiddenOrdered

/-!
# in1277_seven_block_1_factorcritical

Topic: graphs   Node: 824ff3d6e05f

Provenance: helper lemma. OP-1957 seven-block control, experiment 43349

The displayed seven-vertex block 1 in the explicit control graph is 1-factor-critical.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.all false
local instance  aftdLocal_ee8c8ba2eaeba4dc_0 : DecidableRel in1261_seven_graph.Adj := by
  unfold in1261_seven_graph in1261_seven_forbidden_ordered
  infer_instance

private theorem in1277_block_1_perfect_matching_of_adjacency_involution {V : Type*} (G : SimpleGraph V) (f : V → V)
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

private theorem in1277_block_1_factor_block_from_table (A : Finset (Fin 28)) (f : Fin 28 → Fin 28 → Fin 28)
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
  apply in1277_block_1_perfect_matching_of_adjacency_involution H blockPartner
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    exact (h r.val x.val.val r.property x.val.property (by
      intro e; apply x.property; simp only [Finset.coe_singleton, Set.mem_singleton_iff]; exact Subtype.ext e)).2.2.1
  · intro x
    exact (h r.val x.val.val r.property x.val.property (by
      intro e; apply x.property; simp only [Finset.coe_singleton, Set.mem_singleton_iff]; exact Subtype.ext e)).2.2.2

private def in1277_block_1_table (r x : Fin 28) : Fin 28 :=
  if r = 7 ∧ x = 8 then 9 else if r = 7 ∧ x = 9 then 8 else
  if r = 7 ∧ x = 10 then 11 else if r = 7 ∧ x = 11 then 10 else
  if r = 7 ∧ x = 12 then 13 else if r = 7 ∧ x = 13 then 12 else
  if r = 8 ∧ x = 7 then 13 else if r = 8 ∧ x = 13 then 7 else
  if r = 8 ∧ x = 9 then 10 else if r = 8 ∧ x = 10 then 9 else
  if r = 8 ∧ x = 11 then 12 else if r = 8 ∧ x = 12 then 11 else
  if r = 9 ∧ x = 7 then 8 else if r = 9 ∧ x = 8 then 7 else
  if r = 9 ∧ x = 10 then 11 else if r = 9 ∧ x = 11 then 10 else
  if r = 9 ∧ x = 12 then 13 else if r = 9 ∧ x = 13 then 12 else
  if r = 10 ∧ x = 7 then 13 else if r = 10 ∧ x = 13 then 7 else
  if r = 10 ∧ x = 8 then 9 else if r = 10 ∧ x = 9 then 8 else
  if r = 10 ∧ x = 11 then 12 else if r = 10 ∧ x = 12 then 11 else
  if r = 11 ∧ x = 7 then 8 else if r = 11 ∧ x = 8 then 7 else
  if r = 11 ∧ x = 9 then 10 else if r = 11 ∧ x = 10 then 9 else
  if r = 11 ∧ x = 12 then 13 else if r = 11 ∧ x = 13 then 12 else
  if r = 12 ∧ x = 7 then 13 else if r = 12 ∧ x = 13 then 7 else
  if r = 12 ∧ x = 8 then 9 else if r = 12 ∧ x = 9 then 8 else
  if r = 12 ∧ x = 10 then 11 else if r = 12 ∧ x = 11 then 10 else
  if r = 13 ∧ x = 7 then 8 else if r = 13 ∧ x = 8 then 7 else
  if r = 13 ∧ x = 9 then 10 else if r = 13 ∧ x = 10 then 9 else
  if r = 13 ∧ x = 11 then 12 else if r = 13 ∧ x = 12 then 11 else
  x

private theorem in1277_block_1_table_valid : ∀ r x : Fin 28, r ∈ ({7,8,9,10,11,12,13} : Finset (Fin 28)) → x ∈ ({7,8,9,10,11,12,13} : Finset (Fin 28)) → x ≠ r → in1277_block_1_table r x ∈ ({7,8,9,10,11,12,13} : Finset (Fin 28)) ∧ in1277_block_1_table r x ≠ r ∧ in1277_block_1_table r (in1277_block_1_table r x) = x ∧ in1261_seven_graph.Adj x (in1277_block_1_table r x) := by
  decide

theorem in1277_seven_block_1_factorcritical : is_k_factor_critical (in1261_seven_graph.induce {v | v ∈ ({7,8,9,10,11,12,13} : Finset (Fin 28))}) 1 := by
  exact in1277_block_1_factor_block_from_table _ in1277_block_1_table in1277_block_1_table_valid
