import AFTD.Prelude
import AFTD.Kb.Tcs.In1261SevenGraph
import AFTD.Kb.Tcs.IsKFactorCritical
import AFTD.Kb.Tcs.In1261SevenForbiddenOrdered

/-!
# in1277_seven_block_2_factorcritical

Topic: graphs   Node: 1e3425492878

Provenance: helper lemma. OP-1957 seven-block control, experiment 43349

The displayed seven-vertex block 2 in the explicit control graph is 1-factor-critical.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.all false
local instance  aftdLocal_3aaf1a4244be2b93_0 : DecidableRel in1261_seven_graph.Adj := by
  unfold in1261_seven_graph in1261_seven_forbidden_ordered
  infer_instance

private theorem in1277_block_2_perfect_matching_of_adjacency_involution {V : Type*} (G : SimpleGraph V) (f : V → V)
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

private theorem in1277_block_2_factor_block_from_table (A : Finset (Fin 28)) (f : Fin 28 → Fin 28 → Fin 28)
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
  apply in1277_block_2_perfect_matching_of_adjacency_involution H blockPartner
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    exact (h r.val x.val.val r.property x.val.property (by
      intro e; apply x.property; simp only [Finset.coe_singleton, Set.mem_singleton_iff]; exact Subtype.ext e)).2.2.1
  · intro x
    exact (h r.val x.val.val r.property x.val.property (by
      intro e; apply x.property; simp only [Finset.coe_singleton, Set.mem_singleton_iff]; exact Subtype.ext e)).2.2.2

private def in1277_block_2_table (r x : Fin 28) : Fin 28 :=
  if r = 14 ∧ x = 15 then 16 else if r = 14 ∧ x = 16 then 15 else
  if r = 14 ∧ x = 17 then 18 else if r = 14 ∧ x = 18 then 17 else
  if r = 14 ∧ x = 19 then 20 else if r = 14 ∧ x = 20 then 19 else
  if r = 15 ∧ x = 14 then 16 else if r = 15 ∧ x = 16 then 14 else
  if r = 15 ∧ x = 17 then 18 else if r = 15 ∧ x = 18 then 17 else
  if r = 15 ∧ x = 19 then 20 else if r = 15 ∧ x = 20 then 19 else
  if r = 16 ∧ x = 14 then 15 else if r = 16 ∧ x = 15 then 14 else
  if r = 16 ∧ x = 17 then 18 else if r = 16 ∧ x = 18 then 17 else
  if r = 16 ∧ x = 19 then 20 else if r = 16 ∧ x = 20 then 19 else
  if r = 17 ∧ x = 14 then 18 else if r = 17 ∧ x = 18 then 14 else
  if r = 17 ∧ x = 15 then 16 else if r = 17 ∧ x = 16 then 15 else
  if r = 17 ∧ x = 19 then 20 else if r = 17 ∧ x = 20 then 19 else
  if r = 18 ∧ x = 14 then 17 else if r = 18 ∧ x = 17 then 14 else
  if r = 18 ∧ x = 15 then 16 else if r = 18 ∧ x = 16 then 15 else
  if r = 18 ∧ x = 19 then 20 else if r = 18 ∧ x = 20 then 19 else
  if r = 19 ∧ x = 14 then 20 else if r = 19 ∧ x = 20 then 14 else
  if r = 19 ∧ x = 15 then 16 else if r = 19 ∧ x = 16 then 15 else
  if r = 19 ∧ x = 17 then 18 else if r = 19 ∧ x = 18 then 17 else
  if r = 20 ∧ x = 14 then 19 else if r = 20 ∧ x = 19 then 14 else
  if r = 20 ∧ x = 15 then 16 else if r = 20 ∧ x = 16 then 15 else
  if r = 20 ∧ x = 17 then 18 else if r = 20 ∧ x = 18 then 17 else
  x

private theorem in1277_block_2_table_valid : ∀ r x : Fin 28, r ∈ ({14,15,16,17,18,19,20} : Finset (Fin 28)) → x ∈ ({14,15,16,17,18,19,20} : Finset (Fin 28)) → x ≠ r → in1277_block_2_table r x ∈ ({14,15,16,17,18,19,20} : Finset (Fin 28)) ∧ in1277_block_2_table r x ≠ r ∧ in1277_block_2_table r (in1277_block_2_table r x) = x ∧ in1261_seven_graph.Adj x (in1277_block_2_table r x) := by
  decide

theorem in1277_seven_block_2_factorcritical : is_k_factor_critical (in1261_seven_graph.induce {v | v ∈ ({14,15,16,17,18,19,20} : Finset (Fin 28))}) 1 := by
  exact in1277_block_2_factor_block_from_table _ in1277_block_2_table in1277_block_2_table_valid
