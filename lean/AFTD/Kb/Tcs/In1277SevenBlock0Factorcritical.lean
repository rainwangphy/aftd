import AFTD.Prelude
import AFTD.Kb.Tcs.In1261SevenGraph
import AFTD.Kb.Tcs.IsKFactorCritical
import AFTD.Kb.Tcs.In1261SevenForbiddenOrdered
import AFTD.Kb.Tcs.G

/-!
# in1277_seven_block_0_factorcritical

Topic: graphs   Node: 00a7c385c8a3

Provenance: helper lemma. OP-1957 seven-block control, experiment 43349

The displayed seven-vertex block 0 in the explicit control graph is 1-factor-critical.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.all false
local instance  aftdLocal_ce2a2ba91d51f219_0 : DecidableRel in1261_seven_graph.Adj := by
  unfold in1261_seven_graph in1261_seven_forbidden_ordered
  infer_instance

private theorem in1277_perfect_matching_of_adjacency_involution {V : Type*} (G : SimpleGraph V) (f : V → V)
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

private theorem in1277_factor_block_from_table (A : Finset (Fin 28)) (f : Fin 28 → Fin 28 → Fin 28)
 (h : ∀ r x, r ∈ A → x ∈ A → x ≠ r →
   f r x ∈ A ∧ f r x ≠ r ∧ f r (f r x) = x ∧ in1261_seven_graph.Adj x (f r x)) :
 is_k_factor_critical (in1261_seven_graph.induce {v | v ∈ A}) 1 := by
  classical
  intro S hS
  obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hS
  let H := (in1261_seven_graph.induce {v | v ∈ A}).induce ((↑({r} : Finset {v // v ∈ A}) : Set {v // v ∈ A})ᶜ)
  let g : {x : {v // v ∈ A} // x ∈ (↑({r} : Finset {v // v ∈ A}) : Set {v // v ∈ A})ᶜ} →
      {x : {v // v ∈ A} // x ∈ (↑({r} : Finset {v // v ∈ A}) : Set {v // v ∈ A})ᶜ} := fun x =>
    ⟨⟨f r.val x.val.val, (h r.val x.val.val r.property x.val.property (by
       intro e; apply x.property; simp only [Finset.coe_singleton, Set.mem_singleton_iff]; exact Subtype.ext e)).1⟩, by
       simp only [Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff]
       intro e
       have he := congrArg Subtype.val e
       exact (h r.val x.val.val r.property x.val.property (by
         intro ee; apply x.property; simp only [Finset.coe_singleton, Set.mem_singleton_iff]; exact Subtype.ext ee)).2.1 he⟩
  apply in1277_perfect_matching_of_adjacency_involution H g
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    exact (h r.val x.val.val r.property x.val.property (by
      intro e; apply x.property; simp only [Finset.coe_singleton, Set.mem_singleton_iff]; exact Subtype.ext e)).2.2.1
  · intro x
    exact (h r.val x.val.val r.property x.val.property (by
      intro e; apply x.property; simp only [Finset.coe_singleton, Set.mem_singleton_iff]; exact Subtype.ext e)).2.2.2

private def table0 (r x : Fin 28) : Fin 28 :=
  if r = 0 ∧ x = 1 then 2 else if r = 0 ∧ x = 2 then 1 else
  if r = 0 ∧ x = 3 then 4 else if r = 0 ∧ x = 4 then 3 else
  if r = 0 ∧ x = 5 then 6 else if r = 0 ∧ x = 6 then 5 else
  if r = 1 ∧ x = 0 then 4 else if r = 1 ∧ x = 4 then 0 else
  if r = 1 ∧ x = 2 then 3 else if r = 1 ∧ x = 3 then 2 else
  if r = 1 ∧ x = 5 then 6 else if r = 1 ∧ x = 6 then 5 else
  if r = 2 ∧ x = 0 then 4 else if r = 2 ∧ x = 4 then 0 else
  if r = 2 ∧ x = 1 then 3 else if r = 2 ∧ x = 3 then 1 else
  if r = 2 ∧ x = 5 then 6 else if r = 2 ∧ x = 6 then 5 else
  if r = 3 ∧ x = 0 then 4 else if r = 3 ∧ x = 4 then 0 else
  if r = 3 ∧ x = 1 then 2 else if r = 3 ∧ x = 2 then 1 else
  if r = 3 ∧ x = 5 then 6 else if r = 3 ∧ x = 6 then 5 else
  if r = 4 ∧ x = 0 then 5 else if r = 4 ∧ x = 5 then 0 else
  if r = 4 ∧ x = 1 then 2 else if r = 4 ∧ x = 2 then 1 else
  if r = 4 ∧ x = 3 then 6 else if r = 4 ∧ x = 6 then 3 else
  if r = 5 ∧ x = 0 then 4 else if r = 5 ∧ x = 4 then 0 else
  if r = 5 ∧ x = 1 then 2 else if r = 5 ∧ x = 2 then 1 else
  if r = 5 ∧ x = 3 then 6 else if r = 5 ∧ x = 6 then 3 else
  if r = 6 ∧ x = 0 then 4 else if r = 6 ∧ x = 4 then 0 else
  if r = 6 ∧ x = 1 then 2 else if r = 6 ∧ x = 2 then 1 else
  if r = 6 ∧ x = 3 then 5 else if r = 6 ∧ x = 5 then 3 else
  x

private theorem table0_valid : ∀ r x : Fin 28, r ∈ ({0,1,2,3,4,5,6} : Finset (Fin 28)) → x ∈ ({0,1,2,3,4,5,6} : Finset (Fin 28)) → x ≠ r → table0 r x ∈ ({0,1,2,3,4,5,6} : Finset (Fin 28)) ∧ table0 r x ≠ r ∧ table0 r (table0 r x) = x ∧ in1261_seven_graph.Adj x (table0 r x) := by
  decide

theorem in1277_seven_block_0_factorcritical : is_k_factor_critical (in1261_seven_graph.induce {v | v ∈ ({0,1,2,3,4,5,6} : Finset (Fin 28))}) 1 := by
  exact in1277_factor_block_from_table _ table0 table0_valid
