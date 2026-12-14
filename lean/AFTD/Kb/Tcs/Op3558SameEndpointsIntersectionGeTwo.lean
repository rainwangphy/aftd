import AFTD.Prelude

/-!
# op3558_same_endpoints_intersection_ge_two

Topic: graphs   Node: 011163a2aa3a

Provenance: helper lemma. folklore

In a finite simple graph G, let a and b be distinct vertices. If P and Q are walks from a to b, then their set of common vertices has cardinality at least 2.
-/

/-- Any two walks between the same pair of distinct endpoints share at least 2 vertices. -/
theorem op3558_same_endpoints_intersection_ge_two
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    {a b : V} (hab : a ≠ b)
    (P Q : G.Walk a b) :
    2 ≤ {v : V | v ∈ P.support ∧ v ∈ Q.support}.ncard := by
  have haP : a ∈ P.support := SimpleGraph.Walk.start_mem_support P
  have haQ : a ∈ Q.support := SimpleGraph.Walk.start_mem_support Q
  have hbP : b ∈ P.support := SimpleGraph.Walk.end_mem_support P
  have hbQ : b ∈ Q.support := SimpleGraph.Walk.end_mem_support Q
  have haS : a ∈ {v : V | v ∈ P.support ∧ v ∈ Q.support} := ⟨haP, haQ⟩
  have hbS : b ∈ {v : V | v ∈ P.support ∧ v ∈ Q.support} := ⟨hbP, hbQ⟩
  have hsub : ({a, b} : Set V) ⊆ {v : V | v ∈ P.support ∧ v ∈ Q.support} := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact haS
    · rw [Set.mem_singleton_iff] at hx'
      rw [hx']
      exact hbS
  have hcard2 : ({a, b} : Set V).ncard = 2 := by
    rw [Set.ncard_pair hab]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega
