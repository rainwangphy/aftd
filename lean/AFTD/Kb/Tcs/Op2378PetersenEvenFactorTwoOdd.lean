import AFTD.Prelude
import AFTD.Kb.Tcs.Op2378PetersenGraph
import AFTD.Kb.Tcs.Op2378PetersenGraphBasic
import AFTD.Kb.Tcs.IsEvenFactor
import AFTD.Kb.Tcs.Op2378PetersenEdges
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# op_2378_petersen_even_factor_two_odd

Topic: graphs   Node: 39d503f82b60

Provenance: helper lemma. step towards op_2378_partial_r_two

There is an even factor of the witness graph with exactly two odd components.
-/

def in1203w_edges : Finset (Sym2 (Fin 10)) :=
  {s(0,1), s(1,2), s(2,3), s(3,4), s(0,4), s(5,7), s(7,9), s(6,9), s(6,8), s(5,8)}

def in1203w_H : SimpleGraph (Fin 10) :=
  SimpleGraph.fromEdgeSet (↑in1203w_edges : Set (Sym2 (Fin 10)))

theorem in1203w_adj (x y : Fin 10) : in1203w_H.Adj x y ↔ s(x, y) ∈ in1203w_edges ∧ x ≠ y := by
  simp only [in1203w_H, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]

theorem in1203w_closed {V : Type*} {H : SimpleGraph V} (S : Set V)
    (hS : ∀ u v, H.Adj u v → u ∈ S → v ∈ S) {u v : V} (h : H.Reachable u v) (hu : u ∈ S) :
    v ∈ S := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hu
  | cons ha _ ih => exact ih (hS _ _ ha hu)

/-- The 8-cycle 0-1-2-7-5-8-3-4 together with the isolated vertices 6 and 9 is an even factor of the Petersen witness graph with exactly two odd components. -/
theorem op_2378_petersen_even_factor_two_odd :
    ∃ H : SimpleGraph (Fin 10), is_even_factor op_2378_petersen_graph H ∧ H.oddComponents.ncard = 2 := by
  refine ⟨in1203w_H, ⟨?_, ?_⟩, ?_⟩
  · intro x y h
    rw [in1203w_adj] at h
    simp only [op_2378_petersen_graph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
    revert h
    revert x y
    decide
  · intro v
    have e : in1203w_H.neighborSet v = {w | s(v, w) ∈ in1203w_edges ∧ v ≠ w} := by
      ext w
      simp only [SimpleGraph.mem_neighborSet, in1203w_adj, Set.mem_setOf_eq]
    rw [e, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    simp only [Set.toFinset_ofPred]
    clear e
    revert v
    decide
  · have c0 : ∀ u v, in1203w_H.Adj u v → u ∈ {x : Fin 10 | x.val < 5} → v ∈ {x : Fin 10 | x.val < 5} := by
      intro u v h
      rw [in1203w_adj] at h
      simp only [Set.mem_setOf_eq]
      revert h
      revert u v
      decide
    have c1 : ∀ u v, in1203w_H.Adj u v → u ∈ {x : Fin 10 | 5 ≤ x.val} → v ∈ {x : Fin 10 | 5 ≤ x.val} := by
      intro u v h
      rw [in1203w_adj] at h
      simp only [Set.mem_setOf_eq]
      revert h
      revert u v
      decide
    have r : ∀ a b : Fin 10, s(a, b) ∈ in1203w_edges → a ≠ b → in1203w_H.Reachable a b :=
      fun a b h hne => ((in1203w_adj a b).2 ⟨h, hne⟩).reachable
    have r0 : ∀ v : Fin 10, v.val < 5 → in1203w_H.Reachable 0 v := by
      intro v hv
      fin_cases v <;> simp at hv
      · rfl
      · exact r 0 1 (by decide) (by decide)
      · exact (r 0 1 (by decide) (by decide)).trans (r 1 2 (by decide) (by decide))
      · exact (r 0 4 (by decide) (by decide)).trans (r 4 3 (by decide) (by decide))
      · exact r 0 4 (by decide) (by decide)
    have r5 : ∀ v : Fin 10, 5 ≤ v.val → in1203w_H.Reachable 5 v := by
      intro v hv
      fin_cases v <;> simp at hv
      · rfl
      · exact (r 5 8 (by decide) (by decide)).trans (r 8 6 (by decide) (by decide))
      · exact r 5 7 (by decide) (by decide)
      · exact r 5 8 (by decide) (by decide)
      · exact (r 5 7 (by decide) (by decide)).trans (r 7 9 (by decide) (by decide))
    have s0 : (in1203w_H.connectedComponentMk 0).supp = {x : Fin 10 | x.val < 5} := by
      ext v
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
      constructor
      · intro h
        by_contra hv
        have := in1203w_closed _ c1 h (by simp at hv ⊢; omega)
        simp at this
      · intro hv
        exact (r0 v hv).symm
    have s5 : (in1203w_H.connectedComponentMk 5).supp = {x : Fin 10 | 5 ≤ x.val} := by
      ext v
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
      constructor
      · intro h
        by_contra hv
        have := in1203w_closed _ c0 h (by simp at hv ⊢; omega)
        simp at this
      · intro hv
        exact (r5 v hv).symm
    have n0 : ({x : Fin 10 | x.val < 5} : Set (Fin 10)).ncard = 5 := by
      rw [Set.ncard_eq_toFinset_card']
      decide
    have n5 : ({x : Fin 10 | 5 ≤ x.val} : Set (Fin 10)).ncard = 5 := by
      rw [Set.ncard_eq_toFinset_card']
      decide
    have hne : in1203w_H.connectedComponentMk 0 ≠ in1203w_H.connectedComponentMk 5 := by
      intro h
      have h' := SimpleGraph.ConnectedComponent.exact h
      have := in1203w_closed _ c0 h' (by simp)
      simp at this
    have hset : in1203w_H.oddComponents =
        {in1203w_H.connectedComponentMk 0, in1203w_H.connectedComponentMk 5} := by
      ext c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | h v =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, SimpleGraph.oddComponents,
          Set.mem_setOf_eq]
        constructor
        · intro _
          by_cases hv : v.val < 5
          · exact Or.inl (SimpleGraph.ConnectedComponent.sound (r0 v hv).symm)
          · exact Or.inr (SimpleGraph.ConnectedComponent.sound (r5 v (by omega)).symm)
        · rintro (h | h) <;> rw [h]
          · rw [s0, n0]; decide
          · rw [s5, n5]; decide
    rw [hset, Set.ncard_pair hne]
