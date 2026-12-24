import AFTD.Prelude

/-!
# odd_regular_subgraph_card_verts_ne_of_odd_card

Topic: graphs   Node: a1dbc75fc4f0

Provenance: helper lemma. folklore

In any finite simple graph G on a vertex type V of odd cardinality, and for any odd integer k, every k-regular subgraph H of G has strictly fewer vertices than V.
-/

open scoped Classical in
/-- Parity obstruction: in any graph on an odd number of vertices, every k-regular subgraph for odd k has strictly fewer vertices than the whole graph. -/
theorem odd_regular_subgraph_card_verts_ne_of_odd_card
    {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hk : Odd k) (hn : Odd (Fintype.card V))
    (H : G.Subgraph) (hreg : H.coe.IsRegularOfDegree k) :
    Fintype.card H.verts ≠ Fintype.card V := by
  intro heq
  have degree_congr_inst : ∀ (v : H.verts)
      (d1 d2 : Fintype ↑(H.coe.neighborSet v)),
      @SimpleGraph.degree H.verts H.coe v d1 =
        @SimpleGraph.degree H.verts H.coe v d2 := by
    intro v d1 d2
    calc
      @SimpleGraph.degree H.verts H.coe v d1
          = @Fintype.card ↑(H.coe.neighborSet v) d1 :=
            (@SimpleGraph.card_neighborSet_eq_degree H.verts H.coe v d1).symm
      _ = @Fintype.card ↑(H.coe.neighborSet v) d2 :=
            @Fintype.card_congr _ _ d1 d2 (Equiv.refl _)
      _ = @SimpleGraph.degree H.verts H.coe v d2 :=
            @SimpleGraph.card_neighborSet_eq_degree H.verts H.coe v d2
  have hdeg_k : ∀ (v : H.verts) (inst : Fintype ↑(H.coe.neighborSet v)),
      @SimpleGraph.degree H.verts H.coe v inst = k := by
    intro v inst
    calc
      @SimpleGraph.degree H.verts H.coe v inst
          = @SimpleGraph.degree H.verts H.coe v
              (SimpleGraph.Subgraph.coeFiniteAt (G' := H) v) :=
            degree_congr_inst v inst _
      _ = k := hreg v
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges H.coe
  have hsum' : ∑ v : H.verts, @SimpleGraph.degree H.verts H.coe v
      (Subtype.fintype (Membership.mem (H.coe.neighborSet v))) =
      Fintype.card H.verts * k := by
    simp [hdeg_k]
  have hprod : Fintype.card H.verts * k = 2 * H.coe.edgeFinset.card := by
    rw [← hsum']
    exact hsum
  have heven_prod : Even (Fintype.card H.verts * k) := by
    refine ⟨H.coe.edgeFinset.card, ?_⟩
    simpa [two_mul] using hprod
  rw [Nat.even_mul] at heven_prod
  have hevenH : Even (Fintype.card H.verts) := by
    rcases heven_prod with h | h
    · exact h
    · exact absurd h (Nat.not_even_iff_odd.mpr hk)
  have hevenV : Even (Fintype.card V) := by
    rw [← heq]
    exact hevenH
  exact (Nat.not_even_iff_odd.mpr hn) hevenV
