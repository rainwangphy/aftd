import AFTD.Prelude
import AFTD.Kb.Tcs.EdgeExpansion
import AFTD.Kb.Tcs.EdgeBoundary

/-!
# edge_expansion_regular_le_degree

Topic: graphs   Node: ed5ea239b575

Provenance: helper lemma. folklore

For any finite simple graph G on vertex type V with decidable adjacency that is regular of degree d, if Fintype.card V > 1, then the edge expansion edgeExpansion G is at most d.
-/

private lemma edge_expansion_regular_le_degree_eb_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    edgeBoundary G {v} = G.incidenceFinset v := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [edgeBoundary, Finset.mem_filter, Finset.mem_singleton,
      SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, Set.mem_ofPred_eq,
      Sym2.mem_iff, Sym2.eq_iff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨he, w, rfl, hw, h⟩
      refine ⟨he, ?_⟩
      rcases h.2 with ⟨rfl, -⟩ | ⟨-, rfl⟩ <;> simp
    · rintro ⟨he, h⟩
      rcases h with rfl | rfl
      · exact ⟨he, v, rfl, b, by simp [Ne.symm (G.ne_of_adj he)], Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨he, v, rfl, a, by simp [G.ne_of_adj he], Or.inr ⟨rfl, rfl⟩⟩

/-- The edge expansion of a d-regular graph on at least 2 vertices is at most d. -/
lemma edge_expansion_regular_le_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hG_reg : G.IsRegularOfDegree d)
    (hV : 1 < Fintype.card V) :
    edgeExpansion G ≤ (d : ℝ) := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hne
  have hbdd : BddBelow {r : ℝ | ∃ S : Finset V,
      0 < S.card ∧ 2 * S.card ≤ Fintype.card V ∧
        r = ((edgeBoundary G S).card : ℝ) / (S.card : ℝ)} := by
    refine ⟨0, ?_⟩
    rintro r ⟨S, hS, -, rfl⟩
    positivity
  have hmem : ((edgeBoundary G {v}).card : ℝ) / (({v} : Finset V).card : ℝ) ∈
      {r : ℝ | ∃ S : Finset V,
        0 < S.card ∧ 2 * S.card ≤ Fintype.card V ∧
          r = ((edgeBoundary G S).card : ℝ) / (S.card : ℝ)} := by
    refine ⟨{v}, by simp, ?_, rfl⟩
    simp
    omega
  have hle : edgeExpansion G ≤ ((edgeBoundary G {v}).card : ℝ) / (({v} : Finset V).card : ℝ) := by
    rw [edgeExpansion]
    exact csInf_le hbdd hmem
  have hcard : (edgeBoundary G {v}).card = d := by
    rw [edge_expansion_regular_le_degree_eb_singleton G v]
    rw [SimpleGraph.card_incidenceFinset_eq_degree]
    exact hG_reg v
  have hsing : (({v} : Finset V).card : ℝ) = 1 := by simp
  rw [hcard, hsing] at hle
  simpa using hle
