import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneMinDegreeGeThree
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.GraphIsDImmune

/-!
# two_immune_edge_high_degree_endpoint

Topic: graphs   Node: b69f61160faf

Provenance: helper lemma. step towards op_2092_two_immune_min_edges

In a 2-immune simple graph, for every edge uv at least one of deg u, deg v is at least 4.
-/

open scoped Classical in
/-- In a 2-immune graph no edge joins two vertices of degree 3; equivalently every edge has an endpoint of degree at least 4. -/
theorem two_immune_edge_high_degree_endpoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : graph_is_d_immune G 2) {u v : V} (huv : G.Adj u v) :
    4 ≤ G.degree u ∨ 4 ≤ G.degree v := by
  classical
  by_contra! low
  have d := two_immune_min_degree_ge_three G hG
  have h2 : 2 ≤ Fintype.card V := by
    have := Finset.card_le_univ ({u,v} : Finset V); simpa [huv.ne] using this
  have h4 := G.degree_lt_card_verts u
  have h3 := d h2 u
  apply hG
  refine ⟨{u,v}, ImmuneShore2092.small_side G (by simp) (by simp [huv.ne]; omega) ?_ ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · have hpos := Finset.card_pos.mpr (show (G.neighborFinset x ∩ {x,v}).Nonempty from ⟨v, by simp [huv]⟩)
      omega
    · have := Finset.mem_singleton.mp h
      subst x
      have hpos := Finset.card_pos.mpr (show (G.neighborFinset v ∩ {u,v}).Nonempty from ⟨u, by simp [huv.symm]⟩)
      omega
  · intro w _
    exact (Finset.card_le_card Finset.inter_subset_right).trans (show ({u,v}:Finset V).card ≤ 2 by simp [huv.ne])
