import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneMinDegreeGeThree
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.GraphIsDImmune

/-!
# two_immune_four_vertex_has_at_most_one_cubic_neighbor_of_independent_neighbors

Topic: graphs   Node: c1e6d204fc8a

Provenance: helper lemma. OP-2092, Question 1 of https://arxiv.org/html/2611.26556v1; campaign IN-1384.

In a 2-immune finite graph on at least four vertices, a degree-four vertex whose neighbors form an independent set has at most one neighbor of degree three.
-/

open scoped Classical in
theorem two_immune_four_vertex_has_at_most_one_cubic_neighbor_of_independent_neighbors
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : graph_is_d_immune G 2) (hn : 4 ≤ Fintype.card V) (v : V) (hv : G.degree v = 4)
    (ht : ∀ x y, G.Adj v x → G.Adj v y → ¬G.Adj x y) :
    ((G.neighborFinset v).filter (fun x => G.degree x = 3)).card ≤ 1 := by
  classical
  by_contra! h
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp h
  have hx' := Finset.mem_filter.mp hx
  have hy' := Finset.mem_filter.mp hy
  have xa := (G.mem_neighborFinset _ _).mp hx'.1
  have ya := (G.mem_neighborFinset _ _).mp hy'.1
  have adj : ∀ z ∈ ({x,y}:Finset V), G.Adj v z := by
    intro z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  apply hG
  refine ⟨_,ImmuneShore2092.star G (S := {x,y}) hn (by simp [hxy]) (by simp [hxy,hv]) adj ?_
    (fun w z hw hz => ht w z hw (adj z hz))⟩
  intro z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl <;> omega
