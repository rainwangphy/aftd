import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneEdgeCountWithTwoUnitsOfDirectEdgeSurplus
import AFTD.Kb.Tcs.TwoImmuneEdgeBoundFromNumberOfCubicVertices
import AFTD.Kb.Tcs.TwoImmuneEdgeHighDegreeEndpoint
import AFTD.Kb.Tcs.GraphIsDImmune

/-!
# two_immune_sharp_edge_bound_at_most_three_edges_between_noncubic_vertices

Topic: graphs   Node: e960b39fba54

Provenance: original. Related work: OP-2092, arXiv:2611.26556, Section 5, Question 1. This is a partial result in the incidence reduction.

If a finite 2-immune simple graph has n ≥ 5 vertices and m edges, and at most three edges have two noncubic endpoints, then 7m ≥ 15(n−1).
-/

open scoped Classical in
theorem two_immune_sharp_edge_bound_at_most_three_edges_between_noncubic_vertices
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (imm : graph_is_d_immune G 2) (hn : 5 ≤ Fintype.card V)
    (few : (G.between {v | G.degree v ≠ 3} {v | G.degree v ≠ 3}).edgeFinset.card ≤ 3) :
    15*(Fintype.card V-1) ≤ 7*G.edgeFinset.card := by
  classical
  let P := Finset.univ.filter (fun i : V => G.degree i=3)
  let K := G.between ((Pᶜ : Finset V) : Set V) ((Pᶜ : Finset V) : Set V)
  letI : DecidableRel K.Adj := fun x y => Classical.propDecidable (K.Adj x y)
  have eq : (↑(Pᶜ : Finset V) : Set V) = {v | G.degree v ≠ 3} := by ext i; simp [P]
  have edges : K.edgeFinset=(G.between {v | G.degree v ≠ 3} {v | G.degree v ≠ 3}).edgeFinset := by
    ext e; simp only [SimpleGraph.mem_edgeFinset]; dsimp only [K]; rw [eq]
  have cub (i : V) (ip : i ∈ P) := (Finset.mem_filter.mp ip).2
  have low (i : V) (ip : i ∈ P) : G.neighborFinset i ⊆ Pᶜ := by
    intro j jn; apply Finset.mem_compl.mpr; intro jp
    have h := two_immune_edge_high_degree_endpoint G imm ((G.mem_neighborFinset _ _).mp jn)
    have x := cub i ip; have y := cub j jp; omega
  have cnt := (ImmuneMixed2092.direct_count G P low cub imm).2
  change 3*P.card+K.edgeFinset.card=G.edgeFinset.card at cnt
  have bound := two_immune_edge_count_with_two_units_of_direct_edge_surplus G imm hn
  rw [← edges] at bound few
  change 5*(Fintype.card V-1)+2*P.card+min 2 K.edgeFinset.card ≤ 3*G.edgeFinset.card at bound
  omega
