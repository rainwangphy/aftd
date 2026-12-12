import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphNonbacktrackingSubsetHittingTime

/-!
# simple_graph_vertex_nonbacktracking_hitting_matrix

Topic: graphs   Node: a755881a68b5

Provenance: formalization of a published result. Source: arXiv:2612.12817 Section 2.1 (the matrix M_V^nb) with Eq. (3.6). The paper defines M_V^nb(u,v) as the expected first hitting time of v for the walk started at u whose first step is uniform among the neighbours of u; the Lean takes the paper's own first-step identity (3.6) as the definition, with the dart hitting times given by the linear system of simple_graph_nonbacktracking_subset_hitting_time.

The matrix of nonbacktracking first hitting times between vertices, given by the first-step formula. With V : Type* implicit and [Fintype V], it takes, in this order, a simple graph G on V with [DecidableRel G.Adj] and two vertices u v : V, and returns the real number that is 0 if u = v, and otherwise 1 + (1 / (G.degree u : ℝ)) * ∑ e : G.Dart, (if e.fst = u then simple_graph_nonbacktracking_subset_hitting_time G {d : G.Dart | d.snd = v} e else 0). In words: one first step, to a uniformly chosen neighbour of u, and then the expected time for the directed-edge nonbacktracking chain started at that dart out of u to enter the set of darts pointing into v (the knowledge-base definition simple_graph_nonbacktracking_subset_hitting_time, with the target set first and the starting dart second).
-/

noncomputable def simple_graph_vertex_nonbacktracking_hitting_matrix {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℝ := open Classical in if u = v then 0 else 1 + (1 / (G.degree u : ℝ)) * ∑ e : G.Dart, if e.fst = u then simple_graph_nonbacktracking_subset_hitting_time G {d : G.Dart | d.snd = v} e else 0
