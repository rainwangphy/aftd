import AFTD.Prelude
import AFTD.Kb.Tcs.GraphVol
import AFTD.Kb.Tcs.GraphCut

/-!
# set_conductance

Topic: graphs   Node: 5b32cfb209dd

Provenance: formalization of a published result. Source: arXiv:2612.13221, Section 1

For a finite simple graph G on a finite vertex type V with decidable equality and decidable adjacency, the conductance of a finset S of vertices is the rational ratio graph_cut G S / min(graph_vol G S, graph_vol G Sᶜ).
-/

open Finset in
/-- The conductance of a vertex subset S in a finite graph G. -/
def set_conductance {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℚ := (graph_cut G S : ℚ) / ((min (graph_vol G S) (graph_vol G Sᶜ) : ℕ) : ℚ)
