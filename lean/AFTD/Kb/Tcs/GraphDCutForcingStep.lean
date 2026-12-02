import AFTD.Prelude
import AFTD.Kb.Tcs.GraphIsDImmune

/-!
# graph_d_cut_forcing_step

Topic: graphs   Node: eb6ea1e3d083

Provenance: helper lemma. OP-2092, Question 1 in https://arxiv.org/html/2611.26556v1. Campaign IN-1384. For prior propagation rules see https://doi.org/10.4230/LIPIcs.IPEC.2019.19, Observation 2 and Reduction Rule 3. The closed-neighborhood version also accounts for adjacent centers. The unrestricted d=1 density bound is known from https://doi.org/10.1002/jgt.20576.

One bounded-cut forcing step on a finite simple graph changes all vertices of label a to the distinct label b, leaving other labels fixed. It requires either a vertex of label a with at least d+1 neighbors of label b, or vertices of labels a and b whose closed neighborhoods have at least 2d+1 vertices in common.
-/

def graph_d_cut_forcing_step {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (f g : V → V) : Prop := open scoped Classical in
  ∃ a b, a ≠ b ∧ g = (fun u => if f u = a then b else f u) ∧
    ((∃ x, f x = a ∧ d+1 ≤ ((G.neighborFinset x).filter (fun y => f y = b)).card) ∨
      ∃ x y, f x = a ∧ f y = b ∧ 2*d+1 ≤ (insert x (G.neighborFinset x) ∩ insert y (G.neighborFinset y)).card)
