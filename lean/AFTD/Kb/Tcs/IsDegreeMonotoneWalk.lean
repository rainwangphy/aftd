import AFTD.Prelude

/-!
# is_degree_monotone_walk

Topic: graphs   Node: 060d25167187

Provenance: formalization of a published result. Source: arXiv:2612.16388 Section 1

A walk $p$ in a finite simple graph $G$ is a degree-monotone path if it is a simple path and the sequence of vertex degrees along $p$ is either non-decreasing or non-increasing.
-/

/-- A walk in a finite simple graph is degree-monotone if it is a simple path and vertex degrees along it are non-decreasing or non-increasing. -/
def is_degree_monotone_walk {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (p : G.Walk u v) : Prop := p.IsPath ∧ ((p.support.map (G.degree ·)).Pairwise (· ≤ ·) ∨
              (p.support.map (G.degree ·)).Pairwise (· ≥ ·))
