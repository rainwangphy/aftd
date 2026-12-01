import AFTD.Prelude
import AFTD.Kb.Tcs.IsDirPath
import AFTD.Kb.Tcs.DirDist

/-!
# is_shortest_dir_path

Topic: algorithms   Node: 0eb66c5d3f95

Provenance: original. Related work: arXiv:2611.02154, Section 2

A directed path p : List V from s to t in a digraph is a shortest directed path if is_dir_path adj p s t holds and its edge count (p.length - 1 : WithTop ℕ) equals the directed shortest-path distance dir_dist adj s t in WithTop ℕ.
-/

/-- Predicate stating that a directed path is a shortest path. -/
def is_shortest_dir_path {V : Type*} (adj : V → V → Prop) (p : List V) (s t : V) : Prop := is_dir_path adj p s t ∧ (p.length - 1 : WithTop ℕ) = dir_dist adj s t
