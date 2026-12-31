import AFTD.Prelude

/-!
# digraph_successive_windows

Topic: graphs   Node: 666b3b65de0a

Provenance: formalization of a published result. Source: arXiv:2612.47691

Three sets of vertices W1, W2, W3 are successive windows occurring in order along a path P if each set consists of vertices on P, and along P all vertices of W1 precede all vertices of W2, which in turn precede all vertices of W3.
-/

/-- Three successive windows of vertices along a path P occur in order if every vertex in W1 precedes every vertex in W2, and every vertex in W2 precedes every vertex in W3. -/
def digraph_successive_windows {α : Type*} [DecidableEq α] (P : List α) (W1 W2 W3 : Set α) : Prop :=
  (∀ u ∈ W1, u ∈ P) ∧ (∀ v ∈ W2, v ∈ P) ∧ (∀ w ∈ W3, w ∈ P) ∧
  (∀ u ∈ W1, ∀ v ∈ W2, P.idxOf u < P.idxOf v) ∧
  (∀ v ∈ W2, ∀ w ∈ W3, P.idxOf v < P.idxOf w)
