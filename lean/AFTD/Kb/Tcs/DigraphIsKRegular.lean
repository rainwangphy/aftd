import AFTD.Prelude

/-!
# digraph_is_k_regular

Topic: graphs   Node: 0baa20b07b2d

Provenance: formalization of a published result. Source: arXiv:2612.43143, Section 1

A directed graph is k-regular if every vertex has both out-degree and in-degree equal to k.
-/

open scoped Classical in
/-- A directed graph is k-regular if every vertex has both out-degree and in-degree equal to k. -/
def digraph_is_k_regular {V : Type} [Fintype V] (D : Digraph V) (k : ℕ) : Prop :=
  (∀ v : V, (Finset.univ.filter (D.Adj v)).card = k) ∧
  (∀ v : V, (Finset.univ.filter (fun u => D.Adj u v)).card = k)
