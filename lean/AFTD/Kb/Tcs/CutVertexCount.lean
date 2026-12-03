import AFTD.Prelude

/-!
# cut_vertex_count

Topic: graphs   Node: ff1bf56fd6de

Provenance: formalization of a published result. Source: Ahmed Alghafri and Audace A. V. Dossou-Olory, Graphs with a given number of cut vertices and the fewest connected induced subgraphs, §§1.2–1.3, Conjecture 1, https://arxiv.org/html/2612.00029v1.

For any simple graph G on a type V with Fintype V, this natural number is the cardinality of the finset of vertices v for which the induced simple graph on the complement of the singleton {v} fails Mathlib's Connected predicate. On the connected graphs of order at least three in the conjecture these are precisely the cut vertices.
-/

noncomputable def cut_vertex_count {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v : V => ¬ (G.induce ({v}ᶜ : Set V)).Connected)).card
