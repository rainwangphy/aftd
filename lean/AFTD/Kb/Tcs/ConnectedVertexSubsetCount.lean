import AFTD.Prelude

/-!
# connected_vertex_subset_count

Topic: graphs   Node: 211638ed76db

Provenance: formalization of a published result. Source: Ahmed Alghafri and Audace A. V. Dossou-Olory, Graphs with a given number of cut vertices and the fewest connected induced subgraphs, §§1.2–1.3, Conjecture 1, https://arxiv.org/html/2612.00029v1.

For a simple graph G on an arbitrary type V equipped with Fintype V, this natural number counts the finsets S of vertices for which the induced simple graph G.induce (S : Set V) is Connected in Mathlib. Connected includes nonemptiness.
-/

noncomputable def connected_vertex_subset_count {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun S : Finset V => (G.induce (S : Set V)).Connected)).card
