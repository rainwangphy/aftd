import AFTD.Prelude

/-!
# graph_k_page_crossing_number

Topic: graphs   Node: 98ae6071d389

Provenance: formalization of a published result. Source: arXiv:2612.44632 Section 1.1

The k-page crossing number ν_k(G) of a simple graph G on n vertices is the infimum of the number of crossings over all k-page book drawings of G, where each drawing is specified by a vertex ordering along the spine (given by a permutation π) and an assignment p of edges to k pages.
-/

/-- The k-page crossing number of a simple graph on Fin n, minimized over all vertex permutations on the spine and edge assignments to k pages. -/
noncomputable def graph_k_page_crossing_number {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  sInf { m : ℕ | ∃ (π : Equiv.Perm (Fin n)) (p : Sym2 (Fin n) → Fin k),
    m = Finset.card (Finset.filter (fun (quad : Fin n × Fin n × Fin n × Fin n) =>
      let (a, b, c, d) := quad
      a < b ∧ b < c ∧ c < d ∧
      G.Adj (π.symm a) (π.symm c) ∧
      G.Adj (π.symm b) (π.symm d) ∧
      p s(π.symm a, π.symm c) = p s(π.symm b, π.symm d))
      Finset.univ) }
