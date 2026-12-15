import AFTD.Prelude

/-!
# bonsai_component_total

Topic: combinatorics   Node: cd1abf95f8d2

Provenance: formalization of a published result. Source: Adrián Lillo and Mercedes Rosas, Record partitions determine rooted forests, arXiv:2612.18870, Conjecture 6.9 and Section 6. Cutting at records assigns each vertex to the maximum label on its root path.

For a simple graph T on Fin n, a designated vertex r and natural m, sum over all permutations L of Fin n the number of vertices u for which exactly m vertices v satisfy both of these conditions. The distance from r to u plus the distance from u to v equals the distance from r to v, and for every w with dist(r,w)+dist(w,v)=dist(r,v), the label L(w) is at most L(u). For a tree and positive m this counts bonsai components of size m over all labelings.
-/

noncomputable def bonsai_component_total {n : ℕ} (T : SimpleGraph (Fin n))
    (r : Fin n) (m : ℕ) : ℕ := by
  classical
  exact ∑ L : Equiv.Perm (Fin n), (Finset.univ.filter (fun u : Fin n =>
    (Finset.univ.filter (fun v : Fin n =>
      T.dist r u + T.dist u v = T.dist r v ∧
        ∀ w, T.dist r w + T.dist w v = T.dist r v → L w ≤ L u)).card = m)).card
