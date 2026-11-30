import AFTD.Prelude

/-!
# temporal_cut_leaving_arcs

Topic: distributed   Node: c9c13e01b0f1

Provenance: formalization of a published result. Source: arXiv:2611.37489 Section 5

For a finite vertex type V with decidable equality, a simple graph G on V, T : ℕ, and a subset U of V × Fin (T + 1), temporal_cut_leaving_arcs G T U is the Finset of pairs ((u, w), t) in (V × V) × Fin T such that G.Adj u w, (u, t.castSucc) is in U, and (w, t.succ) is not in U.
-/

open Classical in
/-- The set of directed communication arcs leaving temporal cut U in G^[T]. -/
noncomputable def temporal_cut_leaving_arcs {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (T : ℕ)
    (U : Set (V × Fin (T + 1))) : Finset ((V × V) × Fin T) := Finset.filter (fun p : (V × V) × Fin T => G.Adj p.1.1 p.1.2 ∧ (p.1.1, p.2.castSucc) ∈ U ∧ (p.1.2, p.2.succ) ∉ U) Finset.univ
