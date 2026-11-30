import AFTD.Prelude

/-!
# min_cut_capacity

Topic: distributed   Node: 1992f677342b

Provenance: formalization of a published result. Source: arXiv:2611.37489 Section 5

For a finite vertex type V with decidable equality, a static simple graph G on V, T : ℕ, and vertices s, v : V, min_cut_capacity G T s v is the infimum in ℕ of the cardinalities of temporal cuts: the minimum c : ℕ such that there exists U ⊆ V × Fin (T + 1) with (s, 0) in U, (v, Fin.last T) not in U, U closed under forward time steps (u, t.castSucc) ∈ U → (u, t.succ) ∈ U for all u : V and t : Fin T, and c equal to the number of edges ((u, w), t) in (V × V) × Fin T with G.Adj u w, (u, t.castSucc) in U, and (w, t.succ) not in U.
-/

open Classical in
/-- The min-cut capacity C_T(s, v) from (s, 0) to (v, T) in the time-expanded network G^[T]. -/
noncomputable def min_cut_capacity {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (T : ℕ)
    (s v : V) : ℕ := sInf { c : ℕ | ∃ (U : Set (V × Fin (T + 1))),
    (s, 0) ∈ U ∧ (v, Fin.last T) ∉ U ∧
    (∀ (u : V) (t : Fin T), (u, t.castSucc) ∈ U → (u, t.succ) ∈ U) ∧
    c = (Finset.filter (fun p : (V × V) × Fin T => G.Adj p.1.1 p.1.2 ∧ (p.1.1, p.2.castSucc) ∈ U ∧ (p.1.2, p.2.succ) ∉ U) Finset.univ).card }
