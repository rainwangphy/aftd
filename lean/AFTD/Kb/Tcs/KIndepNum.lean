import AFTD.Prelude
import AFTD.Kb.Tcs.IsKIndep

/-!
# k_indep_num

Topic: graphs   Node: e8608cfd956b

Provenance: formalization of a published result. Source: arXiv:2612.41282, Section 1

The k-independence number of a finite simple graph G is the maximum cardinality of a k-independent finite vertex subset.
-/

/-- The k-independence number of a finite simple graph is the maximum cardinality of a k-independent vertex subset. -/
noncomputable def k_indep_num {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ := open Classical in (Finset.univ.filter (fun s : Finset V => is_k_indep G k (s : Set V))).sup Finset.card
