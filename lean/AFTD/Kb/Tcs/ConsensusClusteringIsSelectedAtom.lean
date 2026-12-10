import AFTD.Prelude

/-!
# consensus_clustering_is_selected_atom

Topic: approximation   Node: 78af6b90d05d

Provenance: formalization of a published result. Source: arXiv:2612.11343 Section 3.1

For types V and L with [Fintype V], [DecidableEq V], and [DecidableEq L], a natural number k, an ensemble of partitions P : Fin k → V → L, a real parameter θ, and a label tuple l : Fin k → L, consensus_clustering_is_selected_atom P θ l asserts that there exists some v : V such that P i v = l i for all i : Fin k, and the maximum over i : Fin k of the size of {v : V | P i v = l i}, cast to ℝ, is at most (1 + θ) times the size of {v : V | ∀ i : Fin k, P i v = l i}, cast to ℝ.
-/

/-- An atom set A_l is selected with parameter θ if it is nonempty and s_l ≤ (1 + θ) a_l. -/
def consensus_clustering_is_selected_atom {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L] {k : ℕ}
    (P : Fin k → V → L) (θ : ℝ) (l : Fin k → L) : Prop := (∃ v : V, ∀ i : Fin k, P i v = l i) ∧
   (((Finset.univ : Finset (Fin k)).sup fun i => (Finset.univ.filter fun v => P i v = l i).card : ℕ) : ℝ) ≤
     (1 + θ) * ((Finset.univ.filter fun v => ∀ i : Fin k, P i v = l i).card : ℝ)
