import AFTD.Prelude
import AFTD.Kb.Tcs.ConsensusClusteringAtomSet
import AFTD.Kb.Tcs.ConsensusClusteringInputCluster
import AFTD.Kb.Tcs.ConsensusClusteringIsSelectedAtom
import AFTD.Kb.Tcs.ConsensusClusteringAtomCluster
import AFTD.Kb.Tcs.ConsensusClusteringStrictMajoritiesIntersect
import AFTD.Kb.Tcs.ConsensusClusteringInputClusterUniqueSelectedAtomSet

/-!
# consensus_clustering_atom_clusters_pairwise_disjoint

Topic: approximation   Node: 978c7e377988

Provenance: formalization of a published result. Source: arXiv:2612.11343 Lemma 3.2

For types V and L where V is a finite type with decidable equality and L has decidable equality, an ensemble of k partitions P : Fin k → V → L, and a tolerance parameter θ ∈ ℝ with 0 < θ < 1, every input cluster contains at most one selected atom set (if consensus_clustering_atom_set P l and consensus_clustering_atom_set P l' are both subsets of consensus_clustering_input_cluster P i c for selected l and l', then l = l'), and the atom clusters are pairwise disjoint (for any selected l and l' with l ≠ l', consensus_clustering_atom_cluster P l and consensus_clustering_atom_cluster P l' are disjoint).
-/

/-- Each input cluster contains at most one selected atom set, and the atom clusters are pairwise disjoint. -/
theorem consensus_clustering_atom_clusters_pairwise_disjoint
    {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L] {k : ℕ}
    (P : Fin k → V → L) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (∀ (i : Fin k) (c : L) (l l' : Fin k → L),
      consensus_clustering_is_selected_atom P θ l →
      consensus_clustering_is_selected_atom P θ l' →
      consensus_clustering_atom_set P l ⊆ consensus_clustering_input_cluster P i c →
      consensus_clustering_atom_set P l' ⊆ consensus_clustering_input_cluster P i c →
      l = l') ∧
    (∀ (l l' : Fin k → L),
      consensus_clustering_is_selected_atom P θ l →
      consensus_clustering_is_selected_atom P θ l' →
      l ≠ l' →
      Disjoint (consensus_clustering_atom_cluster P l) (consensus_clustering_atom_cluster P l')) := by
  open Finset in
  constructor
  · intro i c l l' hl hl' hCl hCl'
    exact consensus_clustering_input_cluster_unique_selected_atom_set P θ hθ0 hθ1 i c l l' hl hl' hCl hCl'
  · intro l l' hl hl' hne
    have hk : 0 < k := by
      cases k with
      | zero =>
        exfalso
        apply hne
        ext i
        exact Fin.elim0 i
      | succ k' =>
        exact Nat.succ_pos k'
    rw [disjoint_left]
    intro v hv hv'
    have hmaj : k < 2 * ({i : Fin k | P i v = l i} : Finset (Fin k)).card := by
      simp only [consensus_clustering_atom_cluster, mem_union, mem_filter, mem_univ, true_and] at hv
      rcases hv with h_all | ⟨-, h_maj⟩
      · have : ({i : Fin k | P i v = l i} : Finset (Fin k)) = univ := by
          ext i
          simp [h_all i]
        rw [this, card_univ, Fintype.card_fin]
        omega
      · exact h_maj
    have hmaj' : k < 2 * ({i : Fin k | P i v = l' i} : Finset (Fin k)).card := by
      simp only [consensus_clustering_atom_cluster, mem_union, mem_filter, mem_univ, true_and] at hv'
      rcases hv' with h_all' | ⟨-, h_maj'⟩
      · have : ({i : Fin k | P i v = l' i} : Finset (Fin k)) = univ := by
          ext i
          simp [h_all' i]
        rw [this, card_univ, Fintype.card_fin]
        omega
      · exact h_maj'
    have h_inter := consensus_clustering_strict_majorities_intersect
      ({i : Fin k | P i v = l i}) ({i : Fin k | P i v = l' i}) hmaj hmaj'
    rcases h_inter with ⟨i, hi⟩
    simp only [mem_inter, mem_filter, mem_univ, true_and] at hi
    rcases hi with ⟨hi1, hi2⟩
    have hsub : consensus_clustering_atom_set P l ⊆
        consensus_clustering_input_cluster P i (P i v) := by
      intro w hw
      simp only [consensus_clustering_atom_set, mem_filter, mem_univ, true_and] at hw
      simp only [consensus_clustering_input_cluster, mem_filter, mem_univ, true_and]
      rw [hw i, hi1]
    have hsub' : consensus_clustering_atom_set P l' ⊆
        consensus_clustering_input_cluster P i (P i v) := by
      intro w hw
      simp only [consensus_clustering_atom_set, mem_filter, mem_univ, true_and] at hw
      simp only [consensus_clustering_input_cluster, mem_filter, mem_univ, true_and]
      rw [hw i, hi2]
    have heq : l = l' :=
      consensus_clustering_input_cluster_unique_selected_atom_set
        P θ hθ0 hθ1 i (P i v) l l' hl hl' hsub hsub'
    exact hne heq
