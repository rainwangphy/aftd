import AFTD.Prelude
import AFTD.Kb.Tcs.ConsensusClusteringAtomSet
import AFTD.Kb.Tcs.ConsensusClusteringInputCluster
import AFTD.Kb.Tcs.ConsensusClusteringIsSelectedAtom

/-!
# consensus_clustering_input_cluster_unique_selected_atom_set

Topic: approximation   Node: 9af1376446ef

Provenance: formalization of a published result. Source: arXiv:2612.11343 Lemma 3.2

For types V and L where V is a finite type with decidable equality and L has decidable equality, an ensemble of k partitions P : Fin k → V → L, a tolerance parameter θ ∈ ℝ with 0 < θ < 1, an input partition index i : Fin k, a cluster label c : L, and two label tuples l, l' : Fin k → L that satisfy consensus_clustering_is_selected_atom P θ, if both consensus_clustering_atom_set P l and consensus_clustering_atom_set P l' are subsets of consensus_clustering_input_cluster P i c, then l = l'.
-/

/-- Each input cluster of any input partition contains at most one selected atom set. -/
theorem consensus_clustering_input_cluster_unique_selected_atom_set
    {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L] {k : ℕ}
    (P : Fin k → V → L) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (i : Fin k) (c : L) (l l' : Fin k → L)
    (hl : consensus_clustering_is_selected_atom P θ l)
    (hl' : consensus_clustering_is_selected_atom P θ l')
    (hCl : consensus_clustering_atom_set P l ⊆ consensus_clustering_input_cluster P i c)
    (hCl' : consensus_clustering_atom_set P l' ⊆ consensus_clustering_input_cluster P i c) :
    l = l' := by
  open Finset in
  by_contra hne
  have hli : l i = c := by
    rcases hl.1 with ⟨v, hv⟩
    have hvA : v ∈ consensus_clustering_atom_set P l := by
      simp [consensus_clustering_atom_set, hv]
    have hvC := hCl hvA
    simp [consensus_clustering_input_cluster] at hvC
    rw [← hv i, hvC]
  have hl'i : l' i = c := by
    rcases hl'.1 with ⟨v, hv⟩
    have hvA : v ∈ consensus_clustering_atom_set P l' := by
      simp [consensus_clustering_atom_set, hv]
    have hvC := hCl' hvA
    simp [consensus_clustering_input_cluster] at hvC
    rw [← hv i, hvC]
  have hdisj : Disjoint (consensus_clustering_atom_set P l) (consensus_clustering_atom_set P l') := by
    rw [disjoint_iff_ne]
    intro x hx y hy hxy
    subst hxy
    apply hne
    ext j
    simp only [consensus_clustering_atom_set, mem_filter, mem_univ, true_and] at hx hy
    rw [← hx j, hy j]
  have hcard : (consensus_clustering_atom_set P l).card + (consensus_clustering_atom_set P l').card ≤
      (consensus_clustering_input_cluster P i c).card := by
    rw [← card_union_of_disjoint hdisj]
    apply card_le_card
    exact union_subset hCl hCl'
  have hba : ((consensus_clustering_atom_set P l').card : ℝ) ≤
      θ * ((consensus_clustering_atom_set P l).card : ℝ) := by
    have h_sup : (consensus_clustering_input_cluster P i c).card ≤
        univ.sup (fun j => (consensus_clustering_input_cluster P j (l j)).card) := by
      subst hli
      exact Finset.le_sup (f := fun j => (consensus_clustering_input_cluster P j (l j)).card) (mem_univ i)
    have h_le : (consensus_clustering_atom_set P l).card + (consensus_clustering_atom_set P l').card ≤
        univ.sup (fun j => (consensus_clustering_input_cluster P j (l j)).card) :=
      le_trans hcard h_sup
    have h_real : ((consensus_clustering_atom_set P l).card : ℝ) + ((consensus_clustering_atom_set P l').card : ℝ) ≤
        ((univ.sup (fun j => (consensus_clustering_input_cluster P j (l j)).card) : ℕ) : ℝ) := by
      exact_mod_cast h_le
    have h_all : ((consensus_clustering_atom_set P l).card : ℝ) + ((consensus_clustering_atom_set P l').card : ℝ) ≤
        (1 + θ) * ((consensus_clustering_atom_set P l).card : ℝ) :=
      le_trans h_real hl.2
    linarith
  have hab : ((consensus_clustering_atom_set P l).card : ℝ) ≤
      θ * ((consensus_clustering_atom_set P l').card : ℝ) := by
    have hcard' : (consensus_clustering_atom_set P l').card + (consensus_clustering_atom_set P l).card ≤
        (consensus_clustering_input_cluster P i c).card := by
      rw [add_comm]
      exact hcard
    have h_sup' : (consensus_clustering_input_cluster P i c).card ≤
        univ.sup (fun j => (consensus_clustering_input_cluster P j (l' j)).card) := by
      subst hl'i
      exact Finset.le_sup (f := fun j => (consensus_clustering_input_cluster P j (l' j)).card) (mem_univ i)
    have h_le' : (consensus_clustering_atom_set P l').card + (consensus_clustering_atom_set P l).card ≤
        univ.sup (fun j => (consensus_clustering_input_cluster P j (l' j)).card) :=
      le_trans hcard' h_sup'
    have h_real' : ((consensus_clustering_atom_set P l').card : ℝ) + ((consensus_clustering_atom_set P l).card : ℝ) ≤
        ((univ.sup (fun j => (consensus_clustering_input_cluster P j (l' j)).card) : ℕ) : ℝ) := by
      exact_mod_cast h_le'
    have h_all' : ((consensus_clustering_atom_set P l').card : ℝ) + ((consensus_clustering_atom_set P l).card : ℝ) ≤
        (1 + θ) * ((consensus_clustering_atom_set P l').card : ℝ) :=
      le_trans h_real' hl'.2
    linarith
  have ha_pos : 0 < ((consensus_clustering_atom_set P l).card : ℝ) := by
    rcases hl.1 with ⟨v, hv⟩
    have hne' : (consensus_clustering_atom_set P l).Nonempty := by
      use v
      simp [consensus_clustering_atom_set, hv]
    exact Nat.cast_pos.mpr (Nonempty.card_pos hne')
  set a : ℝ := ((consensus_clustering_atom_set P l).card : ℝ)
  set b : ℝ := ((consensus_clustering_atom_set P l').card : ℝ)
  have h1 : a ≤ θ * (θ * a) := by
    calc a ≤ θ * b := hab
    _ ≤ θ * (θ * a) := by nlinarith
  have h2 : θ * (θ * a) < a := by
    calc θ * (θ * a) = θ^2 * a := by ring
    _ < 1 * a := by
      apply mul_lt_mul_of_pos_right
      · nlinarith
      · exact ha_pos
    _ = a := by ring
  linarith
