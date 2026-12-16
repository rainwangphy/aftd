import AFTD.Prelude
import AFTD.Kb.Tcs.IsKDistanceSet

/-!
# inner_in_subfield_of_dist_in_subfield

Topic: combinatorics   Node: c43fb47838a0

Provenance: helper lemma. arXiv:2612.20755, Lemma 3.1 proof

Let $K \subseteq \mathbb{R}$ be a subfield and let $P_0, P, Q \in \mathbb{R}^d$. If the Euclidean distances $|P - P_0|$, $|Q - P_0|$, and $|P - Q|$ all lie in $K$, then the inner product $\langle P - P_0, Q - P_0 \rangle$ lies in $K$.
-/

/-- The inner product of displacement vectors from a common basepoint lies in K if all pairwise distances between the basepoint and the two points lie in K. -/
theorem inner_in_subfield_of_dist_in_subfield (d : ℕ) (K : Subfield ℝ) (P₀ P Q : EuclideanSpace ℝ (Fin d)) (hP : dist P P₀ ∈ (K : Set ℝ)) (hQ : dist Q P₀ ∈ (K : Set ℝ)) (hPQ : dist P Q ∈ (K : Set ℝ)) : @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (P - P₀) (Q - P₀) ∈ (K : Set ℝ) := by
  rw [dist_eq_norm] at hP hQ hPQ
  have h := norm_sub_sq_real (P - P₀) (Q - P₀)
  have hsub : (P - P₀) - (Q - P₀) = P - Q := by abel
  rw [hsub] at h
  have hinner : @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (P - P₀) (Q - P₀) =
      (‖P - P₀‖ ^ 2 + ‖Q - P₀‖ ^ 2 - ‖P - Q‖ ^ 2) / 2 := by
    linarith
  rw [hinner]
  have h2 : (2 : ℝ) ∈ (K : Set ℝ) := by
    have h11 : (1 + 1 : ℝ) ∈ (K : Set ℝ) := K.add_mem K.one_mem K.one_mem
    norm_num at h11 ⊢
  have hmem : ‖P - P₀‖ ^ 2 + ‖Q - P₀‖ ^ 2 - ‖P - Q‖ ^ 2 ∈ (K : Set ℝ) := by
    have hp2 : ‖P - P₀‖ ^ 2 ∈ (K : Set ℝ) := K.pow_mem hP 2
    have hq2 : ‖Q - P₀‖ ^ 2 ∈ (K : Set ℝ) := K.pow_mem hQ 2
    have hpq2 : ‖P - Q‖ ^ 2 ∈ (K : Set ℝ) := K.pow_mem hPQ 2
    exact K.sub_mem (K.add_mem hp2 hq2) hpq2
  exact K.div_mem hmem h2
