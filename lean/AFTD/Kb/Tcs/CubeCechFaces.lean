import AFTD.Prelude
import AFTD.Kb.Tcs.HammingBall

/-!
# cube_cech_faces

Topic: combinatorics   Node: 6baaf48cde6e

Provenance: formalization of a published result. Source: Adams, Shukla and Singh, Čech complexes of hypercube graphs, §2, description of the generating simplices at integer scales, https://arxiv.org/pdf/2212.05871

For natural numbers n and s, the Čech faces of the binary n-cube at geometric graph scale s form the finite family of all subsets F of binary words of length n covered by the union of two closed Hamming balls of radius floor(s/2) whose centers have Hamming distance at most s mod 2. At even scales the centers coincide. At odd scales they may coincide or be adjacent. The empty face is included.
-/

def cube_cech_faces (n s : ℕ) : Finset (Finset (Fin n → Fin 2)) := (Finset.univ : Finset (Fin n → Fin 2)).powerset.filter (fun F => ∃ u v : Fin n → Fin 2, hammingDist u v ≤ s % 2 ∧ F ⊆ hamming_ball (s / 2) u ∪ hamming_ball (s / 2) v)
