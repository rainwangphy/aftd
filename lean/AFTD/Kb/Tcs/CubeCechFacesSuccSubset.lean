import AFTD.Prelude
import AFTD.Kb.Tcs.CubeCechFaces
import AFTD.Kb.Tcs.HammingBall

/-!
# cube_cech_faces_succ_subset

Topic: combinatorics   Node: 4829457502aa

Provenance: helper lemma. step towards cube_cech_successive_inclusion_nullhomotopic

The Čech face family of the binary n-cube at scale r is contained in that at scale r+1.
-/

/-- The Čech face family of the binary n-cube at scale r is contained in that at scale r+1. -/
theorem cube_cech_faces_succ_subset (n r : ℕ) :
    cube_cech_faces n r ⊆ cube_cech_faces n (r + 1) := by
  intro F hF
  simp only [cube_cech_faces, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
    true_and] at hF ⊢
  obtain ⟨u, v, huv, hFuv⟩ := hF
  refine ⟨u, u, by simp, ?_⟩
  intro x hx
  have hx' := hFuv hx
  simp only [hamming_ball, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx' ⊢
  rcases hx' with h | h
  · omega
  · have htri := hammingDist_triangle u v x
    omega
