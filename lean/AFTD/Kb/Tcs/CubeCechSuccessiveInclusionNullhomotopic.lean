import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteFaceRealization
import AFTD.Kb.Tcs.CubeCechFaces
import AFTD.Kb.Tcs.CubeOddCechEdgeTubeParityBall
import AFTD.Kb.Tcs.CubeCechFacesSuccSubset
import AFTD.Kb.Tcs.CubeCechEvenContiguousChain
import AFTD.Kb.Tcs.CubeCechOddContiguousChain
import AFTD.Kb.Tcs.CubeCechFacesDownwardClosed
import AFTD.Kb.Tcs.SimplicialContiguousChainNullhomotopicNonempty
import AFTD.Kb.Tcs.HammingBall

/-!
# cube_cech_successive_inclusion_nullhomotopic

Topic: combinatorics   Node: 34b4743d4728

Provenance: original. Related work: arXiv:2212.05871, Question 7.5; Theorem 6.1 proves nullhomotopy for two-step inclusions.

For every positive integer n and every natural number r, the barycentric realization of the scale-r Čech complex of the binary hypercube graph is contained in the realization at scale r+1. The natural continuous inclusion between these subspaces is homotopic to a constant map to some point of the scale-(r+1) realization. Here cube_cech_faces uses the graph metric scale convention and finite_face_realization takes barycentric coordinates in the common real simplex on the cube vertices.
-/

lemma cube_cech_successive_inclusion_nullhomotopic_singleton_mem (n s : ℕ) (v : Fin n → Fin 2) :
    {v} ∈ cube_cech_faces n s := by
  rw [cube_cech_faces, Finset.mem_filter]
  refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
  refine ⟨v, v, by simp, ?_⟩
  intro x hx
  simp only [Finset.mem_singleton] at hx
  subst hx
  simp only [Finset.mem_union]
  left
  simp [hamming_ball]

lemma cube_cech_successive_inclusion_nullhomotopic_realization_nonempty (n s : ℕ) :
    (finite_face_realization (cube_cech_faces n s)).Nonempty := by
  let v : Fin n → Fin 2 := fun _ => 0
  refine ⟨Pi.single v 1, ?_⟩
  refine ⟨single_mem_stdSimplex ℝ v, {v}, cube_cech_successive_inclusion_nullhomotopic_singleton_mem n s v, ?_⟩
  intro w hw
  simp only [Finset.mem_singleton] at hw
  exact Pi.single_eq_of_ne hw 1

theorem cube_cech_successive_inclusion_nullhomotopic (n r : ℕ) (hn : 1 ≤ n) :
    ∃ h : finite_face_realization (cube_cech_faces n r) ⊆
        finite_face_realization (cube_cech_faces n (r + 1)),
      ∃ c : finite_face_realization (cube_cech_faces n (r + 1)),
        (ContinuousMap.inclusion h).Homotopic (ContinuousMap.const _ c) := by
  have h_cases : (∃ k, r = 2 * k) ∨ (∃ k, r = 2 * k + 1) := by
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr
    · left; refine ⟨r / 2, ?_⟩; have := Nat.div_add_mod r 2; omega
    · right; refine ⟨r / 2, ?_⟩; have := Nat.div_add_mod r 2; omega
  rcases h_cases with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rcases cube_cech_even_contiguous_chain n k hn with ⟨m, f, v₀, h₀, hm, h_contig⟩
    exact simplicial_contiguous_chain_nullhomotopic_nonempty
      (cube_cech_faces n (2 * k))
      (cube_cech_faces n (2 * k + 1))
      (cube_cech_faces_succ_subset n (2 * k))
      (fun hF hGF => cube_cech_faces_downward_closed n (2 * k + 1) hF hGF)
      (cube_cech_successive_inclusion_nullhomotopic_realization_nonempty n (2 * k + 1))
      m f v₀ h₀ hm h_contig
  · rcases cube_cech_odd_contiguous_chain n k hn with ⟨m, f, v₀, h₀, hm, h_contig⟩
    exact simplicial_contiguous_chain_nullhomotopic_nonempty
      (cube_cech_faces n (2 * k + 1))
      (cube_cech_faces n (2 * k + 1 + 1))
      (cube_cech_faces_succ_subset n (2 * k + 1))
      (fun hF hGF => cube_cech_faces_downward_closed n (2 * k + 1 + 1) hF hGF)
      (cube_cech_successive_inclusion_nullhomotopic_realization_nonempty n (2 * k + 1 + 1))
      m f v₀ h₀ hm h_contig
