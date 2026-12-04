import AFTD.Prelude
import AFTD.Kb.Tcs.CubeCechFaces
import AFTD.Kb.Tcs.FiniteFaceRealization
import AFTD.Kb.Tcs.HammingBall

/-!
# cube_cech_realization_nonempty

Topic: combinatorics   Node: 711a4ac0a0aa

Provenance: helper lemma. Auxiliary nonemptiness step for OP-2957, arXiv:2212.05871, Question 7.5.

For every dimension and every scale, the barycentric realization of the binary cube Čech face family is nonempty.
-/

theorem cube_cech_realization_nonempty (n s : ℕ) : (finite_face_realization (cube_cech_faces n s)).Nonempty := by
  classical
  let x : Fin n → Fin 2 := fun _ => 0
  have hface : ({x} : Finset (Fin n → Fin 2)) ∈ cube_cech_faces n s := by
    simp only [cube_cech_faces, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    refine ⟨x, x, ?_, ?_⟩
    · simp
    · intro v hv
      have hv' : v = x := by simpa using hv
      subst v
      simp [hamming_ball]
  refine ⟨Pi.single x (1 : ℝ), ?_⟩
  refine ⟨single_mem_stdSimplex ℝ x, {x}, hface, ?_⟩
  intro v hv
  have hv' : v ≠ x := by simpa using hv
  simp [hv']
