import AFTD.Prelude
import AFTD.Kb.Tcs.CubeCechFaces
import AFTD.Kb.Tcs.HammingBall

/-!
# cube_cech_faces_downward_closed

Topic: combinatorics   Node: 5d35faaa39bb

Provenance: helper lemma. step towards cube_odd_cech_collapsibility_bounds

The Čech face family of the binary n-cube at scale s is closed under taking subsets: if F is a face and G ⊆ F, then G is a face at the same scale and dimension.
-/

open Finset

/-- cube_cech_faces n s is downward closed. -/
theorem cube_cech_faces_downward_closed (n s : ℕ) {F G : Finset (Fin n → Fin 2)}
    (hF : F ∈ cube_cech_faces n s) (hGF : G ⊆ F) : G ∈ cube_cech_faces n s := by
  classical
  simp only [cube_cech_faces, mem_filter, mem_powerset, subset_univ, true_and] at hF ⊢
  obtain ⟨u,v,huv,hF⟩ := hF
  exact ⟨u,v,huv,hGF.trans hF⟩
