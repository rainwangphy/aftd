import AFTD.Prelude
import AFTD.Kb.Tcs.FaceSubcube
import AFTD.Kb.Tcs.IsSafeForFace

/-!
# not_safe_of_mem_face_subcube

Topic: combinatorics   Node: e062128f71f3

Provenance: helper lemma. arXiv:2612.31706 Section 3

For any face $f$ and out-map $\Psi$, a vertex $v$ that belongs to the subcube $F(f)$ is not safe for $f$.
-/

/-- Vertices inside the subcube of a face cannot be safe for that face. -/
theorem not_safe_of_mem_face_subcube {d : ℕ} (f : Fin d → Option Bool)
    (Ψ : (Fin d → Bool) → (Fin d → Bool)) {v : Fin d → Bool} (hv : v ∈ face_subcube f) :
    ¬ is_safe_for_face f Ψ v := by
  intro h
  exact h.1 hv
