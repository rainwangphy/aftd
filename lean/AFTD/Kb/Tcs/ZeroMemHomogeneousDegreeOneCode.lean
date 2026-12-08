import AFTD.Prelude
import AFTD.Kb.Tcs.HomogeneousDegreeOneCode

/-!
# zero_mem_homogeneous_degree_one_code

Topic: information   Node: c04887cbf0ff

Provenance: helper lemma. arXiv:2612.07561 Section 1.2

The constant zero function is a codeword in the homogeneous degree-one code for any abelian group $G$ and parameters $n, k$.
-/

/-- The zero function belongs to the homogeneous degree-one code. -/
theorem zero_mem_homogeneous_degree_one_code (n k : ℕ) (G : Type*) [AddCommGroup G] :
    (0 : (Fin n → Fin k) → G) ∈ homogeneous_degree_one_code n k G := by
  exact ⟨0, by simp⟩
