import AFTD.Prelude
import AFTD.Kb.Tcs.HammingProductCechFaces

/-!
# hamming_product_cech_faces_downward_closed

Topic: combinatorics   Node: 9d2f614f689d

Provenance: helper lemma. step towards hamming_product_odd_cech_collapsibility_bounds

Every subset of a face of the Hamming-product Čech face family is again a face: if F is a face at scale s and G ⊆ F, then G is also a face at scale s.
-/

open Finset

/-- Every subset of a face of the Hamming-product Čech face family is again a face: if F is a face at scale s and G ⊆ F, then G is also a face at scale s. -/
theorem hamming_product_cech_faces_downward_closed {n : ℕ} (q : Fin n → ℕ) (s : ℕ)
    {F G : Finset ((i : Fin n) → Fin (q i))}
    (hF : F ∈ hamming_product_cech_faces q s) (hGF : G ⊆ F) :
    G ∈ hamming_product_cech_faces q s := by
  simp only [hamming_product_cech_faces,mem_filter,mem_powerset,subset_univ,true_and] at *
  obtain ⟨u,v,ha,h⟩ := hF
  exact ⟨u,v,ha,fun x hx => h x (hGF hx)⟩
