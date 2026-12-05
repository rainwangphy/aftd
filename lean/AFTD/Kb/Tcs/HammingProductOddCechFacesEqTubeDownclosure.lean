import AFTD.Prelude
import AFTD.Kb.Tcs.HammingProductEdgeTubes
import AFTD.Kb.Tcs.HammingProductCechFaces

/-!
# hamming_product_odd_cech_faces_eq_tube_downclosure

Topic: combinatorics   Node: 9091315f580d

Provenance: helper lemma. step towards hamming_product_odd_cech_collapsibility_bounds

For any dimension n, coordinate alphabet sizes q, and natural k, the Čech face family at odd scale 2k+1 equals the downward closure of the edge tubes: the family of all finite subsets contained in some radius-k edge tube.
-/

open Finset
namespace HammingOddGenerators
variable {n : ℕ} {q : Fin n → ℕ}
abbrev Word (q : Fin n → ℕ) := (i : Fin n) → Fin (q i)
def tube (k : ℕ) (u v : Word q) := univ.filter fun x => hammingDist u x ≤ k ∨ hammingDist v x ≤ k
theorem mem_tube (k : ℕ) (u v x : Word q) : x ∈ tube k u v ↔ hammingDist u x ≤ k ∨ hammingDist v x ≤ k := by simp [tube]
theorem generators (k : ℕ) (G : Finset (Word q)) :
    G ∈ hamming_product_edge_tubes q k ↔ ∃ u v, hammingDist u v ≤ 1 ∧ G = tube k u v := by
  simp only [hamming_product_edge_tubes,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨⟨u,v⟩,ha,rfl⟩; exact ⟨u,v,ha,rfl⟩
  · rintro ⟨u,v,ha,rfl⟩; exact ⟨⟨u,v⟩,ha,rfl⟩
theorem face (k : ℕ) (F : Finset (Word q)) : F ∈ hamming_product_cech_faces q (2*k+1) ↔
    ∃ u v, hammingDist u v ≤ 1 ∧ F ⊆ tube k u v := by
  simp only [hamming_product_cech_faces,mem_filter,mem_powerset,subset_univ,true_and,
    show (2*k+1)%2=1 by omega,show (2*k+1)/2=k by omega]
  apply exists_congr; intro u; apply exists_congr; intro v
  apply and_congr_right; intro _
  exact forall_congr' fun x => forall_congr' fun _ => (mem_tube k u v x).symm
end HammingOddGenerators

open HammingOddGenerators

/-- At odd scale 2k+1, the Čech face family of a Hamming product equals the downward closure of its radius-k edge tubes. -/
theorem hamming_product_odd_cech_faces_eq_tube_downclosure (n k : ℕ) (q : Fin n → ℕ) :
    hamming_product_cech_faces q (2 * k + 1) =
      (Finset.univ : Finset ((i : Fin n) → Fin (q i))).powerset.filter
        (fun F => ∃ G ∈ hamming_product_edge_tubes q k, F ⊆ G) := by
  ext F
  simp only [face,mem_filter,mem_powerset,subset_univ,true_and,generators]
  constructor
  · rintro ⟨u,v,ha,hF⟩; exact ⟨_,⟨u,v,ha,rfl⟩,hF⟩
  · rintro ⟨G,⟨u,v,ha,rfl⟩,hF⟩; exact ⟨u,v,ha,hF⟩
