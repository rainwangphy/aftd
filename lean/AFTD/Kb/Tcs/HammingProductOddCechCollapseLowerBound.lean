import AFTD.Prelude
import AFTD.Kb.Tcs.HammingProductCechFacesDownwardClosed
import AFTD.Kb.Tcs.HammingProductTernarySliceMinimalNonface
import AFTD.Kb.Tcs.HammingProductRichCoordinatesEmbedCech
import AFTD.Kb.Tcs.CubeOddCechCollapseLowerBound
import AFTD.Kb.Tcs.HammingProductCechFaces
import AFTD.Kb.Tcs.FiniteFaceElementaryCollapse

/-!
# hamming_product_odd_cech_collapse_lower_bound

Topic: combinatorics   Node: 45f73443eec4

Provenance: helper lemma. step towards hamming_product_odd_cech_collapsibility_bounds

If the Čech face family of a Hamming product at odd scale 2k+1 collapses to the empty family using elementary d-collapses, and at least k+1 coordinates have alphabet size at least 3, then (k+1)*2^k + 1 ≤ d.
-/

open Finset

/-- If the Čech face family of a Hamming product at odd scale 2k+1 collapses to the empty family using elementary d-collapses, and at least k+1 coordinates have alphabet size at least 3, then (k+1)*2^k + 1 ≤ d. -/
theorem hamming_product_odd_cech_collapse_lower_bound (n k d : ℕ) (q : Fin n → ℕ)
    (hq : ∀ i, 2 ≤ q i) (hk : k < n)
    (hc : Relation.ReflTransGen (finite_face_elementary_collapse d) (hamming_product_cech_faces q (2 * k + 1)) ∅)
    (hrich : k + 1 ≤ (Finset.univ.filter (fun i : Fin n => 3 ≤ q i)).card) :
    (k + 1) * 2 ^ k + 1 ≤ d := by
  classical
  obtain ⟨M,hm,hn,he⟩ := hamming_product_ternary_slice_minimal_nonface k
  obtain ⟨a,ha⟩ := hamming_product_rich_coordinates_embed_cech n k q hq hrich
  have hM := OddCechLower.minimal_nonface_bound d _ (fun _ h _ hs => hamming_product_cech_faces_downward_closed q _ h hs)
    (M.image a) (mt (ha M).mp hn) (by
      intro y hy; obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      rw [← image_erase a.injective]; exact (ha _).mpr (he x hx)) hc
  rw [card_image_of_injective _ a.injective,hm] at hM
  omega
