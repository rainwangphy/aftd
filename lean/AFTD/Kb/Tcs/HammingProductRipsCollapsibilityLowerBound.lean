import AFTD.Prelude
import AFTD.Kb.Tcs.HammingProductRipsFaces
import AFTD.Kb.Tcs.CubeRipsAntipodalMatchingExists
import AFTD.Kb.Tcs.FiniteFaceCollapseRestrictToVertices
import AFTD.Kb.Tcs.FiniteFaceElementaryCollapse
import AFTD.Kb.Tcs.HammingProductRipsCollapseLowerBound

/-!
# hamming_product_rips_collapsibility_lower_bound

Topic: combinatorics   Node: f775ab4298cd

Provenance: helper lemma. step towards hamming_product_rips_collapsibility

If the Hamming-product Rips face family of the alphabets Fin(q i) at scale r collapses to the void family by a finite sequence of elementary d-collapses, then 2^r ≤ d: no parameter smaller than 2^r suffices.
-/

/-- Lower half of the collapsibility theorem: every admissible collapse parameter is at least 2^r. -/
theorem hamming_product_rips_collapsibility_lower_bound (n r : ℕ) (q : Fin n → ℕ) (hq : ∀ i, 2 ≤ q i) (hr : r < n)
    {d : ℕ} (hd : Relation.ReflTransGen (finite_face_elementary_collapse d) (hamming_product_rips_faces q r) ∅) :
    2 ^ r ≤ d := by first | exact hamming_product_rips_collapse_lower_bound | (apply hamming_product_rips_collapse_lower_bound <;> assumption) | (apply hamming_product_rips_collapse_lower_bound <;> simp_all) | simpa using hamming_product_rips_collapse_lower_bound | (simp only [finite_face_elementary_collapse, hamming_product_rips_faces] at *; first | exact hamming_product_rips_collapse_lower_bound | (apply hamming_product_rips_collapse_lower_bound <;> assumption) | (apply hamming_product_rips_collapse_lower_bound <;> simp_all) | simpa using hamming_product_rips_collapse_lower_bound)
