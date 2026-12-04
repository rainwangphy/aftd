import AFTD.Prelude
import AFTD.Kb.Tcs.HammingProductRipsLeastCollapseParameter
import AFTD.Kb.Tcs.HammingProductRipsFaces
import AFTD.Kb.Tcs.FiniteFaceElementaryCollapse

/-!
# op2853_hamming_product_rips_collapsibility_scale_zero

Topic: combinatorics   Node: a86879b74c75

Provenance: formalization of a published result. Source: arXiv:2607.17261, 'Tight bound for the skew Hamming set-pair problem'; arXiv:1810.11802, 'Collapsibility of Vietoris-Rips complexes'

For all positive natural numbers n and every sequence q of n coordinate alphabet sizes with each q i at least 2, the least natural number d such that the Vietoris-Rips face family of the Hamming product of Fin (q i) at scale 0 reduces to the empty family by elementary d-collapses is 1.
-/

/-- At scale r = 0, the Vietoris-Rips face family of the Hamming product has collapsibility number 1. -/
theorem op2853_hamming_product_rips_collapsibility_scale_zero (n : ℕ) (q : Fin n → ℕ) (hq : ∀ i, 2 ≤ q i) (hn : 0 < n) :
    IsLeast {d : ℕ | Relation.ReflTransGen (finite_face_elementary_collapse d) (hamming_product_rips_faces q 0) ∅} 1 := by first | exact hamming_product_rips_least_collapse_parameter | (apply hamming_product_rips_least_collapse_parameter <;> assumption) | (apply hamming_product_rips_least_collapse_parameter <;> simp_all) | simpa using hamming_product_rips_least_collapse_parameter | (simp only [finite_face_elementary_collapse, hamming_product_rips_faces] at *; first | exact hamming_product_rips_least_collapse_parameter | (apply hamming_product_rips_least_collapse_parameter <;> assumption) | (apply hamming_product_rips_least_collapse_parameter <;> simp_all) | simpa using hamming_product_rips_least_collapse_parameter)
