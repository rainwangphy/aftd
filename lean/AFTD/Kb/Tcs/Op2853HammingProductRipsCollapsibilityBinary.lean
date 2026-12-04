import AFTD.Prelude
import AFTD.Kb.Tcs.HammingProductRipsLeastCollapseParameter
import AFTD.Kb.Tcs.HammingProductRipsFaces
import AFTD.Kb.Tcs.FiniteFaceElementaryCollapse

/-!
# op2853_hamming_product_rips_collapsibility_binary

Topic: combinatorics   Node: 0b250faaab1f

Provenance: formalization of a published result. Source: arXiv:2607.17261, 'Tight bound for the skew Hamming set-pair problem'; arXiv:1810.11802, 'Collapsibility of Vietoris-Rips complexes'

For all natural numbers n and r with r < n, when each of the n coordinate alphabets has size 2, the least natural number d such that the Vietoris-Rips face family of the product at scale r reduces to the empty family by elementary d-collapses is 2^r.
-/

/-- For the binary hypercube alphabet where each coordinate has size 2, the Vietoris-Rips complex at scale r has collapsibility number 2^r. -/
theorem op2853_hamming_product_rips_collapsibility_binary (n r : ℕ) (hr : r < n) :
    IsLeast {d : ℕ | Relation.ReflTransGen (finite_face_elementary_collapse d) (hamming_product_rips_faces (fun (_ : Fin n) => 2) r) ∅} (2 ^ r) := by first | exact hamming_product_rips_least_collapse_parameter | (apply hamming_product_rips_least_collapse_parameter <;> assumption) | (apply hamming_product_rips_least_collapse_parameter <;> simp_all) | simpa using hamming_product_rips_least_collapse_parameter | (simp only [finite_face_elementary_collapse, hamming_product_rips_faces] at *; first | exact hamming_product_rips_least_collapse_parameter | (apply hamming_product_rips_least_collapse_parameter <;> assumption) | (apply hamming_product_rips_least_collapse_parameter <;> simp_all) | simpa using hamming_product_rips_least_collapse_parameter)
