import AFTD.Prelude
import AFTD.Kb.Tcs.HammingProductRipsLeastCollapseParameter
import AFTD.Kb.Tcs.HammingProductRipsFaces
import AFTD.Kb.Tcs.FiniteFaceElementaryCollapse

/-!
# op2853_hamming_product_rips_collapsible_two_pow

Topic: combinatorics   Node: 5b796ec98100

Provenance: formalization of a published result. Source: arXiv:2607.17261, 'Tight bound for the skew Hamming set-pair problem'; arXiv:1810.11802, 'Collapsibility of Vietoris-Rips complexes'

For all natural numbers n and r with r < n and every sequence q of n coordinate alphabet sizes with each q i at least 2, the Vietoris-Rips face family of the Hamming product of Fin (q i) at scale r reduces to the empty family by elementary (2^r)-collapses.
-/

/-- The Vietoris-Rips face family of the Hamming product at scale r is 2^r-collapsible. -/
theorem op2853_hamming_product_rips_collapsible_two_pow (n r : ℕ) (q : Fin n → ℕ) (hq : ∀ i, 2 ≤ q i) (hr : r < n) :
    Relation.ReflTransGen (finite_face_elementary_collapse (2 ^ r)) (hamming_product_rips_faces q r) ∅ := (hamming_product_rips_least_collapse_parameter n r q hq hr).1
