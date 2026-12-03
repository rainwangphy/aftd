import AFTD.Prelude
import AFTD.Kb.Tcs.HammingProductRipsFaces
import AFTD.Kb.Tcs.FiniteFaceElementaryCollapse
import AFTD.Kb.Tcs.HammingCloseSkewBoundOfGeneralSkewBound
import AFTD.Kb.Tcs.CubeRipsInducedCollapseOfCloseSkewBound
import AFTD.Kb.Tcs.FiniteFaceCollapseRestrictToVertices
import AFTD.Kb.Tcs.CubeRipsAntipodalMatchingExists
import AFTD.Kb.Tcs.HammingProductSkewPairBound
import AFTD.Kb.Tcs.HammingProductRipsCollapsibilityOfSkewBound
import AFTD.Kb.Tcs.HammingProductRipsCollapsibilityLowerBound
import AFTD.Kb.Tcs.HammingProductSkewGeneralBound

/-!
# hamming_product_rips_least_collapse_parameter

Topic: combinatorics   Node: cd40568a6ba2

Provenance: original. Related work: Lew, Collapsibility of simplicial complexes of hypergraphs, Theorems 5.3 and 5.4, https://arxiv.org/pdf/1810.11802; Gao and Zhao, Theorem 2.2, https://arxiv.org/html/2607.17261v1; AFTD OP-1858.

For all natural n and r with r < n and every vector q of n finite alphabet sizes at least two, the least natural number d for which the Rips face family of their product at Hamming scale r collapses to the void family by a finite sequence of elementary d-collapses is 2^r.
-/

/-- The least elementary-collapse parameter for the Hamming-product Rips family is 2^r. -/
theorem hamming_product_rips_least_collapse_parameter (n r : ℕ) (q : Fin n → ℕ) (hq : ∀ i, 2 ≤ q i) (hr : r < n) :
    IsLeast {d : ℕ | Relation.ReflTransGen (finite_face_elementary_collapse d) (hamming_product_rips_faces q r) ∅} (2 ^ r) := by
  apply hamming_product_rips_collapsibility_of_skew_bound n r q hq hr
  intro m a b hfar hcross
  exact hamming_product_skew_pair_bound n r m q hr a b hfar hcross
