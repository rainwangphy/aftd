import AFTD.Prelude
import AFTD.Kb.Tcs.HammingProductRipsCollapsibleOfSkewBound
import AFTD.Kb.Tcs.HammingProductRipsCollapseLowerBound
import AFTD.Kb.Tcs.FiniteFaceElementaryCollapse
import AFTD.Kb.Tcs.HammingProductRipsFaces

/-!
# hamming_product_rips_collapsibility_of_skew_bound

Topic: combinatorics   Node: a3370d0d9b37

Provenance: original. Related work: Conditional form of OP-2853, related to the arbitrary-alphabet skew theorem in arXiv:2607.17261 Theorem 2.2.

For r<n and alphabet size at least two in every coordinate, assume every ordinary skew system of word pairs at threshold r has at most 2^(r+1) pairs. Then the least collapse budget of the product Hamming Rips face family at scale r is exactly 2^r.
-/

theorem hamming_product_rips_collapsibility_of_skew_bound (n r : ℕ) (q : Fin n → ℕ) (hq : ∀ i, 2 ≤ q i) (hr : r < n) (hGeneral : ∀ (m : ℕ) (a b : Fin m → (i : Fin n) → Fin (q i)), (∀ i, r+1 ≤ hammingDist (a i) (b i)) → (∀ i j, i < j → hammingDist (a i) (b j) ≤ r) → m ≤ 2^(r+1)) : IsLeast {d : ℕ | Relation.ReflTransGen (finite_face_elementary_collapse d) (hamming_product_rips_faces q r) ∅} (2^r) := by
  refine ⟨hamming_product_rips_collapsible_of_skew_bound n r q hr hGeneral, ?_⟩
  intro d hd
  exact hamming_product_rips_collapse_lower_bound n r d q hq hr hd
