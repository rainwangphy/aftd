import AFTD.Prelude
import AFTD.Kb.Tcs.HammingProductRipsFaces
import AFTD.Kb.Tcs.FiniteFlagCollapseOfCloseSkewBound
import AFTD.Kb.Tcs.FiniteCloseSkewBoundOfSkewBound
import AFTD.Kb.Tcs.FiniteFaceElementaryCollapse

/-!
# hamming_product_rips_collapsible_of_skew_bound

Topic: combinatorics   Node: 345a812dbcf9

Provenance: helper lemma. Conditional upper-bound helper for OP-2853.

For r<n, the product Hamming Rips face family is 2^r-collapsible provided that every ordered system of pairs of words with diagonal Hamming distances greater than r and earlier-first to later-second distances at most r has at most 2^(r+1) pairs.
-/

theorem hamming_product_rips_collapsible_of_skew_bound (n r : ℕ) (q : Fin n → ℕ) (hr : r < n) (hGeneral : ∀ (m : ℕ) (a b : Fin m → (i : Fin n) → Fin (q i)), (∀ i, r+1 ≤ hammingDist (a i) (b i)) → (∀ i j, i < j → hammingDist (a i) (b j) ≤ r) → m ≤ 2^(r+1)) : Relation.ReflTransGen (finite_face_elementary_collapse (2^r)) (hamming_product_rips_faces q r) ∅ := by
  classical
  let R (x y : (i : Fin n) → Fin (q i)) := hammingDist x y ≤ r
  have href : ∀ x, R x x := by intro x; simp [R]
  have hsym : ∀ x y, R x y → R y x := by intro x y h; simpa [R,hammingDist_comm] using h
  change Relation.ReflTransGen (finite_face_elementary_collapse (2^r))
    ((Finset.univ : Finset ((i : Fin n) → Fin (q i))).powerset.filter (fun F => ∀ x ∈ F, ∀ y ∈ F, R x y)) ∅
  apply finite_flag_collapse_of_close_skew_bound R href hsym (2^r)
  intro t x y hclose hfar hcross
  apply finite_close_skew_bound_of_skew_bound R hsym r t x y hclose hfar hcross
  intro m a b hdiag hcross
  apply hGeneral m a b
  · intro i
    have hh := hdiag i
    dsimp [R] at hh
    omega
  · exact hcross
