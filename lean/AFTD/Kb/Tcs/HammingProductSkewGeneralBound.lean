import AFTD.Prelude
import AFTD.Kb.Tcs.HammingProductSkewPairBound

/-!
# hamming_product_skew_general_bound

Topic: combinatorics   Node: 32dced05be0e

Provenance: helper lemma. step towards hamming_product_rips_collapsibility

For r < n, coordinate alphabets Fin(q i) of size at least two, and two sequences of k words with every diagonal distance at least r+1 and every earlier-first to later-second distance at most r, one has k ≤ 2^(r+1). This is the general-alphabet form of the proved binary `hamming_skew_general_bound`.
-/

/-- General-alphabet one-sided skew bound: at most 2^(r+1) pairs. -/
theorem hamming_product_skew_general_bound (n r : ℕ) (q : Fin n → ℕ) (hq : ∀ i, 2 ≤ q i) (hr : r < n)
    {k : ℕ} (a b : Fin k → (i : Fin n) → Fin (q i))
    (hfar : ∀ i, r + 1 ≤ hammingDist (a i) (b i))
    (hskew : ∀ i j, i < j → hammingDist (a i) (b j) ≤ r) : k ≤ 2 ^ (r + 1) := by first | exact hamming_product_skew_pair_bound | (apply hamming_product_skew_pair_bound <;> assumption) | (apply hamming_product_skew_pair_bound <;> simp_all) | simpa using hamming_product_skew_pair_bound
