import AFTD.Prelude
import AFTD.Kb.Tcs.PrefixTwoSparseIntervalOfUniformPrefix
import AFTD.Kb.Tcs.PrefixTwoSparseDistinctMagnitudes
import AFTD.Kb.Tcs.PrefixTwoSparseControlledSigning

/-!
# prefix_two_sparse_from_magnitude_budget

Topic: combinatorics   Node: 40cd85f54ba6

Provenance: helper lemma. OP-4561, IN-2865. The prefix problem in section 6 of https://www.cs.toronto.edu/~nisarg/papers/prefix-beck-fiala.pdf and arXiv:2202.02217 section 4. The equal-value pairing from the unit case is applied separately to each magnitude at each coordinate, then combined with the controlled signing reduction.

For any d,n and any n vectors in dimension d with at most two nonzero entries per vector and all entries bounded by one in absolute value, suppose that in every coordinate the sum of all distinct absolute values seen there is at most B. There exist signs in {1,−1} for the n vectors making every coordinate of every signed prefix at most 1+2B in absolute value.
-/

open Finset

theorem prefix_two_sparse_from_magnitude_budget {d n : ℕ} (v : Fin n → Fin d → ℝ)
    (hv : ∀ t i, |v t i| ≤ 1) (hs : ∀ t, (Finset.univ.filter (fun i => v t i ≠ 0)).card ≤ 2)
    (B : ℝ) (hb : ∀ i, (∑ w ∈ Finset.univ.image (fun t => |v t i|), w) ≤ B) :
    ∃ ε : Fin n → ℝ, (∀ t, ε t = 1 ∨ ε t = -1) ∧
      ∀ (k : Fin n) (i : Fin d), |∑ t ∈ Finset.univ.filter (fun t => t ≤ k), ε t * v t i| ≤ 1 + 2*B := by
  obtain ⟨b,a,h,q⟩ := prefix_two_sparse_distinct_magnitudes v hs
  refine prefix_two_sparse_controlled_signing v b hv a h _ ?_
  intro l r i
  exact (le_abs_self _).trans (prefix_two_sparse_interval_of_uniform_prefix (b · i) B (fun k => (q k i).trans (hb i)) l r)
