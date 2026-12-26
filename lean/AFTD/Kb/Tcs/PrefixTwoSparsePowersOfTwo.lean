import AFTD.Prelude
import AFTD.Kb.Tcs.PrefixTwoSparseFromMagnitudeBudget
import AFTD.Kb.Tcs.PrefixTwoSparseGeometricImageSum

/-!
# prefix_two_sparse_powers_of_two

Topic: combinatorics   Node: 89480c281d24

Provenance: helper lemma. OP-4561, IN-2865. The prefix problem in section 6 of https://www.cs.toronto.edu/~nisarg/papers/prefix-beck-fiala.pdf and arXiv:2202.02217 section 4. The equal-value pairing from the unit case is applied separately to each magnitude at each coordinate, then combined with the controlled signing reduction.

Let n vectors in dimension d have at most two nonzero entries per vector, with each nonzero magnitude a power of one half with natural exponent. There is one sign in {1,−1} per vector such that each coordinate of every signed prefix sum has absolute value at most five.
-/

open Finset

theorem prefix_two_sparse_powers_of_two {d n : ℕ} (v : Fin n → Fin d → ℝ)
    (hw : ∀ t i, v t i = 0 ∨ ∃ j : ℕ, |v t i| = (1/2:ℝ)^j)
    (hs : ∀ t, (Finset.univ.filter (fun i => v t i ≠ 0)).card ≤ 2) :
    ∃ ε : Fin n → ℝ, (∀ t, ε t = 1 ∨ ε t = -1) ∧
      ∀ (k : Fin n) (i : Fin d), |∑ t ∈ Finset.univ.filter (fun t => t ≤ k), ε t * v t i| ≤ 5 := by
  classical
  rw [show (5 : ℝ) = 1 + 2 * 2 by norm_num]
  refine prefix_two_sparse_from_magnitude_budget v ?_ hs 2 ?_
  · intro t i
    rcases hw t i with e|⟨r,e⟩
    · simp [e]
    rw [e]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  exact prefix_two_sparse_geometric_image_sum v hw
