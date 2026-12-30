import AFTD.Prelude
import AFTD.Kb.Tcs.AdmissibleWordCount

/-!
# not_admissible_word_count_complement

Topic: combinatorics   Node: fef2af5e8e61

Provenance: original. Related work: refutes `admissible_word_count_complement`

The statement `admissible_word_count_complement` is false: The statement is false because the hypothesis `hU : ∀ i, U i ≤ r` does not constrain `L`. When `L v > r` for some `v ∈ {1, ..., m}`, `admissible_words r m L U` is necessarily empty because any word has at most `r` positions, so the count of positions with `v ≤ w t` cannot be at least `L v > r`. Thus the LHS is 0.
However, in the reflected problem, the upper bound function is `r - L (m + 1 - i)`. Since truncated subtraction in `ℕ` gives `r - L (m + 1 - i) = 0` whenever `L (m + 1 - i) > r`, and if `U (m + 1 - i) = r`, the reflected lower bound is `r - r = 0`. The reflected condition for threshold `m + 1 - i` then requires the count to be between 0 and 0, which is satisfied by words that place no values $\ge m + 1 - i$. Such words can exist, yielding a positive count on the RHS while the LHS count is 0.

Explicit counterexample:
- `r = 1`, `m = 1`
- `L = fun _ => 2`
- `U = fun _ => 1`
- `s = 1`
Here `s ≤ r * m` holds (1 ≤ 1 * 1), and `∀ i, U i ≤ r` holds (1 ≤ 1).
- LHS: `admissible_word_count 1 1 (fun _ => 2) (fun _ => 1) 1 = 0`.
- RHS: `admissible_word_count 1 1 (fun i => 1 - 1) (fun i => 1 - 2) (1 * 1 - 1) = admissible_word_count 1 1 (fun _ => 0) (fun _ => 0) 0 = 1` (witnessed by the word w(0) = 0).
Since 0 ≠ 1, the theorem is false.
-/

theorem not_admissible_word_count_complement : ¬ (∀ (r m : ℕ) (L U : ℕ → ℕ) (s : ℕ) (hs : s ≤ r * m)
    (hU : ∀ i, U i ≤ r), admissible_word_count r m L U s =
      admissible_word_count r m (fun i => r - U (m + 1 - i)) (fun i => r - L (m + 1 - i)) (r * m - s)) := by
  intro h
  have h1 : 1 ≤ 1 * 1 := Nat.le_refl 1
  have h2 : ∀ i, (fun _ : ℕ => 1) i ≤ 1 := fun _ => le_rfl
  have h3 := h 1 1 (fun _ => 2) (fun _ => 1) 1 h1 h2
  revert h3
  decide
