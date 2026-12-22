import AFTD.Prelude
import AFTD.Kb.Tcs.IsRainbowZeroSumFree

/-!
# is_rainbow_zero_sum_free_const

Topic: combinatorics   Node: 0092dc63056a

Provenance: helper lemma. arXiv:2612.30376 Definition 4.2

For any natural number m, the constant colouring on (ZMod m) \ {0} into a single colour is rainbow-zero-sum-free.
-/

/-- The constant colouring of the non-zero elements of ZMod m into Unit is rainbow-zero-sum-free. -/
theorem is_rainbow_zero_sum_free_const (m : ℕ) :
    is_rainbow_zero_sum_free (fun (_ : {x : ZMod m // x ≠ 0}) => ()) := by
  intro ⟨S, ⟨a, ha⟩, hsum, hinj⟩
  have hS : S = {a} := by
    ext x
    simp only [Finset.mem_singleton]
    constructor
    · intro hx
      exact hinj hx ha rfl
    · rintro rfl
      exact ha
  rw [hS, Finset.sum_singleton] at hsum
  exact a.2 hsum
