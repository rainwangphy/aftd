import AFTD.Prelude
import AFTD.Kb.Tcs.WalshHadamard

/-!
# walsh_hadamard_is_sign

Topic: communication   Node: 7e0540d5ecb4

Provenance: helper lemma. arXiv:2612.35214 Section 2.3

Every entry of the Walsh-Hadamard matrix of order 2^n is either 1 or -1.
-/

/-- Every entry of the Walsh-Hadamard matrix is 1 or -1. -/
theorem walsh_hadamard_is_sign (n : ℕ) (x y : Fin (2^n)) :
    walsh_hadamard n x y = 1 ∨ walsh_hadamard n x y = -1 := by
  unfold walsh_hadamard
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl
