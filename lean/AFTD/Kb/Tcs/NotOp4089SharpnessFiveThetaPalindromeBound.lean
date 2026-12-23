import AFTD.Prelude
import AFTD.Kb.Tcs.ThetaPalindromicConjugatesLeFour
import AFTD.Kb.Tcs.IsAntimorphicInvolution
import AFTD.Kb.Tcs.IsThetaPalindrome
import AFTD.Kb.Tcs.ThetaPalindromicConjugates

/-!
# not_op_4089_sharpness_five_theta_palindrome_bound

Topic: combinatorics   Node: 063f6cf40130

Provenance: original. Related work: OP-4089, arXiv:2612.29551 Sections 4 and 7. New overlap argument for square prefixes of the image word, using the two conjugate forms in Section 4. The source asks whether five is sharp. IN-2588, experiment 74184.

There is no finite alphabet α with a Fintype instance, antimorphic involution θ on List α, and word w over α such that w is not a θ-palindrome and the set of θ-palindromic θ-conjugates of w has cardinality exactly five.
-/

theorem not_op_4089_sharpness_five_theta_palindrome_bound :
    ¬ (∃ (α : Type) (_ : Fintype α) (θ : List α → List α) (_ : is_antimorphic_involution θ)
      (w : List α), ¬is_theta_palindrome θ w ∧
      (theta_palindromic_conjugates θ w).ncard = 5) := by
  rintro ⟨α,_,θ,inv,w,nonpal,h⟩
  have le := theta_palindromic_conjugates_le_four θ inv w nonpal
  omega
