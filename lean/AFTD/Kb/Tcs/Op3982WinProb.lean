import AFTD.Prelude
import AFTD.Kb.Tcs.Op3982WordCount

/-!
# op_3982_win_prob

Topic: combinatorics   Node: 35ede93ce472

Provenance: helper lemma. step towards op_3982_multiple_sign_changes

Win probability of pattern X against pattern Y after n letters: the total product-measure probability of the words of length n in which Y occurs strictly fewer times than X.
-/

/-- Product-measure win probability of X over Y at length n, extracted verbatim from the target statement's `win_prob`. -/
noncomputable def op_3982_win_prob {α : Type*} [Fintype α] [DecidableEq α] {ℓ : ℕ} (p : α → ℝ) (n : ℕ) (X Y : Fin ℓ → α) : ℝ := ∑ w : Fin n → α, if op_3982_word_count Y w < op_3982_word_count X w
    then (∏ i : Fin n, p (w i)) else 0
