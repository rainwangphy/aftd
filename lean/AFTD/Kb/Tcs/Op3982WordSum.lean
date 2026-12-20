import AFTD.Prelude
import AFTD.Kb.Tcs.Op3982WordCount
import AFTD.Kb.Tcs.Op3982WA
import AFTD.Kb.Tcs.Op3982WB
import AFTD.Kb.Tcs.Op3982WtOfWord

/-!
# op_3982_wordSum

Topic: combinatorics   Node: 3f2cc67413b0

Provenance: helper lemma. step towards op_3982_multiple_sign_changes

Integer numerator of the witness lead: the sum of op_3982_wtOfWord over the words where B occurs strictly more often than A, minus the same sum over the words where A occurs strictly more often than B.
-/

/-- 76^n times the witness lead, as an exact integer sum over Bool words. -/
def op_3982_wordSum (n : ℕ) : ℤ := ∑ w : Fin n → Bool,
    if op_3982_word_count (ℓ := 6) op_3982_wA w < op_3982_word_count (ℓ := 6) op_3982_wB w then
      op_3982_wtOfWord w
    else if op_3982_word_count (ℓ := 6) op_3982_wB w < op_3982_word_count (ℓ := 6) op_3982_wA w then
      - op_3982_wtOfWord w
    else 0
