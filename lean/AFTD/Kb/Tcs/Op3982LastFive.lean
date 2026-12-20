import AFTD.Prelude

/-!
# op_3982_lastFive

Topic: combinatorics   Node: c20928926185

Provenance: helper lemma. step towards op_3982_multiple_sign_changes

The last five letters of a word of length n ≥ 5, listed from the last letter backwards: i ↦ w(n − 1 − i).
-/

/-- Last five letters of a word (reverse order), the transfer state's memory of the past. -/
def op_3982_lastFive {n : ℕ} (hn : 5 ≤ n) (w : Fin n → Bool) : Fin 5 → Bool := fun i => w ⟨n - 1 - i.val, by omega⟩
