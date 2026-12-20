import AFTD.Prelude

/-!
# op_3982_word_count

Topic: combinatorics   Node: aff4d1fc3a3b

Provenance: helper lemma. step towards op_3982_multiple_sign_changes

Number of overlapping occurrences of the pattern X (of length ℓ) in the word w of length n: the cardinality of the set of starting positions i < n + 1 - ℓ at which X occurs contiguously in w.
-/

/-- Overlapping occurrence count of a pattern of length ℓ in a word of length n, extracted verbatim from the target statement's `word_count`. -/
def op_3982_word_count {α : Type*} [Fintype α] [DecidableEq α] {ℓ : ℕ} {n : ℕ} (X : Fin ℓ → α) (w : Fin n → α) : ℕ := ((Finset.range (n + 1 - ℓ)).filter (fun i =>
    if h : i + ℓ ≤ n then ∀ j : Fin ℓ, w ⟨i + j.val, by omega⟩ = X j
    else False)).card
