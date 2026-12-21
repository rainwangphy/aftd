import AFTD.Prelude

/-!
# list_has_square_of_period

Topic: combinatorics   Node: 85982352f101

Provenance: helper lemma. step towards formula_fragments_len_two_avoidability_index_atleast_three

A finite list $u$ has a square of period $m$ (i.e. a factor $xx$ with $|x| = m \ge 1$) if some index $i$ satisfies $i + 2m \le |u|$ and the two length-$m$ blocks starting at $i$ and $i+m$ agree.
-/

/-- A finite word contains a square of period m: two adjacent equal blocks of length m. -/
def list_has_square_of_period {α : Type*} (u : List α) (m : ℕ) : Prop := 0 < m ∧ ∃ i : ℕ, i + 2 * m ≤ u.length ∧ (u.drop i).take m = (u.drop (i + m)).take m
