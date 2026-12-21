import AFTD.Prelude

/-!
# is_squarefree_seq

Topic: combinatorics   Node: 9a2081bc624b

Provenance: helper lemma. step towards formula_fragments_len_two_avoidability_index_atleast_three

An infinite word $w : \mathbb{N} \to \alpha$ is squarefree if no two adjacent equal blocks occur: for no $i$ and $m > 0$ is $w(i+j) = w(i+m+j)$ for all $j < m$.
-/

/-- An infinite word is squarefree if it has no square factor xx with x nonempty. -/
def is_squarefree_seq {α : Type*} (w : ℕ → α) : Prop := ∀ i m : ℕ, 0 < m → ¬ (∀ j : ℕ, j < m → w (i + j) = w (i + m + j))
