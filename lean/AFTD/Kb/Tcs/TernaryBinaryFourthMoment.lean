import AFTD.Prelude
import AFTD.Kb.Tcs.TrifferentEmbedWord

/-!
# ternary_binary_fourth_moment

Topic: information   Node: 6cc94c3db28b

Provenance: formalization of a published result. Source: Girardi, Della Fiore, Lami & Dalai, arXiv:2612.20309, eq. (24)

For a ternary code $C$ of length $n$ and a real weight function $a$, the binary fourth moment is the sum of $a(x) a(y) a(z) a(w)$ over all ordered quadruples $(x, y, z, w) \in C^4$ satisfying $\iota(x) + \iota(y) = \iota(z) + \iota(w)$ under the coordinatewise binary embedding $\iota$.
-/

/-- The fourth moment of a real weight function on a ternary code under binary embedding. -/
def ternary_binary_fourth_moment {n : ℕ} (C : Finset (Fin n → Fin 3)) (a : (Fin n → Fin 3) → ℝ) : ℝ := ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, ∑ w ∈ C,
  if trifferent_embed_word x + trifferent_embed_word y = trifferent_embed_word z + trifferent_embed_word w
  then a x * a y * a z * a w else 0
