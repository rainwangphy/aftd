import AFTD.Prelude
import AFTD.Kb.Tcs.TrifferentEmbedLetter

/-!
# trifferent_embed_word

Topic: combinatorics   Node: 462f9db7a5ba

Provenance: formalization of a published result. Source: arXiv:2612.20309, Section 2.2

The coordinatewise binary embedding of a ternary word x : Fin n → Fin 3 of length n into Fin n → Fin 2 → ZMod 2, defined by composing x with trifferent_embed_letter.
-/

/-- Coordinatewise binary vector embedding of a ternary word. -/
def trifferent_embed_word {n : ℕ} (x : Fin n → Fin 3) : Fin n → Fin 2 → ZMod 2 := trifferent_embed_letter ∘ x
