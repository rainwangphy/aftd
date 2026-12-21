import AFTD.Prelude

/-!
# formula_is_factor

Topic: combinatorics   Node: 9530f08f0834

Provenance: formalization of a published result. Source: arXiv:2612.26006 Sec. 1

A finite word $u$ is a factor of an infinite word $w : ℕ → A$ if there is an index $i$ such that $u$ equals the subword of $w$ of length $|u|$ starting at position $i$.
-/

/-- A finite word is a factor of an infinite word if it appears as a contiguous subword starting at some position. -/
def formula_is_factor {A : Type*} (u : List A) (w : ℕ → A) : Prop := ∃ i : ℕ, u = (List.range u.length).map (fun j => w (i + j))
