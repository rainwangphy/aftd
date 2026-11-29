import AFTD.Prelude
import AFTD.Kb.Tcs.TrifferentIsBad

/-!
# trifferent_is_bad_of_eq

Topic: information   Node: ad1b18db4003

Provenance: helper lemma. arXiv:2611.33212, Section 2.1

For any ternary words $x, y \in (\mathrm{Fin}\,3)^n$, the triple $(x, x, y)$ has no rainbow coordinate, and is therefore bad.
-/

/-- A triple of ternary words in which two words coincide is always bad. -/
lemma trifferent_is_bad_of_eq {n : ℕ} (x y : Fin n → Fin 3) : trifferent_is_bad x x y := by
  intro i
  have h : ({x i, x i, y i} : Finset (Fin 3)) = {x i, y i} := by simp
  rw [h]
  exact Finset.card_le_two
