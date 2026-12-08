import AFTD.Prelude
import AFTD.Kb.Tcs.HasDegreeLe

/-!
# vectorial_has_degree_le

Topic: cryptography   Node: 93be910b4cd8

Provenance: formalization of a published result. Source: arXiv:2612.07480, Section 2

A vectorial function F : (Fin n → ZMod 2) → (Fin m → ZMod 2) has algebraic degree at most d if all its coordinate functions have algebraic degree at most d.
-/

/-- A vectorial Boolean function F has algebraic degree at most d if each of its coordinate functions has algebraic degree at most d. -/
def vectorial_has_degree_le {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (d : ℕ) : Prop := ∀ j : Fin m, has_degree_le (fun x => F x j) d
