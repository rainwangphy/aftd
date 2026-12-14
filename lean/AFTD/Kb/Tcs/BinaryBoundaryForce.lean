import AFTD.Prelude
import AFTD.Kb.Tcs.ThirdColour

/-!
# binary_boundary_force

Topic: combinatorics   Node: b73c41af2fe8

Provenance: formalization of a published result. Source: arXiv:2612.08173 Section 2

The deterministic colour in Fin 3 forced at the root of a complete binary tree of height h by a leaf colouring, or none if no colour is forced.
-/

/-- Deterministic forcing function for height-h binary boundaries under proper 3-colourings. -/
def binary_boundary_force : (h : ℕ) → ((Fin h → Bool) → Fin 3) → Option (Fin 3)
  | 0, f => some (f (fun i => Fin.elim0 i))
  | h + 1, f =>
    let left_force := binary_boundary_force h (fun w => f (Fin.cons false w))
    let right_force := binary_boundary_force h (fun w => f (Fin.cons true w))
    match left_force, right_force with
    | some c₁, some c₂ => if c₁ ≠ c₂ then some (third_colour c₁ c₂) else none
    | _, _ => none
