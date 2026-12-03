import AFTD.Prelude
import AFTD.Kb.Tcs.MagicRectangleSubsets
import AFTD.Kb.Tcs.MagicRectangleMu
import AFTD.Kb.Tcs.MagicRectangleV

/-!
# magic_rectangle_h

Topic: quantum   Node: 64eb6657b3c4

Provenance: formalization of a published result. Source: arXiv:2612.01489 eq. (19)

For n ≥ 2, the endpoint coefficient h_n = - (1/2) * ∑ T, mu(|T|) * v_{T, 0} * v_{T, 1} summing over all nonempty proper subsets T of Fin n, and 0 for n < 2.
-/

/-- The endpoint coefficient h_n = -1/2 * sum_T mu_{|T|} v_{T, 1} v_{T, 2}. -/
noncomputable def magic_rectangle_h (n : ℕ) : ℝ := if hn : 2 ≤ n then
    let j0 : Fin n := ⟨0, lt_of_lt_of_le (by decide) hn⟩
    let j1 : Fin n := ⟨1, hn⟩
    (- (1 / 2 : ℝ)) * ∑ T ∈ magic_rectangle_subsets n,
      (magic_rectangle_mu n T.card * magic_rectangle_v n T j0 * magic_rectangle_v n T j1)
  else 0
