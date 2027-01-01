import AFTD.Prelude

/-!
# p4_uniform_rainbow_density

Topic: combinatorics   Node: d6af7b355d12

Provenance: formalization of a published result. Source: arXiv:2612.51107:161

The benchmark rainbow density U_{P_4, q} = (q)_3 / q^3 for the path P_4 on 4 vertices under independent uniform q-colouring.
-/

/-- The uniform benchmark rainbow density for the path P_4. -/
noncomputable def p4_uniform_rainbow_density (q : ℕ) : ℝ := (Nat.descFactorial q 3 : ℝ) / (q : ℝ) ^ 3
