import AFTD.Prelude

/-!
# cv_reference_odds

Topic: quantum_mechanics   Node: 78c71d66cac5

Provenance: formalization of a published result. Source: arXiv:2612.01750

The function cv_reference_odds takes arguments j : ℕ, d : ℕ, and the base odds x : ℝ directly, defined recursively by cv_reference_odds 0 d x = x, cv_reference_odds (j + 1) 0 x = x, and cv_reference_odds (j + 1) (d + 1) x = cv_reference_odds (j + 1) d x * (1 + cv_reference_odds j d x).
-/

/-- Reference odds recurrence R_j(d) for continuous-variable series-parallel quantum repeaters. -/
def cv_reference_odds : ℕ → ℕ → ℝ → ℝ
  | 0, _, x => x
  | _ + 1, 0, x => x
  | j + 1, d + 1, x => cv_reference_odds (j + 1) d x * (1 + cv_reference_odds j d x)
