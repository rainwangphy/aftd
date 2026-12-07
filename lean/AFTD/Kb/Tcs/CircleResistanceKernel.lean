import AFTD.Prelude

/-!
# circle_resistance_kernel

Topic: graphs   Node: 55f240ff0ad0

Provenance: formalization of a published result. Source: OP-3097

For any real number t, circle_resistance_kernel t is defined as {t} * (1 - {t}), where {t} = Int.fract t is the fractional part of t in [0, 1).
-/

/-- The unit-circle resistance kernel R(t) = {t}(1 - {t}), where {t} in [0, 1) is the fractional part. -/
noncomputable def circle_resistance_kernel (t : ℝ) : ℝ := Int.fract t * (1 - Int.fract t)
