import AFTD.Prelude

/-!
# schur_phase_eta

Topic: quantum   Node: 6bd75922d200

Provenance: helper lemma. step towards schur_full_order_linear_deficit

schur_phase_eta is the primitive twelfth root of unity exp(i*pi/6) written algebraically as sqrt 3 / 2 + (1 / 2) i.
-/

/-- The primitive twelfth root of unity exp(i*pi/6), in algebraic form; all gadget coordinates are powers of it. -/
noncomputable def schur_phase_eta : ℂ := (Real.sqrt 3 / 2 : ℝ) + (1 / 2 : ℝ) * Complex.I
