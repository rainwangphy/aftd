import AFTD.Prelude

/-!
# triangular_three_center_card

Topic: estimation   Node: c592c4a57748

Provenance: helper lemma. folklore

For any real numbers $a, b, c$ with $a > 0$, the triangular three-center codebook $\{(-a, c), (0, -b), (a, c)\}$ has cardinality 3.
-/

/-- The triangular three-center codebook has cardinality 3 when a is strictly positive. -/
theorem triangular_three_center_card (a b c : ℝ) (ha : 0 < a) :
    (({(-a, c), (0, -b), (a, c)} : Finset (ℝ × ℝ))).card = 3 := by
  rw [Finset.card_eq_three]
  refine ⟨(-a, c), (0, -b), (a, c), ?_, ?_, ?_, rfl⟩
  · intro h
    have h1 : -a = 0 := by simpa using congrArg Prod.fst h
    linarith
  · intro h
    have h1 : -a = a := by simpa using congrArg Prod.fst h
    linarith
  · intro h
    have h1 : 0 = a := by simpa using congrArg Prod.fst h
    linarith
