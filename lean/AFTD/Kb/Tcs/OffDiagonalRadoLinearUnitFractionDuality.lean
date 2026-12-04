import AFTD.Prelude
import AFTD.Kb.Tcs.LinearEquation
import AFTD.Kb.Tcs.UnitFractionEquation
import AFTD.Kb.Tcs.HasOffDiagonalRado
import AFTD.Kb.Tcs.OffDiagonalRadoLinearUnitFractionOfCommonMultiple

/-!
# off_diagonal_rado_linear_unit_fraction_duality

Topic: combinatorics   Node: b3af3e170d2f

Provenance: formalization of a published result. Source: arXiv:2612.02949 Lemma 2.4 -- Off-diagonal Rado numbers for equations with unit fractions

Let k, l ≥ 2 be natural numbers. If the off-diagonal Rado number f(L_k, U_l) exists (that is, there exists m such that every 2-coloring of {1, ..., m} contains a Red solution to L_k or a Blue solution to U_l), then the off-diagonal Rado number f(L_l, U_k) also exists (there exists L such that every 2-coloring of {1, ..., L} contains a Red solution to L_l or a Blue solution to U_k).
-/

/-- Duality of existence for linear and unit-fraction off-diagonal Rado numbers (Lemma 2.4). -/
theorem off_diagonal_rado_linear_unit_fraction_duality
    (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) :
    (∃ m, has_off_diagonal_rado (linear_equation k) (unit_fraction_equation l) m) →
    ∃ L, has_off_diagonal_rado (linear_equation l) (unit_fraction_equation k) L := by
  rintro ⟨m, hm⟩
  refine ⟨m.factorial, ?_⟩
  apply off_diagonal_rado_linear_unit_fraction_of_common_multiple k l m m.factorial hk hl
  · exact Nat.factorial_pos m
  · intro a ha
    rw [Finset.mem_Icc] at ha
    exact Nat.dvd_factorial ha.1 ha.2
  · exact hm
